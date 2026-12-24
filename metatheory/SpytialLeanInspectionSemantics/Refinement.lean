module

public import SpytialLeanInspectionSemantics.Query

public section

/-!
# Do we have to finish evaluating the term?

We can walk the term as it stands. If we have a proof of an equality, we can also
walk the term on the other side of the equality. Both walks are sound, even if
evaluation never finishes. If evaluation does finish, what happens to the fields
we have already seen?

Evaluation preserves every constructor we can see. It may reduce arguments of the
constructor, so the terms in those fields can change. This is where we use semantic
atoms. The denotations of the arguments stay the same. Every field we have already
reported therefore occurs in the walk of the result.
-/

namespace SpytialLean.Semantics

universe u v w x

section Instances

variable {World : Type w} {Ty : Type u} {Γ : Context World} {σ : Signature Ty}
  {M : Model World σ} {a b c d : Instance Γ M}

theorem Instance.ContainedIn.refl (a : Instance Γ M) : a.ContainedIn a :=
  ⟨fun _ h => h, fun _ h => h⟩

theorem Instance.ContainedIn.trans (ab : a.ContainedIn b) (bc : b.ContainedIn c) :
    a.ContainedIn c :=
  ⟨fun x h => bc.atoms x (ab.atoms x h), fun t h => bc.tuples t (ab.tuples t h)⟩

theorem Instance.ContainedIn.union (ab : a.ContainedIn b) (cd : c.ContainedIn d) :
    (a.union c).ContainedIn (b.union d) :=
  ⟨fun x => Or.imp (ab.atoms x) (cd.atoms x), fun t => Or.imp (ab.tuples t) (cd.tuples t)⟩

/-- The same atom in an instance containing more information. -/
@[expose] def Instance.ContainedIn.includeNode (le : a.ContainedIn b) {i : Ty}
    (node : a.Node i) : b.Node i :=
  ⟨node.val, le.atoms _ node.property⟩

/-- In particular, a path keeps all its intermediate nodes and all its edges. -/
theorem Instance.ContainedIn.query (le : a.ContainedIn b) {i j : Ty} (q : Query σ i j)
    {s : a.Node i} {t : a.Node j} (answer : q.eval a.edges s t) :
    q.eval b.edges (le.includeNode s) (le.includeNode t) :=
  Query.map le.includeNode (fun _ _ _ _ h => le.tuples _ h) q answer

end Instances

variable {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty} {base : Signature Ty}
  {Γ : Context World} {sem : Semantics World L base Γ} {p : Program L} {i : Ty}

theorem Semantics.root_retained (sem : Semantics World L base Γ) (e : Term L i)
    (root : Atom Γ sem.model i) :
    (Instance.ofAtom root).ContainedIn (sem.walkFrom e root) := by
  cases e with
  | var | op => exact .refl _
  | con => exact Instance.containedIn_union_left _ _

/-- We need only the equality to read the structure already visible on its right-hand
side. Neither term needs to evaluate. -/
theorem proof_walk_sound {e repr : Term L i}
    (proved : Entails Γ (equalityFact (sem.denote e) (sem.denote repr))) :
    (sem.walkFrom repr (sem.denote e)).Sound :=
  sem.walkFrom_sound _ _ fun w h => proved w h h

/-- Normalizing a representation preserves the structure we could already inspect.
The root can be the denotation of the selected term or of any term proved equal to it. -/
theorem Eval.preserves_structure (rules : sem.Implements p) {e v : Term L i} (ev : Eval p e v)
    (root : Atom Γ sem.model i) : (sem.walkFrom e root).ContainedIn (sem.walkFrom v root) := by
  induction ev using Eval.rec (motive_2 := fun args vals _ =>
      ∀ (c : L.Constructor) (pos : Nat) (owner : Atom Γ sem.model (L.result c)),
        (sem.walkFields c pos owner args).ContainedIn (sem.walkFields c pos owner vals)) with
  | var => exact .refl _
  | @con c _ _ _ fields => exact .union (.refl _) (fields c 0 root)
  | op | stuck => exact sem.root_retained _ root
  | nil => exact .refl _
  | cons head _ first rest c pos owner =>
    have same := atom_eq_of_equalInContext (Eval.sound rules head)
    simp only [Semantics.walkFields, same]
    refine .union ?_ (rest c (pos + 1) owner)
    split
    · exact .union (.refl _) (first _)
    · exact .refl _

/-- The plan need only record the result of this evaluation. This applies to direct
computation and to evaluation of a representation obtained by deduction. -/
theorem inspect_retains_structure {Root : Type x} {knowledge : ContextEvidence World Root}
    {e repr : Term L i} (plan : InspectionPlan sem p knowledge e)
    (entry : ExposureContribution sem p knowledge e) (recorded : entry ∈ plan.exposures)
    (facts : knowledge.Sound Γ) (rules : sem.Implements p) (ev : Eval p repr entry.value) :
    (sem.walkFrom repr (sem.denote e)).ContainedIn (inspect sem p knowledge e plan).erase := by
  have same := atom_eq_of_equalInContext (entry.evidence.equalInContext facts rules)
  have kept := ev.preserves_structure rules (sem.denote e)
  rw [same] at kept ⊢
  exact kept.trans (inspect_contains_recorded_structure plan entry recorded facts rules)

end SpytialLean.Semantics
