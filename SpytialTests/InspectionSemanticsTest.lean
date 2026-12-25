module

import SpytialLeanInspectionSemantics
meta import SpytialLeanInspectionSemantics.Relevance
meta import Lean.Util.CollectAxioms

/-!
# Why positive answers?

There are two possible assignments to x. The inspection records R(x, false).
Both R and S hold everywhere. At the assignment x = false, two different
contextual atoms denote the same value.
-/

namespace SpytialLean.Semantics.QueryBoundary

def σ : Signature Unit := ⟨Bool, fun _ => [(), ()]⟩
def model : Model Bool σ := ⟨fun _ => Bool, fun _ _ _ => True⟩
def Γ : Context Bool := fun _ => True

def x : Atom Γ model () := fun w _ => w
def zero : Atom Γ model () := fun _ _ => false
def data : Instance Γ model :=
  .ofTuple ⟨true, .cons x (.cons zero .nil)⟩

def left : data.Node () := ⟨x, List.Mem.head _⟩
def right : data.Node () := ⟨zero, List.Mem.tail _ (List.Mem.head _)⟩

def R : Query σ () () := .edge true rfl
def S : Query σ () () := .edge false rfl

/-- R − S can select a pair in sound data even though it selects nothing in the model. -/
theorem difference_counterexample :
    data.Sound ∧ R.eval data.edges left right ∧ ¬ S.eval data.edges left right ∧
      ∀ w (s t : Bool), ¬ (R.eval (model.edges w) s t ∧ ¬ S.eval (model.edges w) s t) := by
  refine ⟨Instance.sound_ofTuple _ (fun _ _ => trivial), rfl, ?_, ?_⟩
  · intro present
    have eq : false = true := congrArg Tuple.relation
      (show (⟨false, .cons x (.cons zero .nil)⟩ : Tuple σ (Atom Γ model)) =
        ⟨true, .cons x (.cons zero .nil)⟩ from present)
    contradiction
  · exact fun _ _ _ h => h.2 trivial

/-- Distinct nodes need not be unequal in every compatible assignment. -/
theorem distinct_nodes_can_coincide :
    data.Sound ∧ left ≠ right ∧ left.val false trivial = right.val false trivial := by
  refine ⟨Instance.sound_ofTuple _ (fun _ _ => trivial), ?_, rfl⟩
  intro eq
  have impossible : true = false :=
    congrArg (fun node : data.Node () => node.val true trivial) eq
  contradiction

/-- Projecting away a parameter on each edge does not give a single parameter for a path.
For example, Steps R x y and Steps S y z can share y but use different relations. -/
theorem projection_counterexample :
    ∃ step : Bool → Nat → Nat → Prop,
      (∃ r, step r 0 1) ∧ (∃ r, step r 1 2) ∧ ¬ ∃ r, step r 0 1 ∧ step r 1 2 := by
  refine ⟨fun r i j => i = r.toNat ∧ j = i + 1, ⟨false, rfl, rfl⟩, ⟨true, rfl, rfl⟩, ?_⟩
  rintro ⟨r, ⟨h, _⟩, ⟨k, _⟩⟩
  exact Nat.zero_ne_one (h.trans k.symm)

end SpytialLean.Semantics.QueryBoundary

namespace SpytialLean.Semantics.InspectionTest

inductive Op where
  | expand | loop

abbrev L : Language Unit where
  Constructor := Unit
  result _ := ()
  binders _ := [()]
  role _ _ := .data
  Op := Op
  params _ := []
  opResult _ := ()
  Var _ := Nat

abbrev T := Term L ()
def wrap (t : T) : T := .con () (.cons t .nil)
def expand : T := .op Op.expand .nil
def loop : T := .op Op.loop .nil

def p : Program L where
  rule
    | .expand, _ => some (wrap (.var 1))
    | .loop, _ => some loop

theorem expanded : Eval p expand (wrap (.var 1)) :=
  .op .nil rfl (.con (.cons (.var _) .nil))

def base : Signature Unit := ⟨Unit, fun _ => [(), ()]⟩
def Γ : Context Unit := fun _ => True
def sem : Semantics Unit L base Γ where
  Carrier _ := Nat
  constructor _ args := match args with | .cons x .nil => x + 1
  operation
    | .expand, _ => 2
    | .loop, _ => 0
  var x _ _ := x
  holds _ _ args := match args with | .cons x (.cons y .nil) => x = y + 1

theorem rules : sem.Implements p := by
  intro f args body fires world h
  cases f <;> cases fires <;> rfl

-- Inspecting a term and finishing the computation in a field need not be ordered.
example : (sem.relationalize (wrap expand)).ContainedIn
    (sem.walkFrom (wrap (wrap (.var 1))) (sem.denote (wrap expand))) :=
  (show Eval p (wrap expand) (wrap (wrap (.var 1))) from .con (.cons expanded .nil))
    |>.preserves_structure rules (sem.denote (wrap expand))

-- We can inspect a proved representation without running either side of the equality.
example : (sem.walkFrom (wrap loop) (sem.denote (.var 1))).Sound :=
  proof_walk_sound (sem := sem) (e := (.var 1 : T)) (repr := wrap loop) (fun _ _ _ => rfl)

def more : T := wrap (wrap (.var 0))
def facts : ContextEvidence Unit Unit where
  root := id
  facts := [equalityFact (sem.denote expand) (sem.denote more)]

theorem sound : facts.Sound Γ := by
  intro fact present
  obtain rfl := List.mem_singleton.mp present
  intro _ _ _
  rfl

def field : Field L := ⟨(), 0, ()⟩
def project : Query (base.withFields L) () () := .edge (.inr (.field field)) rfl

theorem functional (w : Unit) (_ : Γ w) : project.Functional (sem.model.edges w) := by
  refine sem.field_functional field ?_ w
  intro xs ys h
  cases xs with | cons x tx =>
  cases ys with | cons y ty =>
  cases tx
  cases ty
  have eq : x = y := Nat.succ.inj h
  rw [eq]

def root (x : T) : (sem.relationalize (wrap x)).Node () :=
  ⟨sem.denote (wrap x), Or.inl rfl⟩

def child (x : T) : (sem.relationalize (wrap x)).Node () :=
  ⟨sem.denote x, Or.inr (Or.inl (Or.inl (List.Mem.tail _ (List.Mem.head _))))⟩

theorem selects (x : T) :
    project.eval (sem.relationalize (wrap x)).edges (root x) (child x) :=
  Or.inr (Or.inl (Or.inl rfl))

-- The proof exposes a second constructor where evaluation leaves a variable.
-- The terms differ syntactically, but the common field still has just one denotation.
example : wrap (.var 1) ≠ more := by
  intro h
  cases h

example : (child (.var 1)).val = (child (wrap (.var 0))).val := by
  have computed := Exposes.evaluation (sem := sem) (knowledge := facts) expanded
  have proved : Exposes sem p facts expand more .proof :=
    .proof (representation := more) (List.Mem.head _)
      (.con (.cons (.con (.cons (.var _) .nil)) .nil))
  funext w h
  exact (sem.relationalize_sound _).agree (sem.relationalize_sound _) project
    (selects _) (selects _) w h (functional w h)
    ((computed.equalInContext sound rules w h).symm.trans (proved.equalInContext sound rules w h))

-- A join whose first edge comes from evaluation and whose second comes from
-- a decoded proposition. The plan is partial and discovery was truncated.
def premise : Proposition L base := .relation () (.cons (.var 1) (.cons (.var 0) .nil))
def limited : ContextEvidence Unit Unit := ⟨id, [premise.fact sem], true⟩
def exposed : ExposureContribution sem p limited expand :=
  ⟨wrap (.var 1), .evaluation, .evaluation expanded⟩
def decoded : KnowledgeContribution sem limited :=
  ⟨premise, sem.relationTuple () (.cons (.var 1) (.cons (.var 0) .nil)), List.Mem.head _, rfl⟩
def mixed : InspectionPlan sem p limited expand where
  exposures := [exposed]
  tuples := [decoded]

def across := project.join (.edge (.inl ()) rfl)

example {Future : Type} (Δ : Context Future) :
    ∀ w, Δ w → across.eval (sem.model.edges ()) (2 : Nat) (0 : Nat) := by
  have justified : limited.Sound Γ := by
    intro fact present
    obtain rfl := List.mem_singleton.mp present
    exact fun _ _ _ => rfl
  let d := (inspect sem p limited expand mixed).erase
  have fields := inspect_contains_recorded_structure mixed exposed (List.Mem.head _) justified rules
  have row := inspect_contains_knowledge mixed decoded (List.Mem.head _)
  let start := fields.includeNode (root (.var 1))
  let mid := fields.includeNode (child (.var 1))
  let last : d.Node () :=
    ⟨sem.denote (.var 0), row.atoms _ (List.Mem.tail _ (List.Mem.head _))⟩
  have answer : across.eval d.edges start last :=
    ⟨mid, fields.query project (selects _), row.tuples _ rfl⟩
  exact reported_query_holds_in_context mixed justified rules across Δ
    (fun _ => ()) (fun _ _ => trivial) start last answer

-- A computed point can be justified even in a snapshot with an unrelated false entry.
def noisy : ContextEvidence Unit Unit := ⟨id, [fun _ => False], true⟩
def point : ComputationContribution sem p :=
  ⟨Op.expand, .nil, wrap (.var 1), expanded⟩
def plan : InspectionPlan sem p noisy expand where
  computations := [point, point]
  tuples := []
  exposures := []

example : ¬ noisy.Sound Γ := fun h => h (List.Mem.head _) () trivial

example : ∀ w (h : Γ w), (sem.graphTuple Op.expand .nil (wrap (.var 1))).Holds w h := by
  apply reported_origin_support plan _ rules (o := .computation)
  exact (inspect_origin_iff plan _ _).mpr ⟨point, List.Mem.head _, rfl⟩

example (t) : ¬ (inspect sem p noisy expand plan).origins t .knowledge := by
  simp [inspect_origin_iff, plan]

-- A computation and a connected equation can independently give the same row.
-- Losing the connection removes only the deduction.
open SpytialLean.Inspection (Candidate)

private def eqn : Proposition L base := .equation expand (wrap (.var 1))
private def known : ContextEvidence Unit Unit := ⟨id, [eqn.fact sem], true⟩
private def result : Candidate (PreparedFact sem known) Nat :=
  ⟨⟨eqn, List.Mem.head _, false⟩, [1], true⟩
private def points : InspectionPlan sem p known expand :=
  { computations := [point], tuples := [], exposures := [] }

example :
    let t := sem.graphTuple Op.expand .nil (wrap (.var 1))
    let view := fun roots => inspect sem p known expand (points.withRootedFacts roots [result])
    (view [1]).origins t .knowledge ∧ ¬ (view [0]).origins t .knowledge ∧
      (view [0]).origins t .computation := by
  refine ⟨(rooted_fact_iff points _ _ _).mpr ?_, ?_, ?_⟩
  · exact ⟨result, .direct (List.Mem.head _) rfl (by simp [Candidate.sharesTerm_iff, result]),
      rfl, rfl⟩
  · intro origin
    obtain ⟨f, connected, _⟩ := (rooted_fact_iff points _ _ _).mp origin
    have absent : f ∉ Candidate.select [0] [result] := by
      apply Candidate.omitted_iff.mpr
      exact ⟨fun _ => True, trivial, by simp [Candidate.sharesTerm_iff, result]⟩
    exact absent (Candidate.selected_iff.mpr connected)
  · exact (inspect_origin_iff _ _ _).mpr ⟨point, List.Mem.head _, rfl⟩

end SpytialLean.Semantics.InspectionTest

namespace SpytialLean.Inspection.RelevanceTest

-- The only route to 2 goes through 1. The ineligible shortcut to 3
-- mustn't let the isolated cycle in, and we preserve order and multiplicity.
private def candidates : List (Candidate Nat Nat) :=
  [⟨2, [2, 1], true⟩, ⟨3, [0, 3], false⟩, ⟨4, [3, 4], true⟩,
   ⟨5, [4, 3], true⟩, ⟨1, [1, 0], true⟩, ⟨2, [2, 1], true⟩]

#guard Candidate.proofs [0] candidates == [2, 1, 2]
#guard Candidate.proofs [3] candidates == [4, 5]
#guard Candidate.proofs [] candidates == []
#guard Candidate.proofs [0, 4] candidates == [2, 4, 5, 1, 2]

-- Row selection comes last. A fact used to draw a value or without a
-- positive interpretation can still be a necessary link.
private def describe (proof : Nat) : Fact Nat :=
  ⟨proof == 1, if proof == 4 then none else some proof⟩

#guard Fact.rows ((Candidate.proofs [0] candidates).map describe) == [2, 2]
#guard Fact.rows ((Candidate.proofs [3] candidates).map describe) == [5]

end SpytialLean.Inspection.RelevanceTest

open SpytialLean.Semantics SpytialLean.Inspection in
#eval show Lean.MetaM Unit from do
  for name in #[``reported_tuple_holds_in_context, ``inspect_origin_iff, ``reported_origin_support,
      ``reported_query_holds_in_context, ``Eval.preserves_structure, ``proof_walk_sound,
      ``inspect_retains_structure, ``Instance.ContainedIn.query, ``Semantics.field_functional,
      ``Semantics.graph_functional, ``Query.Functional.join, ``Instance.Sound.answer_iff,
      ``Instance.Sound.agree, ``rooted_fact_iff, ``Candidate.selected_iff, ``Candidate.omitted_iff,
      ``Candidate.proof_iff, ``Candidate.sharesTerm_iff, ``Fact.row_iff, ``Fact.rooted_row_iff] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected axiom in {name}: {axioms}"
