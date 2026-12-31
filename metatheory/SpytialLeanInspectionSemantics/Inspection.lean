module

public meta import SpytialLean.InContext
public meta import SpytialLeanInspectionSemantics.Relevance
-- Unfold the implementation and MetaM's bind in the proofs below.
import all SpytialLean.Context
import all SpytialLean.InContext
import all Init.System.ST
import all Init.Control.StateRef

namespace SpytialLean

open Lean Meta

public meta section

private theorem toOption_ok {x : Except ε α} {y : α} :
    x.toOption = some y ↔ x = .ok y := by cases x <;> simp [Except.toOption]

/--
Fix the Lean environment and a local context Γ of variables, definitions and
hypotheses. Write `inspect Γ t = (v, K)` when inspecting the open term `t` returns
`i`. Here `v` is the reduced term `i.root` and `K` consists of the types of the
proof terms in `i.proofs`.

**Soundness of fact collection.** If `inspect Γ t = (v, K)`, then `t` and
`v` are definitionally equal and each `q ∈ K` has a proof in Γ.

    inspect Γ t = (v, K)  ⟹  Γ ⊢ t ≡ v  ∧  (∀ q ∈ K, Γ ⊢ q)

Pick any assignment satisfying Γ. Give each term its value under that one
assignment. All the relationships in `K` hold of those very values.
-/
theorem inspect_sound {env : Environment} {Γ : LocalContext} {t : Expr}
    {cfg : InspectionConfig} {i : InspectionContext}
    (success : MonadAttach.CanReturn (inspect env Γ t cfg) i) :
    Kernel.isDefEqGuarded env Γ t i.root ∧
    ∀ p ∈ i.proofs, p.hasSorry = false ∧
      ∃ q, Kernel.check env Γ p = .ok q ∧ isProposition env Γ q := by
  -- CanReturn supplies an actual successful execution. Both error paths are impossible.
  obtain ⟨mc, ms, cc, cs, s, s', h⟩ := success
  change EST.bind (collectEvidence Γ t cfg mc ms cc cs) _ s = .ok i s' at h
  unfold EST.bind at h
  split at h
  · dsimp only at h
    split at h
    · rename_i ok
      cases h
      simpa only [Bool.and_eq_true, Array.all_eq_true_iff_forall_mem,
        Bool.not_eq_true', Option.any_eq_true, toOption_ok] using ok
    · cases h
  · cases h

private theorem returns_bind {a : MetaM α} {k : α → MetaM β} {b : β}
    (h : MonadAttach.CanReturn (a >>= k) b) :
    ∃ x, MonadAttach.CanReturn a x ∧ MonadAttach.CanReturn (k x) b := by
  obtain ⟨mc, ms, cc, cs, s, s', h⟩ := h
  change EST.bind (a mc ms cc cs) _ s = .ok b s' at h
  unfold EST.bind at h
  split at h
  · exact ⟨_, ⟨mc, ms, cc, cs, s, _, by assumption⟩, ⟨mc, ms, cc, cs, _, s', h⟩⟩
  · cases h

/--
Inspection tells us which facts hold. Why does a fact belong in the datum for this value?

Start with `v` and its parts. Follow a fact about a term we have reached to the other
terms it concerns. A negative fact can connect terms without asserting a positive tuple.

**Relevance of relationalization.** If the root-only relationalization of
`(v, K)` returns `d`, then `d` was built from `v` and a subset of `K`. Every fact in
that subset has a finite chain back to `v`.
-/
theorem relationalize_relevant {subject : Expr} {i : InspectionContext}
    {cfg : WalkConfig} {obs preds : Array Expr} {d : ContextView}
    (success : MonadAttach.CanReturn (relationalizeValue subject i cfg obs preds) d) :
    ∃ (t : ContextTerms i.proofs) (used : Array (FactTerms i.proofs)),
      MonadAttach.CanReturn (contextTerms i cfg obs) t ∧
      (∀ f ∈ used, Relevant t f) ∧ d.context = i.withFacts used ∧
      MonadAttach.CanReturn (contextView subject (i.withFacts used) cfg obs preds) d := by
  unfold relationalizeValue at success
  obtain ⟨t, ht, hd⟩ := returns_bind success
  refine ⟨t, relevantFacts t, ht, ?_, ?_, hd⟩
  · exact fun _ mem => mem_relevantFacts.mp mem
  · unfold contextView at hd
    obtain ⟨⟨_, _, _, _, _⟩, _, hd⟩ := returns_bind hd
    obtain ⟨⟨_, _⟩, _, hd⟩ := returns_bind hd
    obtain ⟨_, _, _, _, _, _, _, _, h⟩ := returns_bind hd
    cases h
    rfl

/-- A proof of P for *every* assignment satisfying Γ. Abstract the original
    variables and hypotheses in dependency order and check in the empty local context. -/
@[expose] def Entails (env : Environment) (Γ : LocalContext) (P : Expr) : Prop :=
  let statement := Γ.mkForall Γ.getFVars P (generalizeNondepLet := true)
  ∃ proof type, proof.hasSorry = false ∧ Kernel.check env {} proof = .ok type ∧
    Kernel.isDefEqGuarded env {} statement type ∧ isProposition env {} statement

/-- From the IDs alone, the interpretation recovers the type tags and named selectors.
    Each atom has one Lean term in Γ, agreeing with any literal value in the datum.
    The root denotes e and every ordered tuple states a consequence of Γ. -/
structure Sound (env : Environment) (Γ : LocalContext) (e : Expr)
    (I : RootedJsonDataInstance) (ι : Interpretation) : Prop where
  vocabulary : MonadAttach.CanReturn (ι.vocabulary env Γ I)
    (I.data.atoms.map (·.type), (ι.named I).map (·.1.name))
  atoms : ∀ a ∈ I.data.atoms, ∃ t, ι.atom? I a.id = some t ∧
    t.hasSorry = false ∧ a.namesLocal Γ t ∧
    (∃ α, Kernel.check env Γ t = .ok α) ∧
    (t.isLit → (I.literal? a).isSome) ∧
    ∀ v, I.literal? a = some v → Kernel.isDefEqGuarded env Γ t v
  root : ∃ t α u, ι.atom? I I.root = some t ∧
    Entails env Γ (mkApp3 (mkConst ``Eq [u]) α e t)
  tuples : ∀ r ∈ I.data.relations, ∀ row ∈ r.tuples,
    ∃ args P, ι.columns? I row = some args ∧
      ι.relationship? env Γ r row args = some P ∧ Entails env Γ P

private theorem checked_sound {env : Environment} {Γ : LocalContext} {e : Expr} {d : ContextView}
    (checked : MonadAttach.CanReturn (d.check env Γ e) ()) :
    Sound env Γ e d.rooted d.interpretation := by
  unfold ContextView.check at checked
  obtain ⟨names, hn, rest⟩ := returns_bind checked
  obtain ⟨proofs, _, mc, ms, cc, cs, s, s', h⟩ := returns_bind rest
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i ok
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨namesEq, atoms⟩, claims⟩ := ok
  have claim (q : Option Expr) (mem : q ∈ d.interpretation.claims env Γ e d.rooted) :
      ∃ P, q = some P ∧ Entails env Γ P := by
    have valid := (Array.all_eq_true_iff_forall_mem.mp claims) q mem
    simp only [Option.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', toOption_ok] at valid
    obtain ⟨P, rfl, p, _, ⟨⟨hp, type, ht, he⟩, hq⟩⟩ := valid
    exact ⟨P, rfl, Γ.mkLambda Γ.getFVars p (generalizeNondepLet := true), type,
      hp, ht, he, hq⟩
  constructor
  · exact namesEq ▸ hn
  · intro a ha
    have valid := Array.all_eq_true_iff_forall_mem.mp atoms a ha
    simp only [Option.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Option.all_eq_true] at valid
    obtain ⟨t, ht, ⟨⟨⟨⟨hp, named⟩, typed⟩, literal⟩, agrees⟩⟩ := valid
    refine ⟨t, ht, hp, named, ?_, ?_, agrees⟩
    · simpa only [Option.isSome_iff_exists, toOption_ok] using typed
    · intro h
      exact literal.resolve_left (by simp [h])
  · obtain ⟨P, h, proof⟩ := claim (d.interpretation.atom? d.rooted
      d.rooted.root >>= Interpretation.equation? env Γ e) (by simp [Interpretation.claims])
    obtain ⟨t, ht, eq⟩ := Option.bind_eq_some_iff.mp h
    unfold Interpretation.equation? at eq
    obtain ⟨α, _, h⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨sort, hs, h⟩ := Option.bind_eq_some_iff.mp h
    cases sort <;> try contradiction
    case sort u =>
      change some (mkApp3 (mkConst ``Eq [u]) α e t) = some P at h
      rw [← Option.some.inj h] at proof
      exact ⟨t, α, u, ht, proof⟩
  · intro r hr row ht
    obtain ⟨P, hp, proof⟩ := claim (d.interpretation.columns? d.rooted row
        >>= d.interpretation.relationship? env Γ r row) (by
      unfold Interpretation.claims
      exact Array.mem_append.mpr (.inr (Array.mem_flatMap.mpr
        ⟨r, hr, Array.mem_map.mpr ⟨row, ht, rfl⟩⟩)))
    obtain ⟨args, ha, h⟩ := Option.bind_eq_some_iff.mp hp
    exact ⟨args, P, ha, h, proof⟩

/--
**Soundness of inspection.** Fix an assignment satisfying Γ. Give each term its
value under that assignment. If built-in inspection succeeds, the root has the
value of e and every relationship in the final instance holds of those very values.
This includes tuples added by observations.
-/
theorem datum_sound {env : Environment} {Γ : LocalContext} {e : Expr}
    {walk : WalkConfig} {cfg : InspectionConfig} {obs preds : Array Expr}
    {status : ContextViewStatus} {d : ContextView}
    (returned : MonadAttach.CanReturn (inspectAt env Γ e walk cfg obs preds) (status, some d))
    (builtin : d.evidence.usesCustom = false) :
    Sound env Γ e d.rooted d.interpretation := by
  unfold inspectAt at returned
  obtain ⟨i, _, h⟩ := returns_bind returned
  unfold inspectPreparedAt at h
  split at h
  · obtain ⟨_, _, _, _, _, _, h⟩ := h
    cases h
  · obtain ⟨view, _, h⟩ := returns_bind h
    dsimp only at h
    split at h
    · obtain ⟨_, _, _, _, _, _, h⟩ := h
      cases h
      rename_i custom
      simp [builtin] at custom
    · obtain ⟨⟨⟩, checked, _, _, _, _, _, _, h⟩ := returns_bind h
      cases h
      exact checked_sound checked

end

end SpytialLean
