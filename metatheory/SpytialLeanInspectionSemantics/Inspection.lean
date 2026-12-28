module

public meta import SpytialLean.InContext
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

**Theorem 1 (Soundness of inspection).** If `inspect Γ t = (v, K)`, then `t` and
`v` are definitionally equal and each `q ∈ K` has a proof in Γ.

    inspect Γ t = (v, K)  ⟹  Γ ⊢ t ≡ v  ∧  (∀ q ∈ K, Γ ⊢ q)

Pick any assignment satisfying Γ. Give each term its value under that one
assignment. All the relationships in `K` hold of those very values.
-/
theorem inspect_sound {env : Environment} {Γ : LocalContext} {t : Expr}
    {cfg : InspectionConfig} {i : InspectionContext}
    (success : MonadAttach.CanReturn (inspect env Γ t cfg) i) :
    i.scope = Γ ∧ Kernel.isDefEqGuarded env Γ t i.root ∧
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
      refine ⟨rfl, ?_⟩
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

private theorem returned_view {env : Environment} {subject : Expr} {i : InspectionContext}
    {cfg : WalkConfig} {obs preds : Array Expr} {d : ContextView}
    (success : MonadAttach.CanReturn (contextView env subject i cfg obs preds) d) :
    d.context = i ∧
      (d.evidence.usesCustom = false → MonadAttach.CanReturn (d.check env subject) ()) := by
  unfold contextView at success
  obtain ⟨⟨_, _, _, _, _⟩, _, h⟩ := returns_bind success
  obtain ⟨⟨_, _⟩, _, h⟩ := returns_bind h
  obtain ⟨_, _, h⟩ := returns_bind h
  dsimp only at h
  split at h
  · rename_i custom
    obtain ⟨_, _, _, _, _, _, h⟩ := h
    cases h
    exact ⟨rfl, by simp [custom]⟩
  · obtain ⟨⟨⟩, checked, _, _, _, _, _, _, h⟩ := returns_bind h
    cases h
    exact ⟨rfl, fun _ => checked⟩

/--
Inspection tells us which facts hold. Why does a fact belong in the datum for this value?

Start with `v` and its parts. Follow a fact about a term we have reached to the other
terms it concerns. A negative fact can connect terms without asserting a positive tuple.

**Theorem 2 (Relevance of relationalization).** If the root-only relationalization of
`(v, K)` returns `d`, then `d` was built from `v` and a subset of `K`. Every fact in
that subset has a finite chain back to `v`.
-/
theorem relationalize_relevant {env : Environment} {subject : Expr} {i : InspectionContext}
    {cfg : WalkConfig} {obs preds : Array Expr} {d : ContextView}
    (success : MonadAttach.CanReturn (relationalizeValue env subject i cfg obs preds) d) :
    ∃ (t : ContextTerms i.proofs) (used : Array (FactTerms i.proofs)),
      MonadAttach.CanReturn (contextTerms i cfg obs) t ∧
      (∀ f ∈ used, Relevant t f) ∧ d.context = i.withFacts used ∧
      MonadAttach.CanReturn (contextView env subject (i.withFacts used) cfg obs preds) d := by
  unfold relationalizeValue at success
  obtain ⟨t, ht, hd⟩ := returns_bind success
  refine ⟨t, (relevantFacts t).unattach, ht, ?_, ?_, hd⟩
  · intro f mem
    obtain ⟨h, _⟩ := Array.mem_unattach.mp mem
    exact h
  · exact (returned_view hd).1

/-- The reading must exist, and the kernel must accept a proof of that very proposition. -/
def Proved (env : Environment) (Γ : LocalContext) (claim : Option Expr) : Prop :=
  ∃ q p type, claim = some q ∧ p.hasSorry = false ∧ Kernel.check env Γ p = .ok type ∧
    Kernel.isDefEqGuarded env Γ q type ∧ isProposition env Γ q

private theorem checked_claim {env : Environment} {subject : Expr} {d : ContextView}
    (success : MonadAttach.CanReturn (d.check env subject) ())
    {q : Option Expr} (mem : q ∈ d.claims env subject) : Proved env d.context.scope q := by
  unfold ContextView.check at success
  obtain ⟨proofs, _, mc, ms, cc, cs, s, s', h⟩ := returns_bind success
  dsimp only at h
  split at h
  · rename_i ok
    have valid := (Array.all_eq_true_iff_forall_mem.mp ok) q mem
    simp only [Option.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', toOption_ok] at valid
    obtain ⟨claim, rfl, p, _, ⟨⟨hp, type, ht, he⟩, hq⟩⟩ := valid
    exact ⟨claim, p, type, rfl, hp, ht, he, hq⟩
  · cases h

/--
**Theorem 3 (Soundness of relationalization).** For the built-in relationalizer,
the root denotes the inspected term.
Read each tuple in the returned datum in column order, using the same Lean term for
an atom wherever it occurs. Each resulting proposition has a proof in the original
context. This includes the relationships added by observations.
-/
theorem relationalize_sound {env : Environment} {subject : Expr} {i : InspectionContext}
    {cfg : WalkConfig} {obs preds : Array Expr} {d : ContextView}
    (success : MonadAttach.CanReturn (relationalizeValue env subject i cfg obs preds) d)
    (builtin : d.evidence.usesCustom = false) :
    Proved env i.scope (d.rootClaim? env subject) ∧
    ∀ r ∈ d.data.relations, ∀ t ∈ r.tuples, Proved env i.scope (d.claim? env r t) := by
  unfold relationalizeValue at success
  obtain ⟨_, _, hd⟩ := returns_bind success
  obtain ⟨ctx, checked⟩ := returned_view hd
  specialize checked builtin
  have scope : d.context.scope = i.scope := by rw [ctx]; rfl
  rw [← scope]
  constructor
  · exact checked_claim checked (by simp [ContextView.claims])
  · intro r hr t ht
    apply checked_claim checked
    exact Array.mem_append.mpr (.inr (Array.mem_flatMap.mpr
      ⟨r, hr, Array.mem_map.mpr ⟨t, ht, rfl⟩⟩))

/-- Inspect `t` in Γ and relationalize the result. The root denotes `t` and every
    relationship in the resulting datum has a proof in that same Γ. -/
theorem datum_sound {env : Environment} {Γ : LocalContext} {t : Expr}
    {cfg : InspectionConfig} {i : InspectionContext} {walk : WalkConfig}
    {obs preds : Array Expr} {d : ContextView}
    (collected : MonadAttach.CanReturn (inspect env Γ t cfg) i)
    (produced : MonadAttach.CanReturn (relationalizeValue env t i walk obs preds) d)
    (builtin : d.evidence.usesCustom = false) :
    Proved env Γ (d.rootClaim? env t) ∧
    ∀ r ∈ d.data.relations, ∀ row ∈ r.tuples, Proved env Γ (d.claim? env r row) := by
  rw [← (inspect_sound collected).1]
  exact relationalize_sound produced builtin

end

end SpytialLean
