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

**Theorem 2 (Relevance of relationalization).** If the root-only relationalization of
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
  refine ⟨t, (relevantFacts t).unattach, ht, ?_, ?_, hd⟩
  · intro f mem
    obtain ⟨h, _⟩ := Array.mem_unattach.mp mem
    exact h
  · unfold contextView at hd
    obtain ⟨⟨_, _, _, _, _⟩, _, hd⟩ := returns_bind hd
    obtain ⟨⟨_, _⟩, _, hd⟩ := returns_bind hd
    obtain ⟨_, _, _, _, _, _, _, _, h⟩ := returns_bind hd
    cases h
    rfl

end

end SpytialLean
