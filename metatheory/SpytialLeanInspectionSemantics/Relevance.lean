module

public meta import SpytialLean.Relevance
import all SpytialLean.Relevance

namespace SpytialLean

open Lean

public meta section

variable {K : Array Expr} {t : ContextTerms K} {f : FactTerms K}

namespace Relevance

private theorem mem_step {fs : List (FactTerms K)} :
    f ∈ step t fs ↔ f ∈ t.facts ∧
      (∃ x ∈ f.requiresAnyOf, accessible t fs x) ∧ (∀ y ∈ f.requiresAllOf, accessible t fs y) := by
  simp only [step, List.mem_filter, Array.mem_toList_iff, Bool.and_eq_true,
    Array.any_eq_true', Array.all_eq_true']

private theorem step_mono {xs ys : List (FactTerms K)} (h : xs.Sublist ys) :
    (step t xs).Sublist (step t ys) := by
  have keep (x : ExprStructEq) (hx : accessible t xs x) : accessible t ys x := by
    simp only [accessible, Bool.or_eq_true, List.any_eq_true] at *
    exact hx.imp_right fun ⟨f, hf, ex⟩ => ⟨f, h.subset hf, ex⟩
  have sub := (List.filter_sublist (l := t.facts.toList)
    (p := fun f => f.requiresAnyOf.any (accessible t xs) &&
      f.requiresAllOf.all (accessible t xs))).filter
      (fun f => f.requiresAnyOf.any (accessible t ys) &&
        f.requiresAllOf.all (accessible t ys))
  rw [List.filter_eq_self.mpr] at sub
  · exact sub
  · intro f hf
    obtain ⟨_, ⟨x, hx, ax⟩, required⟩ := mem_step.mp hf
    simp only [Bool.and_eq_true, Array.any_eq_true', Array.all_eq_true']
    exact ⟨⟨x, hx, keep x ax⟩, fun y hy => keep y (required y hy)⟩

private theorem step_sound {fs : List (FactTerms K)} (sound : ∀ g ∈ fs, Relevant t g)
    (h : f ∈ step t fs) : Relevant t f := by
  have reached (x : ExprStructEq) (hx : accessible t fs x) : Accessible t x := by
    simp only [accessible, Bool.or_eq_true, List.any_eq_true] at hx
    rcases hx with root | ⟨g, hg, part⟩
    · exact .root root
    · exact .via (sound g hg) part
  obtain ⟨mem, ⟨x, hx, ax⟩, required⟩ := mem_step.mp h
  exact .fact mem hx (reached x ax) fun y hy => reached y (required y hy)

/-- Each round extends the previous one. Equal lengths therefore imply a fixed point. -/
private theorem close_correct (fs : List (FactTerms K)) (grows : fs.Sublist (step t fs))
    (sound : ∀ f ∈ fs, Relevant t f) :
    step t (close t fs) = close t fs ∧ ∀ f ∈ close t fs, Relevant t f := by
  induction fs using close.induct t with
  | case1 fs next h ih =>
    rw [close, if_pos h]
    exact ih (step_mono grows) fun _ hf => step_sound sound hf
  | case2 fs next h =>
    rw [close, if_neg h]
    exact ⟨(grows.eq_of_length_le (Nat.le_of_not_gt h)).symm, sound⟩

/-- Induction on the two rules. Every derivation is included in any fixed point
with the same roots and available facts, regardless of their order. -/
private theorem complete {u : ContextTerms K} (roots : t.roots = u.roots)
    (facts : ∀ f ∈ t.facts, f ∈ u.facts) {fs : List (FactTerms K)}
    (fixed : step u fs = fs) (rel : Relevant t f) : f ∈ fs := by
  apply Relevant.rec (motive_1 := fun x _ => accessible u fs x)
    (motive_2 := fun g _ => g ∈ fs) (t := t) _ _ _ rel
  · intro x hx
    simp only [accessible, Bool.or_eq_true]
    exact .inl (roots ▸ hx)
  · intro x g _ part mem
    simp only [accessible, Bool.or_eq_true, List.any_eq_true]
    exact .inr ⟨g, mem, part⟩
  · intro g x mem hx _ _ ax required
    rw [← fixed]
    exact mem_step.mpr ⟨facts g mem, ⟨x, hx, ax⟩, required⟩

end Relevance

open Relevance

/-- The executable selection computes exactly the inductively defined relevance relation. -/
theorem mem_relevantFacts : f ∈ relevantFacts t ↔ Relevant t f := by
  have h := close_correct (t := t) [] (List.nil_sublist _) (by simp)
  rw [relevantFacts, List.mem_toArray]
  exact ⟨h.2 f, complete rfl (fun _ => id) h.1⟩

/-- Permuting classified facts can change presentation order, never membership. -/
theorem relevantFacts_perm {u : ContextTerms K} (roots : t.roots = u.roots)
    (perm : t.facts.Perm u.facts) : f ∈ relevantFacts t ↔ f ∈ relevantFacts u := by
  have closed (v : ContextTerms K) :=
    (close_correct (t := v) [] (List.nil_sublist _) (by simp)).1
  constructor
  · intro hf
    rw [relevantFacts, List.mem_toArray]
    exact complete roots (fun _ => perm.mem_iff.mp) (closed u) (mem_relevantFacts.mp hf)
  · intro hf
    rw [relevantFacts, List.mem_toArray]
    exact complete roots.symm (fun _ => perm.mem_iff.mpr) (closed t) (mem_relevantFacts.mp hf)

end
end SpytialLean
