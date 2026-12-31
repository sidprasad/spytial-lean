module

public meta import SpytialLeanInspectionSemantics.Relevance
import all SpytialLean.Relevance

/-!
# Which changes affect an inspection?

The two inspections choose facts from the same pool of proofs `K`. A fact common to both
has the same inputs and outputs in both. In particular, these results concern selection
after proof search and classification. A change to the hypotheses can affect both stages.
-/

namespace SpytialLean

open Lean

public meta section

variable {K : Array Expr} {t u : ContextTerms K} {f : FactTerms K} {x : ExprStructEq}

/-- A property of the initial terms that is preserved by each fact holds of every
accessible term. The induction includes facts that require several accessible inputs. -/
theorem Accessible.of_closed {P : ExprStructEq → Prop} (h : Accessible t x)
    (root : ∀ z, t.roots.contains z → P z)
    (step : ∀ g ∈ t.facts, (∃ z ∈ g.requiresAnyOf, P z) → (∀ z ∈ g.requiresAllOf, P z) →
      ∀ y, g.makesAccessible.contains y → P y) : P x := by
  apply Accessible.rec (motive_1 := fun z _ => P z)
    (motive_2 := fun g _ => ∀ y, g.makesAccessible.contains y → P y) (t := t) _ _ _ h
  · exact fun {z} => root z
  · exact fun {_ _} _ added ih => ih _ added
  · exact fun {g z} mem src _ _ ih req => step g mem ⟨z, src, ih⟩ req

/-- A fact is selected exactly when its inputs are accessible. -/
theorem mem_relevantFacts_iff_inputs :
    f ∈ relevantFacts t ↔ f ∈ t.facts ∧ (∃ y ∈ f.requiresAnyOf, Accessible t y) ∧
      (∀ z ∈ f.requiresAllOf, Accessible t z) := by
  rw [mem_relevantFacts]
  constructor
  · rintro ⟨mem, src, seen, req⟩
    exact ⟨mem, ⟨_, src, seen⟩, req⟩
  · rintro ⟨mem, ⟨_, src, seen⟩, req⟩
    exact .fact mem src seen req

/-- The terms reached by the executable selection are exactly the accessible terms. -/
theorem accessible_iff : Relevance.accessible t (relevantFacts t).toList x ↔ Accessible t x := by
  simp only [Relevance.accessible, Bool.or_eq_true, List.any_eq_true, Array.mem_toList_iff,
    mem_relevantFacts]
  constructor
  · rintro (seed | ⟨g, hg, hx⟩)
    · exact .root seed
    · exact .via hg hx
  · rintro (seed | ⟨hg, hx⟩)
    · exact .inl seed
    · exact .inr ⟨_, hg, hx⟩

/-- To bound the accessible terms it suffices to check the facts absent from `u`. -/
private theorem transfer (roots : ∀ z, t.roots.contains z → Accessible u z)
    (extra : ∀ g ∈ t.facts, g ∉ u.facts →
      (∃ z ∈ g.requiresAnyOf, Accessible u z) → (∀ z ∈ g.requiresAllOf, Accessible u z) →
      ∀ y, g.makesAccessible.contains y → Accessible u y)
    (h : Accessible t x) : Accessible u x := by
  apply h.of_closed roots
  intro g hg src req
  by_cases mem : g ∈ u.facts
  · obtain ⟨z, hz, seen⟩ := src
    exact fun _ => Accessible.via (.fact mem hz seen req)
  · exact extra g hg mem src req

/-- Enlarging the initial selection or the available facts preserves accessibility. -/
theorem Accessible.mono (roots : ∀ z, t.roots.contains z → Accessible u z)
    (facts : ∀ g ∈ t.facts, g ∈ u.facts) (h : Accessible t x) : Accessible u x :=
  transfer roots (fun g hg missing => (missing (facts g hg)).elim) h

private theorem selected_of_accessible (mem : f ∈ u.facts)
    (keep : ∀ z, Accessible t z → Accessible u z) (h : f ∈ relevantFacts t) :
    f ∈ relevantFacts u := by
  obtain ⟨_, ⟨y, hy, seen⟩, req⟩ := mem_relevantFacts_iff_inputs.mp h
  exact mem_relevantFacts_iff_inputs.mpr ⟨mem, ⟨y, hy, keep y seen⟩, fun z hz => keep z (req z hz)⟩

/-- A larger inspection retains every fact from a smaller one. It is enough for the
original starting terms to be accessible in the larger inspection. -/
theorem relevantFacts_mono (roots : ∀ z, t.roots.contains z → Accessible u z)
    (facts : ∀ g ∈ t.facts, g ∈ u.facts) (h : f ∈ relevantFacts t) : f ∈ relevantFacts u :=
  selected_of_accessible (facts f (mem_relevantFacts_iff_inputs.mp h).1)
    (fun _ => Accessible.mono roots facts) h

/-- Locality. New facts may mention accessible terms as results. If every new fact
lacks a necessary input in the old inspection, even a cycle of new facts changes nothing. -/
theorem relevantFacts_locality (roots : t.roots = u.roots) (old : ∀ g ∈ t.facts, g ∈ u.facts)
    (blocked : ∀ g ∈ u.facts, g ∉ t.facts →
      (∀ y ∈ g.requiresAnyOf, ¬ Accessible t y) ∨ (∃ z ∈ g.requiresAllOf, ¬ Accessible t z)) :
    f ∈ relevantFacts u ↔ f ∈ relevantFacts t := by
  have original (g : FactTerms K) (hg : g ∈ u.facts)
      (src : ∃ y ∈ g.requiresAnyOf, Accessible t y) (req : ∀ z ∈ g.requiresAllOf, Accessible t z) :
      g ∈ t.facts := by
    apply Classical.byContradiction
    intro missing
    obtain ⟨y, hy, seen⟩ := src
    rcases blocked g hg missing with none | ⟨z, hz, absent⟩
    · exact none y hy seen
    · exact absent (req z hz)
  have keep (z) : Accessible u z → Accessible t z :=
    transfer (fun _ h => .root (roots.symm ▸ h))
      (fun g hg missing src req => (missing (original g hg src req)).elim)
  constructor
  · intro h
    obtain ⟨hf, ⟨y, hy, seen⟩, req⟩ := mem_relevantFacts_iff_inputs.mp h
    have mem := original f hf ⟨y, hy, keep y seen⟩ (fun z hz => keep z (req z hz))
    exact selected_of_accessible mem keep h
  · exact relevantFacts_mono (fun _ h => .root (roots ▸ h)) old

/-- A new equation `f(x) = y` cannot bring in `x` merely because `y` is accessible. -/
theorem relevantFacts_add_unseen_call (t : ContextTerms K) (equation : FactTerms K)
    {arg call : ExprStructEq} (inputs : ∀ z ∈ equation.requiresAnyOf, z = arg ∨ z = call)
    (unseenArg : ¬ Accessible t arg) (unseenCall : ¬ Accessible t call) :
    f ∈ relevantFacts { t with facts := t.facts.push equation } ↔ f ∈ relevantFacts t := by
  refine relevantFacts_locality ?_ ?_ ?_
  · rfl
  · exact fun _ h => Array.mem_push.mpr (.inl h)
  intro g hg missing
  have eq := (Array.mem_push.mp hg).resolve_left missing
  subst g
  left
  intro z hz
  rcases inputs z hz with rfl | rfl
  · exact unseenArg
  · exact unseenCall

/-- A negative fact may itself be relevant. Adding facts with no outputs leaves the
accessible terms unchanged. -/
theorem Accessible.iff_of_no_outputs (roots : t.roots = u.roots)
    (old : ∀ g ∈ t.facts, g ∈ u.facts)
    (extra : ∀ g ∈ u.facts, g ∉ t.facts → ∀ z, ¬ g.makesAccessible.contains z) :
    Accessible u x ↔ Accessible t x :=
  ⟨transfer (fun _ h => .root (roots.symm ▸ h))
      (fun g hg missing _ _ z hz => (extra g hg missing z hz).elim),
    Accessible.mono (fun _ h => .root (roots ▸ h)) old⟩

/-- In particular, adding negative facts cannot change which old facts are selected. -/
theorem relevantFacts_of_no_outputs (roots : t.roots = u.roots)
    (old : ∀ g ∈ t.facts, g ∈ u.facts)
    (extra : ∀ g ∈ u.facts, g ∉ t.facts → ∀ z, ¬ g.makesAccessible.contains z)
    (mem : f ∈ t.facts) : f ∈ relevantFacts u ↔ f ∈ relevantFacts t :=
  ⟨selected_of_accessible mem (fun _ => (Accessible.iff_of_no_outputs roots old extra).mp),
    relevantFacts_mono (fun _ h => .root (roots ▸ h)) old⟩

end
end SpytialLean
