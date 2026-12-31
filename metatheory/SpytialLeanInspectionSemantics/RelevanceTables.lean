module

public meta import SpytialLeanInspectionSemantics.RelevanceLaws

/-!
# Inspecting a function and inspecting its graph

Suppose the only facts available are equations `f(x) = y`, one per input. Inspecting
`v` follows successive applications of `f`. State the same facts as `R(x, y)` instead,
and inspection reaches every `x` whose successive images eventually meet those of `v`.

The hypotheses below describe the classification of individual facts on distinct
variables. The conclusions describe the result of running `relevantFacts` on the
entire table. Neither a bound on path length nor acyclicity is assumed.
-/

namespace SpytialLean.Relevance

open Lean

public meta section

variable {K : Array Expr} {t : ContextTerms K} {α : Type} {v x y : α} {f : α → α}

/-- Each equation has two possible inputs, the argument and the call itself.
Keys belonging to different arguments are distinct. Each result is a variable. -/
structure FunctionFacts (t : ContextTerms K) (f : α → α) (v : α) where
  key : α → ExprStructEq
  call : α → ExprStructEq
  distinct : ∀ {i j z}, (z = key i ∨ z = call i) → (z = key j ∨ z = call j) → i = j
  row : α → FactTerms K
  root : ∀ z, t.roots.contains z ↔ z = key v
  rows : ∀ g, g ∈ t.facts ↔ ∃ i, g = row i
  inputs : ∀ i z, z ∈ (row i).requiresAnyOf ↔ z = key i ∨ z = call i
  requiresAll : ∀ i, (row i).requiresAllOf = #[]
  outputs : ∀ i z, (row i).makesAccessible.contains z ↔ (z = key i ∨ z = call i) ∨ z = key (f i)

namespace FunctionFacts

variable (T : FunctionFacts t f v)

private theorem follow (h : Accessible t (T.key x)) : Relevant t (T.row x) := by
  apply Relevant.fact ((T.rows _).mpr ⟨x, rfl⟩) ((T.inputs x _).mpr (.inl rfl)) h
  simp [T.requiresAll]

private theorem visit (n : Nat) : Accessible t (T.key (Nat.repeat f n v)) := by
  induction n with
  | zero => exact .root ((T.root _).mpr rfl)
  | succ n ih => exact .via (T.follow ih) ((T.outputs _ _).mpr (.inr rfl))

private theorem reached {z : ExprStructEq} (seen : Accessible t z)
    (input : z = T.key x ∨ z = T.call x) : ∃ n, Nat.repeat f n v = x := by
  refine seen.of_closed (P := fun a =>
    ∀ i, a = T.key i ∨ a = T.call i → ∃ n, Nat.repeat f n v = i) ?_ ?_ x input
  · intro a ha i hi
    exact ⟨0, T.distinct (.inl ((T.root a).mp ha)) hi⟩
  · rintro g mem ⟨a, ha, ih⟩ _ b hb i hi
    obtain ⟨j, rfl⟩ := (T.rows g).mp mem
    obtain ⟨n, rfl⟩ := ih j ((T.inputs j a).mp ha)
    rcases (T.outputs _ b).mp hb with same | next
    · exact ⟨n, T.distinct same hi⟩
    · exact ⟨n + 1, T.distinct (.inl next) hi⟩

/-- Accessible variables are precisely the forward orbit of the inspected variable. -/
theorem accessible_iff : Accessible t (T.key x) ↔ ∃ n, Nat.repeat f n v = x := by
  refine ⟨fun h => T.reached h (.inl rfl), ?_⟩
  rintro ⟨n, rfl⟩
  exact T.visit n

/-- The selected equations are exactly those for the inputs in that orbit. -/
theorem mem_iff : T.row x ∈ relevantFacts t ↔ ∃ n, Nat.repeat f n v = x := by
  constructor
  · intro h
    obtain ⟨_, ⟨z, hz, seen⟩, _⟩ := mem_relevantFacts_iff_inputs.mp h
    exact T.reached seen ((T.inputs _ _).mp hz)
  · exact fun h => mem_relevantFacts.mpr (T.follow (T.accessible_iff.mpr h))

end FunctionFacts

/-- Two vertices lie in one component if a path joins them in either direction
at each step. The predicate itself need not be symmetric. -/
inductive Connected (R : α → α → Prop) (v : α) : α → Prop
  | root : Connected R v v
  | forward {a b} : Connected R v a → R a b → Connected R v b
  | backward {a b} : Connected R v b → R a b → Connected R v a

/-- In a table of positive binary facts, either argument suffices to select
a row. Selecting a row makes both arguments accessible. -/
structure PredicateFacts (t : ContextTerms K) (R : α → α → Prop) (v : α) where
  key : α → ExprStructEq
  distinct : ∀ {i j}, key i = key j → i = j
  row : ∀ i j, R i j → FactTerms K
  root : ∀ z, t.roots.contains z ↔ z = key v
  rows : ∀ g, g ∈ t.facts ↔ ∃ i j h, g = row i j h
  inputs : ∀ i j h z, z ∈ (row i j h).requiresAnyOf ↔ z = key i ∨ z = key j
  requiresAll : ∀ i j h, (row i j h).requiresAllOf = #[]
  outputs : ∀ i j h z, (row i j h).makesAccessible.contains z ↔ z = key i ∨ z = key j

namespace PredicateFacts

variable {R : α → α → Prop} (T : PredicateFacts t R v)

private theorem edge (h : R x y) (seen : Accessible t (T.key x) ∨ Accessible t (T.key y)) :
    Relevant t (T.row x y h) := by
  have mem := (T.rows _).mpr ⟨x, y, h, rfl⟩
  rcases seen with hx | hy
  · apply Relevant.fact mem ((T.inputs x y h _).mpr (.inl rfl)) hx
    simp [T.requiresAll]
  · apply Relevant.fact mem ((T.inputs x y h _).mpr (.inr rfl)) hy
    simp [T.requiresAll]

/-- Accessible variables are precisely the component containing the inspected variable. -/
theorem accessible_iff : Accessible t (T.key x) ↔ Connected R v x := by
  constructor
  · intro seen
    refine seen.of_closed (P := fun z => ∀ i, z = T.key i → Connected R v i) ?_ ?_ x rfl
    · intro z hz i hi
      exact T.distinct (((T.root z).mp hz).symm.trans hi) ▸ Connected.root
    · rintro g mem ⟨a, ha, ih⟩ _ b hb i hi
      obtain ⟨j, k, h, rfl⟩ := (T.rows g).mp mem
      have both : Connected R v j ∧ Connected R v k := by
        rcases (T.inputs j k h a).mp ha with hj | hk
        · exact ⟨ih j hj, .forward (ih j hj) h⟩
        · exact ⟨.backward (ih k hk) h, ih k hk⟩
      rcases (T.outputs j k h b).mp hb with hj | hk
      · exact T.distinct (hj.symm.trans hi) ▸ both.1
      · exact T.distinct (hk.symm.trans hi) ▸ both.2
  · intro path
    induction path with
    | root => exact .root ((T.root _).mpr rfl)
    | forward _ e ih => exact .via (T.edge e (.inl ih)) ((T.outputs _ _ e _).mpr (.inr rfl))
    | backward _ e ih => exact .via (T.edge e (.inr ih)) ((T.outputs _ _ e _).mpr (.inl rfl))

/-- The selected facts are exactly those in that component. -/
theorem mem_iff (h : R x y) :
    T.row x y h ∈ relevantFacts t ↔ Connected R v x ∧ Connected R v y := by
  constructor
  · intro selected
    have rel := mem_relevantFacts.mp selected
    exact ⟨T.accessible_iff.mp (.via rel ((T.outputs x y h _).mpr (.inl rfl))),
      T.accessible_iff.mp (.via rel ((T.outputs x y h _).mpr (.inr rfl)))⟩
  · exact fun c => mem_relevantFacts.mpr (T.edge h (.inl (T.accessible_iff.mpr c.1)))

end PredicateFacts

private theorem repeat_succ (f : α → α) (v : α) (n : Nat) :
    Nat.repeat f (n + 1) v = Nat.repeat f n (f v) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

/-- In the graph of a function, two vertices are connected exactly when their
forward orbits meet. They may reach the common vertex at different times. -/
theorem connected_graph_iff :
    Connected (fun a b => f a = b) v x ↔ ∃ m n, Nat.repeat f m v = Nat.repeat f n x := by
  constructor
  · intro path
    induction path with
    | root => exact ⟨0, 0, rfl⟩
    | @forward a b _ e ih =>
      change f a = b at e
      subst b
      obtain ⟨m, n, eq⟩ := ih
      cases n with
      | zero => exact ⟨m + 1, 0, congrArg f eq⟩
      | succ n => exact ⟨m, n, eq.trans (repeat_succ f a n)⟩
    | @backward a b _ e ih =>
      change f a = b at e
      subst b
      obtain ⟨m, n, eq⟩ := ih
      exact ⟨m, n + 1, eq.trans (repeat_succ f a n).symm⟩
  · rintro ⟨m, n, eq⟩
    have path : Connected (fun a b => f a = b) v (Nat.repeat f m v) := by
      clear eq
      induction m with
      | zero => exact .root
      | succ m ih => exact .forward ih rfl
    rw [eq] at path
    clear eq
    induction n with
    | zero => exact path
    | succ n ih => exact ih (.backward path rfl)

/-- Stating the same equations as binary facts admits every variable whose orbit
meets that of `v`, including variables outside the forward orbit of `v`. -/
theorem PredicateFacts.accessible_graph_iff (T : PredicateFacts t (fun a b => f a = b) v) :
    Accessible t (T.key x) ↔ ∃ m n, Nat.repeat f m v = Nat.repeat f n x :=
  T.accessible_iff.trans connected_graph_iff

/-- The same characterization for membership in the executable selection. -/
theorem PredicateFacts.mem_graph_iff (T : PredicateFacts t (fun a b => f a = b) v) :
    T.row x (f x) rfl ∈ relevantFacts t ↔ ∃ m n, Nat.repeat f m v = Nat.repeat f n x := by
  rw [T.mem_iff, ← connected_graph_iff]
  exact ⟨And.left, fun h => ⟨h, .forward h rfl⟩⟩

end
end SpytialLean.Relevance
