import SpytialLean

/-!
# Kruskal's algorithm: which way do we use the new edge?

The invariant is that some minimum spanning tree contains all the edges selected so far.
`kruskal_step` proves that accepting a cheapest edge between distinct components preserves
the invariant. See the [safe edge theorem and its exchange diagram][exchange].

[exchange]: https://www.algoparc.ics.hawaii.edu/~nodari/teaching/s15/Notes/Topic-17.html

Inspect `u` in `reroute`. The old tree edge has endpoints `x` and `y`. Its replacement is
stored as the pair `(u, v)`, but paths can traverse it either way. Which endpoint is on the
same side as `x`? The solid arrow records the added edge in `F`. Dashed arrows record paths
in the retained graph `E`. Their interiors and lengths are unknown. The four names need
not denote distinct vertices.
-/

namespace Kruskal

variable {V : Type} {E F : V → V → Prop} {u v x y : V}

/-- Undirected connectivity via cuts. Every vertex predicate preserved by edges agrees
at the two endpoints. Taking the predicate "reachable from u" gives the usual criterion. -/
def Path (E : V → V → Prop) (u v : V) : Prop :=
  ∀ S : V → Prop, (∀ a b, E a b → (S a ↔ S b)) → (S u ↔ S v)

theorem Path.refl (u : V) : Path E u u := fun _ _ => Iff.rfl

theorem Path.edge (h : E u v) : Path E u v := fun _ closed => closed u v h

theorem Path.symm (h : Path E u v) : Path E v u := fun S closed => (h S closed).symm

theorem Path.trans (h : Path E u v) (k : Path E v x) : Path E u x :=
  fun S closed => (h S closed).trans (k S closed)

theorem Path.replace (h : Path E u v) (lift : ∀ a b, E a b → Path F a b) : Path F u v :=
  fun S closed => h S fun a b ab => lift a b ab S closed

theorem Path.cross {S : V → Prop} (h : Path E u v) (cuts : ¬ (S u ↔ S v)) :
    ∃ a b, E a b ∧ ¬ (S a ↔ S b) := by
  apply Classical.byContradiction
  intro noEdge
  exact cuts (h S fun a b ab => Classical.byContradiction fun split => noEdge ⟨a, b, ab, split⟩)

/-- Replace one traversal of the old edge by a path through the new one. -/
theorem reroute (kept : ∀ a b, E a b → F a b) (added : F u v)
    (sides : (Path E u x ∧ Path E v y) ∨ (Path E u y ∧ Path E v x)) : Path F x y := by
  have lift : ∀ {a b}, Path E a b → Path F a b :=
    fun path => path.replace fun a b e => .edge (kept a b e)
  -- Neither pairing follows from the disjunction. Even the goal supplies no path.
  spytial u with [orientation F directlyRight, edgeStyle F (lineStyle "#0f766e" solid 3)]
    titled "Before splitting on the two possible pairings"
  rcases sides with ⟨ux, vy⟩ | ⟨uy, vx⟩
  · spytial u with [
      orientation F directlyRight,
      edgeStyle F (lineStyle "#0f766e" solid 3),
      orientation Path directlyBelow,
      edgeStyle Path (lineStyle "#475569" dashed)
    ] titled "Use the edge from u to v"
    exact (lift ux).symm.trans ((Path.edge added).trans (lift vy))
  · spytial u with [
      orientation F directlyRight,
      edgeStyle F (lineStyle "#0f766e" solid 3),
      orientation Path directlyBelow,
      edgeStyle Path (lineStyle "#475569" dashed)
    ] titled "Use the edge from v to u"
    exact (lift vx).symm.trans ((Path.edge added).symm.trans (lift uy))

/-- Store an undirected edge once, in either order. -/
def Edge (T : List (V × V)) (a b : V) : Prop := (a, b) ∈ T

variable {T : List (V × V)}

theorem Path.keep (h : Path (Edge T) u v) (e : V × V) : Path (Edge (e :: T)) u v :=
  h.replace fun _ _ ab => .edge (List.mem_cons_of_mem e ab)

/-- When deleting (x, y) separates u and v, at least one endpoint still reaches u. -/
private theorem reaches_endpoint (h : Path (Edge ((x, y) :: T)) u v)
    (apart : ¬ Path (Edge T) u v) : Path (Edge T) u x ∨ Path (Edge T) u y := by
  obtain ⟨a, b, ab, cross⟩ := h.cross (S := Path (Edge T) u) (fun eq => apart (eq.mp (.refl u)))
  rcases List.mem_cons.mp ab with eq | kept
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact Classical.byContradiction fun neither =>
      cross ⟨fun h => (neither (.inl h)).elim, fun h => (neither (.inr h)).elim⟩
  · have step : Path (Edge T) a b := .edge kept
    exact (cross ⟨fun h => h.trans step, fun h => h.trans step.symm⟩).elim

/-- Find a crossing edge on a u-v path. An arbitrary crossing edge of T could lie
on a different branch. If deleting it still leaves u connected to v, keep looking. -/
private theorem find_exchange {S : V → Prop} {T : List (V × V)}
    (cuts : ¬ (S u ↔ S v)) (h : Path (Edge T) u v) :
    ∃ x y R, T.Perm ((x, y) :: R) ∧ ¬ (S x ↔ S y) ∧
      ((Path (Edge R) u x ∧ Path (Edge R) v y) ∨ (Path (Edge R) u y ∧ Path (Edge R) v x)) := by
  obtain ⟨a, b, ab, cross⟩ := h.cross cuts
  obtain ⟨L, R, rfl⟩ := List.append_of_mem ab
  have move : (L ++ (a, b) :: R).Perm ((a, b) :: (L ++ R)) := List.perm_middle
  have path : Path (Edge ((a, b) :: (L ++ R))) u v :=
    h.replace fun _ _ e => .edge (move.mem_iff.mp e)
  by_cases shorter : Path (Edge (L ++ R)) u v
  · obtain ⟨x, y, P, perm, cut, pairing⟩ := find_exchange cuts shorter
    refine ⟨x, y, (a, b) :: P, (move.trans (.cons _ perm)).trans (.swap _ _ _), cut, ?_⟩
    exact pairing.imp (fun ⟨p, q⟩ => ⟨p.keep _, q.keep _⟩) (fun ⟨p, q⟩ => ⟨p.keep _, q.keep _⟩)
  · refine ⟨a, b, L ++ R, move, cross, ?_⟩
    rcases reaches_endpoint path shorter with ua | ub <;>
      rcases reaches_endpoint path.symm (fun h => shorter h.symm) with va | vb
    · exact (shorter (ua.trans va.symm)).elim
    · exact .inl ⟨ua, vb⟩
    · exact .inr ⟨ub, va⟩
    · exact (shorter (ub.trans vb.symm)).elim
termination_by T.length
decreasing_by subst_vars; simp

def Spans (G : V → V → Prop) (T : List (V × V)) : Prop :=
  (∀ a b, Edge T a b → G a b) ∧ ∀ a b, Path (Edge T) a b

def cost (w : V × V → Nat) (T : List (V × V)) : Nat := (T.map w).sum

/-- A spanning tree has the fewest edges among spanning subgraphs. Among these trees
minimize weight. This allows zero weights and ties. -/
structure MST (G : V → V → Prop) (w : V × V → Nat) (T : List (V × V)) : Prop where
  spans : Spans G T
  fewest : ∀ Q, Spans G Q → T.length ≤ Q.length
  cheapest : ∀ Q, Spans G Q → T.length = Q.length → cost w T ≤ cost w Q

/-- The accepted edges A are contained in some minimum spanning tree. A cheapest
edge joining distinct A-components can be added while maintaining that invariant. -/
theorem kruskal_step {G A : V → V → Prop} {w : V × V → Nat}
    (tree : MST G w T) (chosen : ∀ a b, A a b → Edge T a b)
    (available : G u v) (apart : ¬ Path A u v)
    (light : ∀ a b, G a b → ¬ Path A a b → w (u, v) ≤ w (a, b)) :
    ∃ U, MST G w U ∧ (∀ a b, A a b → Edge U a b) ∧ Edge U u v := by
  -- Cut around the component of u in the chosen forest.
  obtain ⟨x, y, R, perm, cross, pairing⟩ :=
    find_exchange (S := Path A u) (fun eq => apart (eq.mp (.refl u))) (tree.spans.2 u v)
  have different : ¬ Path A x y :=
    fun p => cross ⟨fun h => h.trans p, fun h => h.trans p.symm⟩
  have old : Edge T x y := perm.mem_iff.mpr List.mem_cons_self
  let U := (u, v) :: R
  have added : Edge U u v := List.mem_cons_self
  have detour : Path (Edge U) x y :=
    reroute (E := Edge R) (fun _ _ e => List.mem_cons_of_mem _ e) added pairing
  have spans : Spans G U := by
    constructor
    · intro a b e
      rcases List.mem_cons.mp e with eq | kept
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        exact available
      · exact tree.spans.1 a b (perm.mem_iff.mpr (List.mem_cons_of_mem _ kept))
    · intro i j
      apply (tree.spans.2 i j).replace
      intro a b e
      rcases List.mem_cons.mp (perm.mem_iff.mp e) with eq | kept
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        exact detour
      · exact .edge (List.mem_cons_of_mem _ kept)
  have len : T.length = U.length := perm.length_eq
  have bound : cost w U ≤ cost w T := by
    unfold cost
    rw [(perm.map w).sum_nat]
    exact Nat.add_le_add_right (light x y (tree.spans.1 _ _ old) different) _
  refine ⟨U, ⟨spans, ?_, ?_⟩, ?_, added⟩
  · exact fun Q h => len ▸ tree.fewest Q h
  · exact fun Q h eq => Nat.le_trans bound (tree.cheapest Q h (len.trans eq))
  · intro a b ab
    rcases List.mem_cons.mp (perm.mem_iff.mp (chosen a b ab)) with eq | kept
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact (different (.edge ab)).elim
    · exact List.mem_cons_of_mem _ kept

end Kruskal
