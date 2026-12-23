module

public import SpytialLean
public meta import SpytialLean
public meta import ProofWidgets.Demos.Graph.MVarGraph

/-!
# Why solve the witness first?

Compare the two panels at each `spytial_mvars` below. The graph comes from
[ProofWidgets' MVarGraph](https://github.com/leanprover-community/ProofWidgets4/blob/6e311e2a844da9b2cc3971187df2fe0066947b93/ProofWidgets/Demos/Graph/MVarGraph.lean).
Both panels start from the unsolved goals and follow dependencies **toward their users**.
A solid arrow points to an assignment using the source. A dashed arrow points to a goal
whose type mentions the source.

Spytial takes a snapshot at a tactic call. The stock panel follows the cursor, shows the
types and offers clickable details of assignments. Both treat a delayed assignment as an
assignment. Neither graph is a proof of the propositions at the vertices.
-/

open Lean Meta Elab Tactic SpytialLean

namespace MVarGraphProofWidgets

structure Vertex where
  mvar ::
  id : String
  goal : String
  current : Bool
  assigned : Bool
  deriving SpytialIdentity

inductive Snapshot where
  | empty
  | vertex (node : Vertex) (rest : Snapshot)
  | edge (src dst : Vertex) (byAssignment : Bool) (rest : Snapshot)

spytial_spec Snapshot [
  hideAtom univ - Vertex,
  hideField Vertex_mvar,
  attribute goal,
  atomStyle current.Bool_true (borderStyle "#0f766e" 3),
  atomStyle assigned.Bool_true (fillStyle "#e2e8f0"),
  inferredEdge assignment ~src.(byAssignment.Bool_true <: dst),
  inferredEdge inType ~src.(byAssignment.Bool_false <: dst) (lineStyle "#2563eb" dashed),
  orientation ~src.(byAssignment.Bool_true <: dst) below,
  orientation ~src.(byAssignment.Bool_false <: dst) right
]

-- Reuse the upstream extractor. Keep the full identifier even for two goals with
-- the same display name. Each vertex gets its own entry, including isolated goals.
local elab "spytial_mvars" : tactic => withMainContext do
  let goals ← getUnsolvedGoals
  let g := (← buildMVarGraph).filterReachable goals
  let mut snapshot := mkConst ``Snapshot.empty
  let mut vertices : Std.HashMap MVarId Expr := {}
  for (m, _) in g do
    let v := mkApp4 (mkConst ``Vertex.mvar) (toExpr (toString m.name)) (toExpr s!"?{← m.getName}")
      (toExpr (goals.head? == some m)) (toExpr (← m.isAssignedOrDelayedAssigned))
    vertices := vertices.insert m v
    snapshot := mkApp2 (mkConst ``Snapshot.vertex) v snapshot
  for (m, ns) in g do
    for (n, assigned) in ns do
      snapshot := mkApp4 (mkConst ``Snapshot.edge) vertices[m]! vertices[n]!
        (toExpr assigned) snapshot
  let (props, _) ← spytialInContextProps snapshot
  Widget.savePanelWidgetInfo SpytialWidget.javascriptHash (return props) (← getRef)

show_panel_widgets [local MVarGraph]

-- The existential example from the same ProofWidgets demo.
example {α : Type} {P : α → Prop} {a : α} (pa : P a) : ∃ x, P x := by
  refine ⟨?w, ?h⟩
  -- Both holes feed the original goal. Only ?h has a type depending on the other hole.
  spytial_mvars
  exact a
  -- ?h now asks for P a. The solved witness is no longer reachable from an open goal.
  spytial_mvars
  exact pa

end MVarGraphProofWidgets
