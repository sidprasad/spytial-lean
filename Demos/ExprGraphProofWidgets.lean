module

import all Demos.GraphBasicProofWidgets
import all ProofWidgets.Demos.Graph.ExprGraph

/-!
# Which constants in `foo` depend on one another?

Compare the two commands below on the same `foo` from ProofWidgets v0.0.105,
[`Graph/ExprGraph.lean`](https://github.com/leanprover-community/ProofWidgets4/blob/6e311e2a844da9b2cc3971187df2fe0066947b93/ProofWidgets/Demos/Graph/ExprGraph.lean).
Lean supplies the constants used directly in the declaration. Within that set, an arrow
from `a` to `b` means that `b` uses `a`. For instance, both `Nat` and `Int` point to
`instNatCastInt`. The upstream widget also offers interactive types and documentation.
-/

open Lean SpytialLean GraphBasicProofWidgets

namespace ExprGraphProofWidgets

private meta def dependencies (name : Name) : MetaM Graph := do
  let nodes := (← getConstInfo name).getUsedConstantsAsSet
  let mut edges := #[]
  for user in nodes do
    for dependency in (← getConstInfo user).getUsedConstantsAsSet do
      if nodes.contains dependency then
        edges := edges.push (toString dependency, toString user)
  return (nodes.toArray.map toString, edges)

def fooGraph : Graph := by_elab return toExpr (← dependencies ``foo)

#expr_graph foo
#spytial fooGraph with [..directedGraph, size String 154 44]

end ExprGraphProofWidgets
