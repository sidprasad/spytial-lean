module

public import SpytialLean
public meta import ProofWidgets.Component.GraphvizDisplay
public meta import ProofWidgets.Component.HtmlDisplay

/-!
# Directed clusters with ProofWidgets and Spytial

In the static example from `ProofWidgets/Demos/Graph/Graphviz.lean`, Graphviz expands
`a -> b, c -> d` into four arrows. Spytial reads those arrows and the cluster memberships
as pairs in Lean. Compare the two inspections after changing only the cluster of `c`.
The comparison covers the arrows, clusters and fills. Spytial draws boxes. Parsing DOT,
choosing polygon shapes and the subsequent JavaScript click demo are outside its scope.
-/

open ProofWidgets Jsx

namespace GraphvizProofWidgets

abbrev Graph := List (String × String) × List (Nat × String)

def diamond (clusterOfC : Nat) : Graph :=
  ([("a", "b"), ("a", "c"), ("b", "d"), ("c", "d")], [(0, "b"), (clusterOfC, "c")])

-- Pairs starting with a vertex are arrows. A numeric key groups its member vertices.
spytial_ops clustered : Prod [
  hideAtom univ - String,
  size String 54 44,
  atomStyle String (borderStyle "#000000" 1),
  inferredEdge arc String <: (~fst.snd),
  edgeStyle arc noLabels,
  orientation String <: (~fst.snd) below,
  align (let e = String <: (~fst.snd) | ~e.e - iden) horizontal,
  group Nat <: (~fst.snd) cluster noLabels,
  atomStyle {v : String | @str:v = "a"} (fillStyle "#d62728"),
  atomStyle {v : String | @str:v = "b"} (fillStyle "#1f77b4"),
  atomStyle {v : String | @str:v = "c"} (fillStyle "#2ca02c"),
  atomStyle {v : String | @str:v = "d"} (fillStyle "#d3d3d3")
]

-- Adapted from Wojciech Nawrocki’s Graphviz demo (Lean FRO, LLC, 2026, Apache-2.0).
-- Reopening cluster_0 adds c to the same cluster as b.
meta def display (clusterOfC : Nat) : Html :=
  <GraphvizDisplay dot={s!"digraph \{
    node [style=filled]
    a [fillcolor=\"#d62728\", shape=triangle]
    subgraph cluster_0 \{ b [fillcolor=\"#1f77b4\", shape=diamond] }
    subgraph cluster_{clusterOfC} \{ c [fillcolor=\"#2ca02c\", shape=trapezium] }
    a -> b, c -> d
  }"} />

-- Two singleton clusters, as in the original demo.
#html display 1
#spytial (diamond 1) with [..clustered]

-- One cluster containing b and c. The four arrows and all fills stay the same.
#html display 0
#spytial (diamond 0) with [..clustered]

end GraphvizProofWidgets
