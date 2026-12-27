module

public import SpytialLean
import all ProofWidgets.Demos.Graph.Basic

/-!
# Directed graphs with ProofWidgets and Spytial

Compare each `#html` with the following inspections. First draw the basic
example twice, then break its cycle and try ProofWidgets' complete graph.
These examples compare graph structure.
See the original demo for arbitrary SVG labels, click details and centering.
-/

open SpytialLean ProofWidgets Jsx

namespace GraphBasicProofWidgets

abbrev Graph := Array String × Array (String × String)

def basic : Graph :=
  (#["a", "b", "c", "d", "e", "f"], #[("b", "c"), ("d", "e"), ("e", "f"), ("f", "d")])

-- Keep the vertex array so that "a" survives. Only the inner pairs have
-- strings at both ends. The outer pair connects the two arrays.
spytial_ops directedGraph : Prod [
  hideAtom univ - String,
  inferredEdge arc String <: (~fst.snd) :> String,
  edgeStyle arc noLabels
]

spytial_ops graphView : Prod [..directedGraph, size String 54 44]

-- Amber vertices have no incident edges. Teal vertices can reach themselves
-- in one or more steps. Lay out the simple cycle in this example clockwise.
spytial_ops markComponents : Prod [
  ..graphView,
  atomStyle (let e = String <: (~fst.snd) :> String | String - (e.univ + univ.e))
    (fillStyle "#fef3c7") (borderStyle "#b45309" 2),
  atomStyle (let e = String <: (~fst.snd) :> String | {x : String | x in x.^e})
    (fillStyle "#ccfbf1") (borderStyle "#0f766e" 2),
  cyclic (let e = String <: (~fst.snd) :> String | e & ~^e) clockwise
]

meta def display (g : Graph) : Html :=
  <ForceGraphDisplay vertices={g.1.map ({id := ·})} edges={g.2.map mkEdge} />

#html display basic
#spytial basic with [..graphView]
#spytial basic with [..markComponents]

-- Remove only f → d. The three teal vertices lose their highlight together.
def cut : Graph := (basic.1, basic.2.pop)

#html display cut
#spytial cut with [..markComponents]

-- Project the existing widget records to data. Quoting the computed arrays
-- avoids asking the inspector to unfold the loop in ProofWidgets' complete.
def clique : Graph := by_elab
  return Lean.toExpr (K₁₀.1.map (·.id), K₁₀.2.map fun e => (e.source, e.target))

#html <ForceGraphDisplay vertices={K₁₀.1} edges={K₁₀.2}
    forces={#[.link { distance? := some 150 }]} />
#spytial clique with [..graphView]

end GraphBasicProofWidgets
