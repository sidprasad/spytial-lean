module

public import SpytialLean
import all ProofWidgets.Demos.Dynkin

/-!
# Dynkin diagrams with ProofWidgets and Spytial

Compare each `#html` with the following `#spytial` in the infoview.
All three matrices have the same size. Only the first has the numbering
assumed by `Matrix.get_node_pos_E`.

This layout covers simply laced paths and E diagrams. Each undirected bond
contributes two negative entries, so Spytial shows both directions. The
arrows carry no information about root lengths.
-/

open SpytialLean ProofWidgets

namespace DynkinProofWidgets

-- Finite functions give Spytial the indices and adjacency relation directly.
-- Keep every index, even when its row has no negative entry.
structure Diagram (n : Nat) where
  idx : Fin n → Nat
  bond : Fin n → Fin n → Prop

instance : SpytialIdentity (Diagram n) := .asWritten

meta def ofMatrix (m : Matrix (Fin n) (Fin n) Int) : Diagram n :=
  ⟨Fin.val, fun i j => m i j < 0⟩

spytial_spec Diagram [
  hideAtom univ - univ.(Diagram.idx),
  size Nat 44 44,
  inferredEdge link (let v = Diagram.idx | ~v.(Diagram.bond).v),
  edgeStyle link noLabels,
  -- Hang the leaf next to the degree-three vertex below it.
  orientation (let v = Diagram.idx, e = ~v.(Diagram.bond).v |
    {i, j : Nat | j in i.e && #(i.e) = 3 && one j.e}) directlyBelow,
  -- The remaining path has two ends. Choose the smaller one as the left
  -- end. For each bond, removing it leaves the nearer endpoint on that side.
  orientation (let v = Diagram.idx, e = ~v.(Diagram.bond).v,
    spur = {i, j : Nat | j in i.e && #(i.e) = 3 && one j.e},
    path = e - spur - ~spur,
    ends = {i : Nat | one i.path},
    start = {i : ends | no j : ends | @num:j < @num:i} |
    {i, j : Nat | j in i.path && i in start.*(path - (i -> j + j -> i))}) directlyRight
]

-- The original E₈ has leaf 1 attached to 3.
#html cartanMatrix.E₈.toHtml
#spytial (ofMatrix cartanMatrix.E₈)

-- Permute rows and columns together. Leaf 6 now belongs below 3, and
-- vertex 1 lies between 5 and 7 on the horizontal path.
meta def swap (i : Fin 8) : Fin 8 :=
  if i = 1 then 6 else if i = 6 then 1 else i

meta def reindexed : Matrix (Fin 8) (Fin 8) Int :=
  fun i j => cartanMatrix.E₈ (swap i) (swap j)

#html reindexed.toHtml
#spytial (ofMatrix reindexed)

-- A₈ has no branch at all.
meta def a₈ : Matrix (Fin 8) (Fin 8) Int := fun i j =>
  if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0

#html a₈.toHtml
#spytial (ofMatrix a₈)

end DynkinProofWidgets
