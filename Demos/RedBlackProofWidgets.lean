module

meta import Lean.Elab.Tactic.ElabTerm
public meta import SpytialLean
import ProofWidgets.Component.HtmlDisplay
import all ProofWidgets.Demos.RbTree

/-!
# Red-black trees with ProofWidgets and Spytial

[Figure 6 of *An Extensible User Interface for Lean 4*](https://doi.org/10.4230/LIPIcs.ITP.2023.24)
uses ProofWidgets to compare the two sides of a goal about Okasaki's `balance`.
The first proof uses the original polymorphic keys. Compare the same red
subtree before and after `cases shape : a`. In the black branch, the stock
presenter still sees the variable `a`. Spytial also sees the equation for
`a`. The next inspection substitutes the constructor so both show it.

The second proof uses keys 10, 20, and 30 for the paper's `x`, `y`, and `z`.

Both widgets inspect `input` at each `spytial` line. The stock ProofWidgets
presenter in **HTML Display** shows `a` as a symbolic subtree. Before the case
split, Spytial uses `notRed` and a lemma to label `a` with `rootColor: black`,
where the empty tree counts as black.

Start at `spytial input` in the black case. Spytial uses the case equation
`shape` to show the key and children of `a`. In the red case, the proof
specializes `notRed` to forbid the constructor in `shape`. Choose the preview
that omits `notRed` to see the two red children under 10. Both the left-left
and left-right patterns of `balance` would match.
-/

open SpytialLean ProofWidgets RBTree RBColour

namespace RedBlackProofWidgets

private meta def rootColor : RBTree Nat → RBColour
  | .empty => .black
  | .node color .. => color

private theorem rootColor_of_notRed {a : RBTree Nat}
    (notRed : ¬ ∃ l k r, a = node red l k r) : rootColor a = black := by
  cases a with
  | empty => rfl
  | node color l k r =>
      cases color with
      | red => exact False.elim (notRed ⟨l, k, r, rfl⟩)
      | black => rfl

spytial_ops treeLayout : RBTree [
  orientation l + r below,
  orientation l.*(l + r) left, orientation r.*(l + r) right,
  align ~(l + r).(l + r) - iden horizontal,
  edgeStyle l noLabels, edgeStyle r noLabels,
  hideAtom univ - inspectedRoot.*(l + r),
  hideField RBTree_node, hideField a, tag color.univ "key" a,
  atomStyle RBTree - color.univ (borderStyle "#64748b" 1) (fillStyle "#ffffff"),
  atomStyle {t : RBTree | @:(t.color) = red}
    (borderStyle "#b91c1c" 2) (fillStyle "#fee2e2"),
  atomStyle {t : RBTree | @:(t.color) = black}
    (borderStyle "#1e293b" 2) (fillStyle "#f1f5f9")
]

-- Extend the same layout to call attention to consecutive red nodes.
spytial_ops treeView : RBTree [
  ..treeLayout, attribute color,
  edgeStyle l filter: (let reds = {t : RBTree | @:(t.color) = red} | reds -> reds)
    (lineStyle "#b91c1c" 3),
  edgeStyle r filter: (let reds = {t : RBTree | @:(t.color) = red} | reds -> reds)
    (lineStyle "#b91c1c" 3)
]

/-- Show an inspected term with the stock red-black tree widget. -/
local syntax "with_proofwidgets_tree " term:max tacticSeq : tactic

open Lean Elab Tactic in
local elab_rules : tactic
  | `(tactic| with_proofwidgets_tree $tree:term $body:tacticSeq) => withMainContext do
      -- Unfold the outer let binding to expose the input's constructor.
      let tree ← Meta.whnf (← elabTerm tree none)
      let html ← RBTree.presenter.present tree
      Widget.savePanelWidgetInfo HtmlDisplayPanel.javascriptHash
        (Server.rpcEncode (⟨html⟩ : HtmlDisplayProps)) (← getRef)
      evalTactic body

-- The stock demo defines its types as `meta`. Draw separate occurrences as it does.
set_option spytial.identity.auto false in
example {α : Type} (x y z : α) (a b c d : RBTree α)
    (h : ¬ ∃ e w f, a = node red e w f) :
    balance black (node red a x (node red b y c)) z d =
      node red (node black a x b) y (node black c z d) := by
  -- Select the constructor argument of balance, which is still stuck on a.
  let subtree := node red a x (node red b y c)
  let balanced := node red (node black a x b) y (node black c z d)
  with_proofwidgets_tree subtree
    spytial subtree with [..treeLayout] titled "Before splitting on a"
  with_proofwidgets_tree balanced
    spytial balanced with [..treeLayout] titled "Right-hand side"
  cases shape : a with
  | empty => rfl
  | node color l k r =>
      cases color with
      | black =>
          with_proofwidgets_tree subtree
            spytial subtree with [..treeLayout] titled "Same subtree with the case equation"
          let expanded := node red (node black l k r) x (node red b y c)
          with_proofwidgets_tree expanded
            spytial expanded with [..treeLayout] titled "Constructor substituted explicitly"
          rfl
      | red => exact False.elim (h ⟨l, k, r, shape⟩)

set_option spytial.identity.auto false in
theorem balance_with_nonred_subtree (a b c d : RBTree Nat)
    (notRed : ¬ ∃ l k r, a = node red l k r) :
    balance black (node red a 10 (node red b 20 c)) 30 d =
      node red (node black a 10 b) 20 (node black c 30 d) := by
  let input := node black (node red a 10 (node red b 20 c)) 30 d
  with_proofwidgets_tree input
    spytial input fyi [rootColor_of_notRed notRed]
      with [..treeView, attribute rootColor] titled "Before splitting on a"
  cases shape : a with
  | empty => rfl
  | node color l k r =>
      cases color with
      | black =>
          with_proofwidgets_tree input
            spytial input with [..treeView] titled "The case equation opens a"
          rfl
      | red =>
          replace notRed : a ≠ node red l k r := fun eq => notRed ⟨l, k, r, eq⟩
          with_proofwidgets_tree input
            spytial input with [..treeView] titled "Impossible red branch"
          exact False.elim (notRed shape)

end RedBlackProofWidgets
