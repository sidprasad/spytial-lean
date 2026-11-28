module

public import SpytialLeanInspectionSemantics.Correctness

/-!
# Relational inspection by computation and proof

Suppose `xs` is a variable and the context contains `h : xs = 7 :: tail`. Evaluating `xs`
leaves it opaque. Using `h` exposes a cons cell, so inspection can report `head(xs, 7)`.
An `InspectionResult` records the two atoms, the tuple relating them, and how it was obtained.

**Soundness under partial inspection.** Every reported tuple holds under every assignment
satisfying the local hypotheses (`reported_tuple_holds_in_context`). This assumes that the
retained facts follow from those hypotheses and that the program's evaluation rules preserve
meaning. In the example, the head is 7 for every possible tail. An omitted tuple can still hold.

**Coverage.** Once the plan records the cons cell, its head and tail fields both appear in the
result (`inspect_contains_recorded_structure`). A complete plan additionally covers every
applicable exposure and every tuple decodable from a retained fact. It therefore includes the
structure found by any evaluation of the selected term (`complete_plan_contains_evaluated_structure`).

**Agreement.** If proof and evaluation expose different terms for the same expression, those terms
denote the same value (`Exposes.agree`). Walking the same term from the same root gives the same
atoms and tuples for either origin (`same_residual_same_structure`).

The model leaves the translation of production Lean expressions and the choice of evidence abstract.
-/
