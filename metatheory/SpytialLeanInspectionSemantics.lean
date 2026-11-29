module

public import SpytialLeanInspectionSemantics.Relational
public import SpytialLeanInspectionSemantics.Structural
public import SpytialLeanInspectionSemantics.Decoder
public import SpytialLeanInspectionSemantics.Trace
public import SpytialLeanInspectionSemantics.Inspection
public import SpytialLeanInspectionSemantics.Correctness

/-!
# Soundness of inspection and reification of values

## Soundness under partial inspection

Every tuple an inspection reports holds under every assignment satisfying the local hypotheses.
`reported_tuple_holds_in_context` proves this for any plan, assuming the retained facts follow
from the context and the evaluation rules preserve meaning. The model leaves the translation of
Lean expressions and the choice of evidence abstract.

For example, inspecting `h : xs = 7 :: tail` can expose the tuple `head(xs, 7)`. A plan that
skips `h` can omit that true tuple. Once the plan records the cons cell, both its head and tail
fields are included (`inspect_contains_recorded_structure`).

## Reification of relationalized values

For any value `v` of a type with certified structural exposure, decoding the rooted graph
produced by the typed relationalizer recovers the original value.
[Round-trip proof](../SpytialLean/StructuralExposure.lean)

```lean
import SpytialLean.ReifyInstances
open SpytialLean

example (xs : List Nat) : reify (Structural.relationalize xs) = Except.ok xs :=
  Structural.reify_relationalize xs
```

The graph of `[7, 8]` reifies to `[7, 8]`. The single fact `head(xs, 7)` leaves the rest of
the list undetermined. For closed values where `relationalize%` uses a certified lossless
identity, `Structural.reify_relationalize_of_lossless` proves the round trip through that walk.
[Lossless identity proof](../SpytialLean/LosslessIdentity.lean)
-/
