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

Suppose the source is `x :: xs`. Membership in the unary relation `List_cons` tells
the decoder which constructor to call, even if the atom displays a local name.
If the `head` edge reifies to `x` and the `tail` edge reifies to `xs`, the decoder returns
`x :: xs`. The same argument works inside another value. Lean generates and checks
one such lemma per constructor, then uses those lemmas to prove reconstruction by induction.

| Default rule | What the inverse reads |
| --- | --- |
| Natural or string literal | The decimal digits or the contents between the two outer quotes. |
| Nullary constructor | The atom's type and unique constructor membership. |
| Constructor with fields | The membership and one child per named field. The target type supplies the type parameters. Implicit data fields are children too. |
| Structure exposed by projection | The same constructor membership and fields as direct construction, when the projections give the constructor's field schema. |
| Reused atom | Both incoming edges lead to the same reconstructed subvalue. The sharing key must preserve the full exposed structure. |
| Filtered proof field | A decoder can reconstruct a proof from the retained data when the property is decidable. Proof irrelevance gives the original value, as in `Fin n` and `Subtype`. |
| Finite function or predicate table | Read input columns and the result for each point, or take membership in the predicate's positive rows. An empty registered table determines the constantly false predicate when the owner is unique and enumeration is complete. |

The shared builder emits a constructor membership once per fresh constructor atom.
The graph proof shows that adding fields or visiting children preserves that membership
and its uniqueness. A reused atom keeps its original membership. A leaf with an arbitrary
display label supplies no constructor evidence. The decoder rejects missing, malformed
or conflicting memberships at a constructor node. Repeating the same fact is harmless.

For values with certified structural exposure and lossless sharing, the literal, constructor
and field inverses give a theorem about every field path. If following
the names in `path` in the source `v` selects `w`, following them in the rooted build and
reifying returns `w`. The empty path recovers all of `v`. Consequently two distinct values of
the same certified type have distinct rooted encodings. The hypothesis on identity concerns the
source's reuse keys. [Field-path and injectivity proofs](../SpytialLean/StructuralReconstruction.lean)

```lean
import SpytialLean
open SpytialLean

local instance : LosslessIdentity (List Nat) := by spytial_lossless
example (xs : List Nat) : reify (Structural.relationalizeCandidate xs) = .ok xs :=
  Structural.reify_relationalize_of_lossless xs
```

For tables, `reifyFunction_writeTable` and `reifyPredicate_writeTable` recover the function
after the graph write used by the expression walker. The hypotheses require a complete
domain enumeration, correctly decoded columns, and a fresh table for the owner. An empty
extension needs a unique possible owner because the datum registers each field per type.
Deciding which points hold and reducing function applications take place in Lean's expression
adapter. A single observed function result determines only that point. [Table inverse laws](../SpytialLean/TableReification.lean)

A hole, a stuck match's scrutinees, an opaque leaf, or a projected-away data field can leave
several values possible. For a concrete counterexample, the default walk emits the same rooted
datum for `fun x : Nat => 0` and `fun x : Nat => 1`. The two functions disagree at zero, so
every decoder fails to recover at least one. [Checked counterexample](../SpytialLean/Reify.lean)
-/
