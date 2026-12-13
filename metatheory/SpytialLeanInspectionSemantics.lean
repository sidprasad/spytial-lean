module

public import SpytialLeanInspectionSemantics.Relational
public import SpytialLeanInspectionSemantics.Structural
public import SpytialLeanInspectionSemantics.Decoder
public import SpytialLeanInspectionSemantics.Trace
public import SpytialLeanInspectionSemantics.Inspection
public import SpytialLeanInspectionSemantics.Correctness

/-!
# Soundness of partial inspection and reconstruction of values

## Soundness under partial inspection

Every tuple an inspection reports holds under every assignment satisfying the local hypotheses.
`reported_tuple_holds_in_context` proves this for any plan, assuming the retained facts follow
from the context and the evaluation rules preserve meaning. The model leaves the translation of
Lean expressions and the choice of evidence abstract.

For example, inspecting `h : xs = 7 :: tail` can expose the tuple `head(xs, 7)`. A plan that
skips `h` can omit that true tuple. Once the plan records the cons cell, both its head and tail
fields are included (`inspect_contains_recorded_structure`).

## Reconstruction of literal and inductive values

For a value `v : α`, let `R(v)` be `Structural.relationalizeCandidate v`. It returns
a datum `D` and a root atom `a`. Write `D, a ⊨ v : α` for `StructurallyRepresents ⟨a, D⟩ v`.
This judgment checks the structure of `v` against the datum independently of `reify`.
The caller supplies the root and expected Lean type. Atom IDs serve as references.

### Which values?

* The two [literal](https://lean-lang.org/doc/api/Lean/Expr.html#Lean.Literal) rules
  cover every `Nat` and `String` value.
* The constructor rule covers supported [inductive types](https://lean-lang.org/doc/reference/latest/The-Type-System/Inductive-Types/),
  including structures. Spytial supplies instances for `Bool`, `PUnit`, `Int`, `Option`,
  `Prod`, `Sum` and `List` over supported types. For example, `-3 : Int` uses
  `Int.negSucc` applied to the natural literal `2`.
* `deriving SpytialReify` supports first-order, non-indexed inductive data types with
  type parameters and direct recursion at unchanged parameters. Each constructor must
  have distinct field relations. Its data fields may be implicit and must themselves
  have structural support. A structure is the one-constructor case.
* `Fin n` and `Subtype p` have dedicated instances. For `Subtype p` the underlying
  type must be supported and `p` must be decidable. The expected type supplies `n` or
  `p`. Reification checks the retained `val` and rebuilds the proof. Proof irrelevance
  gives equality with the original value.

For example, `List (List Nat)` composes two supported instances. A recursively defined
`Tree` with a field of type `List Tree` requires nested recursion. Automatic derivation
excludes that case, mutual recursion, indexed families, value parameters, fields depending
on earlier fields, and proof-, type- or function-valued fields.

### Correctness of relationalization

If `R(v) = ⟨a, D⟩` and sharing is lossless, then `D, a ⊨ v : α`.
[`Structural.relationalizeCandidate_represents`](../SpytialLean/LosslessIdentity.lean)
establishes this for every value of the type. The sharing condition concerns only the
source. Occurrences with the same reuse key must expose the same literal or the same
constructor with recursively matching fields. Preserving each occurrence separately
also suffices (`Structural.relationalizeAsWritten_represents`).

| Source value | What relationalization preserves at `a` |
| --- | --- |
| Natural or string literal | A typed atom labeled with decimal digits or the string between outer quotes. |
| Nullary constructor, e.g. `List.nil` | The atom belongs to exactly the corresponding unary constructor relation. |
| `x :: xs` | `List_cons(a)` and unique `head(a, b)` and `tail(a, c)` targets, with `b` representing `x` and `c` representing `xs`. |
| Structure | The constructor membership and one target per data field. Projection gives the same representation when it exposes that field schema. |

As relationalization visits children and adds fields, earlier constructor memberships
remain unique. Reusing an atom preserves the representation at both occurrences.

### Completeness of reification

If `D, a ⊨ v : α` then `reify (α := α) ⟨a, D⟩ = .ok v`.
[`reify_of_structurallyRepresents`](../SpytialLean/ReifyCore.lean) applies to any
datum satisfying the judgment. For `x :: xs`, the unique membership selects `List.cons`.
The element type's completeness theorem recovers `x`. The induction hypothesis for
the shorter decoding depth recovers `xs`. The generated lemma
`instSpytialReifyList_decodeAt.ofCtor.cons` combines them. A display label alone
cannot establish membership.

### Reconstruction theorem

Composing these results gives `reify (R(v)) = .ok v` under lossless sharing
(`Structural.reify_relationalize_of_lossless`). For example, this proof covers every
list of records, including repeated entries.

```lean
import SpytialLean
open SpytialLean

structure Entry where
  name : String
  count : Nat
  deriving SpytialIdentity, SpytialReify

local instance : LosslessIdentity (List Entry) := by spytial_lossless

example (xs : List Entry) : reify (Structural.relationalizeCandidate xs) = .ok xs :=
  reify_of_structurallyRepresents (Structural.relationalizeCandidate_represents xs)
```

[`Structural.reify_fieldPath`](../SpytialLean/StructuralReconstruction.lean) recovers
any subvalue selected by a path of field names. The empty path recovers the entire
value. Consequently, distinct values of the same certified type have distinct rooted data.

## Limits of the claim

The theorem concerns typed values. An expression of a supported type can still be
opaque to inspection. `#spytial` and `relationalize%` use the proved computation when
the closed expression agrees with the typed exposure and a sharing certificate is
available. The option `spytial.certifyReification` checks the exact datum emitted for a
closed expression, including when inspection uses the expression adapter.

Finite function and predicate tables have [separate inverse laws](../SpytialLean/TableReification.lean).
`reifyFunction_writeTable` and `reifyPredicate_writeTable` require a complete enumeration,
correctly decoded columns and a fresh table for the owner. An empty predicate table
determines the constantly false predicate when its owner is unique. A single observed
application determines only that point.

A hole, a stuck match's scrutinees, an opaque leaf, or a projected-away data field can leave
several values possible. For a concrete counterexample, the default walk emits the same rooted
datum for `fun x : Nat => 0` and `fun x : Nat => 1`. The two functions disagree at zero, so
every decoder fails to recover at least one. [Checked counterexample](../SpytialLean/Reify.lean)
-/
