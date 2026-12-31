# Facts belong to the values being inspected

Tactic-mode `spytial` shows the inspected expression together with relevant,
proof-backed context. A local name should not change which facts are relevant,
and a fact referring to an already represented symbolic subtree should refer
to that same subtree atom.

## Relevant context

`spytial x nvm [ih]` omits the local declaration `ih` as a source of evidence
for this inspection. The infoview marks it as omitted in **Local context**.
Later proof steps and inspections can still use it. A fact with another source
can still appear. If both `fyi [ih]` and `nvm [ih]` name the same declaration,
the exclusion wins in either order. `spytial.datum x nvm [ih]` prints the
corresponding diagram data.

Spytial prepares the context using Aesop normalization with Lean simplification,
structural eliminators, and selected forward rules. It checks the resulting proof
terms before selecting the relevant subset. See [evidence and context preparation](evidence.md).

Which of those facts belong in an inspection of `v`? Start with `v` and the
values exposed by walking its known structure. Call these values *accessible*.

Each fact has a rule with three sets of terms. A fact is *relevant* when
at least one term in `requiresAnyOf` and every term in `requiresAllOf` are
accessible. It then makes the terms in `makesAccessible` accessible.

| Fact | Requires any of | Requires all of | Makes accessible |
| --- | --- | --- | --- |
| `x = C(a)` | `x`, `C(a)` | — | `x`, `C(a)`, `a` |
| `f(x) = y` | `f(x)`, `x` | — | `f(x)`, `x`, `y` |
| `R(x,y)` | `x`, `y` | — | `x`, `y` |
| `R(x,C(a))` | `x`, `C(a)` | `C(a)` | `x`, `C(a)` |
| `¬R(x,y)` | `x`, `y` | — | — |
| `C(a) = C(b)` | `C(a)`, `C(b)` | `C(a)`, `C(b)` | — |

A dash denotes the empty set. These rules apply to the facts left by context
preparation. If it simplifies `C(a) = C(b)` to `a = b`, the resulting fact is
an alias. Either `a` or `b` then suffices to make the other accessible.

Writing an equation the other way around leaves its direction unchanged.
A negative fact can be relevant without making any further terms accessible.
For instance, inspecting `x` can retain `¬R(x,y)` without bringing in unrelated
facts about `y`. This applies to disequalities as well. A comparison of two
constructed values requires both of them. A disjunction or implication cannot
connect its separate claims.

Why require constructed inputs? Knowing a field does not give access to every
object with that field. A function or predicate applied to `C(a)` requires the
whole `C(a)`, even if `a` is accessible. An equation giving `C(a)` as a *result*
can supply that whole. So a fact that cannot yet be followed can become relevant
later. A name whose known value is `C(a)` obeys the same condition. This applies
to records and pairs as well as recursive data. Primitive values and enumeration
labels have no fields to follow.

Whether a constructor is inspected directly or supplied by a relevant equation,
its fields are inspected in the same way. A computed field gives access to its
value. An argument discarded by the computation gives no reason to include
facts about that argument. The same applies to the inputs of a function or
predicate. If `first a b` evaluates to `a`, a fact `R x (first a b)` can lead
from `x` to `a` without bringing in facts about `b`. If a call remains
unevaluated, its data arguments are still accessible. A Boolean choice
with an unknown guard retains the guard and both alternatives. Once the
guard is known, only the chosen alternative contributes to the result.

Repeat the two rules until no new facts qualify. This gives the **least fixed
point**. In particular, a fact cannot supply its own missing inputs. The earlier
proof search has a budget. [Relevance](../SpytialLean/Relevance.lean) has no
second cutoff. For fixed starting values and classified facts, reordering the
facts leaves membership unchanged. The selected proofs retain their original
order for display.

An equation can help evaluate a term without belonging in the inspection of
its result. Only relevant facts supply rows from the context.

### Which calls share a result?

Given `f x = y`, the calls `g (f x)` and `g y` should share one result, even
if that result is unknown. If the context also contains `g (first y x) = z`,
both calls give `z`. The same holds in the opposite proof order, or if one
of the calls occurs in a field of the inspected value.

An equation can contain a call on each side. If `first x z` computes to `x`,
either spelling of `f y = first x z` gives `f y = x`. If neither side of
`f x = g y` computes, the two applications share one result. Observing `f`
still leaves the graph point for `g` in the diagram.

After relevance selection, the inspector compares calls at their computed
inputs. An equation can supply an input to another call. Two equations for
the same call can identify two names for its result. Lean checks the resulting
equalities. They help interpret the selected facts without selecting new ones.
Writing `x = f x` gives one loop at `x`.

An index needs special care. Given `w : Fin (f x)` and `f x = y`, replacing
`f x` by `y` in `g (f x) w` could leave `w` at the wrong type. The diagram
keeps `f x` as the index and shows the equality separately. This holds even
when a type abbreviation hides the dependency in the declaration of `w`.

### Local names

Matching expands local definitions and keeps the names of observers such as
`height`. Types, proofs, instances, function names and incidental closed scalars
do not connect facts. A closed value selected as the root is still accessible.

This makes both spellings of an inspection retain the same context:

```lean
let left := Tree.node ll lx lr
let before := Tree.node left x r
spytial before observing [height]
spytial (Tree.node (.node ll lx lr) x r) observing [height]
```

Both spellings retain the same facts and relational identity. For display,
however, a user-written name is more informative than a constructor name:
`before` labels the first inspection's root, while the inline inspection falls
back to `node`. Refined structured locals used below the root likewise label
their atoms. If several in-scope aliases denote one atom, the nearest local
declaration wins, except that the explicitly inspected name always wins at the
root. Primitive values keep their value labels (`3`, `true`, `"text"`, and so
on) instead of being renamed by refinements. A contextual name for a symbolic
primitive does win over its generated label, and expressions referring to that
atom use the same contextual name.

To inspect the original input inside a pattern match, keep the match equation.
For example, in the `.node outer leftKey inner` arm of `match leftShape : left with`,
the local context contains `leftShape : left = Tree.node outer leftKey inner`.
`spytial left` can then draw the two child edges. A plain `match left with` can
leave the branch with independent locals and no evidence identifying them as
children of `left`. A proof can retain the same evidence with
`cases leftShape : left with`. [Runnable nested matches](../Demos/AVL.lean#L116)

After a rotation, root-only inspection does not import an old constructor-built
parent merely because it shares leaves with the new tree. Facts wholly about
subtrees of the selected result remain relevant, but inequalities involving an
obsolete parent are omitted from that view.

The widget shows one relational datum: the selected expression together with
the relationships retained by its root-only projection. Opaque relation
endpoints and function results may extend that datum. Use `rootOnly := false`
programmatically when the full extracted context, including alternate
structures, is required. The scrollable **Local context** below a single
diagram shows each retained proposition at its source. Hover or focus a linked
fact to highlight the values and tuples the walk recorded for it. For example,
when `height` is an attribute, `height B < height A` can highlight both
subtrees and put a yellow marker behind their height lines. Click to pin the highlight.
In the declaration explorer, **Side by side** shows which facts are unique to
each selected point.

`spytial.datum` prints the same datum. The widget payload additionally records the
selected root and its source term so the infoview can identify what was inspected.

The AVL demo displays the key field and observes `height` and `bf` in each proof
branch. Two inputs have the same exposed constructors and the same root balance
factor of −2. The heights of the unopened grandchildren determine whether promoting
the left child repairs the root. [AVL demo](../Demos/AVL.lean)

Contradiction checks still happen before projection. Inconsistency and
extraction truncation keep their existing behavior. Programmatic callers that
request `rootOnly := false` continue to receive unfiltered extracted knowledge.

## Sharing symbolic subtrees

For classifier-based identity in context mode, repeated occurrences of
the same open constructor term reuse an atom. Local let aliases are normalized
for this comparison, as are Lean's natural-literal encodings. This includes the
default derived structural identity: identical terms necessarily have identical
keys, even when those keys cannot yet be evaluated. Different variables remain
different: `node a k r` is not merged with `node b k r` merely because both have
the same constructor and key. Unknown type parameters are not solved to find an
identity instance.

This also applies when an occurrence is nested inside an observation, such as
`height (node a k r)`. The height relation attaches to the subtree already
reached through the parent's field, rather than to a second copy.

Ordinary command-mode walks, closed-value identity, and custom relationalizers
are unchanged. The shortcut respects the existing type-level identity policy;
it does not apply to `asWritten`, `Raw`, or decider-based identities, which can
deliberately distinguish occurrences. There is no new observation option.

## Observations and relationships

For a known node with unknown children, `observing [height]` records:

```text
height(left, ¿x?)
height(right, ¿y?)
height(parent, (max ¿x? ¿y?) + 1)
```

The observer is residualized before its result is added. Known child heights
can therefore compute the parent's height, while deterministic symbolic
results are labelled as expressions over genuinely unknown leaves. In tactic
mode, Spytial can ask Lean focused arithmetic questions needed to simplify a
symbolic `max`; successful answers are checked proofs and do not become extra
proofs retained for the inspection. An independently retained fact such as
`height r + 1 < height l` can still introduce `add` and comparison relations.
See
[Observations](observations.md) for the evaluation and result-representation
contract.

In particular, neither retaining branch inequalities nor observing heights
proves that an arbitrary result is balanced. That requires appropriate
preconditions and a proof.

The datum-level regression tests are in `SpytialTests/ContextInspectionTest.lean`.
