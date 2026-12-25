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
Spytial starts from the selected root and the symbolic values represented by
its expression walk, including children exposed by known equalities. Local
`let` names are expanded for matching; global observers such as `height` stay
folded.

An eligible fact is retained when a data occurrence in it matches one of
these anchors. Its symbolic data occurrences then become anchors for further
facts. The [selector](../metatheory/SpytialLeanInspectionSemantics/Relevance.lean)
keeps exactly the facts reachable this way, in their original order.

[Does every retained fact get an edge?](../metatheory/README.md#does-every-fact-we-keep-get-an-edge)
A fact can connect two others without justifying a row. The drawing can
therefore be disconnected. Inspecting a proof skips the value filter and
keeps the prepared consequences of that proof.

Types, proof terms, typeclass instances, and shared function heads are not
connections between facts. Nor are incidental closed scalars: mentioning `1`
in a height comparison must not pull in every other fact about `1`. A closed
value explicitly selected as the root is still an anchor.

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
endpoints may extend that datum, but a second constructor-built recursive value
does not overwrite the selected structure's shape. Use `rootOnly := false`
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
