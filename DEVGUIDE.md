# Development Guide

## Architecture overview

spytial-lean has two build systems that feed into each other:

1. **Widget JS** (pnpm + rollup) — compiles `widget/src/spytialWidget.tsx` into a single JS file at `.lake/build/js/spytialWidget.js`
2. **Lean** (lake) — compiles the Lean library, embedding the widget JS via `include_str`

The Lean build depends on the widget JS through the `widgetJsAll` lake target,
which runs `pnpm install --frozen-lockfile` and `pnpm run build` in `widget/`
whenever its tracked inputs (sources, rollup configs, `package.json`,
`pnpm-lock.yaml`) change. The lockfile is committed; dependency changes go
through `pnpm add` / `pnpm remove` in `widget/`.

The widget's spytial-core dependency is declared in
[`widget/package.json`](widget/package.json) and pinned in `pnpm-lock.yaml`.
Core preserves relations by `id`; selectors
resolve a `name` to the set union of all records with that name. Lean stores
relations by ID and emits structural field IDs qualified by the exposed owner
type. Observations and checked facts use the full constant name or unique local
head identity plus retained column types. Same-named fields, observations, and
facts therefore coexist without losing tuples or changing selector spelling.

The default walker emits a unary relation for each exposed constructor.
For example, a cons cell belongs to `List_cons` (ID `lean:ctor:List.cons`).
The name is available to selectors. The ID uses the fully qualified Lean
declaration so two constructors with the same short name remain distinct.
An opaque leaf contributes no membership, even if its label is `cons`.
A structure exposed by projection contributes its actual constructor.

Reification requires exactly one distinct, well-typed constructor membership
at each constructor node. It rejects older label-only constructor data. Rebuild
those data from Lean to reify them. Natural and string literals still use their
labels. The expected Lean type and distinguished root are inputs to the decoder.
The core datum gains only ordinary relations, with no extra atom properties.

Reification selects the structural field ID determined by the owner's type and
field name. A same-named observation cannot supply a missing field or corrupt an
existing one. Custom relationalizers can pass an explicit `id` to
`WalkState.addTuple` / `addRelation`; display names stay separate.

`ReconstructionInvariance` makes that separation a theorem. `JsonDataInstance.SameStructure`
compares atoms, constructor memberships and field tuples, ignoring relation
names and relation-level metadata. `Structural.reify_relationalize_of_sameStructure`
preserves the unchecked round trip for a `LosslessIdentity` value after any change
preserving this view and the root. Its corollaries allow arbitrary relation
renaming and appending relations with nonstructural IDs, with atoms fixed.
No uniqueness requirement on display names enters these proofs.

## Context inspection

[Evidence and context preparation](docs/evidence.md) describes the preparation,
normalization, proof-export, and interpretation boundaries shared by functions and
theorems. Whole-value commands keep the structural computation path.
[What can we conclude from an inspection?](metatheory/README.md) explains
soundness and reconstruction. [InContext.lean](SpytialLean/InContext.lean)
identifies the terms in the inspected value and in each fact.
[Relevance.lean](metatheory/SpytialLeanInspectionSemantics/Relevance.lean)
proves the traversal follows exactly the connections those inputs allow.
[The implementation tests](SpytialTests/InspectionCertificateTest.lean)
check that a field and a fact about it use the same atom, including after
an equality supplies the field's value.
[`spytial.certifyInspection`](docs/evidence.md#checking-the-emitted-datum)
asks Lean to check the root and every row using the meanings recorded during
the walk. [The widget data](SpytialLean/InspectionDatum.lean) is a projection
of the same result.

## Structural reconstruction

The [value rules](SpytialLean/ValueFragment.lean) cover `Nat`, `String` and
finite constructor applications, including structures. A field has an already
described type or is a direct recursive occurrence at unchanged parameters.
`ValueFragment.accepts_iff` characterizes membership independently of any
decoder. The [reconstruction proof](SpytialLean/ValueFragment.lean)
proceeds by induction on these rules. `ValueFragment.reify_iff` characterizes
successful reads even when the datum came from elsewhere.

`Bool`, `PUnit`, `Int`, `Option`, `Prod`, `Sum` and `List` use the constructor
rule. `Fin n` and decidable subtypes have separate instances that rebuild
a proof from the retained data.

| Capability | Guarantee |
| --- | --- |
| `SpytialReify α` | A decoder for values of `α`. |
| `StructuralReification α` | An independent structural checker whose success implies decoding. |
| `StructuralExposure α` | A typed exposure into the shared walker, with proofs connecting it to that checker. |
| `FirstOrder α` | One declaration for `α` and a typing derivation for every value exposed at that type. |
| `LosslessIdentity α` | The selected sharing policy preserves the full structure of every value of `α`. |

`deriving SpytialReify` supplies the first three together for supported datatypes.
Add `FirstOrder` after `SpytialReify` to prove membership in the fragment,
as in [the list and tree examples](SpytialTests/ValueFragmentTest.lean).
Use `deriving LosslessIdentity` to prove the sharing law for a concrete type.
For a parameterized type, instantiate it first, as in
`instance : LosslessIdentity (List Nat) := by spytial_lossless`.

`Structural.relationalizeCandidate_represents` proves that relationalization
preserves the literal or constructor and its fields. Applying
`reify_of_structurallyRepresents` gives `Structural.reify_relationalize_of_lossless`,
which recovers every value of the certified type. `Structural.reify_fieldPath`
also recovers a subvalue inside an enclosing value.

Automatic derivation accepts first-order, non-indexed inductive data types
with type parameters. Recursive fields must use the same type and parameters
directly. Each constructor needs distinct field-relation names. Explicit,
implicit, strict-implicit and instance-implicit data fields all come from
relations, so a default instance cannot replace a stored field. Mutual or
nested recursion, value parameters, dependent fields and proof-, type- or
function-valued fields require separate instances and proofs.

The default expression walker can tabulate finite functions and predicates. Both root
decoders take the expected function signature and a reader for the input columns.
`SpytialReify.ofFunctionTable` also takes a complete domain enumeration and uses decidable
equality on results to reject conflicting rows. `SpytialReify.ofPredicateTable` reads the
positive rows. An empty table is recoverable when the field relation exists and the owner
is the only atom of its type. The corresponding field decoders accept an owner and field name.

## Prerequisites

- Lean 4 (pinned by `lean-toolchain`, installed via [elan](https://github.com/leanprover/elan))
- Node.js + [pnpm](https://pnpm.io/)
- [just](https://github.com/casey/just) (optional)

Run `nix develop` for a shell with these tools. To load it with direnv, run
`ln -s nix/envrc .envrc` and `direnv allow` from the repository root.

## Tasks

### Build

Build the widget JS and Lean library with `just build`, or directly with lake:

```sh
lake build
```

The first build also fetches the Lean dependencies (Aesop, Batteries, and
ProofWidgets4) pinned in `lake-manifest.json`. Under the hood `just build` runs `pnpm install
--frozen-lockfile` and `pnpm run build` in `widget/` before compiling Lean.

### Tests

Run the headless unit tests (relationalizer naming, selector checking, coverage
checking) with `just test`, or directly with lake:

```sh
lake build SpytialTests
```

`SpytialTests/SelectorTest.lean` is the behavioral contract for the selector DSL. It
pins the SGQ lowering of every surface form: the Forge precedence battery,
word and symbolic connectives, quantifiers and `let`, the integer layer, box
join, and the negated comparisons. It also pins one diagnostic per checker
error class.

After building the tests, `node render/infoview-test.mjs --rpc-only` checks the
widget payloads served by Lean, including proof edits and tactic backtracking.
Build `renderHarnessJs` and run the same script without the flag to exercise
the interactions in Playwright Chromium as well.

### Demos

Elaborate every demo — each `#spytial` site typechecks and its spec elaborates —
with `just demos`, or directly with lake:

```sh
lake build Demos
```

### Snapshot renders

`#spytial_snapshot` dumps widget props from any Lean file; a pinned container
renders the dumps to PNGs. See `render/README.md`.

### Widget reload

The built JS's hash is part of the `widgetJsAll` trace, so `just build`
re-embeds it whenever its bytes change. Lake still only reruns the widget build
when a tracked input changes — after rebuilding a local spytial-core checkout
(below), rebuild and re-embed with:

```sh
just widget-reload
```

Either way, restart the Lean server (VS Code: **Cmd+Shift+P → "Lean 4: Restart
Server"**) to pick up the new widget.

### Changed spytial-core

spytial-core is a registry dependency (`spytial-core` in `widget/package.json`).
Bump the version and run `pnpm install` in `widget/`; the next `just build`
re-embeds it. For an unreleased core, point the dependency at a local checkout
(`"spytial-core": "file:../../spytial-core"`) and use `just widget-reload`
after each core rebuild.

## Widget build details

### How spytial-core is bundled

`widget/src/spytialWidget.tsx` selects the inspection and arranges the explorer
panes. `diagramLayout.ts` evaluates the Lean payload with `spytial-core`. Each
`DiagramWidget.tsx` owns one graph element and renders its diagnostics with
`ErrorMessageModal` from `spytial-core/react`.

Rollup bundles these ES modules and inlines their dynamic imports so Lean can
serve the widget as one file. The infoview supplies React. The standalone
render harness bundles React as well. Both use the VS Code theme rules in
`widget/src/widgetStyles.ts`.

### Build output

```
widget/src/spytialWidget.tsx
  → (tsc)    widget/dist/spytialWidget.js
  → (rollup) .lake/build/js/spytialWidget.js
```

The final `.lake/build/js/spytialWidget.js` is what `include_str` embeds into
the Lean `@[widget_module]`.

## Adding a new SpytialOp

There is nothing to add here. The op surface is derived from spytial-core's
`docs/spytial-language.json` while `SpytialLean/SpecLang.lean` elaborates, and
the selector grammar from simple-graph-query's `docs/sgq-language.json` in
`SpytialLean/Sgq.lean`; the op elaborator in `SpytialLean/OpElab.lean`, the serializer and the usage
strings read those tables. A new item or field lands by bumping the dependency and
rebuilding, and a shape the tables cannot represent fails that build naming
the item. What stays hand-written — the Lean-side spelling choices and the
facts the manifest does not carry yet — is listed in
[docs/language-manifests.md](docs/language-manifests.md). Pin new surface in
`SpytialTests/SpecSurfaceTest.lean` and show it in a `Demos/` file.

## Debugging

### Inspect relationalizer output

```lean
#spytial.datum myValue
```

Shows the JSON data instance: atoms and relations with their names. The spec
elaborator checks selector names against the same vocabulary.

### Inspect the generated spec

```lean
#spytial.spec myValue with [orientation left below]
```

Shows the spec string that gets passed to `parseLayoutSpec`.

### Widget console errors

In VS Code, open the Developer Tools (**Help → Toggle Developer Tools**) and check the Console tab for `SpytialWidget render error` messages.
