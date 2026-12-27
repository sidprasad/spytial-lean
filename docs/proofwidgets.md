# What does a diagram author have to write?

These eight comparisons use examples from
[ProofWidgets v0.0.105](https://github.com/leanprover-community/ProofWidgets4/tree/6e311e2a844da9b2cc3971187df2fe0066947b93/ProofWidgets/Demos),
the version pinned by this project. Run [the evaluation](evaluation.md#reproducing-the-evaluation)
and open the examples in the Lean infoview. The tree and set examples ask
what a presenter can learn from the proof context. Graphs test how the
layout responds to changes in the input and what data the author must extract.

## Red-black trees

In [RedBlackProofWidgets.lean](../Demos/RedBlackProofWidgets.lean), put the
cursor on the first `spytial subtree` and then the one in the black branch.
The selected expression is `node red a x (node red b y c)` both times.
It is the red argument of `balance`. The right-hand side is inspected
separately. Neither drawing requires evaluating `balance`.

| Selection | ProofWidgets | Spytial |
| --- | --- | --- |
| Original subtree | 5 positions | 5 positions |
| Same subtree with `shape : a = node black l k r` | 5 positions | 7 positions |
| Constructor substituted for `a` | 7 positions | 7 positions |
| Right-hand side | 7 positions | 7 positions |

Each symbolic subtree counts as one position. The stock presenter faithfully
draws the syntax it receives. In the second row Spytial can also use the
case equation, so the reader sees the black node with key `k` and its
children `l` and `r`. The third row checks that the stock presenter
draws the same ordered tree once given the expanded expression. Keeping the
case equation with `cases shape : a` is a deliberate change from the
original proof's `match`.

The [Lean presenter](https://github.com/leanprover-community/ProofWidgets4/blob/6e311e2a844da9b2cc3971187df2fe0066947b93/ProofWidgets/Demos/RbTree.lean#L50-L134)
recognizes constructors, evaluates colors and builds a second tree type with
symbolic leaves. Its [React component](https://github.com/leanprover-community/ProofWidgets4/blob/6e311e2a844da9b2cc3971187df2fe0066947b93/widget/src/rbTree.tsx)
converts that tree to D3 data and draws nodes with interactive Lean labels.
Spytial exposes `l`, `r`, `a` and `color` from the constructor. The author
specifies the child order, alignment, visible nodes, keys and colors in
`treeLayout`. The local `with_proofwidgets_tree` tactic calls the stock
presenter for comparison. Removing that wrapper leaves the Spytial inspection
intact.

The second proof adds red-to-red edge highlighting and a lemma about root
color. Those are additional author choices. The lemma supplies the color
before the split, and the inconsistent red case deliberately raises a warning.

## Set inclusion

In [VennProofWidgets.lean](../Demos/VennProofWidgets.lean), select all three
hypotheses in the ProofWidgets panel at `spytial R`. The
[stock presenter](https://github.com/leanprover-community/ProofWidgets4/blob/6e311e2a844da9b2cc3971187df2fe0066947b93/ProofWidgets/Demos/Venn.lean#L42-L117)
recognizes top-level subset hypotheses and generates a Penrose program.
Spytial follows facts connected to `R`. Each arrow records an inclusion
available in the proof context. Rectangular groups use reachability to
show nesting. Neither the distance between boxes nor their separation
establishes proper inclusion or disjointness.

| Evidence available | ProofWidgets | Spytial |
| --- | --- | --- |
| Original `S ⊆ U`, `T ⊆ U`, `R ⊆ S` | 3 inclusions | 3 arrows, with R nested inside U |
| `h : ∃ M, A ⊆ M ∧ M ⊆ B` | No direct inclusion | A → ¿M? → B |
| After `obtain ⟨M, h₁, h₂⟩ := h` | 2 inclusions | A → M → B |
| Control with `∃ M, A ⊆ M ∨ M ⊆ B` | No direct inclusion | No arrows |
| Separate proofs of `∃ M, A ⊆ M` and `∃ M, M ⊆ B` | No direct inclusion | Two arrows with different intermediate nodes |

The goal `R ⊆ U` supplies no direct edge. In the second proof, keep
`spytial A` fixed and select `h` before `obtain`, then `h₁` and `h₂`
afterwards. The two edges share a witness within each state. No equality
between witnesses across states is assumed. In the disjunction control
neither individual inclusion is justified. The last control inspects the pair
`(A, B)` to keep both components. Both binders are named M, but they have
different scopes. No path connects A to B.

This example exposed a gap in the generic translation. A set is a predicate.
The old argument filter erased both endpoints of `A ⊆ B`, even when Lean
had recovered both proofs. The [translator](../SpytialLean/Relationalizer.lean)
now checks the binder before type substitution. An explicit operand declared
at a type parameter can hold a predicate, while the relation parameter in
`Steps step x y` stays out of the tuple. The change has no special case for
sets. [Regression tests](../SpytialTests/TacticTest.lean) cover the transition
through `obtain`, a disjunction and the arity of `Steps`.

## Dynkin diagrams

In [DynkinProofWidgets.lean](../Demos/DynkinProofWidgets.lean), compare
each `#html` with the following `#spytial`. Start with the E₈ Cartan matrix
from [Dynkin.lean](https://github.com/leanprover-community/ProofWidgets4/blob/6e311e2a844da9b2cc3971187df2fe0066947b93/ProofWidgets/Demos/Dynkin.lean#L21-L75).
Both presenters put the leaf numbered 1 below 3. Why there?

ProofWidgets reads the upper triangle to decide which lines to draw.
It chooses coordinates using the size and the index. Spytial gets the
indices and the relation `m i j < 0` from two finite functions. The author
specifies that a leaf adjacent to a degree-three vertex goes directly
below it. Removing that bond leaves a path. Choose its smaller endpoint
as the left end. For each path edge, the endpoint that can still reach
that end after removing the edge goes on the left.

| Matrix | ProofWidgets positions | Spytial positions |
| --- | --- | --- |
| Original E₈ | 1 below 3 | 1 below 3 |
| Swap rows 1 and 6 and the corresponding columns | 1 still below 3 | 6 below 3, with 1 between 5 and 7 |
| A₈, a path of the same size | 1 still below 3 | All eight indices in order on one row |

The swap preserves the graph up to renaming. The stock SVG still contains
all seven correct lines. But the line from 3 to 6 passes through the
centers of 4 and 5. The visible segment from 5 to 6 can look like a bond
even though that matrix entry is zero. Spytial preserves the branch
convention across the swap without specifying new coordinates.

This comparison covers simply laced paths and E diagrams. Spytial labels
the indices and draws a two-ended arrow for the two reciprocal entries of
each bond. The stock circles are unlabeled. The rule assumes the remaining
graph is a path and does not handle multiple bonds or root lengths.

## Directed graphs

In [GraphBasicProofWidgets.lean](../Demos/GraphBasicProofWidgets.lean),
start with the arrays from [Graph/Basic.lean](https://github.com/leanprover-community/ProofWidgets4/blob/6e311e2a844da9b2cc3971187df2fe0066947b93/ProofWidgets/Demos/Graph/Basic.lean).
ProofWidgets already has a general graph renderer. Its author maps the
strings and pairs to vertex and edge records. Spytial uses the strings
as vertices and joins the two fields of each pair to recover an arc.
Keeping the array of vertices matters because `a` occurs in no pair.

| Inspection | Vertices | Directed edges | What to check |
| --- | ---: | ---: | --- |
| `basic` with `graphView` | 6 | 4 | Isolate a, edge b → c, cycle d → e → f → d |
| `basic` with `markComponents` | 6 | 4 | Amber a and teal d, e, f, with the cycle arranged clockwise |
| `cut` with `markComponents` | 6 | 3 | Removing f → d clears all three teal highlights. The isolate stays amber. |
| `clique` with `graphView` | 10 | 90 | Both directions of all 45 distinct pairs, with no self-loops |

Only the layout changes between the first two inspections. Only the
edge array changes between the next two. The author writes `x in x.^e`
to select vertices that can reach themselves in at least one step.
No traversal or list of vertices to recolor appears in the Lean program.
The clockwise rule here targets a simple cycle. The complete graph uses
the plain layout and projects IDs and endpoints from the upstream `K₁₀`.
Spytial combines reciprocal arcs into 45 two-ended links.

This reproduces the graph structure in the first two upstream examples.
ProofWidgets also lets the author specify forces, insert arbitrary SVG and
Markdown labels, display details on click and center the viewport. Those
features remain outside this comparison.

## Clusters, dependencies and incidence

[Graphviz](../Demos/GraphvizProofWidgets.lean) compares the four arrows of the
upstream diamond and the two singleton clusters. Change the cluster of c.
The four arrows and the vertex colors stay fixed, but b and c now share a
group. The author supplies edge and membership pairs as Lean data and a
separate DOT input for the stock widget. This comparison leaves out polygon
shapes, DOT parsing and the interactive recoloring example.

[ExprGraph](../Demos/ExprGraphProofWidgets.lean) starts from the upstream
declaration `foo`. The Lean adapter asks the environment for the constants
used by `foo`, then restricts the dependency edges to those constants.
It reuses the layout from Graph/Basic with wider boxes. The graph has 17
vertices and 11 arrows, including the self-reference of `Prod.mk`. Six
vertices are isolated. The stock widget also exposes types and documentation.

[MVarGraph](../Demos/MVarGraphProofWidgets.lean) reuses ProofWidgets'
`buildMVarGraph` and `filterReachable`. After `refine ⟨?w, ?h⟩` both holes
occur in the assignment of the original goal. Only the type of `?h` refers
to `?w`. Solving `?w` removes that dependency. These are snapshots of Lean's
metavariable context. The stock panel follows the cursor and offers assignment
details. This example gives Spytial credit only for the presentation.

[Euclidean geometry](../Demos/EuclideanProofWidgets.lean) isolates the first
[line-uniqueness proof](https://github.com/leanprover-community/ProofWidgets4/blob/6e311e2a844da9b2cc3971187df2fe0066947b93/ProofWidgets/Demos/Euclidean.lean#L185-L194).
The stock construction editor depends on `Char.utf16Size`, unavailable in
the project's Lean 4.33.1. The local proof takes the three geometric laws
it uses as hypotheses. The new incidence of b with L gives the two lines
two common points. The proof still needs b ≠ c. This is partial coverage.
The incidence graph omits the geometry of points and lines and the interactive
construction tools.

## Authoring cost

| Example | ProofWidgets demo code | Spytial layout code | Spytial operations |
| --- | --- | --- | --- |
| Red-black tree | 63 Lean lines and 81 TSX lines | 13 Lean lines | 5 constraints and 8 directives |
| Set inclusion | 63 Lean lines and 31 Penrose lines | 5 Lean lines | 2 constraints and 1 directive |
| Dynkin | 38 Lean lines | 20 Lean lines including the matrix adapter | 4 constraints and 2 directives |

These counts describe source size. They cannot establish time saved. Count
nonblank, noncomment lines in the three pinned Lean presenter sections linked
above, the tree component, and the complete [set domain](https://github.com/leanprover-community/ProofWidgets4/blob/6e311e2a844da9b2cc3971187df2fe0066947b93/widget/penrose/setTheory.dsl)
and [style](https://github.com/leanprover-community/ProofWidgets4/blob/6e311e2a844da9b2cc3971187df2fe0066947b93/widget/penrose/venn.sty).
The style also includes intersection rules unused by this example. On the
Spytial side count the `treeLayout` declaration, the first `spytial R with […]`
block including the call, and the Dynkin code from `structure Diagram`
through `spytial_spec Diagram`. Exclude example inputs, example proofs,
other calls, comparison code and shared infrastructure on both sides. The generic
translator change is a library cost incurred during this comparison.
ProofWidgets also provides selection and interactive code labels. Spytial
requires an inspection in the source and uses its own visual conventions.

For Graph/Basic, excluding the call would omit most of the stock example.
Counting the call on both sides, the first graph takes **5 lines** in
ProofWidgets (`mkEdge` and `#html`) and **7 lines** in Spytial (`directedGraph`,
`graphView` and `#spytial`). Count the stock lines with the two inline arrays once
each. The Spytial arrays are separate data definitions. The optional
`markComponents` adds eight lines for two styles and a cyclic constraint.
Projecting the existing `K₁₀` records takes two more lines in that example.
The benefit here is being able to ask a new question about the same
graph by adding selectors to its layout.

## Scope of the comparison

The [upstream directory](https://github.com/leanprover-community/ProofWidgets4/tree/6e311e2a844da9b2cc3971187df2fe0066947b93/ProofWidgets/Demos)
contains 19 Lean files including four in `Graph/`. Count one file once, even
when it has several examples. We selected the eight whose subject is a
mathematical or program structure that can be compared as a diagram of
objects and relations. For each, the table specifies what is compared.
Several demos also provide editing and interaction features beyond this scope.

| Status | Files | What to compare |
| --- | --- | --- |
| Reproduced here | `RbTree`, `Venn`, `Dynkin` | Ordered colored trees with symbolic leaves, nested set inclusions and the E₈ branch and spine. Boxes replace circles. |
| Graph structure reproduced here | `Graph/Basic` | Isolates, directed arcs, a cycle and K₁₀. The remaining interaction and presentation examples are outside the comparison. |
| Static graph | `Graph/Graphviz` | Directions, clusters and colors given equivalent Lean data. |
| Graphs with Lean adapters | `Graph/ExprGraph`, `Graph/MVarGraph` | Direct constant dependencies and two kinds of goal dependencies. The latter reuses upstream extraction. |
| Partial | `Euclidean` | Point-line incidence in the first proof only. |

The remaining 11 files demonstrate expression presentation, UI or editing
(`ExprPresentation`, `Jsx`, `Macro`, `Maximizable`, `SelectInsertConv`),
computation and updates (`LazyComputation`, `RefreshComponent`), or custom
graphics (`Svg`, `InteractiveSvg`, `Plot`, `Rubiks`). A static graph
would miss the main behavior in each.
