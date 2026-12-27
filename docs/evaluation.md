# What can a reader infer from a diagram?

Inspect `A` under `h : ∃ M, A ⊆ M ∧ M ⊆ B`. There are two arrows. The important
part is that the first ends where the second starts. This is enough to prove
`A ⊆ B`, even before giving the intermediate set a name.

Now change the hypothesis to `(∃ M, A ⊆ M) ∧ (∃ M, M ⊆ B)`. There are still two
inclusions, but the two binders named `M` need not denote the same set. For
example, take the first witness to be the universal set and the second to be
empty. The hypotheses hold for **any** A and B. Joining those arrows would be
an error. The [set example](../Demos/VennProofWidgets.lean) exercises both cases.

## Soundness

Let D be the relational instance produced by a partial inspection in context Γ.
For a world w satisfying Γ, let ρ evaluate each typed atom at w. For every
positive binary query q, the following inclusion holds.

$$
  (a,b) \in q(D) \quad\Longrightarrow\quad (\rho(a),\rho(b)) \in q(\mathcal M_w).
$$

The [Lean proof](../metatheory/SpytialLeanInspectionSemantics/Query.lean) has three steps.

1. Each reported tuple holds under every assignment satisfying Γ
   ([`inspect_sound`](../metatheory/SpytialLeanInspectionSemantics/Correctness.lean)).
   This assumes that retained facts follow from Γ and the evaluation rules preserve meaning.
2. Evaluating all nodes at one assignment preserves edges. `Query.map` proves
   that any such map preserves identity, union, intersection, converse,
   relational composition and nonempty transitive closure. For composition,
   both halves use the image of the same intermediate node. For closure,
   every step of a finite walk survives. `Instance.Sound.path` gives a direct
   fact at the endpoints if the underlying relation is transitive.
3. `reported_query_holds_in_context` allows a later proof state Δ to bind new
   variables and strengthen the assumptions. Every satisfying assignment
   of Δ must restrict to a satisfying assignment of Γ. Evaluate the original
   atoms and relations under that restriction. Repeating a bounded search
   in Δ may produce a different diagram.

The argument never requires complete discovery. It applies to the typed
inspection model. Applying it to a widget requires the expression adapter to
interpret each node consistently and to preserve the meanings of resolved
relations. Lean checks exported proof terms. Tests exercise the adapter,
selector translation and layout. Those implementations remain outside the proof.

[Checked counterexamples](../metatheory/SpytialLeanInspectionSemantics/QueryBoundary.lean)
show why the qualifications matter.

| Observation | What can go wrong |
| --- | --- |
| A pair belongs to `R - S` in D | Search may have missed a true S row. Absence can guide layout without establishing negation. |
| Two nodes have distinct IDs | A compatible assignment can give them the same value. Counting nodes need not count distinct values. |
| Two `Steps` rows meet | After projecting out the relation argument, each row may use a different relation. The path does not establish reachability under one fixed relation. |

## Proofs in progress

These three proofs were selected to vary **what changes** while inspecting the
same term. They use Lean's standard library and Spytial. Open the linked file
and move the cursor between the `spytial` calls.

| Proof | Question at the inspection | What the next proof step uses |
| --- | --- | --- |
| [Kruskal's safe edge](../Demos/Kruskal.lean) | Which way must we traverse the replacement edge? | Before splitting, only the edge u → v is available. The two branches attach x and y to opposite ends. One branch uses symmetry of the new edge's path. |
| [Pasting pullback squares](../Demos/Pullback.lean) | Which square can supply a preimage? | The first lift adds x₂. Its vertical arrow ends at g₁(y₁), supplying the equation for the second lift. The three diagrams have 3, 5 and 7 arrows. |
| [Information flow](../Demos/InformationFlow.lean) | How can two executions agree on public output if they took different branches? | Confinement adds two low-equivalence edges. Traverse the first backwards, then use input agreement and the second edge. There is no goal edge between the outputs. |

`kruskal_step` proves preservation of the minimum-spanning-tree invariant
under one greedy step, following the [safe-edge argument](https://www.algoparc.ics.hawaii.edu/~nodari/teaching/s15/Notes/Topic-17.html).
Trees are minimum-edge-count spanning lists, with natural weights used to choose
among them. `pasteHoriz` specializes [mathlib's pasting lemma](https://github.com/leanprover-community/mathlib4/blob/v4.33.0/Mathlib/CategoryTheory/Limits/Shapes/Pullback/Pasting.lean#L91-L105)
to types and functions. The information-flow proof isolates the secret-guard case
of [Nipkow's noninterference proof](https://isabelle.in.tum.de/library/HOL/HOL-IMP/Sec_Typing.html)
for two-bit stores and terminating runs. Its control proves that two individually
noninterfering branches can leak a bit when the secret chooses between them.

## Coverage and layout size

Each row counts inspection sites in one file. Ranges give the minimum and
maximum across its ordinary diagrams. They count the operations in each
expanded layout once, even when a selector is used on many edges. For example,
the same graph layout handles a six-vertex graph and a complete directed graph
on ten vertices. The red-black-tree site that reports a contradiction contributes
to the site count only.

| Case | Sites | Nodes | Arrows | Constraints | Directives |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Red-black trees](../Demos/RedBlackProofWidgets.lean) | 7 | 5–9 | 4–8 | 5 | 8–12 |
| [Set inclusions](../Demos/VennProofWidgets.lean) | 5 | 2–4 | 0–3 | 0–2 | 0–1 |
| [Dynkin diagrams](../Demos/DynkinProofWidgets.lean) | 3 | 8 | 14 | 4 | 2 |
| [Directed graphs](../Demos/GraphBasicProofWidgets.lean) | 4 | 6–10 | 3–90 | 2–3 | 2–4 |
| [Graphviz clusters](../Demos/GraphvizProofWidgets.lean) | 2 | 4 | 4 | 5 | 7 |
| [Constant dependencies](../Demos/ExprGraphProofWidgets.lean) | 1 | 17 | 11 | 2 | 2 |
| [Metavariable dependencies](../Demos/MVarGraphProofWidgets.lean) | 2 | 2–3 | 1–3 | 3 | 6 |
| [Euclidean incidence](../Demos/EuclideanProofWidgets.lean) | 2 | 5 | 4–5 | 1 | 2 |
| [Kruskal](../Demos/Kruskal.lean) | 3 | 2–4 | 1–3 | 1–2 | 1–2 |
| [Pullback pasting](../Demos/Pullback.lean) | 3 | 4–6 | 3–7 | 4 | 0 |
| [Information flow](../Demos/InformationFlow.lean) | 2 | 4 | 3–5 | 2 | 1 |

## Reproducing the evaluation

Run `just evaluate` at the repository root, or run the commands below.

```sh
lake build SpytialLeanInspectionSemantics Demos
node widget/evaluation.mjs
```

The [runner](../widget/evaluation.mjs) opens the source files through Lean's
language server and requests the widget at each inspection. The
[ProofWidgets comparison](proofwidgets.md) accounts for 26 sites across
eight upstream examples. The three proofs above add eight sites. Of the 34,
33 produce ordinary diagrams. The inconsistent red-black-tree branch must
produce a diagnosis.

For each ordinary site the runner compares the complete directed graph,
including isolated nodes, against the expected objects and arrows. It
also checks case-specific properties such as cluster membership, fill,
line style and entailed directions. It uses the layout before reciprocal
arrows are combined for display. The expected answers are written down in
the runner independently of the selector implementation. The checks concern
Spytial's output. The stock presenters are available for manual comparison
where indicated. No timing or human performance claim follows from these cases.

`.lake/evaluation/summary.json` records source lines, visible nodes, directed
edges, groups, constraints and directives. Counts are per inspection with
reusable layouts expanded. They exclude the cost of authoring Lean adapters.
The exact widget inputs are under `.lake/evaluation/cases/`. To produce PNGs
with the [render harness](../render/README.md), run the following with Chromium
installed for the pinned Playwright version.

```sh
lake build renderHarnessJs
node render/render.mjs .lake/evaluation/cases .lake/evaluation/out
```
