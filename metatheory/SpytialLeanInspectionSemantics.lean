module

public import SpytialLeanInspectionSemantics.Relational
public import SpytialLeanInspectionSemantics.Structural
public import SpytialLeanInspectionSemantics.Decoder
public import SpytialLeanInspectionSemantics.Trace
public import SpytialLeanInspectionSemantics.Inspection
public import SpytialLeanInspectionSemantics.Provenance
public import SpytialLeanInspectionSemantics.Correctness
public import SpytialLeanInspectionSemantics.Query
public import SpytialLeanInspectionSemantics.Refinement
public import SpytialLeanInspectionSemantics.Functional

/-!
# Soundness of inspection by computation and deduction

We inspect a term in a context. Some of what we see comes from evaluating the term.
Some of it comes from propositions proved in the context. Can we use the two together?

`reported_tuple_holds_in_context` says that every tuple of an inspection holds in every
assignment satisfying the hypotheses. We assume that computation preserves meaning and
that the retained propositions follow from the hypotheses. In particular, there is no
completeness assumption on proof search.

`reported_query_holds_in_context` lets us use several such tuples in one inference.
We interpret all their atoms in a single assignment. This preserves the witnesses
shared by the two sides of a join, even when the sides have different origins.

For a particular run, [`Certified.query`](../SpytialLean/InspectionQuery.lean) uses the
same argument on the emitted datum. Its premise is a kernel-checked interpretation
of the root and rows in the original Lean context.

Soundness alone tells us little about what we might have missed. In the model,
`Eval.preserves_structure` tells us what we keep as we evaluate. For whole values,
`ValueFragment.reconstruction` and `ValueFragment.reify_iff` concern the actual
structural walker and decoder in [SpytialLean](../SpytialLean/ValueFragment.lean).

[What can we conclude from an inspection?](README.md) explains these results and
their hypotheses. This module imports the semantics independently of the widget.
-/
