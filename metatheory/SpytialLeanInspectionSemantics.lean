module

public import SpytialLeanInspectionSemantics.Relational
public import SpytialLeanInspectionSemantics.Relevance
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
# What can we conclude from an inspection?

Some of what we draw comes from computing. Some of it comes from the hypotheses.
Can we use both kinds of information to say something about the term we inspected?

Start with a row. `reported_tuple_holds_in_context` says that its claim holds for
every assignment of values satisfying the hypotheses. We assume computation preserves
meaning and the facts we keep follow from the hypotheses. Proof search may miss facts.

Which facts do we keep? [`Candidate.selected_iff`](SpytialLeanInspectionSemantics/Relevance.lean)
says that for a value we take exactly the eligible facts connected to its
root by shared terms. A fact can connect two others without contributing
a row of its own. `Fact.rooted_row_iff` says when it does contribute a row.

Now follow an edge and then another. The atom in the middle has the same value on
both sides. `reported_query_holds_in_context` lets us reason about a whole path this
way, even when we computed some of the edges and deduced others.

Spytial keeps the Lean terms and predicates as it builds the datum for the widget.
For a particular inspection, [`Datum.Justified.sound`](../SpytialLean/InspectionCertificate.lean)
takes proofs about those terms to a proof about the projected data.
[`Certified.query_from_root`](../SpytialLean/InspectionQuery.lean) then gives us the
conclusion about the original Lean term.

What could we have missed? In the model, `Eval.preserves_structure` tells us which
fields we keep as we evaluate. For whole values, we can ask if we can recover the
value from the datum. `ValueFragment.reconstruction` and `ValueFragment.reify_iff`
concern the actual [structural walk and decoder](../SpytialLean/ValueFragment.lean).

[The guide](README.md) explains these results and their assumptions.
This module imports the semantics independently of the widget.
-/
