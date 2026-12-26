module

public import SpytialLeanInspectionSemantics.Relational
public import SpytialLeanInspectionSemantics.Relevance
public import SpytialLeanInspectionSemantics.Structural
public import SpytialLeanInspectionSemantics.Decoder
public import SpytialLeanInspectionSemantics.Trace
public import SpytialLeanInspectionSemantics.Inspection
public import SpytialLeanInspectionSemantics.Correctness

/-!
# What can I conclude from an inspection?

We compute some of what we draw. We deduce some of it from the hypotheses.
`reported_tuple_holds_in_context` says that either way the claim holds in
every assignment satisfying the hypotheses. This assumes that computation
preserves meaning and that the retained propositions follow from the hypotheses.

What if a row is missing? `InspectionPlan.Complete` asks what we could
have drawn from the exposures, propositions and requests available to us.
The [guide](README.md) explains what we check about the actual datum and
when we can get the value back from it.
-/
