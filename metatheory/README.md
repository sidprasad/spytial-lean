# What can I conclude from what Spytial draws?

## Soundness

If I put `spytial` in the middle of a proof, I can **compute** some of
what I draw and **deduce** some of it from the hypotheses. Can I use the
two together?

I need the same atom to mean the same thing everywhere I use it. Spytial
keeps a Lean term with each atom and a predicate with each relation. The
[datum](../SpytialLean/InspectionDatum.lean) the widget gets is a projection.
The root stands for the term I asked about. Take any row in that projection.
[`Certified.row`](../SpytialLean/InspectionCertificate.lean) gives me a proof
that the predicate holds of the terms in the row, in that order.

With [`set_option spytial.certifyInspection true`](../docs/evidence.md#checking-the-emitted-datum)
Lean checks this particular inspection, including coverage, before display.
Aesop and `simp` can help find proofs. The kernel checks them in the original
context. This check is off by default.

## Reification

I could draw just the root and be sound. If I gave Spytial a whole value,
I'd like to be able to **get it back**. All the decoder gets is the type,
the root and the data.

[`ValueFragment.reconstruction`](../SpytialLean/ValueFragment.lean) proves
the round trip for natural numbers, strings and finite constructor values.
Fields have distinct names and declared types. Direct recursion keeps the
same parameters. If two occurrences share an atom they must agree on the
structure we read back. Keeping occurrences separate always works.

What if all I have is the datum? [`ValueFragment.reify_iff`](../SpytialLean/ValueFragment.lean)
says exactly when reading it succeeds. We get a well-typed value and
evidence that the datum represents it. We can also
[follow a path of fields](../SpytialLean/StructuralReconstruction.lean)
and decode just the part we reach.

For a closed Lean value with a structural decoder,
[`set_option spytial.certifyReification true`](../SpytialLean/Reify.lean)
asks Lean to prove that reading the actual output of `#spytial` or
`relationalize%` gives me back the value I supplied.

## Which facts make it into the diagram?

If I learn the value of a field, I still want to see what I already knew
about it. Dropping a fact about that field could leave every row sound.
[Coverage](../SpytialLean/InspectionCertificate.lean) asks the question in the
other direction.

* **Structure.** For each exposed data field, can I follow it from its
  owner? If we tabulate a field, we check the table, including empty ones.
* **Deduction.** For each supported fact we kept, can I find its row with
  the arguments in the right places? When inspecting a value we follow
  [connections through shared terms](SpytialLeanInspectionSemantics/Relevance.lean)
  starting at that value and its parts.
* **Observation.** For each represented input the requested function
  accepts, do I get an answer? We fix the inputs before adding answers.
  For a predicate we ask about each combination of inputs. A proof gives
  us a row. Failure to find a proof leaves the question open.

### Does every fact we keep get an edge?

No. An equality may already have supplied the value we drew. A fact can
also connect two terms without justifying a positive row. The drawing
can be disconnected.

[Completeness](SpytialLeanInspectionSemantics/Inspection.lean) is relative
to the propositions Spytial actually retained. Knowing two propositions
hold in exactly the same circumstances doesn't tell us we saw both.
[Proof search](../docs/evidence.md) can miss facts. We also rely on
Spytial to recognize the fields, relations and applicable inputs. The
proofs concern the data we pass to the widget. They stop before rendering.
