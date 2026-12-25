# What can we conclude from an inspection?

If I put `spytial` in the middle of a proof, what am I allowed to conclude
from what it draws?

We **compute** some of what we draw. We **deduce** some of it from the
hypotheses. What I want is to use the two together. Can I start at the term
I asked Spytial to draw, follow a field, then follow a relation I know
something about from a hypothesis, and conclude something about the
original term?

**Yes, if we can justify the rows and we mean the same thing by an atom
everywhere we use it.** That's what we ask Lean to check.

## What does a diagram say?

`spytial.datum` lets us see the data behind the diagram. We call this the
**datum**. Each **atom** stands for a Lean term. The **root** is the atom
for the term I asked to inspect. We might know very little about the value
of that term and quite a lot about how it relates to other terms.

A **row** of a relation lists atoms in order. What would we have to prove
to put a row there?

| What we drew | What has to hold in Lean |
| --- | --- |
| A constructor | We can write the value as an application of that constructor. |
| A field | That field has the value at the other end of the edge. |
| A predicate | The predicate holds of the terms in the row, in that order. |
| A function we are `observing` | Applying it to the inputs gives the reported result. |
| A function or predicate stored in a field | Use the field of the first atom. Its function gives the reported result or its predicate holds of the inputs. |
| A `match` that can't reduce yet | The term in the last column is inspected at the indicated position in the match. |

By **soundness** we mean that these claims follow from the hypotheses at
the point of inspection. We can miss a fact. We shouldn't invent one.

## Which facts make it into the diagram?

If I learn the value of a field, do I still get to see what I already
knew about it? I should. If I know a predicate holds of the field, I
want the row for that predicate to mention **the very atom I get to by
following the field**. Otherwise I can't use the two facts together.

We can get this wrong and still pass the soundness check. We could
leave the predicate out altogether. Every row we did draw could be true.

Which facts do we have to work with? The ones we got from the hypotheses
and [proof search](../docs/evidence.md). When I inspect a value, Spytial
starts with the term I asked about and the parts it finds in that term.
It remembers which variable a field came from even when it can draw the
field's value. A fact about one of these terms can mention other terms.
We can then pick up facts about *those* terms too.

### Does every fact we keep get an edge?

No. An equality in **Local context** may have given us the value we drew.
A disjunction can mention two terms without telling us which disjunct
holds. So a fact can connect two others without giving us a row of its
own. **The drawing can be disconnected.**

How far do we get? Given [the terms and facts Spytial allows](../docs/context-inspection.md#relevant-context),
we [follow every connection back to the value](SpytialLeanInspectionSemantics/Relevance.lean).
That proof would still go through if we missed that a hypothesis mentions
a field in the first place. We [test this on the actual datum](../SpytialTests/InspectionCertificateTest.lean)
by checking the atom IDs in both rows.

## Why does it matter that we use the same atom?

I want the value at the end of one edge to be the value at the beginning
of the next. Otherwise I have two perfectly good facts and no reason to put
them together. This is also why, when we use several consequences of an
existential, we keep the *same* witness. It needn't be the *only* witness.

Several terms can satisfy a predicate. Two atoms can even stand for the
same value. And a second inspection might discover different facts.

## What about the implementation?

When we create an atom we have the Lean term. When we add a row we know
which field, function or predicate we mean. Why throw that information
away and try to work it out again from the diagram?

We [keep it](../SpytialLean/InspectionMeaning.lean). This is the
**interpretation** of the diagram. In particular, the arguments I have
already supplied to a function or predicate stay fixed when I ask to
observe it. Only the remaining inputs become argument columns.

We use this information in two ways.

- **To draw the diagram**, drop the Lean information and keep the atoms
  and relations. This is the [projection to JSON](../SpytialLean/InspectionDatum.lean).
  `Graph.project_finish` shows we get the same data, in the same order,
  as the structural walk used for reconstruction. The root stays with
  the datum in Lean. The widget receives the atoms and relations.
- **To check the diagram**, prove that the root stands for the term I asked
  about and prove each row using the meaning stored with its relation.
  The [checker](../SpytialLean/CertifyInspection.lean) also checks the IDs,
  the types of the columns and their references to atoms.

Why is there a theorem here? A row in the JSON refers to atoms by ID.
The diagram and its interpretation have exactly the same IDs
(`Datum.wellFormed_project`). Looking up an atom gets us the term we kept
(`Datum.Justified.atom`). Looking up a relation gets us the predicate we
used to prove the row (`Datum.Justified.meaning`).
[**`Datum.Justified.sound`**](../SpytialLean/InspectionCertificate.lean)
gives us soundness after projection. We can take **any** row and
get a proof of its claim in Lean (`Certified.row`).

### How do I ask Lean to check?

Enable `set_option spytial.certifyInspection true`. The commands and tactics
then display the data only after Lean has checked that particular inspection,
including the rows added by `observing`. The extra proof check is off by
default. It takes work to check a large diagram, and sometimes I want to
look at a term while it still has holes. We can draw that term, but we
can't use an unresolved hole as evidence. A custom drawing also needs to
supply the meanings of its atoms and relations to pass the check.

What about Aesop and `simp`? They help us find proofs. The
[Lean kernel](../SpytialLean/Evidence.lean) checks the proof for the actual
data in the original context. If computation changed a term mentioned in
a hypothesis, we use the proof that they're equal to apply the hypothesis
to the term in the diagram. A failed search tells us nothing about whether
the proposition is true.

## What can we conclude by following edges?

Following one edge and then another is a **join**. We can do this any
number of times, mixing what we computed with what we proved.
[**`Certified.query_from_root`**](../SpytialLean/InspectionQuery.lean)
lets us use the answer to say something about the original term, even
when we drew its fields by using a hypothesis that it equals another term.

Which questions can we ask? We can follow a relation forwards or backwards,
chain relations, ask for either or both of two properties, stay at the same atom,
or follow a path of positive length. These are the **positive binary queries**
formalized in [`Query`](SpytialLeanInspectionSemantics/Query.lean).
`Certified.query` lets us start at any atom.

Why *positive*? If we don't see a row, we can't conclude that the predicate
is false. We can't count the atoms to establish the number of distinct
values either. And a path gives us reachability. To conclude that the
relation itself holds between the endpoints we need transitivity.

### When does one answer suffice?

If the relation is a function, knowing one result settles the question
at that input. [`Instance.Sound.answer_iff`](SpytialLeanInspectionSemantics/Functional.lean)
makes this precise. For an injective constructor the value determines the
fields. A sequence of field selections still determines a single value.
This explains when two inspections have to agree on an answer. Both
have to give one, and the question has to determine a single value.

## Why give inspection a semantics as well?

With `fyi` and `nvm` I can change which facts Spytial uses. Proof search
can also stop early. Should we have to prove soundness all over again
each time we change the search?

The implementation check is about one run in Lean. The semantics asks
what we need from computation and deduction for *any* such choice to be
sound.

A **world** is an assignment of values to the variables. We care about
assignments satisfying the hypotheses. An [atom](SpytialLeanInspectionSemantics/Relational.lean)
can have different values in different worlds. Within a world we interpret
it once.

We assume that computation preserves meaning (`Semantics.Implements`)
and that the propositions we keep follow from the hypotheses
(`ContextEvidence.Sound`). [`reported_tuple_holds_in_context`](SpytialLeanInspectionSemantics/Correctness.lean)
then gives us every reported row in every such world. If the hypotheses
contradict one another, no assignment can satisfy them. [Checking for contradictions](../docs/evidence.md#bounds-and-state)
is a separate step.

[`Query.map`](SpytialLeanInspectionSemantics/Query.lean) is the argument we
use twice. A map that preserves the edges preserves answers to positive
queries. For the implementation we map each atom to its Lean value. For
[`reported_query_holds_in_context`](SpytialLeanInspectionSemantics/Query.lean)
we map it to its value in a world satisfying the hypotheses. Either way,
the middle atom of a join goes to the same value on both sides.

### Where did a row come from?

[`Eval.sound`](SpytialLeanInspectionSemantics/Structural.lean) lets us
compute a result or expose a constructor's fields.
[`Semantics.decode_sound`](SpytialLeanInspectionSemantics/Decoder.lean)
shows that a proposition we accept and the row we derive from it have the
same meaning. An unresolved disjunction gives us neither disjunct.

The two interact. A proved equality can give us another term to compute
with. [`Exposes.equalInContext`](SpytialLeanInspectionSemantics/Correctness.lean)
lets us attach fields discovered this way to the original term.
[`checked_existential_has_shared_atom`](SpytialLeanInspectionSemantics/Correctness.lean)
gives us a shared witness. `inspect_reuses_existential_witness` tells us
where to find it when we record both facts.

A row can have several justifications. [`inspect_origin_iff`](SpytialLeanInspectionSemantics/Provenance.lean)
says which justifications we retain in the model, even when the row
occurs just once. `reported_origin_support` tells us which premise suffices
for each.

Can we tell whether a row came from a fact even if we could also compute
it? [**`rooted_fact_iff`**](SpytialLeanInspectionSemantics/Provenance.lean)
answers this in the model. Given the connections we found, a row has a
deduction behind it exactly when a fact we reach decodes to that row
and we didn't use it to supply structure. We can lose the deduction
and still see the row.

## Does inspection need a budget?

There are three separate questions here.

**Can we draw what we already know?** Yes. In the model the structural
walk follows the finite syntax of the term. An opaque term still gives us
an atom. A proved equality lets us inspect the other side immediately
([`proof_walk_sound`](SpytialLeanInspectionSemantics/Refinement.lean)).
Neither step needs a budget.

**Could computing more invalidate that picture?**
[`Eval.preserves_structure`](SpytialLeanInspectionSemantics/Refinement.lean)
says that if evaluation finishes, we keep every atom and field the walk
could already see. The terms may change, but what they stand for stays the
same. `Instance.ContainedIn.query` tells us that the positive answers stay
true too.

**Will we finish computing and proving facts?** The evaluation rules allow
recursion. We have no general termination theorem for them. The implementation
[bounds proof search](../docs/evidence.md#bounds-and-state) so it can return
with partial information. Once we have a finite list of results, putting
them together is a terminating computation. We can prove soundness without
having to find every result.

So what can we promise to include?
[`inspect_contains_recorded_structure`](SpytialLeanInspectionSemantics/Correctness.lean)
retains every field from the structural walk of each recorded result.
`inspect_retains_structure` includes what we saw before evaluating it.
`extracted_inspection_correct` gives a stronger conclusion when we assume
that the plan includes every applicable way of exposing the term and every
retained proposition we know how to turn into a row. Even then, proof
search may have missed consequences of the hypotheses.

## Can we get the value back?

A diagram with just the root and no rows can be sound. I'd be rather
unhappy with that guarantee if I asked Spytial to draw a whole value.

This is where **reification** comes in. Given the type, the datum and the
root, can we read back the value we started with?

[**`ValueFragment.reconstruction`**](../SpytialLean/ValueFragment.lean)
starts with a well-typed value and proves that reading the result of the
walk recovers it. The values covered here are natural numbers, strings and
finite constructor applications. Fields have distinct names and the declared
types, in order. A field may recurse directly at unchanged parameters.
`accepts_iff` lets us decide whether a value and its declaration fit these
rules.

What if we [share atoms](../SpytialLean/StructuralSharing.lean)? Two
occurrences that we merge must have the same structure once we forget the
keys we used to identify them. Keeping occurrences separate always works
for a well-typed value (`HasType.reconstructible`).

### What if we start with the datum?

[**`ValueFragment.reify_iff`**](../SpytialLean/ValueFragment.lean) goes in
both directions. Reading succeeds with a given value exactly when we can
derive its type and the datum represents that structure at the root.
We get the typing derivation *from* a successful read. The values we can
get back are exactly the well-typed ones (`hasType_iff_reifiable`).

[Representation](../SpytialLean/StructuralEncoding.lean) checks the literal
labels, the constructor and a unique target for each required field. This
condition is about being able to read a field. It places no restriction on
how many values can satisfy an arbitrary predicate. Unrelated rows can be
present.

Why does the decoder need a bound? Unlike a term, a datum can have cycles.
`Typing.readAt_iff_depth` gives the exact depth we need when the datum
represents a value. It's the number of nodes on a longest root-to-leaf path.
The walk proves that the [bound computed from the atom count](../SpytialLean/ReifyCore.lean)
suffices. There is no budget for the user to tune.

### Which Lean values can we recover?

[`FirstOrder.reconstruction`](../SpytialLean/ValueFragment.lean) connects
the value rules to the registered Lean decoder. This direction matters. A
registered decoder can accept more inputs. The general
[lossless round trip](../SpytialLean/LosslessIdentity.lean) also applies to
certified structural types outside these rules. At a fixed type, distinct
values must then have distinct rooted encodings.

Can I get back just part of the value?
[`Structural.reify_fieldPath_of_represents`](../SpytialLean/StructuralReconstruction.lean)
lets us follow the fields first and decode at the destination. We need a
representation at the root and a certified way to expose and decode the
part. We can do this without a decoder for the enclosing value.

[Changing the presentation](../SpytialLean/ReconstructionInvariance.lean)
preserves reconstruction when the root, atom array and keyed constructor
and field rows stay fixed. [Finite tables](../SpytialLean/TableReification.lean)
have separate inverse laws. Recovering a function or predicate requires
coverage of its domain, a fresh table with unambiguous ownership and correct
decoding of the columns.

## What did we formalize?

The [semantics](SpytialLeanInspectionSemantics.lean) explains why computation
and deduction compose under the stated assumptions. The
[implementation proof](../SpytialLean/InspectionCertificate.lean) applies
to the data Spytial actually projects, with the meanings it recorded. The
kernel checks each requested proof in the Lean context in which we asked
the question.

We rely on Spytial to recognize the terms in a hypothesis and choose
the intended relations. The soundness check proves what the recorded
Lean relations say about the terms in the datum. It doesn't check the
selector parser, text labels, JSON serialization or how the widget draws
the result.

For a particular closed expression,
[`spytial.certifyReification`](../SpytialLean/Reify.lean) checks that decoding
the emitted datum recovers the input. That's a different question from
whether every row holds.
