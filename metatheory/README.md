# What can we conclude from an inspection?

We can learn something about a term by computing with it. We can also learn
something about it by proving a proposition about it. Spytial puts the results
of both in a single relational instance.

Why should we be able to read across the two? In particular, what licenses us
to start with something we computed, follow a relation we obtained by deduction,
and draw a conclusion about the term we started with?

## Soundness

Fix a term `e` in a context `Γ`. A *world* assigns values to the variables. We
care about all the assignments that satisfy `Γ`. An [atom](SpytialLeanInspectionSemantics/Relational.lean)
of a given sort supplies a value of that sort in each of these worlds.

There is a reason to make atoms functions of the world. Two occurrences of
the same atom have to stand for the same value **in any one assignment**.
The value can vary from one assignment to the next. And two different atoms
can have the same value in a particular assignment. We can have several
answers at one input. Nor do we require that repeating the inspection give us
the same set of answers.

[**`reported_tuple_holds_in_context`**](SpytialLeanInspectionSemantics/Correctness.lean).
Take any tuple in the inspection. Interpret all its atoms in the same world
satisfying `Γ`. The resulting tuple belongs to the interpretation of its
relation in that world.

What do we have to assume? The rules we use to compute preserve meaning
(`Semantics.Implements`), and the propositions we retain follow from `Γ`
(`ContextEvidence.Sound`). We can be quite selective about which propositions
to retain. The theorem holds for every inspection plan. It is conditional
on the hypotheses. If no world satisfies them, the statement is vacuous.
[Checking for contradictions](../docs/evidence.md#bounds-and-state) is a separate step.

### Where does the tuple come from?

**Computation.** [`Eval.sound`](SpytialLeanInspectionSemantics/Structural.lean)
says that evaluation preserves the denotation of the term. So we can record
the arguments and result of a computation as a point in the operation's graph.
We can also read the fields of a constructor we expose by evaluating the term.

**Deduction.** Having a proof of a proposition is only half the story. We
have to say why the relation we chose to draw means what we proved.
[`Semantics.decode_sound`](SpytialLeanInspectionSemantics/Decoder.lean)
proves an equivalence between each accepted proposition and its tuple.
A negation or an unresolved disjunction supplies no unconditional positive row.

The two interact. A proved equality can give us another term to compute with.
[`Exposes.equalInContext`](SpytialLeanInspectionSemantics/Correctness.lean)
lets us attach the fields we discover this way to the original term. It is
the equality that licenses this change of root.

A tuple can have several justifications. [`inspect_origin_iff`](SpytialLeanInspectionSemantics/Provenance.lean)
says exactly which origins survive assembly. All of them do, even when the
tuple occurs only once. `reported_origin_support` tells us which premise
suffices for each origin. We can justify a computed tuple without appealing
to the retained facts at all. A retained proposition may itself depend on
many hypotheses.

### Can we follow several relations?

Yes, provided we are careful about the question. [`Query.map`](SpytialLeanInspectionSemantics/Query.lean)
says that a map preserving sorts and edges preserves the answers to positive binary queries.
These are built from relations and identity by union, intersection, converse,
join and nonempty transitive closure.

The interesting case is a join. Its two halves have to agree on the intermediate
value. Interpreting the shared atom once gives us exactly that value. This is
also why we keep a single witness when we use several consequences of an
existential. [`checked_existential_has_shared_atom`](SpytialLeanInspectionSemantics/Correctness.lean)
gives us such a witness. `inspect_reuses_existential_witness` shows where it
occurs in the output when a complete plan records the same witness term in
both retained predicates. The witness need not be unique.

[**`reported_query_holds_in_context`**](SpytialLeanInspectionSemantics/Query.lean)
applies this argument to an inspection. The answer holds in every compatible
world, including under stronger hypotheses. We may fail to rediscover it
on a subsequent inspection. We cannot infer falsity from an absent row,
inequality from distinct atoms, or the cardinality of a relation from a count
of its visible tuples. A path establishes reachability. To conclude that the
relation itself holds between the endpoints we use transitivity.

### When do we know the whole answer?

Seeing one answer tells us very little about how many we missed. But if
the relation is functional in the model, one answer settles the question at
that input. [`Instance.Sound.answer_iff`](SpytialLeanInspectionSemantics/Functional.lean)
makes this precise. Constructor injectivity gives us functionality of a
field. Composition preserves it, so this works for a whole field path.
Agreement of two sound inspections on such an answer follows immediately.
It is the values of the answers that agree. The inspections can differ.

## What about the implementation?

We have a proof of a proposition in Lean. We hand it to Spytial and get
back a tuple of strings. Did we put the right atoms in the right columns?
Checking the proof a second time would tell us very little about this.

We can ask Lean to check the tuple. In fact, we ask it to check the entire
datum at once. Why bother? Checking each tuple with its own interpretation
of the atoms would lose precisely what we needed for a join.

[`Certified d e I`](../SpytialLean/InspectionCertificate.lean) is a proposition
in the original Lean context. `d` is the rooted datum we got back, `e` is
the term we asked to inspect, packaged with its type, and `I` gives a Lean
value to each atom ID and a relation to each relation ID.

- The root denotes `e`.
- [`Certified.row`](../SpytialLean/InspectionCertificate.lean) says that every
  tuple in `d`, read in order using `I`, satisfies its relation. For a function
  graph we have to prove an equality. For a field we have to exhibit the
  constructor arguments and identify the reported child with the right one.
- [`Certified.query`](../SpytialLean/InspectionQuery.lean) applies `Query.map`
  directly to `d`. Any positive binary answer we read off the datum holds
  of the corresponding Lean values. If we start at the root,
  `Certified.query_from_root` gives us a conclusion about `e` itself, even
  when we used a proved equality to inspect another term in its place.

Do we have to assume Aesop and `simp` are sound? They produce proof terms.
We ask the [kernel](../SpytialLean/Evidence.lean) to check the proof in the
original context, with the usual assumptions of the Lean environment.
We can run out of time looking for a proof. That gives us no license to
include an unproved row.

[`spytial.certifyInspection`](../SpytialLean/CertifyInspection.lean) requests
this check at the point where we have the final datum. It is off by default.
An unknown relation, conflicting meanings for one ID, or a failed proof
prevents us from displaying a certified result.

There is still a choice here. We reconstruct `I` from the declarations,
terms and evidence of the inspection. The kernel checks the claim for that
particular `I`. Whether we chose the intended Lean meaning for each ID is
still a question about the adapter. We have a proof for each successful
check. We have no general proof about every execution of the metaprogram.

## How much work do we have to do?

We can inspect the term as it stands. A structural walk recurses on finite
syntax. An opaque term still contributes an atom. With a proved equality
we can walk the other side immediately, too
([`proof_walk_sound`](SpytialLeanInspectionSemantics/Refinement.lean)).

Why is it safe to do this early? [`Eval.preserves_structure`](SpytialLeanInspectionSemantics/Refinement.lean)
shows that evaluating the term preserves every atom and field we could already
see. The terms in a field may change. Their denotations stay the same.
`Instance.ContainedIn.query` carries the positive answers along with them.

The evaluation rules allow recursion. They give us no general termination
guarantee. [Proof search](../SpytialLean/Context/Forward.lean) has its own
step and heartbeat limits. Once we have a finite plan, assembling it needs
no search budget. Soundness needs neither termination of all computations
nor exhaustive deduction.

What can we promise to include? [`inspect_contains_recorded_structure`](SpytialLeanInspectionSemantics/Correctness.lean)
retains the whole structural walk of each recorded result.
`inspect_retains_structure` includes what we saw before evaluating it.
The stronger `extracted_inspection_correct` assumes a complete plan. Here
completeness is relative to the applicable exposures and decodable retained
propositions. It says nothing about finding every consequence of `Γ`.

## Can we get the value back?

An inspection that reports no tuples is sound. We would be rather unhappy
with this guarantee if we set out to inspect a whole value. We can ask a
stronger question here. Given the type, the datum and its root, can we
reconstruct the value?

[**`ValueFragment.reconstruction`**](../SpytialLean/ValueFragment.lean)
starts with a well-typed value and proves that reading the result of the
walk recovers it. The fragment consists of natural and string literals and
finite constructor applications. Fields have distinct names and the declared
types, in order. A field may recurse directly at unchanged parameters.
`accepts_iff` lets us decide membership from the value and declaration alone.

There is one obligation when we [share atoms](../SpytialLean/StructuralSharing.lean).
Occurrences with the same reuse key must expose the same structure after
erasing identity annotations. Keeping occurrences separate discharges this
obligation for every well-typed value (`HasType.reconstructible`).

What if all we have is the datum? [**`ValueFragment.reify_iff`**](../SpytialLean/ValueFragment.lean)
goes in both directions. A read returns a value exactly when the value has
a typing derivation whose structure the datum represents at the root.
[Representation](../SpytialLean/StructuralEncoding.lean) checks canonical literal
labels, constructor membership and a unique target for each required field.
We get the typing derivation *from* a successful read. Consequently the
possible results of reification are exactly the well-typed values
(`hasType_iff_reifiable`). This checks the structure used by the read.
Unrelated rows can be present.

The decoder follows references in an arbitrary datum, so it bounds recursion.
`Typing.readAt_iff_depth` gives the precise bound once we have a representation.
We need the number of nodes on a longest root-to-leaf path. The walk proves
the [limit computed from the atom count](../SpytialLean/ReifyCore.lean) suffices.
There is no budget to tune.

### What transfers to Lean?

[`FirstOrder.reconstruction`](../SpytialLean/ValueFragment.lean) connects the
source rules to the registered Lean decoder. This direction matters. A registered decoder can accept more inputs
than the fragment decoder. The general [lossless round trip](../SpytialLean/LosslessIdentity.lean)
also applies to certified structural types outside the fragment. At a fixed
type, distinct values must then have distinct rooted encodings, and any pure
inspection of the recovered value gives the same result.

We need even less to recover a part. [`Structural.reify_fieldPath_of_represents`](../SpytialLean/StructuralReconstruction.lean)
lets us follow the fields first and decode at the destination. We need a
representation at the root and a certified exposure and decoder for the part. We can do
this without a decoder for the enclosing value.

[Changing the presentation](../SpytialLean/ReconstructionInvariance.lean)
preserves reconstruction when the root, atom array and keyed constructor
and field rows stay fixed. [Finite tables](../SpytialLean/TableReification.lean)
have separate inverse laws. Recovering a function or predicate requires
coverage of its domain, a fresh table with unambiguous ownership and correct
decoding of the columns.

## What did we formalize?

The [inspection semantics](SpytialLeanInspectionSemantics.lean) starts with
typed terms, resolved relation symbols and retained evidence. The implementation
check starts with the actual rooted datum. Both stop at relation IDs. Neither
justifies a conclusion based on labels, selector parsing or rendering.

The reconstruction proofs use the [structural walker](../SpytialLean/RelationalizerCore.lean)
that builds the datum. For a particular closed expression,
[`spytial.certifyReification`](../SpytialLean/Reify.lean) checks that decoding
the emitted datum recovers the input. This is a separate question from whether
every reported row holds.
