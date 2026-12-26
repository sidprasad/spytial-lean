module

public import SpytialLeanInspectionSemantics.Decoder
public import SpytialLeanInspectionSemantics.Trace

public section

/-!
# Inspection by computation and deduction

Which term do we walk? We can evaluate the selected term `e` itself. We can also
use a proof that `e` equals a representation `r` and evaluate `r`. In the latter
case we need no evaluation of `e`.

```text
         e ⇓ v                    (e = r) ∈ K     r ⇓ v
   ───────────────────           ──────────────────────
   Γ, K ⊢ e ⇒ v @ eval           Γ, K ⊢ e ⇒ v @ proof
```

Here `⇓` is `Eval` and `⇒` is `Exposes`. In both cases we walk the residual `v`
with the denotation of `e` as its root. The second rule needs a justification
for using that root. This is where we use the soundness of the retained facts
in `K`. We leave the choice of proofs to the producer of `K`.
-/

namespace SpytialLean.Semantics

universe u v w x

/-- Two typed atoms denote the same value in every world allowed by the context. -/
@[expose] public def EqualInContext {World : Type u} {Ty : Type v}
    {context : Context World} {signature : Signature Ty}
    {model : Model World signature} {sort : Ty}
    (left right : Atom context model sort) : Prop :=
  ∀ world (compatible : context world), left world compatible = right world compatible

/-- Exposure of a representation of `expression`, recording how it was obtained. -/
public inductive Exposes {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty}
    {base : Signature Ty} {context : Context World}
    (sem : Semantics World L base context) (program : Program L) {KnowledgeRoot : Type x}
    (knowledge : ContextEvidence sem KnowledgeRoot) {sort : Ty}
    (expression : Term L sort) : Term L sort → Exposure → Prop where
  /-- EXPOSE-EVAL: the expression evaluates to `value`. -/
  | evaluation {value} (evaluates : Eval program expression value) :
      Exposes sem program knowledge expression value .evaluation
  /-- EXPOSE-PROOF: checked knowledge contains `expression = representation`, then the same
  operational semantics used by EXPOSE-EVAL normalizes that representation before walking it. -/
  | proof {representation value}
      (known : Proposition.equation expression representation ∈ knowledge.facts)
      (normalizes : Eval program representation value) :
      Exposes sem program knowledge expression value .proof

/--
A derivation may combine observations from computation and deduction in any order.
Each observation must be justified. The general rule allows any finite selection.
-/
public inductive Inspection {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty}
    {base : Signature Ty} {context : Context World}
    (sem : Semantics World L base context) (program : Program L) {KnowledgeRoot : Type x}
    (knowledge : ContextEvidence sem KnowledgeRoot) {sort : Ty}
    (expression : Term L sort) : Trace context sem.model → Prop where
  | opaqueTerm :
      Inspection sem program knowledge expression (Trace.ofAtom (sem.denote expression))
  /-- Walk the exposed representation from the expression's own atom. -/
  | exposed {value exposure} (exposes : Exposes sem program knowledge expression value exposure) :
      Inspection sem program knowledge expression
        (sem.structuralTrace exposure (sem.denote expression) value)
  /-- Retain a computed point of an owned named operation's graph. -/
  | computed {operation : L.Op} {arguments : Arguments (Term L) (L.params operation)}
      {result : Term L (L.opResult operation)}
      (evaluates : Eval program (.op operation arguments) result) :
      Inspection sem program knowledge expression
        (Trace.ofTuple .computation (sem.graphTuple operation arguments result))
  /-- Report the tuple obtained by the defined decoder from a checked proposition. -/
  | proved {proposition : Proposition L base}
      {tuple : Tuple (base.withFields L) (Atom context sem.model)}
      (known : proposition ∈ knowledge.facts) (decoded : sem.Decodes proposition tuple) :
      Inspection sem program knowledge expression (Trace.ofTuple .knowledge tuple)
  | combine {left right}
      (leftInspection : Inspection sem program knowledge expression left)
      (rightInspection : Inspection sem program knowledge expression right) :
      Inspection sem program knowledge expression (left.union right)

/-- One finite exposure contribution selected by an inspection producer. The evidence ensures the
entry can only describe an applicable evaluation or retained-proof exposure. -/
public structure ExposureContribution {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty}
    {base : Signature Ty} {context : Context World}
    (sem : Semantics World L base context) (program : Program L) {KnowledgeRoot : Type x}
    (knowledge : ContextEvidence sem KnowledgeRoot) {sort : Ty}
    (expression : Term L sort) where
  value : Term L sort
  source : Exposure
  evidence : Exposes sem program knowledge expression value source

namespace ExposureContribution

variable {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty} {base : Signature Ty}
  {context : Context World} {sem : Semantics World L base context}
  {program : Program L} {KnowledgeRoot : Type x}
  {knowledge : ContextEvidence sem KnowledgeRoot} {sort : Ty}
  {expression : Term L sort}

/-- Materialize one exposure contribution as a structural trace. -/
@[expose] public def trace
    (contribution : ExposureContribution sem program knowledge expression) :
    Trace context sem.model :=
  sem.structuralTrace contribution.source (sem.denote expression) contribution.value

end ExposureContribution

/-- An operation and the arguments at which we asked to observe it. -/
public structure Observation {Ty : Type u} (L : Language.{u, v} Ty) where
  operation : L.Op
  arguments : Arguments (Term L) (L.params operation)

/-- One computed function-graph point selected by the inspection producer. -/
public structure ComputationContribution {World : Type w} {Ty : Type u}
    {L : Language.{u, v} Ty} {base : Signature Ty}
    {context : Context World} (sem : Semantics World L base context)
    (program : Program L) extends Observation L where
  result : Term L (L.opResult operation)
  evaluates : Eval program (.op operation arguments) result

namespace ComputationContribution

variable {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty} {base : Signature Ty}
  {context : Context World} {sem : Semantics World L base context}
  {program : Program L}

/-- Materialize one evaluated operation as a graph tuple. -/
@[expose] public def trace (contribution : ComputationContribution sem program) :
    Trace context sem.model :=
  Trace.ofTuple .computation
    (sem.graphTuple contribution.operation contribution.arguments contribution.result)

end ComputationContribution

/-- The same witness term must satisfy both parts of the existential. -/
public structure WitnessContribution {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty}
    {base : Signature Ty} {context : Context World}
    (sem : Semantics World L base context) where
  sort : Ty
  term : Term L sort
  left : World → sem.Carrier sort → Prop
  rightPredicate : World → sem.Carrier sort → Prop
  realizes : ∀ world (compatible : context world),
    left world (sem.denote term world compatible) ∧
      rightPredicate world (sem.denote term world compatible)

namespace WitnessContribution

variable {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty} {base : Signature Ty}
  {context : Context World} {sem : Semantics World L base context}

/-- Materialize the shared existential term as one typed atom. -/
@[expose] public def trace (contribution : WitnessContribution sem) :
    Trace context sem.model :=
  Trace.ofAtom (sem.denote contribution.term)

end WitnessContribution

/-- One supported checked proposition and its decoder output, selected by an inspection producer. -/
public structure KnowledgeContribution {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty}
    {base : Signature Ty} {context : Context World}
    (sem : Semantics World L base context) {KnowledgeRoot : Type x}
    (knowledge : ContextEvidence sem KnowledgeRoot) where
  proposition : Proposition L base
  tuple : Tuple (base.withFields L) (Atom context sem.model)
  known : proposition ∈ knowledge.facts
  decoded : sem.Decodes proposition tuple

namespace KnowledgeContribution

variable {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty} {base : Signature Ty}
  {context : Context World} {sem : Semantics World L base context}
  {KnowledgeRoot : Type x} {knowledge : ContextEvidence sem KnowledgeRoot}

/-- Materialize one checked tuple with its knowledge origin. -/
@[expose] public def trace (contribution : KnowledgeContribution sem knowledge) :
    Trace context sem.model :=
  Trace.ofTuple .knowledge contribution.tuple

end KnowledgeContribution

/-- The finite inventory consumed by canonical inspection. It separates discovery from assembly:
every listed contribution carries its evidence, while `Complete` below states that discovery did
not omit any applicable exposure or retained tuple. -/
public structure InspectionPlan {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty}
    {base : Signature Ty} {context : Context World}
    (sem : Semantics World L base context) (program : Program L) {KnowledgeRoot : Type x}
    (knowledge : ContextEvidence sem KnowledgeRoot) {sort : Ty}
    (expression : Term L sort) where
  witnesses : List (WitnessContribution sem) := []
  computations : List (ComputationContribution sem program) := []
  exposures : List (ExposureContribution sem program knowledge expression)
  tuples : List (KnowledgeContribution sem knowledge)

namespace InspectionPlan

variable {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty} {base : Signature Ty}
  {context : Context World} {sem : Semantics World L base context}
  {program : Program L} {KnowledgeRoot : Type x}
  {knowledge : ContextEvidence sem KnowledgeRoot} {sort : Ty}
  {expression : Term L sort}

/--
What could be missing? A way of exposing the term, a row for a proposition we
kept, or a result for an application we asked about. The inputs to this
question are independent of the plan. In particular a truncated search can
still have a complete plan for the propositions it did find.
-/
public structure Complete (plan : InspectionPlan sem program knowledge expression)
    (requested : List (Observation L) := []) : Prop where
  exposures : ∀ e : ExposureContribution sem program knowledge expression, e ∈ plan.exposures
  tuples : ∀ t : KnowledgeContribution sem knowledge, t ∈ plan.tuples
  observations : ∀ c : ComputationContribution sem program,
    c.toObservation ∈ requested → c ∈ plan.computations

end InspectionPlan

/-- A complete plan for these retained propositions and requested observations. -/
public structure Extraction {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty}
    {base : Signature Ty} {context : Context World}
    (sem : Semantics World L base context) (program : Program L) {KnowledgeRoot : Type x}
    (knowledge : ContextEvidence sem KnowledgeRoot) {sort : Ty}
    (expression : Term L sort) where
  knowledgeSound : knowledge.Sound
  plan : InspectionPlan sem program knowledge expression
  requested : List (Observation L) := []
  complete : plan.Complete requested

/-- Assemble the root and the observations selected by this plan. Equal tuples keep all their
origins. A partial plan can omit tuples that hold in the context. -/
@[expose] public def inspect {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty}
    {base : Signature Ty} {context : Context World}
    (sem : Semantics World L base context) (program : Program L) {KnowledgeRoot : Type x}
    (knowledge : ContextEvidence sem KnowledgeRoot) {sort : Ty}
    (expression : Term L sort) (plan : InspectionPlan sem program knowledge expression) :
    Trace context sem.model :=
  (Trace.ofAtom (sem.denote expression)).union
    ((Trace.unions (plan.witnesses.map WitnessContribution.trace)).union
      ((Trace.unions (plan.computations.map ComputationContribution.trace)).union
        ((Trace.unions (plan.exposures.map ExposureContribution.trace)).union
          (Trace.unions (plan.tuples.map KnowledgeContribution.trace)))))

/-- Compose an extracted snapshot with the concrete relational inspection rules. -/
@[expose] public def Extraction.inspect
    {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty} {base : Signature Ty}
    {context : Context World} {sem : Semantics World L base context}
    {program : Program L} {KnowledgeRoot : Type x}
    {knowledge : ContextEvidence sem KnowledgeRoot} {sort : Ty}
    {expression : Term L sort} (extraction : Extraction sem program knowledge expression) :
    Trace context sem.model :=
  SpytialLean.Semantics.inspect sem program knowledge expression extraction.plan

end SpytialLean.Semantics
