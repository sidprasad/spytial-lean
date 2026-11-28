module

public import SpytialLeanInspectionSemantics.Decoder
public import SpytialLeanInspectionSemantics.Trace -- re-exports InspectionResult and its old names

public section

/-!
# Inspection by computation and proof

`Exposes.evaluation` obtains a residual `v` by evaluating the selected term `e`.
`Exposes.proof` takes a retained equality `e = r` and evaluates `r` to `v`. Inspection walks
`v` from the atom for `e` in both cases.

An `InspectionPlan` records the finite contributions selected at this site. `plan.inspect` combines
them, including contributions from a partial plan. `InspectionPlan.Complete` adds coverage of
every applicable exposure and every decodable retained proposition.
-/

namespace SpytialLean.Semantics

universe u v w x

/-- Two typed atoms denote the same value in every world allowed by the context. -/
@[expose] public def EqualInContext {World : Type u} {Ty : Type v}
    {context : Context World} {signature : Signature Ty}
    {model : Model World signature} {sort : Ty}
    (left right : Atom context model sort) : Prop :=
  ∀ world (compatible : context world), left world compatible = right world compatible

/-- The fact that two atoms agree in a given world whenever it satisfies the context. -/
@[expose] public def equalityFact {World : Type u} {Ty : Type v}
    {context : Context World} {signature : Signature Ty}
    {model : Model World signature} {sort : Ty}
    (left right : Atom context model sort) : Fact World :=
  fun world => ∀ compatible : context world,
    left world compatible = right world compatible

/-- Exposure of a representation of `expression`, recording how it was obtained. -/
public inductive Exposes {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty}
    {base : Signature Ty} {context : Context World}
    (sem : Semantics World L base context) (program : Program L) {KnowledgeRoot : Type x}
    (knowledge : ContextEvidence World KnowledgeRoot) {sort : Ty}
    (expression : Term L sort) : Term L sort → Exposure → Prop where
  /-- EXPOSE-EVAL: the expression evaluates to `value`. -/
  | evaluation {value} (evaluates : Eval program expression value) :
      Exposes sem program knowledge expression value .evaluation
  /-- EXPOSE-PROOF: checked knowledge contains `expression = representation`, then the same
  operational semantics used by EXPOSE-EVAL normalizes that representation before walking it. -/
  | proof {representation value}
      (known : equalityFact (sem.denote expression) (sem.denote representation) ∈ knowledge.facts)
      (normalizes : Eval program representation value) :
      Exposes sem program knowledge expression value .proof

/-- A derivation of `Inspection … expression result` explains how each part of the result was
obtained. The rules retain the root, walk an exposed value, record an operation's inputs and
output, decode a known proposition, or merge two results. The caller selects which context facts
are relevant to the expression. -/
public inductive Inspection {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty}
    {base : Signature Ty} {context : Context World}
    (sem : Semantics World L base context) (program : Program L) {KnowledgeRoot : Type x}
    (knowledge : ContextEvidence World KnowledgeRoot) {sort : Ty}
    (expression : Term L sort) : InspectionResult context sem.model → Prop where
  | opaqueTerm :
      Inspection sem program knowledge expression (InspectionResult.ofAtom (sem.denote expression))
  /-- Walk the exposed representation from the expression's own atom. -/
  | exposed {value exposure} (exposes : Exposes sem program knowledge expression value exposure) :
      Inspection sem program knowledge expression
        (sem.structuralResult exposure (sem.denote expression) value)
  /-- Report a named operation's arguments and the result of evaluating it. -/
  | computed {operation : L.Op} {arguments : Arguments (Term L) (L.params operation)}
      {result : Term L (L.opResult operation)}
      (evaluates : Eval program (.op operation arguments) result) :
      Inspection sem program knowledge expression
        (InspectionResult.ofTuple .computation (sem.graphTuple operation arguments result))
  /-- Report the tuple obtained by the defined decoder from a checked proposition. -/
  | proved {proposition : Proposition L base}
      {tuple : Tuple (base.withFields L) (Atom context sem.model)}
      (known : proposition.fact sem ∈ knowledge.facts) (decoded : sem.Decodes proposition tuple) :
      Inspection sem program knowledge expression (InspectionResult.ofTuple .knowledge tuple)
  | combine {left right}
      (leftInspection : Inspection sem program knowledge expression left)
      (rightInspection : Inspection sem program knowledge expression right) :
      Inspection sem program knowledge expression (left.union right)

/-- A value selected for the structural walk, with the evaluation or proof that exposed it. -/
public structure ExposureContribution {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty}
    {base : Signature Ty} {context : Context World}
    (sem : Semantics World L base context) (program : Program L) {KnowledgeRoot : Type x}
    (knowledge : ContextEvidence World KnowledgeRoot) {sort : Ty}
    (expression : Term L sort) where
  value : Term L sort
  source : Exposure
  evidence : Exposes sem program knowledge expression value source

namespace ExposureContribution

variable {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty} {base : Signature Ty}
  {context : Context World} {sem : Semantics World L base context}
  {program : Program L} {KnowledgeRoot : Type x}
  {knowledge : ContextEvidence World KnowledgeRoot} {sort : Ty}
  {expression : Term L sort}

/-- Materialize one exposure contribution as a structural result. -/
@[expose] public def toResult
    (contribution : ExposureContribution sem program knowledge expression) :
    InspectionResult context sem.model :=
  sem.structuralResult contribution.source (sem.denote expression) contribution.value

end ExposureContribution

/-- One computed function-graph point selected by the inspection producer. -/
public structure ComputationContribution {World : Type w} {Ty : Type u}
    {L : Language.{u, v} Ty} {base : Signature Ty}
    {context : Context World} (sem : Semantics World L base context)
    (program : Program L) where
  operation : L.Op
  arguments : Arguments (Term L) (L.params operation)
  result : Term L (L.opResult operation)
  evaluates : Eval program (.op operation arguments) result

namespace ComputationContribution

variable {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty} {base : Signature Ty}
  {context : Context World} {sem : Semantics World L base context}
  {program : Program L}

/-- Materialize one evaluated operation as a graph tuple. -/
@[expose] public def toResult (contribution : ComputationContribution sem program) :
    InspectionResult context sem.model :=
  InspectionResult.ofTuple .computation
    (sem.graphTuple contribution.operation contribution.arguments contribution.result)

end ComputationContribution

/-- A witness retained from an existential proof. Its `term` is the same term used in both
facts about the witness. `realizes` says it satisfies both predicates in every compatible world. -/
public structure WitnessContribution {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty}
    {base : Signature Ty} {context : Context World}
    (sem : Semantics World L base context) {KnowledgeRoot : Type x}
    (knowledge : ContextEvidence World KnowledgeRoot) where
  sort : Ty
  term : Term L sort
  left : World → sem.Carrier sort → Prop
  rightPredicate : World → sem.Carrier sort → Prop
  known : (fun world => ∃ value, left world value ∧ rightPredicate world value) ∈
    knowledge.facts
  realizes : ∀ world (compatible : context world),
    left world (sem.denote term world compatible) ∧
      rightPredicate world (sem.denote term world compatible)

namespace WitnessContribution

variable {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty} {base : Signature Ty}
  {context : Context World} {sem : Semantics World L base context}
  {KnowledgeRoot : Type x} {knowledge : ContextEvidence World KnowledgeRoot}

/-- Materialize the shared existential term as one typed atom. -/
@[expose] public def toResult (contribution : WitnessContribution sem knowledge) :
    InspectionResult context sem.model :=
  InspectionResult.ofAtom (sem.denote contribution.term)

end WitnessContribution

/-- One supported checked proposition and its decoder output, selected by an inspection producer. -/
public structure KnowledgeContribution {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty}
    {base : Signature Ty} {context : Context World}
    (sem : Semantics World L base context) {KnowledgeRoot : Type x}
    (knowledge : ContextEvidence World KnowledgeRoot) where
  proposition : Proposition L base
  tuple : Tuple (base.withFields L) (Atom context sem.model)
  known : proposition.fact sem ∈ knowledge.facts
  decoded : sem.Decodes proposition tuple

namespace KnowledgeContribution

variable {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty} {base : Signature Ty}
  {context : Context World} {sem : Semantics World L base context}
  {KnowledgeRoot : Type x} {knowledge : ContextEvidence World KnowledgeRoot}

/-- Materialize one checked tuple with its knowledge origin. -/
@[expose] public def toResult (contribution : KnowledgeContribution sem knowledge) :
    InspectionResult context sem.model :=
  InspectionResult.ofTuple .knowledge contribution.tuple

end KnowledgeContribution

/-- The finite observations selected for this inspection, grouped by kind. Each entry
carries evidence for adding it to the result. A bounded search can supply a partial plan. -/
public structure InspectionPlan {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty}
    {base : Signature Ty} {context : Context World}
    (sem : Semantics World L base context) (program : Program L) {KnowledgeRoot : Type x}
    (knowledge : ContextEvidence World KnowledgeRoot) {sort : Ty}
    (expression : Term L sort) where
  witnesses : List (WitnessContribution sem knowledge) := []
  computations : List (ComputationContribution sem program) := []
  exposures : List (ExposureContribution sem program knowledge expression)
  tuples : List (KnowledgeContribution sem knowledge)

namespace InspectionPlan

variable {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty} {base : Signature Ty}
  {context : Context World} {sem : Semantics World L base context}
  {program : Program L} {KnowledgeRoot : Type x}
  {knowledge : ContextEvidence World KnowledgeRoot} {sort : Ty}
  {expression : Term L sort}

/-- The plan includes every applicable exposure and every tuple decodable from a retained fact. -/
public structure Complete (plan : InspectionPlan sem program knowledge expression) : Prop where
  exposures : ∀ {value source}, Exposes sem program knowledge expression value source →
    ∃ contribution, contribution ∈ plan.exposures ∧
      contribution.value = value ∧ contribution.source = source
  tuples : ∀ (proposition : Proposition L base)
    (tuple : Tuple (base.withFields L) (Atom context sem.model)),
    proposition.fact sem ∈ knowledge.facts → sem.Decodes proposition tuple →
      ∃ contribution, contribution ∈ plan.tuples ∧
        contribution.proposition = proposition ∧ contribution.tuple = tuple

/-- The selected root and each recorded contribution, before their tuples and origins are merged. -/
@[reducible, expose] public def resultsToMerge
    (plan : InspectionPlan sem program knowledge expression) :
    List (InspectionResult context sem.model) :=
  InspectionResult.ofAtom (sem.denote expression) ::
    (plan.witnesses.map WitnessContribution.toResult ++
     plan.computations.map ComputationContribution.toResult ++
     plan.exposures.map ExposureContribution.toResult ++
     plan.tuples.map KnowledgeContribution.toResult)

/-- Assemble the selected root and every listed contribution. Set union merges equal tuples and
retains all their origins. -/
@[reducible, expose] public def inspect (plan : InspectionPlan sem program knowledge expression) :
    InspectionResult context sem.model :=
  InspectionResult.unions plan.resultsToMerge

end InspectionPlan

/-- A complete inspection plan together with a proof that its retained facts follow from the
local hypotheses. -/
public structure Extraction {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty}
    {base : Signature Ty} {context : Context World}
    (sem : Semantics World L base context) (program : Program L) {KnowledgeRoot : Type x}
    (knowledge : ContextEvidence World KnowledgeRoot) {sort : Ty}
    (expression : Term L sort) where
  knowledgeSound : knowledge.FactsHoldInContext context
  plan : InspectionPlan sem program knowledge expression
  complete : plan.Complete

/-- Inspect a plan with its model, program, evidence, and selected expression given explicitly. -/
@[expose] public def inspect {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty}
    {base : Signature Ty} {context : Context World}
    (sem : Semantics World L base context) (program : Program L) {KnowledgeRoot : Type x}
    (knowledge : ContextEvidence World KnowledgeRoot) {sort : Ty}
    (expression : Term L sort) (plan : InspectionPlan sem program knowledge expression) :
    InspectionResult context sem.model :=
  plan.inspect

/-- Compose an extracted snapshot with the concrete relational inspection rules. -/
@[expose] public def Extraction.inspect
    {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty} {base : Signature Ty}
    {context : Context World} {sem : Semantics World L base context}
    {program : Program L} {KnowledgeRoot : Type x}
    {knowledge : ContextEvidence World KnowledgeRoot} {sort : Ty}
    {expression : Term L sort} (extraction : Extraction sem program knowledge expression) :
    InspectionResult context sem.model :=
  extraction.plan.inspect

/-! ## Former names for contribution results -/

abbrev ExposureContribution.trace := @ExposureContribution.toResult
abbrev ComputationContribution.trace := @ComputationContribution.toResult
abbrev WitnessContribution.trace := @WitnessContribution.toResult
abbrev KnowledgeContribution.trace := @KnowledgeContribution.toResult

end SpytialLean.Semantics
