module

public import SpytialLeanInspectionSemantics.Inspection

public section

/-!
# Correctness of relational inspection

The proof of `reported_tuple_holds_in_context` follows a tuple's origin back to the inspection
rule that produced it. `inspect_contains_recorded_structure` proves what survives the merge.
-/

namespace SpytialLean.Semantics

universe u v w x

/-- Pointwise equality of contextual atoms is equality of the semantic terms themselves. -/
public theorem atom_eq_of_equalInContext {World : Type u} {Ty : Type v}
    {context : Context World} {signature : Signature Ty}
    {model : Model World signature} {sort : Ty} {left right : Atom context model sort}
    (equal : EqualInContext left right) : left = right := by
  funext world compatible
  exact equal world compatible

namespace Exposes

variable {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty} {base : Signature Ty}
  {context : Context World} {sem : Semantics World L base context}
  {program : Program L} {KnowledgeRoot : Type x}
  {knowledge : ContextEvidence World KnowledgeRoot} {sort : Ty}
  {expression value : Term L sort} {exposure : Exposure}

/-- Every exposure, by evaluation or by proof, exposes a value equal to the selected expression. -/
public theorem equalInContext (knowledgeSound : knowledge.FactsHoldInContext context)
    (implements : sem.RulesPreserveMeaning program)
    (exposes : Exposes sem program knowledge expression value exposure) :
    EqualInContext (sem.denote expression) (sem.denote value) := by
  cases exposes with
  | evaluation evaluates => exact Eval.sound implements evaluates
  | proof known normalizes =>
      intro world compatible
      calc
        sem.denote expression world compatible = sem.denote _ world compatible :=
          knowledgeSound known world compatible compatible
        _ = sem.denote value world compatible := Eval.sound implements normalizes world compatible

/-- Two exposures of the same expression denote the same atom even when their residuals differ. -/
public theorem agree {other : Term L sort} {otherSource : Exposure}
    (first : Exposes sem program knowledge expression value exposure)
    (second : Exposes sem program knowledge expression other otherSource)
    (knowledgeSound : knowledge.FactsHoldInContext context)
    (implements : sem.RulesPreserveMeaning program) :
    sem.denote value = sem.denote other :=
  (atom_eq_of_equalInContext (first.equalInContext knowledgeSound implements)).symm.trans
    (atom_eq_of_equalInContext (second.equalInContext knowledgeSound implements))

/-- The structural result of any exposure is sound. -/
public theorem structuralResult_tuples_hold (knowledgeSound : knowledge.FactsHoldInContext context)
    (implements : sem.RulesPreserveMeaning program)
    (exposes : Exposes sem program knowledge expression value exposure) :
    (sem.structuralResult exposure (sem.denote expression) value).TuplesHoldInContext :=
  sem.structuralResult_tuples_hold exposure _ value
    (exposes.equalInContext knowledgeSound implements)

/-- Whatever the exposure, its structural result erases to ordinary relationalization of the
exposed value. -/
public theorem withoutOrigins_structuralResult
    (knowledgeSound : knowledge.FactsHoldInContext context)
    (implements : sem.RulesPreserveMeaning program)
    (exposes : Exposes sem program knowledge expression value exposure) :
    (sem.structuralResult exposure (sem.denote expression) value).withoutOrigins =
      sem.relationalize value :=
  sem.withoutOrigins_structuralResult_of_denotes exposure
    (exposes.equalInContext knowledgeSound implements)

end Exposes

variable {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty} {base : Signature Ty}
  {context : Context World} {sem : Semantics World L base context}
  {program : Program L} {KnowledgeRoot : Type x}
  {knowledge : ContextEvidence World KnowledgeRoot} {sort : Ty}
  {expression : Term L sort}

/-- Every tuple from walking a recorded exposure holds in the context. -/
public theorem ExposureContribution.tuples_hold
    (contribution : ExposureContribution sem program knowledge expression)
    (knowledgeSound : knowledge.FactsHoldInContext context)
    (implements : sem.RulesPreserveMeaning program) :
    contribution.toResult.TuplesHoldInContext :=
  contribution.evidence.structuralResult_tuples_hold knowledgeSound implements

/-- Evaluation establishes the reported relation between an operation's inputs and output. -/
public theorem ComputationContribution.tuples_hold
    (contribution : ComputationContribution sem program)
    (implements : sem.RulesPreserveMeaning program) :
    contribution.toResult.TuplesHoldInContext := by
  apply InspectionResult.sound_ofTuple
  intro world compatible
  apply sem.graphTuple_holds_iff.mpr
  exact Eval.sound implements contribution.evaluates world compatible

/-- A retained witness contributes an atom but no unsupported relational claim. -/
public theorem WitnessContribution.tuples_hold (contribution : WitnessContribution sem knowledge) :
    contribution.toResult.TuplesHoldInContext :=
  InspectionResult.sound_ofAtom _

/-- A decoded tuple holds because its source proposition follows from the context. -/
public theorem KnowledgeContribution.tuples_hold
    (contribution : KnowledgeContribution sem knowledge)
    (knowledgeSound : knowledge.FactsHoldInContext context) :
    contribution.toResult.TuplesHoldInContext := by
  apply InspectionResult.sound_ofTuple
  exact sem.checked_decode_holds knowledgeSound contribution.known contribution.decoded

/-- Every result derived by inspection contains only justified tuples. -/
public theorem Inspection.sound {result : InspectionResult context sem.model}
    (implements : sem.RulesPreserveMeaning program)
    (knowledgeSound : knowledge.FactsHoldInContext context)
    (inspection : Inspection sem program knowledge expression result) :
    result.TuplesHoldInContext := by
  induction inspection with
  | opaqueTerm => exact InspectionResult.sound_ofAtom _
  | exposed exposes => exact exposes.structuralResult_tuples_hold knowledgeSound implements
  | computed evaluates =>
      exact ComputationContribution.tuples_hold ⟨_, _, _, evaluates⟩ implements
  | proved known decoded =>
      exact KnowledgeContribution.tuples_hold ⟨_, _, known, decoded⟩ knowledgeSound
  | combine _ _ leftSound rightSound => exact InspectionResult.sound_union leftSound rightSound

/-- If computation and checked decoding produce one graph point, union emits one row while
retaining both justifications. -/
public theorem computed_and_proved_graph_keep_both_origins
    {World : Type w} {Ty : Type u} {context : Context World}
    {signature : Signature Ty} {model : Model World signature}
    (tuple : Tuple signature (Atom context model)) :
    let combined := (InspectionResult.ofTuple .computation tuple).union
      (InspectionResult.ofTuple .knowledge tuple)
    tuple ∈ combined.tuples ∧ combined.origins tuple .computation ∧
      combined.origins tuple .knowledge ∧ combined.withoutOrigins = Instance.ofTuple tuple :=
  InspectionResult.same_tuple_keeps_both_origins .computation .knowledge tuple

/-- Every listed exposure survives the merge. -/
public theorem inspect_contains_exposure
    (plan : InspectionPlan sem program knowledge expression)
    (contribution : ExposureContribution sem program knowledge expression)
    (present : contribution ∈ plan.exposures) :
    contribution.toResult.ContainedIn plan.inspect := by
  apply InspectionResult.containedIn_unions_of_mem
  simp [InspectionPlan.resultsToMerge,
    List.mem_map_of_mem (f := ExposureContribution.toResult) present]

/-- Every listed checked tuple survives the merge. -/
public theorem inspect_contains_knowledge
    (plan : InspectionPlan sem program knowledge expression)
    (contribution : KnowledgeContribution sem knowledge)
    (present : contribution ∈ plan.tuples) :
    contribution.toResult.ContainedIn plan.inspect := by
  apply InspectionResult.containedIn_unions_of_mem
  simp [InspectionPlan.resultsToMerge,
    List.mem_map_of_mem (f := KnowledgeContribution.toResult) present]

/-- Every listed witness atom survives the merge. -/
public theorem inspect_contains_witness
    (plan : InspectionPlan sem program knowledge expression)
    (contribution : WitnessContribution sem knowledge)
    (present : contribution ∈ plan.witnesses) :
    contribution.toResult.ContainedIn plan.inspect := by
  apply InspectionResult.containedIn_unions_of_mem
  simp [InspectionPlan.resultsToMerge,
    List.mem_map_of_mem (f := WitnessContribution.toResult) present]

/-- Every listed computation survives the merge. -/
public theorem inspect_contains_computation
    (plan : InspectionPlan sem program knowledge expression)
    (contribution : ComputationContribution sem program)
    (present : contribution ∈ plan.computations) :
    contribution.toResult.ContainedIn plan.inspect := by
  apply InspectionResult.containedIn_unions_of_mem
  simp [InspectionPlan.resultsToMerge,
    List.mem_map_of_mem (f := ComputationContribution.toResult) present]

/-- A reported origin occurs exactly when a listed result carries it and has an inspection
derivation. Root and witness atoms alone contribute no origins. -/
public theorem reported_origin_iff_listed (plan : InspectionPlan sem program knowledge expression)
    (tuple : Tuple (base.withFields L) (Atom context sem.model)) (origin : Origin) :
    plan.inspect.origins tuple origin ↔
      ∃ result ∈ plan.resultsToMerge, Inspection sem program knowledge expression result ∧
        result.origins tuple origin := by
  rw [InspectionPlan.inspect, InspectionResult.origin_unions]
  constructor
  · rintro ⟨result, listed, source⟩
    refine ⟨result, listed, ?_, source⟩
    simp only [InspectionPlan.resultsToMerge, List.mem_cons, List.mem_append, List.mem_map,
      or_assoc] at listed
    rcases listed with rfl | ⟨_, _, rfl⟩ | ⟨computed, _, rfl⟩ |
      ⟨exposed, _, rfl⟩ | ⟨proved, _, rfl⟩
    · exact .opaqueTerm
    · exact False.elim source
    · exact .computed computed.evaluates
    · exact .exposed exposed.evidence
    · exact .proved proved.known proved.decoded
  · rintro ⟨result, listed, _, source⟩
    exact ⟨result, listed, source⟩

/-- Soundness of partial inspection. Take any reported tuple and any world satisfying the local
hypotheses. The relation reported by that tuple holds in that world. -/
public theorem reported_tuple_holds_in_context
    (plan : InspectionPlan sem program knowledge expression)
    (factsHold : knowledge.FactsHoldInContext context)
    (rulesPreserveMeaning : sem.RulesPreserveMeaning program)
    (tuple : Tuple (base.withFields L) (Atom context sem.model))
    (reported : tuple ∈ plan.inspect.tuples)
    (world : World) (compatible : context world) : tuple.Holds world compatible := by
  obtain ⟨origin, recorded⟩ := (plan.inspect.tuplesHaveOrigins tuple).mp reported
  obtain ⟨result, _, derived, source⟩ := (reported_origin_iff_listed plan tuple origin).mp recorded
  have member := (result.tuplesHaveOrigins tuple).mpr ⟨origin, source⟩
  exact derived.sound rulesPreserveMeaning factsHold tuple member world compatible

/-- A listed exposure contributes the ordinary atoms and tuples of its residual, even in a
partial plan and even when only a proof exposes that structure. -/
public theorem inspect_contains_recorded_structure
    (plan : InspectionPlan sem program knowledge expression)
    (contribution : ExposureContribution sem program knowledge expression)
    (present : contribution ∈ plan.exposures)
    (knowledgeSound : knowledge.FactsHoldInContext context)
    (implements : sem.RulesPreserveMeaning program) :
    (sem.relationalize contribution.value).ContainedIn plan.inspect.withoutOrigins := by
  rw [← contribution.evidence.withoutOrigins_structuralResult knowledgeSound implements]
  exact InspectionResult.containedIn_withoutOrigins
    (inspect_contains_exposure plan contribution present)

/--
One existential proof produces one contextual atom satisfying both projected facts. A
`WitnessContribution` records the corresponding shared syntax term in an extraction plan, and
`inspect_reuses_existential_witness` below connects that term to decoded tuples and final output.
-/
public theorem checked_existential_has_shared_atom
    {World : Type u} {Ty : Type v} {KnowledgeRoot : Type w}
    {context : Context World} {signature : Signature Ty}
    {model : Model World signature} {sort : Ty}
    {knowledge : ContextEvidence World KnowledgeRoot}
    {left right : World → model.Carrier sort → Prop}
    (knowledgeSound : knowledge.FactsHoldInContext context)
    (known : (fun world => ∃ value, left world value ∧ right world value) ∈ knowledge.facts) :
    ∃ witness : Atom context model sort,
      (∀ world (compatible : context world), left world (witness world compatible)) ∧
      (∀ world (compatible : context world), right world (witness world compatible)) := by
  have proof : Entails context
      (fun world => ∃ value, left world value ∧ right world value) :=
    knowledgeSound known
  let witness := fun world compatible => Classical.choose (proof world compatible)
  refine ⟨witness, ?_, ?_⟩
  · intro world compatible
    exact (Classical.choose_spec (proof world compatible)).1
  · intro world compatible
    exact (Classical.choose_spec (proof world compatible)).2

/-- Two decoded predicate facts below one retained existential witness use the same typed atom.
The plan contains one witness term; intrinsic argument positions show that both decoded tuples and
the final inspection result reuse its denotation rather than allocate unrelated witnesses. -/
public theorem inspect_reuses_existential_witness
    {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty} {base : Signature Ty}
    {context : Context World} {sem : Semantics World L base context}
    {program : Program L} {KnowledgeRoot : Type x}
    {knowledge : ContextEvidence World KnowledgeRoot} {rootSort : Ty}
    {expression : Term L rootSort} (plan : InspectionPlan sem program knowledge expression)
    (complete : plan.Complete) (witness : WitnessContribution sem knowledge)
    (witnessPresent : witness ∈ plan.witnesses)
    (firstSymbol secondSymbol : base.Relation)
    (firstArgs : Arguments (Term L) (base.columns firstSymbol))
    (secondArgs : Arguments (Term L) (base.columns secondSymbol))
    (firstPosition secondPosition : Nat)
    (firstOccurs : firstArgs.At firstPosition witness.term)
    (secondOccurs : secondArgs.At secondPosition witness.term)
    (firstKnown : (Proposition.relation firstSymbol firstArgs).fact sem ∈ knowledge.facts)
    (secondKnown : (Proposition.relation secondSymbol secondArgs).fact sem ∈ knowledge.facts) :
    let atom := TypedAtom.mk witness.sort (sem.denote witness.term)
    ∃ first second,
      first ∈ plan.tuples ∧ second ∈ plan.tuples ∧
      first.tuple = sem.relationTuple firstSymbol firstArgs ∧
      second.tuple = sem.relationTuple secondSymbol secondArgs ∧
      atom ∈ first.tuple.atoms ∧ atom ∈ second.tuple.atoms ∧
      atom ∈ plan.inspect.atoms := by
  dsimp only
  obtain ⟨first, firstPresent, _, firstTuple⟩ := complete.tuples
    (.relation firstSymbol firstArgs) (sem.relationTuple firstSymbol firstArgs) firstKnown rfl
  obtain ⟨second, secondPresent, _, secondTuple⟩ := complete.tuples
    (.relation secondSymbol secondArgs) (sem.relationTuple secondSymbol secondArgs) secondKnown rfl
  have firstUses : TypedAtom.mk witness.sort (sem.denote witness.term) ∈ first.tuple.atoms := by
    rw [firstTuple]
    exact sem.relationTuple_contains_term firstOccurs
  have secondUses : TypedAtom.mk witness.sort (sem.denote witness.term) ∈ second.tuple.atoms := by
    rw [secondTuple]
    exact sem.relationTuple_contains_term secondOccurs
  refine ⟨first, second, firstPresent, secondPresent, firstTuple, secondTuple,
    firstUses, secondUses, ?_⟩
  have retained := inspect_contains_witness plan witness witnessPresent
  exact retained.atoms _ (by rfl)

section Agreement

variable {representation value : Term L sort}

/-- Evaluating `e` to `v` reports exactly the ordinary atoms and tuples of `v`. -/
public theorem evaluation_reports_ordinary_structure (implements : sem.RulesPreserveMeaning program)
    (evaluates : Eval program expression value) :
    (sem.structuralResult .evaluation (sem.denote expression) value).withoutOrigins =
      sem.relationalize value :=
  sem.withoutOrigins_structuralResult_of_denotes .evaluation (Eval.sound implements evaluates)

/-- If checked knowledge contains `e = representation` and that representation evaluates to `v`,
the proof-origin structural result is ordinary relationalization of the normalized `v`. -/
public theorem proof_reports_ordinary_structure
    (knowledgeSound : knowledge.FactsHoldInContext context)
    (implements : sem.RulesPreserveMeaning program)
    (known : equalityFact (sem.denote expression) (sem.denote representation) ∈ knowledge.facts)
    (normalizes : Eval program representation value) :
    (sem.structuralResult .proof (sem.denote expression) value).withoutOrigins =
      sem.relationalize value :=
  (Exposes.proof known normalizes).withoutOrigins_structuralResult knowledgeSound implements

/-- Walking the same term from the same root yields the same atoms and tuples for either origin. -/
public theorem same_residual_same_structure (sem : Semantics World L base context)
    (root : Atom context sem.model sort) (value : Term L sort) (first second : Exposure) :
    (sem.structuralResult first root value).withoutOrigins =
      (sem.structuralResult second root value).withoutOrigins := rfl

/-- Proof and evaluation reaching a common residual are one instance of this agreement. -/
public theorem normalized_proof_trace_agrees_with_evaluation
    (knowledgeSound : knowledge.FactsHoldInContext context)
    (implements : sem.RulesPreserveMeaning program)
    (evaluates : Eval program expression value)
    (known : equalityFact (sem.denote expression) (sem.denote representation) ∈ knowledge.facts)
    (normalizes : Eval program representation value) :
    (sem.structuralResult .proof (sem.denote expression) value).withoutOrigins =
      (sem.structuralResult .evaluation (sem.denote expression) value).withoutOrigins := by
  rw [proof_reports_ordinary_structure knowledgeSound implements known normalizes,
    evaluation_reports_ordinary_structure implements evaluates]

/-- The identity map witnesses the isomorphism of the two structural results. -/
public theorem normalized_proof_trace_isomorphic_to_evaluation
    (knowledgeSound : knowledge.FactsHoldInContext context)
    (implements : sem.RulesPreserveMeaning program)
    (evaluates : Eval program expression value)
    (known : equalityFact (sem.denote expression) (sem.denote representation) ∈ knowledge.facts)
    (normalizes : Eval program representation value) :
    Instance.TypedIsomorphic
      (sem.structuralResult .proof (sem.denote expression) value).withoutOrigins
      (sem.structuralResult .evaluation (sem.denote expression) value).withoutOrigins :=
  Instance.typedIsomorphic_of_eq
    (normalized_proof_trace_agrees_with_evaluation knowledgeSound implements evaluates known
      normalizes)

/-- Completeness of the plan makes canonical inspection retain every applicable exposure. -/
public theorem inspect_contains_every_exposure
    (plan : InspectionPlan sem program knowledge expression) (complete : plan.Complete)
    {source : Exposure} (exposes : Exposes sem program knowledge expression value source) :
    (sem.structuralResult source (sem.denote expression) value).ContainedIn plan.inspect := by
  obtain ⟨contribution, present, valueEq, sourceEq⟩ := complete.exposures exposes
  cases valueEq
  cases sourceEq
  exact inspect_contains_exposure plan contribution present

/-- Completeness of the plan likewise retains every checked relational tuple. -/
public theorem inspect_contains_every_decoded_tuple
    (plan : InspectionPlan sem program knowledge expression) (complete : plan.Complete)
    (proposition : Proposition L base)
    (tuple : Tuple (base.withFields L) (Atom context sem.model))
    (known : proposition.fact sem ∈ knowledge.facts) (decoded : sem.Decodes proposition tuple) :
    (InspectionResult.ofTuple .knowledge tuple).ContainedIn plan.inspect := by
  obtain ⟨contribution, present, propositionEq, tupleEq⟩ :=
    complete.tuples proposition tuple known decoded
  cases propositionEq
  cases tupleEq
  exact inspect_contains_knowledge plan contribution present

/-- A complete plan includes the ordinary structure found by any evaluation of the term. -/
public theorem complete_plan_contains_evaluated_structure
    (plan : InspectionPlan sem program knowledge expression) (complete : plan.Complete)
    (knowledgeSound : knowledge.FactsHoldInContext context)
    (implements : sem.RulesPreserveMeaning program)
    (evaluates : Eval program expression value) :
    (sem.relationalize value).ContainedIn plan.inspect.withoutOrigins := by
  obtain ⟨contribution, present, rfl, _⟩ := complete.exposures (Exposes.evaluation evaluates)
  exact inspect_contains_recorded_structure plan contribution present knowledgeSound implements

/-- For a complete extraction, inspection reports true, well-typed tuples and includes the
ordinary structure of the evaluated term. Forgetting origins preserves the reported data. -/
public theorem extracted_inspection_correct
    (extraction : Extraction sem program knowledge expression)
    (implements : sem.RulesPreserveMeaning program) (evaluates : Eval program expression value) :
    let result := extraction.inspect
    result.TuplesHoldInContext ∧
      (∀ tuple, tuple ∈ result.withoutOrigins.tuples →
        ∃ arguments : Arguments (Atom context sem.model)
            ((base.withFields L).columns tuple.relation),
          tuple.arguments = arguments) ∧
      Instance.ContainedIn (sem.relationalize value) result.withoutOrigins ∧
      (sem.structuralResult .evaluation (sem.denote expression) value).withoutOrigins =
        sem.relationalize value ∧
      result.withoutOrigins.atoms = result.atoms ∧
      result.withoutOrigins.tuples = result.tuples := by
  exact ⟨reported_tuple_holds_in_context extraction.plan extraction.knowledgeSound implements,
    InspectionResult.type_correct _, complete_plan_contains_evaluated_structure extraction.plan
      extraction.complete extraction.knowledgeSound implements evaluates,
    evaluation_reports_ordinary_structure implements evaluates, rfl, rfl⟩

end Agreement

/-! ## Former theorem names -/

abbrev Exposes.structuralTrace_sound := @Exposes.structuralResult_tuples_hold
abbrev Exposes.erase_structuralTrace := @Exposes.withoutOrigins_structuralResult
abbrev ExposureContribution.trace_sound := @ExposureContribution.tuples_hold
abbrev ComputationContribution.trace_sound := @ComputationContribution.tuples_hold
abbrev WitnessContribution.trace_sound := @WitnessContribution.tuples_hold
abbrev KnowledgeContribution.trace_sound := @KnowledgeContribution.tuples_hold
abbrev evaluation_trace_is_relationalization := @evaluation_reports_ordinary_structure
abbrev proof_trace_is_relationalization := @proof_reports_ordinary_structure

@[deprecated reported_tuple_holds_in_context (since := "2026-11-28")]
theorem inspect_sound (plan : InspectionPlan sem program knowledge expression)
    (knowledgeSound : knowledge.FactsHoldInContext context)
    (implements : sem.RulesPreserveMeaning program) :
    plan.inspect.TuplesHoldInContext :=
  reported_tuple_holds_in_context plan knowledgeSound implements

@[deprecated complete_plan_contains_evaluated_structure (since := "2026-11-28")]
theorem canonical_inspection_sound_and_contains_evaluation {value : Term L sort}
    (plan : InspectionPlan sem program knowledge expression) (complete : plan.Complete)
    (knowledgeSound : knowledge.FactsHoldInContext context)
    (implements : sem.RulesPreserveMeaning program)
    (evaluates : Eval program expression value) :
    let result := plan.inspect
    result.TuplesHoldInContext ∧ (sem.relationalize value).ContainedIn result.withoutOrigins :=
  ⟨reported_tuple_holds_in_context plan knowledgeSound implements,
    complete_plan_contains_evaluated_structure plan complete knowledgeSound implements evaluates⟩

end SpytialLean.Semantics
