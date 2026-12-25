module

public import SpytialLeanInspectionSemantics.Inspection
public import SpytialLeanInspectionSemantics.Relevance

public section

/-!
# What justifies an individual tuple?

Soundness asks us to trust all the facts selected for an inspection. Which of them
did we need for this tuple? We can ask the question separately for each of its origins.
This matters when computation and a proof independently give us the same tuple.

We first invert assembly. The origins recorded for a tuple are exactly those supplied
by the plan. We then recover the premise needed for each origin, before assuming that
any of the retained facts hold.
-/

namespace SpytialLean.Semantics

universe u v w x y

private theorem Trace.origin_unions_map {World : Type w} {Ty : Type u} {Γ : Context World}
    {σ : Signature Ty} {M : Model World σ} {α : Type y} (xs : List α) (f : α → Trace Γ M)
    (t : Tuple σ (Atom Γ M)) (o : Origin) :
    (Trace.unions (xs.map f)).origins t o ↔ ∃ x ∈ xs, (f x).origins t o := by
  induction xs <;> simp [Trace.unions, Trace.empty, Trace.origin_union, *]

variable {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty} {base : Signature Ty}
  {Γ : Context World} {sem : Semantics World L base Γ} {p : Program L} {Root : Type x}
  {K : ContextEvidence World Root} {i : Ty} {e : Term L i}
  (plan : InspectionPlan sem p K e) (t : Tuple (base.withFields L) (Atom Γ sem.model))

/-- No origin is lost or invented, even when several contributions produce the same row. -/
theorem inspect_origin_iff (o : Origin) :
    (inspect sem p K e plan).origins t o ↔
      match o with
      | .computation => ∃ c ∈ plan.computations,
          t = sem.graphTuple c.operation c.arguments c.result
      | .knowledge => ∃ c ∈ plan.tuples, t = c.tuple
      | .structural source => ∃ c ∈ plan.exposures, c.source = source ∧
          t ∈ (sem.walkFrom c.value (sem.denote e)).tuples := by
  cases o <;> simp [inspect, Trace.origin_union, Trace.origin_unions_map, WitnessContribution.trace,
    ComputationContribution.trace, ExposureContribution.trace, KnowledgeContribution.trace,
    Semantics.structuralTrace, Instance.tag, Trace.ofAtom, Trace.ofTuple, and_comm, eq_comm]

/-- A computed row needs no retained premise. A decoded row has the meaning of its
selected proposition. A proof exposure needs just the equality supplying the structure.
In both proof cases the same premise suffices for every compatible assignment. -/
theorem reported_origin_support (rules : sem.Implements p) {o : Origin}
    (reported : (inspect sem p K e plan).origins t o) :
    match o with
    | .computation | .structural .evaluation => ∀ w (h : Γ w), t.Holds w h
    | .knowledge => ∃ c ∈ plan.tuples, t = c.tuple ∧
        ∀ w (h : Γ w), c.proposition.Holds sem w h ↔ t.Holds w h
    | .structural .proof => ∃ repr : Term L i,
        equalityFact (sem.denote e) (sem.denote repr) ∈ K.facts ∧
        ∀ w (h : Γ w), sem.denote e w h = sem.denote repr w h → t.Holds w h := by
  have source := (inspect_origin_iff plan t o).mp reported
  cases o with
  | computation =>
    obtain ⟨c, _, rfl⟩ := source
    exact fun w h => sem.graphTuple_holds_iff.mpr (Eval.sound rules c.evaluates w h)
  | knowledge =>
    obtain ⟨c, member, rfl⟩ := source
    exact ⟨c, member, rfl, fun _ _ => sem.decode_sound c.decoded⟩
  | structural src =>
    obtain ⟨c, _, rfl, member⟩ := source
    cases c with
    | mk value src evidence =>
      cases evidence with
      | evaluation ev =>
        exact fun w h => sem.walkFrom_holds w h _ _ (Eval.sound rules ev w h) t member
      | proof known ev =>
        exact ⟨_, known, fun w h eq => sem.walkFrom_holds w h _ _
          (eq.trans (Eval.sound rules ev w h)) t member⟩

/-! ## Which rows did we get by deduction?

We already have the computations and the structure to draw. Choose the rows
that come directly from the prepared facts using the very same selection
rule as Spytial. Even when a computation also gives us the row, we can ask
whether we obtained it from a fact.
-/

open SpytialLean.Inspection (Candidate)

/-- A proposition we have evidence for. We may already have used an
equality to draw the value of a variable. -/
structure PreparedFact (sem : Semantics World L base Γ) (K : ContextEvidence World Root) where
  proposition : Proposition L base
  known : proposition.fact sem ∈ K.facts
  suppliesValue : Bool

def PreparedFact.describe (fact : PreparedFact sem K) :
    SpytialLean.Inspection.Fact (KnowledgeContribution sem K) where
  suppliesValue := fact.suppliesValue
  row? := match h : sem.decode fact.proposition with
    | none => none
    | some t => some ⟨fact.proposition, t, fact.known, h⟩

variable {TermId : Type y} [BEq TermId] (rootTerms : List TermId)
  (facts : List (Candidate (PreparedFact sem K) TermId))

/-- Choose the rows justified directly by the facts, keeping all the other
ways of learning about the value fixed. -/
@[expose] def InspectionPlan.withRootedFacts : InspectionPlan sem p K e :=
  let inputs := (Candidate.proofs rootTerms facts).map PreparedFact.describe
  { plan with tuples := SpytialLean.Inspection.Fact.rows inputs }

/-- A row has a justification by deduction exactly when a connected fact
decodes to it and we didn't use that fact to supply structure. -/
theorem rooted_fact_iff :
    (inspect sem p K e (plan.withRootedFacts rootTerms facts)).origins t .knowledge ↔
      ∃ f, Candidate.Connected rootTerms facts f ∧ f.proof.suppliesValue = false ∧
        sem.Decodes f.proof.proposition t := by
  rw [inspect_origin_iff]
  change (∃ c ∈ (plan.withRootedFacts rootTerms facts).tuples, t = c.tuple) ↔ _
  simp only [InspectionPlan.withRootedFacts, SpytialLean.Inspection.Fact.rooted_row_iff]
  constructor
  · rintro ⟨c, ⟨f, connected, unused, decoded⟩, rfl⟩
    refine ⟨f, connected, unused, ?_⟩
    unfold PreparedFact.describe at decoded
    split at decoded
    · contradiction
    · cases decoded
      assumption
  · rintro ⟨f, connected, unused, decoded⟩
    refine ⟨⟨_, t, f.proof.known, decoded⟩, ⟨f, connected, unused, ?_⟩, rfl⟩
    unfold PreparedFact.describe
    unfold Semantics.Decodes at decoded
    split
    · next missing => exact absurd (missing.symm.trans decoded) (by simp)
    · next found =>
      cases Option.some.inj (found.symm.trans decoded)
      rfl

end SpytialLean.Semantics
