module

public import SpytialLeanInspectionSemantics.Structural

public section

/-!
# The result of one inspection

An `InspectionResult` adds origins to the atoms and tuples of a relational instance. If both
computation and a retained fact yield the same tuple, the result records both origins.
`result.withoutOrigins` gives the underlying instance.
-/

namespace SpytialLean.Semantics

universe u v w

/-- How inspection obtained the term it structurally walks. -/
public inductive Exposure where
  | evaluation
  | proof
  deriving DecidableEq

/-- Where a reported tuple came from. -/
public inductive Origin where
  | structural (exposure : Exposure)
  | computation
  | knowledge
  deriving DecidableEq

/-- The atoms and tuples reported by one inspection, with the origins of each tuple. -/
public structure InspectionResult {World : Type u} {Ty : Type v} (context : Context World)
    {signature : Signature Ty} (model : Model World signature) where
  atoms : FiniteSet (TypedAtom (Atom context model))
  tuples : FiniteSet (Tuple signature (Atom context model))
  origins : Tuple signature (Atom context model) → Origin → Prop
  tuplesHaveOrigins : ∀ tuple, tuple ∈ tuples ↔ ∃ origin, origins tuple origin
  tuplesUseAtoms : ∀ tuple, tuple ∈ tuples → ∀ atom, atom ∈ tuple.atoms → atom ∈ atoms

namespace InspectionResult

variable {World : Type u} {Ty : Type v} {context : Context World}
  {signature : Signature Ty} {model : Model World signature}

/-- Every tuple in a result carries arguments indexed by its declared relation columns. This is
the explicit type-correctness statement obtained from the intrinsic representation. -/
public theorem type_correct (result : InspectionResult context model) :
    ∀ tuple, tuple ∈ result.tuples →
      ∃ arguments : Arguments (Atom context model) (signature.columns tuple.relation),
        tuple.arguments = arguments := by
  intro tuple _
  exact ⟨tuple.arguments, rfl⟩

/-- The atoms and tuples available for presentation. -/
@[expose] public def withoutOrigins (result : InspectionResult context model) :
    Instance context model where
  atoms := result.atoms
  tuples := result.tuples
  tuplesUseAtoms := result.tuplesUseAtoms

/-- The result with no atoms, tuples, or origins. -/
@[expose] public def empty : InspectionResult context model :=
  { (Instance.empty : Instance context model) with
    origins := fun _ _ => False
    tuplesHaveOrigins := by simp [Instance.empty, FiniteSet.mem_empty] }

/-- A result containing one atom and no relational claims. -/
@[expose] public def ofAtom {sort : Ty} (atom : Atom context model sort) :
    InspectionResult context model :=
  { Instance.ofAtom atom with
    origins := fun _ _ => False
    tuplesHaveOrigins := by simp [Instance.ofAtom, FiniteSet.mem_empty] }

/-- A result containing one tuple with the given origin and exactly the atoms it uses. -/
@[expose] public def ofTuple (origin : Origin) (tuple : Tuple signature (Atom context model)) :
    InspectionResult context model :=
  { Instance.ofTuple tuple with
    origins := fun candidate source => candidate = tuple ∧ source = origin
    tuplesHaveOrigins := by simp [Instance.ofTuple, FiniteSet.mem_singleton] }

/-- Merge two inspection results. Equal tuples keep every origin that occurs in either result. -/
@[expose] public def union (left right : InspectionResult context model) :
    InspectionResult context model :=
  { left.withoutOrigins.union right.withoutOrigins with
    origins := fun tuple origin => left.origins tuple origin ∨ right.origins tuple origin
    tuplesHaveOrigins := by
      intro tuple
      change (tuple ∈ left.tuples ∨ tuple ∈ right.tuples) ↔ _
      rw [left.tuplesHaveOrigins, right.tuplesHaveOrigins, exists_or] }

/-- Every reported tuple holds in every world satisfying the local hypotheses. -/
@[expose] public def TuplesHoldInContext (result : InspectionResult context model) : Prop :=
  result.withoutOrigins.TuplesHoldInContext

/-- The singleton result records exactly its supplied origin. -/
public theorem origin_ofTuple (origin source : Origin)
    (tuple : Tuple signature (Atom context model)) :
    (ofTuple origin tuple).origins tuple source ↔ source = origin := by
  simp [ofTuple]

/-- A tuple has an origin in the union exactly when it has that origin in either input. -/
public theorem origin_union (left right : InspectionResult context model)
    (tuple : Tuple signature (Atom context model)) (origin : Origin) :
    (left.union right).origins tuple origin ↔
      left.origins tuple origin ∨ right.origins tuple origin := by
  rfl

/-- `larger` retains every atom, tuple, and origin reported by `smaller`. -/
public structure ContainedIn (smaller larger : InspectionResult context model) : Prop where
  atoms : ∀ atom, atom ∈ smaller.atoms → atom ∈ larger.atoms
  tuples : ∀ tuple, tuple ∈ smaller.tuples → tuple ∈ larger.tuples
  origins : ∀ tuple origin, smaller.origins tuple origin → larger.origins tuple origin

public theorem ContainedIn.refl (result : InspectionResult context model) :
    result.ContainedIn result where
  atoms _ present := present
  tuples _ present := present
  origins _ _ present := present

public theorem ContainedIn.trans {first second third : InspectionResult context model}
    (firstSecond : first.ContainedIn second) (secondThird : second.ContainedIn third) :
    first.ContainedIn third where
  atoms atom present := secondThird.atoms atom (firstSecond.atoms atom present)
  tuples tuple present := secondThird.tuples tuple (firstSecond.tuples tuple present)
  origins tuple origin present := secondThird.origins tuple origin
    (firstSecond.origins tuple origin present)

public theorem containedIn_union_left (left right : InspectionResult context model) :
    left.ContainedIn (left.union right) where
  atoms _ present := Or.inl present
  tuples _ present := Or.inl present
  origins _ _ present := Or.inl present

public theorem containedIn_union_right (left right : InspectionResult context model) :
    right.ContainedIn (left.union right) where
  atoms _ present := Or.inr present
  tuples _ present := Or.inr present
  origins _ _ present := Or.inr present

/-- Combine a finite list of results using deduplicating union. -/
@[expose] public def unions : List (InspectionResult context model) → InspectionResult context model
  | [] => empty
  | first :: rest => first.union (unions rest)

/-- Each origin in a finite union comes from a member result, and every such origin survives. -/
public theorem origin_unions (results : List (InspectionResult context model))
    (tuple : Tuple signature (Atom context model)) (origin : Origin) :
    (unions results).origins tuple origin ↔ ∃ result ∈ results, result.origins tuple origin := by
  induction results with
  | nil => simp [unions, empty]
  | cons first rest ih => simp [unions, origin_union, ih]

/-- Merging a list preserves the atoms, tuples, and origins of each member. -/
public theorem containedIn_unions_of_mem {candidate : InspectionResult context model} :
    ∀ {results : List (InspectionResult context model)}, candidate ∈ results →
      candidate.ContainedIn (unions results)
  | [], present => by simp at present
  | first :: rest, present => by
      rcases List.mem_cons.mp present with equal | present
      · subst candidate
        exact containedIn_union_left first (unions rest)
      · exact (containedIn_unions_of_mem present).trans
          (containedIn_union_right first (unions rest))

/-- Forgetting origins preserves containment of atoms and tuples. -/
public theorem containedIn_withoutOrigins {smaller larger : InspectionResult context model}
    (contained : smaller.ContainedIn larger) :
    Instance.ContainedIn smaller.withoutOrigins larger.withoutOrigins where
  atoms := contained.atoms
  tuples := contained.tuples

public theorem withoutOrigins_ofAtom {sort : Ty} (atom : Atom context model sort) :
    (ofAtom atom).withoutOrigins = Instance.ofAtom atom := rfl

public theorem withoutOrigins_ofTuple (origin : Origin)
    (tuple : Tuple signature (Atom context model)) :
    (ofTuple origin tuple).withoutOrigins = Instance.ofTuple tuple := rfl

public theorem withoutOrigins_union (left right : InspectionResult context model) :
    (left.union right).withoutOrigins = left.withoutOrigins.union right.withoutOrigins := by
  rfl

/-- Combining a result with itself gives the same atoms and tuples. -/
public theorem withoutOrigins_union_self (result : InspectionResult context model) :
    (result.union result).withoutOrigins = result.withoutOrigins := by
  rw [withoutOrigins_union, Instance.union_self]

/-- Repeating a contribution does not create a second origin entry either. -/
public theorem origin_union_self (result : InspectionResult context model)
    (tuple : Tuple signature (Atom context model)) (origin : Origin) :
    (result.union result).origins tuple origin ↔ result.origins tuple origin := by
  simp [origin_union]

/-- When two sources justify one tuple, presentation still sees one row and the result retains both
origins. -/
public theorem same_tuple_keeps_both_origins (first second : Origin)
    (tuple : Tuple signature (Atom context model)) :
    let combined := (ofTuple first tuple).union (ofTuple second tuple)
    tuple ∈ combined.tuples ∧ combined.origins tuple first ∧
      combined.origins tuple second ∧ combined.withoutOrigins = Instance.ofTuple tuple := by
  refine ⟨Or.inl rfl, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, ?_⟩
  rw [withoutOrigins_union, withoutOrigins_ofTuple, withoutOrigins_ofTuple,
    Instance.ofTuple_union_self]

/-- A result is sound exactly when its erasure is sound. -/
public theorem tuplesHold_iff_withoutOrigins (result : InspectionResult context model) :
    result.TuplesHoldInContext ↔ result.withoutOrigins.TuplesHoldInContext := by rfl

/-- An atom alone makes no relational claim. -/
public theorem sound_ofAtom {sort : Ty} (atom : Atom context model sort) :
    (ofAtom atom).TuplesHoldInContext :=
  Instance.sound_ofAtom atom

/-- A tuple that holds in every compatible world gives a sound singleton result. -/
public theorem sound_ofTuple (origin : Origin) (tuple : Tuple signature (Atom context model))
    (holds : ∀ world (compatible : context world), tuple.Holds world compatible) :
    (ofTuple origin tuple).TuplesHoldInContext :=
  Instance.sound_ofTuple tuple holds

/-- Combining sound results preserves soundness. -/
public theorem sound_union {left right : InspectionResult context model}
    (leftSound : left.TuplesHoldInContext) (rightSound : right.TuplesHoldInContext) :
    (left.union right).TuplesHoldInContext :=
  Instance.sound_union (left := left.withoutOrigins) (right := right.withoutOrigins)
    leftSound rightSound

/-- A finite union of sound results is sound. -/
public theorem sound_unions : ∀ {results : List (InspectionResult context model)},
    (∀ result, result ∈ results → result.TuplesHoldInContext) → (unions results).TuplesHoldInContext
  | [], _ => Instance.sound_empty
  | first :: rest, sound =>
      sound_union (sound first (by simp))
        (sound_unions fun result present => sound result (by simp [present]))

end InspectionResult

namespace Instance

variable {World : Type u} {Ty : Type v} {context : Context World}
  {signature : Signature Ty} {model : Model World signature}

/-- Record one origin on every tuple of an instance. -/
@[expose] public def withOrigin (origin : Origin) (data : Instance context model) :
    InspectionResult context model :=
  { data with
    origins := fun tuple source => tuple ∈ data.tuples ∧ source = origin
    tuplesHaveOrigins := by simp }

/-- Tagging preserves soundness, since an origin does not change what a tuple means. -/
public theorem sound_withOrigin (origin : Origin) {data : Instance context model}
    (sound : data.TuplesHoldInContext) : (data.withOrigin origin).TuplesHoldInContext :=
  sound

/-- Erasing the origins just recorded gives the instance back. -/
public theorem withoutOrigins_withOrigin (origin : Origin) (data : Instance context model) :
    (data.withOrigin origin).withoutOrigins = data := by
  cases data
  rfl

end Instance

namespace Semantics

variable {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty} {base : Signature Ty}
  {context : Context World}

/-- The structural result of an exposed representation: the walk from the selected term's own
atom over the exposed value, with every tuple tagged by how the value was exposed. -/
@[expose] public def structuralResult (sem : Semantics World L base context) (exposure : Exposure)
    {sort : Ty} (root : Atom context sem.model sort) (value : Term L sort) :
    InspectionResult context sem.model :=
  (sem.walkFrom value root).withOrigin (.structural exposure)

/-- Forgetting the origin gives the atoms and tuples of the structural walk. -/
public theorem withoutOrigins_structuralResult (sem : Semantics World L base context)
    (exposure : Exposure) {sort : Ty} (root : Atom context sem.model sort) (value : Term L sort) :
    (sem.structuralResult exposure root value).withoutOrigins = sem.walkFrom value root :=
  Instance.withoutOrigins_withOrigin _ _

/-- The structural result is sound whenever the root denotes the exposed value. -/
public theorem structuralResult_tuples_hold (sem : Semantics World L base context)
    (exposure : Exposure) {sort : Ty} (root : Atom context sem.model sort) (value : Term L sort)
    (denotes : ∀ world (compatible : context world),
      root world compatible = sem.denote value world compatible) :
    (sem.structuralResult exposure root value).TuplesHoldInContext :=
  Instance.sound_withOrigin _ (sem.walkFrom_sound value root denotes)

/-- When the root denotes the exposed value, the walk reports precisely that value's ordinary
atoms and tuples. -/
public theorem withoutOrigins_structuralResult_of_denotes (sem : Semantics World L base context)
    (exposure : Exposure) {sort : Ty} {root : Atom context sem.model sort} {value : Term L sort}
    (denotes : ∀ world (compatible : context world),
      root world compatible = sem.denote value world compatible) :
    (sem.structuralResult exposure root value).withoutOrigins = sem.relationalize value := by
  have rootEq : root = sem.denote value := funext fun world => funext fun compatible =>
    denotes world compatible
  rw [withoutOrigins_structuralResult, relationalize, rootEq]

end Semantics

end SpytialLean.Semantics
