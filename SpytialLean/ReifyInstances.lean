module

public import SpytialLean.ReifyCore
public import SpytialLean.ValueFragment
public meta import SpytialLean.ReifyDeriving

namespace SpytialLean

/- These instances decode the constructor and field schema emitted by the existing relationalizer. -/
deriving instance SpytialReify, FirstOrder for Bool, PUnit, Int
deriving instance SpytialReify, FirstOrder for Option, Prod, Sum, List

/-- Invert a constructor with a data field and a filtered proof about that field. Deciding the
property produces the proof needed to call the constructor. Lean proof irrelevance gives the
same value for every proof of that property. -/
@[expose, instance_reducible] public def SpytialReify.ofProofField {α : Type u} {β : Type v} [SpytialReify α]
    (type ctor field : String) (p : α → Prop) [DecidablePred p]
    (mk : (x : α) → p x → β) : SpytialReify β where
  reifyAt datum root
    | 0 => reifyError "reify: decoder fuel exhausted"
    | fuel + 1 => (datum.constructorAt root type).bind fun id =>
        if id == constructorRelationId ctor then
          (datum.decodeChildWith root field (fun child => SpytialReify.decodeAt datum child fuel)).bind
            fun x => if h : p x then .ok (mk x h) else reifyError "reify: invalid proof field"
        else reifyError "reify: unexpected constructor"

public theorem SpytialReify.decodeAt_ofProofField {α : Type u} {β : Type v} [SpytialReify α]
    {type ctor field : String} {p : α → Prop} [DecidablePred p] {mk : (x : α) → p x → β}
    {datum : JsonDataInstance} {root : String} {fuel : Nat} {x : α}
    (found : datum.constructorAt root type = .ok (constructorRelationId ctor))
    (decoded : datum.decodeChildWith root field (fun child => SpytialReify.decodeAt datum child fuel)
      = .ok x) (proof : p x) :
    (ofProofField type ctor field p mk).reifyAt datum root (fuel + 1) = .ok (mk x proof) := by
  unfold ofProofField
  simp [Except.bind, found, decoded, proof]

public instance {α : Type u} [SpytialReify α] {p : α → Prop} [DecidablePred p] :
    SpytialReify (Subtype p) :=
  .ofProofField "Subtype" ("Subtype" ++ ".mk") "val" p Subtype.mk

public instance : SpytialReify (Fin n) :=
  .ofProofField "Fin" ("Fin" ++ ".mk") "val" (· < n) Fin.mk

/-- The retained field supplies all the computational data of a proof-carrying value. -/
@[expose] public def JsonDataInstance.proofFieldRepresents [SpytialReify α] [StructuralReification α]
    (type : String) (val : β → α) (datum : JsonDataInstance) (root : String) : Nat → β → Bool
  | 0, _ => false
  | fuel + 1, value => datum.constructorRepresents root type (type ++ ".mk")
      (datum.childRepresentsWith root "val"
        (fun id => StructuralReification.representsAt datum id fuel) (val value))

@[expose, instance_reducible] public def StructuralReification.ofProofField [SpytialReify α] [StructuralReification α]
    (type : String) (p : α → Prop) [DecidablePred p]
    (mk : (x : α) → p x → β) (val : β → α) (valid : ∀ v, p (val v))
    (eta : ∀ v, mk (val v) (valid v) = v) :
    @StructuralReification β (.ofProofField type (type ++ ".mk") "val" p mk) := by
  letI : SpytialReify β := .ofProofField type (type ++ ".mk") "val" p mk
  exact {
    representsAt := JsonDataInstance.proofFieldRepresents type val
    reifyAt_complete datum root fuel v h := by
      cases fuel with
      | zero => contradiction
      | succ fuel =>
        simp only [JsonDataInstance.proofFieldRepresents, JsonDataInstance.constructorRepresents_iff] at h
        exact (SpytialReify.decodeAt_ofProofField h.1
          (JsonDataInstance.decodeChildWith_complete
            (fun _ => StructuralReification.decodeAt_complete) h.2) (valid v)).trans
          (congrArg Except.ok (eta v)) }

public instance : StructuralReification (Fin n) :=
  StructuralReification.ofProofField "Fin" (· < n) Fin.mk Fin.val Fin.isLt (fun _ => rfl)

public instance [SpytialReify α] [StructuralReification α] {p : α → Prop} [DecidablePred p] :
    StructuralReification (Subtype p) :=
  StructuralReification.ofProofField "Subtype" p Subtype.mk Subtype.val Subtype.property (fun _ => rfl)

@[expose, instance_reducible] public def StructuralExposure.ofProofField [SpytialReify α] [StructuralReification α] [ValueIdentity α]
    [StructuralExposure α] [SpytialReify β] [r : StructuralReification β] [ValueIdentity β]
    (type : String) (val : β → α) (checker : r.representsAt = JsonDataInstance.proofFieldRepresents type val) :
    StructuralExposure β where
  typeKey := IdentityKey.ofString type
  expose v := ⟨type, .ctor "mk" (type ++ ".mk"), [("val", StructuralExposure.nodeOf (val v))]⟩
  wellFormed v := by
    simpa [ExposedValue.withIdentity, StructuralEncoding.Node.WellFormed,
      StructuralEncoding.Node.FieldsWellFormed] using StructuralExposure.nodeOf_wellFormed (val v)
  structuralComplete datum root fuel v h := by
    rw [checker]
    cases fuel with
    | zero => simp [StructuralEncoding.Node.representsAt] at h
    | succ fuel =>
      simp only [ExposedValue.withIdentity, StructuralEncoding.Node.representsAt,
        StructuralEncoding.Node.headRepresents, List.all_cons, List.all_nil, Bool.and_true] at h
      exact JsonDataInstance.constructorRepresents_mono
        (JsonDataInstance.childRepresentsWith_mono
          (fun _ => StructuralExposure.representsAt_of_node)) h

public instance [ValueIdentity (Fin n)] : StructuralExposure (Fin n) :=
  StructuralExposure.ofProofField "Fin" Fin.val rfl

public instance [SpytialReify α] [StructuralReification α] [ValueIdentity α] [StructuralExposure α]
    {p : α → Prop} [DecidablePred p] [ValueIdentity (Subtype p)] : StructuralExposure (Subtype p) :=
  StructuralExposure.ofProofField "Subtype" Subtype.val rfl

end SpytialLean
