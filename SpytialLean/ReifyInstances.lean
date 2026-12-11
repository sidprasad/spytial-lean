module

public import SpytialLean.ReifyCore
public import SpytialLean.StructuralExposure
public meta import SpytialLean.ReifyDeriving

namespace SpytialLean

/- These instances decode the constructor and field schema emitted by the existing relationalizer. -/
deriving instance SpytialReify for Bool, PUnit, Int
deriving instance SpytialReify for Option, Prod, Sum, List

/-- Invert a constructor with a data field and a filtered proof about that field. Deciding the
property produces the proof needed to call the constructor. Lean proof irrelevance gives the
same value for every proof of that property. -/
@[expose, instance_reducible] public def SpytialReify.ofProofField {α : Type u} {β : Type v} [SpytialReify α]
    (type ctor field : String) (p : α → Prop) [DecidablePred p]
    (mk : (x : α) → p x → β) : SpytialReify β where
  reifyAt datum root
    | 0 => reifyError "reify: decoder fuel exhausted"
    | fuel + 1 => (datum.expectAtom root type).bind fun atom =>
        if atom.label == ctor || atom.label == type then
          (datum.decodeChildWith root field (fun child => SpytialReify.decodeAt datum child fuel)).bind
            fun x => if h : p x then .ok (mk x h) else reifyError "reify: invalid proof field"
        else reifyError "reify: unknown structure tag"

public theorem SpytialReify.decodeAt_ofProofField {α : Type u} {β : Type v} [SpytialReify α]
    {type ctor field : String} {p : α → Prop} [DecidablePred p] {mk : (x : α) → p x → β}
    {datum : JsonDataInstance} {root : String} {atom : JsonAtom} {fuel : Nat} {x : α}
    (found : datum.expectAtom root type = .ok atom) (tag : atom.label = ctor ∨ atom.label = type)
    (decoded : datum.decodeChildWith root field (fun child => SpytialReify.decodeAt datum child fuel)
      = .ok x) (proof : p x) :
    (ofProofField type ctor field p mk).reifyAt datum root (fuel + 1) = .ok (mk x proof) := by
  unfold ofProofField
  rcases tag with tag | tag <;> simp_all [Except.bind]

public instance {α : Type u} [SpytialReify α] {p : α → Prop} [DecidablePred p] :
    SpytialReify (Subtype p) :=
  .ofProofField "Subtype" "mk" "val" p Subtype.mk

public instance : SpytialReify (Fin n) :=
  .ofProofField "Fin" "mk" "val" (· < n) Fin.mk

end SpytialLean
