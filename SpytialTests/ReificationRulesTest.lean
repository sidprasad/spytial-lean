module

public import SpytialLean.Reify
public import SpytialLean.StructuralReconstruction
import all SpytialLean.TableReification
import all SpytialLean.ReifyInstances
import all SpytialLean.ReifyCore
public meta import SpytialLean.LosslessIdentityDeriving

open SpytialLean

namespace ReificationRulesTest

public structure Leaf where
  value : Nat
  deriving SpytialIdentity, SpytialReify, LosslessIdentity

public structure Pair where
  left : Leaf
  right : Leaf
  deriving SpytialIdentity, SpytialReify, LosslessIdentity

-- The same proof works when the two leaves share an atom.
example (a b : Nat) :
    reifyFieldPath (Structural.relationalizeCandidate (Pair.mk ⟨a⟩ ⟨b⟩)) ["right", "value"] =
      .ok b :=
  Structural.reify_fieldPath _ rfl

-- Both tags that the default walker uses for a structure select its constructor.
example {d : JsonDataInstance} {root : String} {atom : JsonAtom} (fuel n : Nat)
    (found : d.expectAtom root "Leaf" = .ok atom) (tag : atom.label = "Leaf")
    (field : d.decodeChildWith root "value" (fun id => SpytialReify.decodeAt d id fuel) = .ok n) :
    SpytialReify.decodeAt d root (fuel + 1) = .ok (Leaf.mk n) :=
  instSpytialReifyLeaf_decodeAt.ofCtor.mk fuel found (.inr tag) field

private def boolDomain := [false, true]
private theorem allBools (b : Bool) : b ∈ boolDomain := by cases b <;> simp [boolDomain]

local instance : SpytialReify (Bool → Nat) :=
  .ofFunctionTable boolDomain allBools TableReification.unary
local instance : SpytialReify (Bool → Prop) := .ofPredicateTable TableReification.unary

private def functionData := relationalize% (fun b : Bool => if b then (7 : Nat) else 9)
private def emptyPredicate := relationalize% (fun _b : Bool => False)
private def positivePredicate := relationalize% (fun b : Bool => b = true)

example : reify functionData = .ok (fun b : Bool => if b then (7 : Nat) else 9) := by
  apply TableReification.reifyFunction_tabulation boolDomain allBools (by decide) _
    (fun b => #[if b then "atom_2" else "atom_1"]) (fun b => if b then "atom_4" else "atom_3")
    #["Bool → Nat", "Bool", "Nat"]
  · cbv
  · intro b _
    cases b <;> cbv
  · intro b _
    cases b <;> cbv

-- The empty extension has no atoms for the domain. Absence of its relation is a distinct case.
example : reify emptyPredicate = .ok (fun _ : Bool => False) := by
  apply TableReification.reifyPredicate_tabulation boolDomain allBools _ (fun _ => #[]) #[]
  · cbv
  · simp

example : reify positivePredicate = .ok (fun b : Bool => b = true) := by
  apply TableReification.reifyPredicate_tabulation boolDomain allBools _ (fun _ => #["atom_1"])
    #["Bool → Prop", "Bool"]
  · cbv
  · intro b _ h
    cases h
    cbv

example :
    (reify (α := Bool → Prop) { emptyPredicate with data.relations := #[] }).isOk = false := by
  cbv

private structure Gate where
  accepts : Bool → Bool → Prop

private instance : SpytialIdentity Gate := .asWritten

private def gateData := relationalize% (Gate.mk fun x y => x = true ∧ y = false)
private def boolPair (datum : JsonDataInstance) : List String → Except ReifyError (Bool × Bool)
  | [x, y] => do
      let read := fun id => SpytialReify.decodeAt (α := Bool) datum id (datum.atoms.size + 1)
      return (← read x, ← read y)
  | _ => reifyError "expected two input columns"

-- A predicate field uses its owner and its two input columns in order.
example : TableReification.reifyPredicate gateData.data gateData.root "accepts" (boolPair gateData.data) =
    .ok (fun (x, y) => x = true ∧ y = false) := by
  cbv
  congr 1
  funext (x, y)
  apply propext
  change (x, y) ∈ [(true, false)] ↔ x = true ∧ y = false
  simp only [List.mem_singleton, Prod.mk.injEq]

-- A data table with a missing or repeated key cannot define a unique result at every input.
private def changeFunctionRows (f : Array JsonTuple → Array JsonTuple) : RootedJsonDataInstance :=
  { functionData with data.relations := functionData.data.relations.map fun r =>
      { r with tuples := f r.tuples } }

#guard !(reify (α := Bool → Nat) (changeFunctionRows (·.pop))).isOk
#guard !(reify (α := Bool → Nat) (changeFunctionRows (fun rows => rows ++ rows))).isOk

-- Both proof fields are filtered by the default builder. The expected type supplies the bound.
example : reify (relationalize% (⟨2, by decide⟩ : Fin 4)) = .ok (⟨2, by decide⟩ : Fin 4) := by
  cbv
local instance : SpytialIdentity { n : Nat // n < 4 } := .asWritten
example : reify (relationalize% (⟨2, by decide⟩ : { n : Nat // n < 4 })) =
    .ok (⟨2, by decide⟩ : { n : Nat // n < 4 }) := by cbv

end ReificationRulesTest
