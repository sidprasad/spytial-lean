module

public import SpytialLean.Reify
public import SpytialLean.Enum
public import SpytialLean.StructuralReconstruction
import all SpytialLean.TableReification
import all SpytialLean.ReifyInstances
import all SpytialLean.ReifyCore
public meta import SpytialLean.LosslessIdentityDeriving

open SpytialLean

namespace ReificationRulesTest

/- A displayed name is not a constructor. Even with a lossless sharing policy,
the expression walker can stop at a closed, irreducible leaf. -/
public inductive Switch where
  | on | off
  deriving SpytialIdentity, SpytialReify, LosslessIdentity, DecidableEq

@[irreducible] public def off : Switch := Switch.on
private def unknown := relationalize% off
private def known := relationalize% Switch.off

#guard unknown.data.atoms[0]!.label == known.data.atoms[0]!.label
#guard unknown.data.relations.isEmpty
example : (reify (α := Switch) unknown).isOk = false := by cbv
example : reify known = .ok Switch.off := Structural.reify_relationalize_of_lossless _
#guard !(reify (α := Option Switch) (relationalize% (some off))).isOk

-- Even the same type and constructor spellings can refer to distinct declarations.
public inductive Other.Switch where
  | off
  deriving SpytialReify
#guard !(reify (α := Other.Switch) known).isOk

-- One membership, up to repetition. Conflicting or malformed evidence fails closed.
private def withRows (rs : Array JsonRelation) : RootedJsonDataInstance :=
  { known with data.relations := rs }
private def membership := known.data.relations[0]!
#guard (reify (α := Switch) (withRows #[membership, membership])).toOption == some .off
#guard !(reify (α := Switch) (withRows #[])).isOk
#guard !(reify (α := Switch) (withRows #[{ membership with id := "observed" }])).isOk
#guard !(reify (α := Switch) (withRows #[membership, { membership with
  id := constructorRelationId "ReificationRulesTest.Switch.on" }])).isOk
#guard !(reify (α := Switch) (withRows #[{ membership with
  tuples := #[{ atoms := #[known.root], types := #["Other"] }] }])).isOk
#guard !(reify (α := Switch) (withRows #[{ membership with
  tuples := #[{ atoms := #[known.root, known.root], types := #["Switch", "Switch"] }] }])).isOk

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

-- Projection and direct construction now share this one inverse rule.
example {d : JsonDataInstance} {root : String} (fuel n : Nat)
    (found : d.constructorAt root "Leaf" = .ok (constructorRelationId "ReificationRulesTest.Leaf.mk"))
    (field : d.decodeChildWith root "value" (fun id => SpytialReify.decodeAt d id fuel) = .ok n) :
    SpytialReify.decodeAt d root (fuel + 1) = .ok (Leaf.mk n) :=
  instSpytialReifyLeaf_decodeAt.ofCtor.mk fuel found field

private def boolDomain := [false, true]
private theorem allBools (b : Bool) : b ∈ boolDomain := by cases b <;> simp [boolDomain]

local instance : SpytialReify (Bool → Nat) :=
  .ofFunctionTable "Bool → Nat" boolDomain allBools TableReification.unary
local instance : SpytialReify (Bool → Prop) := .ofPredicateTable "Bool → Prop" TableReification.unary

private def functionData := relationalize% (fun b : Bool => if b then (7 : Nat) else 9)
private def emptyPredicate := relationalize% (fun _b : Bool => False)
private def positivePredicate := relationalize% (fun b : Bool => b = true)

example : reify functionData = .ok (fun b : Bool => if b then (7 : Nat) else 9) := by
  cbv
  congr 1
  funext b
  cases b <;> rfl

-- The empty extension has no atoms for the domain. Absence of its relation is a distinct case.
example : reify emptyPredicate = .ok (fun _ : Bool => False) := by
  apply TableReification.reifyPredicate_of_rows boolDomain allBools _ (fun _ => #[]) #[]
  · cbv
  · simp

example : reify positivePredicate = .ok (fun b : Bool => b = true) := by
  cbv
  congr 1
  funext b
  apply propext
  change b ∈ [true] ↔ b = true
  exact List.mem_singleton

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

-- A repeated tuple denotes the same graph point. Distinct results for one input conflict.
private def changeFunctionRows (f : Array JsonTuple → Array JsonTuple) : RootedJsonDataInstance :=
  { functionData with data.relations := functionData.data.relations.map fun r =>
      if r.id == fieldRelationId "Bool → Nat" "maps" then { r with tuples := f r.tuples } else r }

#guard !(reify (α := Bool → Nat) (changeFunctionRows (·.pop))).isOk
#guard (reify (α := Bool → Nat) (changeFunctionRows (fun rows => rows ++ rows))).toOption.map
  (fun f => (f false, f true)) == some (9, 7)
#guard !(reify (α := Bool → Nat) (changeFunctionRows fun rows =>
  rows.push { rows[0]! with atoms := rows[0]!.atoms.set! 2 rows[1]!.atoms[2]! })).isOk

-- Both proof fields are filtered by the default builder. The expected type supplies the bound.
example : reify (relationalize% (⟨2, by decide⟩ : Fin 4)) = .ok (⟨2, by decide⟩ : Fin 4) := by
  cbv
local instance : SpytialIdentity { n : Nat // n < 4 } := .asWritten
example : reify (relationalize% (⟨2, by decide⟩ : { n : Nat // n < 4 })) =
    .ok (⟨2, by decide⟩ : { n : Nat // n < 4 }) := by cbv

private structure Wrapper where
  maps : Bool → Nat

private instance : SpytialIdentity Wrapper := .asWritten
#guard !(reify (α := Bool → Nat) (relationalize% (Wrapper.mk fun b => if b then 2 else 1))).isOk

section
-- All four predicates on Bool. The walk cannot decide the quantifier in the first one.
local instance : SpytialEnum (Bool → Prop) :=
  ⟨[fun _ => ∀ n : Nat, n = n, fun _ => False, fun b => b = true, fun b => b = false]⟩

private def predicates := relationalize% (fun _p : Bool → Prop => (0 : Nat))
-- The outer table puts its first domain element in column 1 of its first row.
private def skippedId :=
  ((predicates.data.fieldTuples "(Bool → Prop) → Nat" "maps").head!).atoms[1]!
#guard (predicates.data.expectAtom skippedId "Bool → Prop").isOk
#guard !(predicates.data.fieldTuples "Bool → Prop" "maps").isEmpty
#guard !(reify (α := Bool → Prop) { predicates with root := skippedId }).isOk
end

public structure Ticket where
  slot : Fin 4
local instance : SpytialIdentity (Fin 4) := .asWritten
public instance : SpytialIdentity Ticket := .asWritten
deriving instance SpytialReify, LosslessIdentity for Ticket

example (ticket : Ticket) : reify (Structural.relationalizeCandidate ticket) = .ok ticket :=
  Structural.reify_relationalize_of_lossless ticket

example (ticket : Ticket) :
    reifyFieldPath (Structural.relationalizeCandidate ticket) ["slot", "val"] = .ok ticket.slot.val :=
  Structural.reify_fieldPath _ rfl

example : LosslessIdentity {n : Nat // n < 4} := by spytial_lossless

private def ticketSample := Ticket.mk ⟨2, by decide⟩

#eval show Lean.MetaM Unit from do
  let v := Lean.mkConst ``ticketSample
  let some result ← ClosedValue.relationalize? v | throwError "expected certified proof-field reconstruction"
  discard <| Reify.certifyReification v result.datum
  if (← ClosedValue.relationalize? v { filterProofs := false }).isSome then
    throwError "the proof-erasing exposure was selected with proof filtering disabled"

end ReificationRulesTest
