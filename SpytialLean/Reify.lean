module

public import SpytialLean.ReifyCore
public import SpytialLean.ReifyInstances
public import SpytialLean.StructuralExposure
public meta import SpytialLean.ReifyOptions
public meta import SpytialLean.Relationalizer
public meta import SpytialLean.ClosedValue
public meta import Lean.ToExpr
public meta import Lean.Meta.Tactic.Cbv

namespace SpytialLean.Reify

open Lean Elab Meta Term

/-!
# Can we read back the value we inspected?

`SpytialReify` decodes a rooted datum. It gets no access to the terms that produced
the diagram. For closed values with a compatible `LosslessIdentity` instance,
`#spytial` and `relationalize%` can use the structural walk whose round trip we proved.
Other terms use the expression walk. Both keep the Lean meanings used to check the rows.
The decoder only sees the projected data and the root.

Quoting a value, reducing a Lean expression and finding its instances need Lean's
environment. Decoding the resulting `RootedJsonDataInstance` is pure and typed.

`set_option spytial.certifyReification true` asks Lean to check that decoding this
particular output of `#spytial` or `relationalize%` recovers the original closed value.
It leaves the identity policy alone. Checking the rows of an inspection, including
one inside a proof, is a separate question handled by `spytial.certifyInspection`.
-/

/-- Quote a fully instantiated host value and use Spytial's closed-value production route.

The `ToExpr` instance performs only the host-to-expression boundary. In particular, the returned
datum contains no copy of `value` for the decoder to retrieve. Compatible certified values use the
proved typed pipeline; other values use the expression walk. -/
public meta def relationalizeValue {α : Type u} [ToExpr α]
    (value : α) (config : WalkConfig := {}) : MetaM RootedJsonDataInstance := do
  let expression := toExpr value
  unless isClosedValue expression do
    throwError "spytial reify: expected a closed value"
  if let some result ← ClosedValue.relationalize? expression config then
    return result.datum
  SpytialLean.relationalizeRooted expression config

public meta instance : ToExpr JsonAtom where
  toTypeExpr := mkConst ``JsonAtom
  toExpr atom := mkApp3 (mkConst ``JsonAtom.mk)
    (toExpr atom.id) (toExpr atom.type) (toExpr atom.label)

public meta instance : ToExpr JsonTuple where
  toTypeExpr := mkConst ``JsonTuple
  toExpr tuple := mkApp2 (mkConst ``JsonTuple.mk) (toExpr tuple.atoms) (toExpr tuple.types)

public meta instance : ToExpr JsonRelation where
  toTypeExpr := mkConst ``JsonRelation
  toExpr relation := mkApp4 (mkConst ``JsonRelation.mk) (toExpr relation.id)
    (toExpr relation.name) (toExpr relation.types) (toExpr relation.tuples)

public meta instance : ToExpr JsonDataInstance where
  toTypeExpr := mkConst ``JsonDataInstance
  toExpr data := mkApp2 (mkConst ``JsonDataInstance.mk) (toExpr data.atoms)
    (toExpr data.relations)

public meta instance : ToExpr RootedJsonDataInstance where
  toTypeExpr := mkConst ``RootedJsonDataInstance
  toExpr datum := mkApp2 (mkConst ``RootedJsonDataInstance.mk)
    (toExpr datum.root) (toExpr datum.data)

/-- Prove reconstruction of this exact output of the production walk by establishing
`StructurallyRepresents datum value` and applying completeness of reification. Checking the
structural relation avoids imposing an irrelevant ordering on the datum's relation array.

The proof covers this invocation, including the identity policy used here. It works with
occurrence-preserving or merged graphs. Lossy custom identities can fail the check. -/
public meta def certifyReification (value : Expr) (datum : RootedJsonDataInstance) : MetaM Expr := do
  unless isClosedValue value do
    throwError "spytial reify: certification requires a closed, fully instantiated value"
  try
    let type ← whnf (← inferType value)
    let proposition ← mkAppOptM ``structurallyRepresents
      #[some type, none, none, some (toExpr datum), some value]
    let proposition ← mkEq proposition (mkConst ``Bool.true)
    let goal ← mkFreshExprMVar proposition
    let [decideGoal] ← goal.mvarId!.applyConst ``of_decide_eq_true
      | throwError "could not create the representation proof obligation"
    Lean.Meta.Tactic.Cbv.cbvDecideGoal decideGoal
    let represented ← instantiateMVars goal
    let proof ← mkAppM ``reify_of_structurallyRepresents #[represented]
    let proof ← instantiateMVars proof
    checkWithKernel proof
    return proof
  catch error =>
    throwError "spytial reify: could not certify the emitted datum; the value may be unsupported, \
      irreducible, or lose structure under its identity policy\n{error.toMessageData}"

/-- Check the opted-in guarantee without altering the already-emitted datum or its metadata. -/
public meta def certifyReificationIfRequested (value : Expr) (datum : RootedJsonDataInstance) :
    MetaM Unit := do
  if spytial.certifyReification.get (← getOptions) then
    discard <| certifyReification value datum

/-- The closed-value and expression walkers both return the term and relation meanings
captured while constructing the diagram. -/
public meta def inspectValue (value : Expr) (config : WalkConfig := {})
    (observations : Array Expr := #[]) : MetaM InspectionResult := do
  let result ← match ← ClosedValue.relationalize? value config observations with
    | some result => pure result.toInspectionResult
    | none => SpytialLean.inspectExpr value config observations
  certifyReificationIfRequested value result.output.project
  return result

/-- Project an inspection for clients that use the data and the selector evidence. -/
public meta def relationalizeWithEvidence (value : Expr) (config : WalkConfig := {})
    (observations : Array Expr := #[]) :
    MetaM (RootedJsonDataInstance × Provenance × SelectorEvidence) := do
  let result ← inspectValue value config observations
  return (result.output.project, result.prov, result.evidence)

public section

/-- Relationalize a closed, fully elaborated term during elaboration and embed the resulting
`RootedJsonDataInstance` in a kernel-checked declaration.

For example, a concrete structural reconstruction round trip can be stated directly as:

```lean
theorem example :
    reify (relationalize% (some 7 : Option Nat)) = Except.ok (some 7) := by
  apply reify_of_structurallyRepresents
  decide_cbv
```

With an available `LosslessIdentity` certificate and compatible ordinary inspection semantics, `%`
elaborates directly to the proved pure `Structural.relationalizeCandidate` application. Its round trip
then follows from `Structural.reify_relationalize_of_lossless`, without checking a particular datum.
Other closed values embed the rooted datum from the expression walk. Open terms,
metavariables, universe parameters, and terms containing `sorry` are rejected. Optional
`spytial.certifyReification` additionally checks the concrete datum produced during elaboration.
-/
syntax:max "relationalize% " term:67 : term

elab_rules : term
  | `(relationalize% $value) => do
      let valueExpression ← elabTerm value none
      synthesizeSyntheticMVarsNoPostponing
      let valueExpression ← instantiateMVars valueExpression
      unless isClosedValue valueExpression do
        throwErrorAt value
          "`relationalize%` requires a closed, fully instantiated value without `sorry`"
      if let some result ← ClosedValue.relationalize? valueExpression then
        certifyReificationIfRequested valueExpression result.datum
        return result.program
      let datum ← SpytialLean.relationalizeRooted valueExpression
      certifyReificationIfRequested valueExpression datum
      return toExpr datum

/-- A concrete theorem through the actual relationalizer. The general proof used here is
`reify_of_structurallyRepresents`; `decide_cbv` kernel-checks that this elaboration-time datum has the
independent structural representation of the closed value. -/
public theorem relationalize_nat_roundtrip :
    SpytialLean.reify (relationalize% (37 : Nat)) = Except.ok 37 := by
  apply reify_of_structurallyRepresents
  decide_cbv

/-- The default walk leaves a function over an unenumerated domain as a labeled lambda atom.
These two closed functions produce the identical rooted datum and disagree at zero. -/
public theorem no_left_inverse_for_untabulated_functions :
    ¬ ∃ read : RootedJsonDataInstance → Except ReifyError (Nat → Nat),
      read (relationalize% (fun _x : Nat => (0 : Nat))) = .ok (fun _ => 0) ∧
      read (relationalize% (fun _x : Nat => (1 : Nat))) = .ok (fun _ => 1) := by
  rintro ⟨read, zero, one⟩
  have equal : (fun _ : Nat => (0 : Nat)) = (fun _ : Nat => (1 : Nat)) :=
    Except.ok.inj (zero.symm.trans one)
  exact Nat.zero_ne_one (congrFun equal 0)

end

end SpytialLean.Reify
