module

public import SpytialLean.LosslessIdentity
public meta import SpytialLean.Relationalizer
public meta import SpytialLean.ReifyCore

namespace SpytialLean.ClosedValue

open Lean Meta RelationalizerCore

public meta initialize registerTraceClass `spytial.closedValue

/-!
The closed-value production route evaluates the typed exposure and runs the proved shared engine.
It is selected only when a `LosslessIdentity` certificate is already available and the exposure agrees
with ordinary expression inspection, including the selected identity policy. Unsupported inspection
features use the expression walk with the same identity policy.

We record constructor and field meanings as we expose the source. The metadata pass only
associates those terms with the IDs assigned by the shared engine. It cannot allocate atoms
or relations. The decoder sees the projection alone.
The universal proof is about `program`, the pure Lean computation being evaluated. This does not
prove the metaprogram or Lean's compiled evaluator correct; optional concrete-output certification
at the command boundary remains a separate check.
-/

/-- A production datum computed by the universally proved typed program, with inspection metadata.
`roundTrip` proves `reify program = Except.ok value`, not an equality obtained by testing a
decoder. -/
public meta structure Result extends InspectionResult where
  program : Expr
  roundTrip : Expr

public meta def Result.datum (r : Result) : RootedJsonDataInstance := r.output.project

public meta def Result.provenance (r : Result) : Provenance := r.prov

private meta structure Prepared where
  types : Std.HashMap IdentityKey ExprStructEq := {}
  meanings : Inspection.Meanings := {}

private meta inductive Source where
  | node (typeName : String) (original : Expr) (atom : Inspection.AtomMeaning)
      (fields : List (String × Source))

private meta def decline : MetaM α := throwError "not an ordinary certified closed value"

private meta unsafe def evalClosedUnsafe (α : Type) (type value : Expr) : MetaM α :=
  evalExpr α type value

@[implemented_by evalClosedUnsafe]
private meta opaque evalClosed (α : Type) (type value : Expr) : MetaM α

-- Compare with the identity policy of the expression walk, not merely with whichever ValueIdentity
-- instance happens to be available. In particular, `.eqv` is not the same as `.asWritten`.
private meta def selectedKey (type value : Expr) : MetaM (Option IdentityKey) := do
  if let some inst ← synthInstance? (← mkAppM ``SpytialIdentity #[type]) then
    let via ← whnf (← mkAppOptM ``SpytialIdentity.viaOf #[some type, some inst])
    if via.isAppOf ``IdentityVia.asWritten then return none
    unless via.isAppOf ``IdentityVia.identity do decline
    let key ← mkAppOptM ``SpytialIdentity.runtimeKey? #[some type, some inst, some value]
    evalClosed (Option IdentityKey) (mkApp (mkConst ``Option [.zero])
      (mkConst ``IdentityKey)) key
  else
    let some inst ← synthInstance? (← mkAppM ``ToIdentityKey #[type]) | decline
    let key ← mkAppOptM ``ToIdentityKey.toKey #[some type, some inst, some value]
    return some (← evalClosed IdentityKey (mkConst ``IdentityKey) key)

-- Admission inspects structure and policies, but never builds a graph. The finite typed node
-- bounds this traversal. Type tags must also distinguish the Lean types present in this value.
private meta partial def prepare (filterProofs : Bool) (original : Expr) (node : Node IdentityKey IdentityKey) :
    StateT Prepared MetaM Source := do
  let originalType ← inferType original
  if originalType.isAppOf ``Raw || originalType.isAppOf ``Viewed then liftM decline
  let reduced ← whnf original
  let type ← whnf (← inferType reduced)
  let head := type.getAppFn.constName!
  if (getSpytialRelationalizerName? (← getEnv) head).isSome then liftM decline
  let .value identity typeName head children := node
  let expectedKey ← selectedKey type reduced
  match identity, expectedKey with
  | .asWritten, none => pure ()
  | .keyed typeKey valueKey, some expected =>
      unless valueKey == expected do liftM decline
      if let some previous := (← get).types[typeKey]? then
        unless previous.val.equal type do liftM decline
      else modify fun s => { s with types := s.types.insert typeKey ⟨type⟩ }
  | _, _ => liftM decline
  unless typeName == (← sigOfType type) do liftM decline
  let fields ← match reduced with
    | .lit (.natVal n) =>
        unless head == .literal (toString n) && children.isEmpty do liftM decline
        pure []
    | .lit (.strVal value) =>
        unless head == .literal ("\"" ++ value ++ "\"") && children.isEmpty do liftM decline
        pure []
    | _ =>
        let .const constructor _ := reduced.getAppFn | liftM decline
        let some (.ctorInfo info) := (← getEnv).find? constructor | liftM decline
        unless head == .ctor (shortName constructor) constructor.toString do liftM decline
        let ctor := reduced.getAppFn
        let ctorId := constructorRelationId constructor.toString
        modify fun s => { s with meanings := s.meanings.declare ctorId (.constructor ctor) }
        let arguments := reduced.getAppArgs.extract info.numParams reduced.getAppArgs.size
        let names := ctorDataBinderNames info
        let mut fields := []
        let mut remaining := children
        for (argument, index) in arguments.zipIdx do
          if filterProofs && (← isProofArg argument) then continue
          let (name, child) :: tail := remaining | liftM decline
          remaining := tail
          unless name == fieldRelName (shortName constructor) names index do liftM decline
          let fieldId := fieldRelationId typeName name
          let field := Inspection.RelationMeaning.field ctor (info.numParams + index)
          modify fun s => { s with meanings := s.meanings.declare fieldId field }
          let source ← prepare filterProofs argument child
          fields := (name, source) :: fields
        unless remaining.isEmpty do liftM decline
        pure fields.reverse
  return .node typeName original ⟨reduced, reduced.getAppArgs⟩ fields

-- Reused atoms retain their first representative; aliases are recorded in the same postorder as
-- walkExpr's withSelectorTerm. No source values are decoded from labels.
private meta partial def attach (datum : JsonDataInstance) (root : String) :
    Source → StateT WalkState MetaM Unit
  | .node typeName original atom fields => do
      unless (← get).provenance.contains root do
        modify fun s => { s.bindAtom root atom.term atom.arguments with
          provenance := s.provenance.insert root atom.term }
        if let .const ctor _ := atom.term.getAppFn then
          modify fun s => { s with
            inputs := s.inputs.constructor root typeName ctor.toString (fields.map Prod.fst) }
        for (name, child) in fields do
          let .ok childRoot := datum.child root name | liftM decline
          attach datum childRoot child
      modify (·.rememberSelectorTerm original root)

/-- Try the proved route without deriving new identity instances or changing the environment.
Only ordinary closed inspection is admitted; custom renderers, view wrappers, observations,
contextual refinements, and equivalence-decider identities use the expression walk. Imported
host definitions need to be available for meta evaluation (`meta import`); otherwise this route
declines too. `trace.spytial.closedValue` explains evaluation and certificate failures. -/
public meta def relationalize? (value : Expr) (cfg : WalkConfig := {})
    (observations : Array Expr := #[]) : MetaM (Option Result) := withoutModifyingEnv do
  unless isClosedValue value && spytial.identity.auto.get (← getOptions) do return none
  unless observations.isEmpty && cfg.observations.isEmpty && !cfg.functionGraphs &&
      !cfg.shareSymbolicValues && cfg.refinements.isEmpty && cfg.observationResults.isEmpty &&
      cfg.observationResiduals.isEmpty && cfg.observationDomain.isNone do return none
  let saved ← saveState
  try
    let type ← whnf (← inferType value)
    let certificateType ← mkAppOptM ``LosslessIdentity #[some type, none, none, none, none]
    let some certificate ← synthInstance? certificateType
      | trace[spytial.closedValue] "no available LosslessIdentity certificate for {type}"
        return none
    let proof ← mkAppOptM ``Structural.reify_relationalize_of_lossless
      #[some type, none, none, none, none, some certificate, some value]
    let proof ← instantiateMVars proof
    checkWithKernel proof
    let program ← instantiateMVars (← mkAppM ``Structural.relationalizeCandidate #[value])
    let exposed ← instantiateMVars (← mkAppM ``StructuralExposure.nodeOf #[value])
    let nodeType ← inferType exposed
    let node ← evalClosed (Node IdentityKey IdentityKey) nodeType exposed
    let (source, prepared) ← (prepare cfg.filterProofs value node).run {}
    let (root, engine) := Engine.empty.addNode node
    let (_, state) ← (attach engine.graph.toDataInstance root source).run
      { meanings := prepared.meanings, atoms := engine.graph.atoms,
        relations := engine.graph.relations }
    return some { toInspectionResult := state.finish root #[], program, roundTrip := proof }
  catch error =>
    trace[spytial.closedValue] "using expression walk: {error.toMessageData}"
    saved.restore
    return none

end SpytialLean.ClosedValue
