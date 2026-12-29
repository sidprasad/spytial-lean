module

public meta import SpytialLean.LeanSelector
meta import Lean.Meta.Tactic.SolveByElim

namespace SpytialLean

open Lean Meta

/-- An observed predicate is an applied Lean term: its captured parameters are
fixed, and only its remaining arguments become columns. -/
public meta def predicateObservationName (predicate : Expr) : MetaM String := do
  -- Lean normally hides implicit arguments. Show a fixed parameter when the
  -- remaining arguments do not determine it, even if it is implicit.
  if predicate.isApp then
    let info := (← getFunInfo predicate.getAppFn).paramInfo
    for i in [:min info.size predicate.getAppNumArgs] do
      if !info[i]!.isExplicit && !info.any (·.backDeps.contains i) then
        return (← withOptions (pp.explicit.set · true) (ppExpr predicate)).pretty
  return (← ppExpr predicate).pretty

private meta def predicateConstructors (predicate : Expr) : MetaM (List Name) := do
  forallTelescopeReducing (← inferType predicate) fun args _ => do
    let claim ← whnf (mkAppN predicate args)
    let .const name _ := claim.getAppFn | return []
    let some (.inductInfo info) := (← getEnv).find? name | return []
    return info.ctors

private meta def proveObservedTuple? (claim : Expr) (facts : PredicateEvidence)
    (constructors : List Name) : MetaM (Option Expr) := do
  if let some proof ← provePredicate? facts claim then return some proof
  if constructors.isEmpty then return none
  withoutModifyingState <| withNewMCtxDepth do
    let goal ← mkFreshExprSyntheticOpaqueMVar claim
    let rules : List (Elab.TermElabM Expr) :=
      (constructors ++ [``Eq.refl]).map fun name => liftM (mkConstWithFreshMVarLevels name)
    let known := facts.facts.toList.map (·.2)
    let solved ← observing? <| SolveByElim.solveByElim
      { maxDepth := 8, constructor := false, exfalso := false, intro := false, symm := false }
      rules (fun _ => pure known) [goal.mvarId!]
    unless solved == some [] do return none
    let proof ← instantiateMVars goal
    if proof.hasMVar then return none
    return some (← checkPredicateProof claim proof)

/-- A captured argument can follow a column. Show the intervening columns
    as holes so the fixed input stays in the right position. -/
public meta def RelationDecl.appliedName (decl : RelationDecl) : MetaM String := do
  let fixed := decl.arguments.toList.reverse.dropWhile (·.isNone) |>.reverse
  if fixed.all (·.isSome) then
    return ← predicateObservationName (mkAppN decl.head (fixed.filterMap id).toArray)
  let mut name := "@" ++ (← ppExpr decl.head).pretty
  for arg in fixed do
    let some x := arg | name := name ++ " _"; continue
    let text := (← ppExpr x).pretty
    name := name ++ " " ++ (if x.isAtomic then text else "(" ++ text ++ ")")
  return name

/-- Derive a selector from its Lean operation. Use the applied name on request
    or when two applications of the same head need distinguishing. -/
public meta def RelationDecl.selector (decl : RelationDecl) (meanings : RelationMeanings) :
    MetaM String := do
  if decl.observed || (!decl.head.isConstOf ``Eq && decl.arguments.any (·.isSome) &&
      meanings.any (fun _ other => other.head.equal decl.head && other.arguments != decl.arguments)) then
    return ← decl.appliedName
  let some name ← (if decl.kind == .prop then propRelName? else relationHeadName?) decl.head
    | throwError "spytial: unnamed relation {decl.head}"
  return name

private meta def distinguishApplications (data : JsonDataInstance) (meanings : RelationMeanings) :
    MetaM JsonDataInstance := do
  if meanings.size < 2 then return data
  let relations ← data.relations.mapM fun r => do
    let some decl := meanings[r.id]? | return r
    return { r with name := ← decl.selector meanings }
  return { data with relations }

/-- Observe proof-backed membership over a fixed set of represented atoms.
Missing proofs leave tuples absent. Constructor search uses the retained
evidence, so an omitted local hypothesis cannot leak back into the picture. -/
public meta def observePredicates (ctx : LeanSelCtx) (predicates : Array Expr) :
    MetaM (JsonDataInstance × SelectorEvidence) := do
  if predicates.isEmpty then
    return (← distinguishApplications ctx.di ctx.evidence.meanings, ctx.evidence)
  withoutModifyingState <| withNewMCtxDepth do
    let prepared ← preparePredicateEvidence ctx.evidence
    let mut data := ctx.di
    let mut evidence := ctx.evidence
    for predicate in predicates do
      let kind ← classifyLeanRel predicate
      unless kind.shape matches .pred true do
        throwError "predicate observation expects a proposition, got {← inferType predicate}"
      let columns ← kind.domains.mapM (predicateColumn ctx prepared)
      let types ← kind.domains.mapM sigOfType
      let name ← predicateObservationName predicate
      let args := predicate.getAppArgs.map some ++ Array.replicate columns.size none
      let (id, meanings) ← relationIdFor evidence.meanings types
        ⟨predicate.getAppFn, args, .prop, true⟩
      evidence := { evidence with meanings }
      let existing := data.relations.findIdx? (·.id == id)
      let relation : JsonRelation := match existing with
        | some i => { data.relations[i]! with name }
        | none => { id, name, types, tuples := #[] }
      let points := columns.foldl (fun n column => n * column.size) 1
      if points > 4096 then
        throwError "observing {name} would query {points} tuples; the limit is 4096"
      let constructors ← predicateConstructors predicate
      let rec visit (columns : List (Array (String × Expr))) (args : Array Expr)
          (ids : Array String) : StateT (JsonRelation × SelectorEvidence) MetaM Unit := do
        match columns with
        | col :: rest =>
          for (id, term) in col do visit rest (args.push term) (ids.push id)
        | [] =>
          if (← get).1.tuples.any (·.atoms == ids) then return
          let claim := mkAppN predicate args
          let some proof ← liftM (proveObservedTuple? claim prepared constructors) | return
          modify fun (rel, ev) => ({ rel with tuples := rel.tuples.push { atoms := ids, types } },
            { ev with proofs := ev.proofs.push proof })
      let (_, (observed, updatedEvidence)) ← (visit columns.toList #[] #[]).run (relation, evidence)
      evidence := updatedEvidence
      data := { data with relations := match existing with
        | some index => data.relations.set! index observed
        | none => data.relations.push observed }
    return (← distinguishApplications data evidence.meanings, evidence)

end SpytialLean
