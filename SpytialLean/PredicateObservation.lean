module

public meta import SpytialLean.LeanSelector
meta import Lean.Meta.Tactic.SolveByElim

namespace SpytialLean

open Lean Meta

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

private meta def fixedInputs (decl : RelationDecl) : List (Option Expr) :=
  decl.arguments.toList.reverse.dropWhile (·.isNone) |>.reverse

/-- A captured argument can follow a column. Show intervening columns as holes. -/
private meta def appliedName (decl : RelationDecl) : MetaM String := do
  let fixed := fixedInputs decl
  if fixed.all (·.isSome) then
    let app := mkAppN decl.head (fixed.filterMap id).toArray
    if app.isApp then
      let info ← getFunInfoNArgs decl.head fixed.length
      unless info.paramInfo.any (·.isExplicit) do
        return (← withOptions (pp.explicit.set · true) (ppExpr app)).pretty
    return (← ppExpr app).pretty
  let head := (← ppExpr decl.head).pretty
  let mut name := if head.startsWith "@" then head else "@" ++ head
  for arg in fixed do
    match arg with
    | none => name := name ++ " _"
    | some x =>
      let text := (← ppExpr x).pretty
      name := name ++ " " ++ (if x.isAtomic then text else "(" ++ text ++ ")")
  return name

/-- Keep a short name when possible. Two different applications can print
    identically even when a later argument's type mentions the hidden parameter. -/
public meta def RelationDecl.selector (decl : RelationDecl) (meanings : RelationMeanings) :
    MetaM String := do
  -- Ordinary overloads with different columns share the short selector.
  let competes := fun other : RelationDecl =>
    (decl.observed || decl.types == other.types) &&
    (if other.head == decl.head then fixedInputs other != fixedInputs decl
     else decl.head.constName?.any other.head.isConstOf)
  if !decl.observed && (decl.head.isConstOf ``Eq || !meanings.any (fun _ d => competes d)) then
    let some name ← (if decl.kind == .prop then propRelName? else relationHeadName?) decl.head
      | throwError "spytial: unnamed relation {decl.head}"
    return name
  let name ← appliedName decl
  for (_, other) in meanings do
    unless competes other do continue
    if name == (← appliedName other) then
      return ← withOptions (fun o => pp.universes.set (pp.explicit.set o true) true)
        (appliedName decl)
  return name

/-- Only fixed inputs belong in the observed predicate's name. -/
public meta def predicateObservationName (predicate : Expr) (meanings : RelationMeanings := {}) :
    MetaM String :=
  RelationDecl.selector ⟨predicate.getAppFn, predicate.getAppArgs.map some, .prop, #[], true⟩ meanings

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
      let (id, meanings) ← relationIdFor evidence.meanings
        ⟨predicate.getAppFn, args, .prop, types, true⟩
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
