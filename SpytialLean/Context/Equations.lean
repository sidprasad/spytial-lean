module

public meta import SpytialLean.Context.Refinements
public meta import SpytialLean.LeanSelector

/-!
# Equations for the calls in an inspection

Relevance determines which equations to display. Here the question is which
of their applications denote the same result. The answers supply evidence for
the walk and the final check, without adding any facts to the selection.
-/

namespace SpytialLean

open Lean Meta

public meta section

/-- Equalities can be used in either direction and inside constructor arguments.
Use Lean's congruence closure with just the checked equations, without adding
ambient hypotheses or searching for new facts to display. -/
def proveByEqualities? (ev : PredicateEvidence) (x y : Expr) :
    MetaM (Option Expr) := do
  let goal ← mkFreshExprMVar (← mkEq x y)
  let params ← Grind.mkOnlyParams { clean := false }
  let check : Grind.GrindM (Option Expr) := do
    let g ← Grind.mkGoalCore goal.mvarId!
    let (result, _) ← Grind.GoalM.run g do
      for (fact, proof) in ev.facts do
        if fact.isAppOfArity ``Eq 3 then
          Grind.add (← Grind.preprocessLight fact) proof
          Grind.processNewFacts
      Grind.proveEq? x y
    return result
  check.run params

/-- A local equation can enable computation inside a call. The resulting
    equation need not follow by congruence alone. Substitute the checked
    refinements in the claim and its evidence, then compare by reduction. -/
def proveByRefinement? (ev : PredicateEvidence) (q : Expr) : MetaM (Option Expr) := do
  let mut rules : SimpTheorems := {}
  for ((p, h), i) in ev.facts.zipIdx do
    let some (id, _) ← refinementOf? p | continue
    let some (_, lhs, _) := p.eq? | continue
    let h ← if lhs.equal (mkFVar id) then pure h else mkEqSymm h
    rules ← rules.add (.other (.num `spytial.refinement i)) #[] (← orientCallForSimp h)
  let ctx ← Simp.mkContext (config := { maxSteps := ev.simpContext.config.maxSteps })
    (simpTheorems := #[rules])
  let (goal, _) ← simp q ctx
  let restore := fun h => do mkEqMPR (← goal.getProof' q) h
  if let some (_, x, y) := goal.expr.eq? then
    if ← isDefEq x y then return some (← restore (← mkEqRefl x))
  for (p, h) in ev.facts do
    unless p.getAppFn.equal q.getAppFn && p.getAppNumArgs == q.getAppNumArgs do continue
    let (fact, _) ← simp p ctx
    if ← isDefEq fact.expr goal.expr then
      return some (← restore (← mkEqMP (← fact.getProof' p) h))
    if let some (_, x, y) := fact.expr.eq? then
      if ← isDefEq (← mkEq y x) goal.expr then
        return some (← restore (← mkEqSymm (← mkEqMP (← fact.getProof' p) h)))
  return none

private structure CallEquation where
  call : Expr
  value : Expr
  proof : Expr

/-- In `g n w`, the type of `w` can depend on `n` even if its declaration
    hides that dependency behind a definition. Ask for the dependencies of
    each argument at the application itself. -/
private def dependentArguments (terms : Array Expr) : MetaM (Array Expr) := do
  let (_, indices) ← StateT.run (s := (#[] : Array Expr)) do
    for term in terms do
      term.forEach fun e => do
        unless e.isApp && e.appFn!.isApp && !e.hasLooseBVars do return
        let args := e.appFn!.getAppArgs
        unless args.any (·.isApp) do return
        let info ← getFunInfoNArgs e.getAppFn (args.size + 1)
        let some last := info.paramInfo[args.size]? | return
        for i in last.backDeps do
          if args[i]!.isApp then modify (·.push args[i]!)
  return indices

/-- With `w : Fin (f x)`, replacing `f x` by `y` in `g (f x) w` would leave
    `w` at the wrong type. Keep the application and display its equality
    separately, just as for a local used as an index. -/
def callsInTypes (ctx : InspectionContext) : MetaM (ExprStructMap Expr) := do
  let mut vars := collectFVars {} ctx.root
  let mut terms := #[ctx.root]
  let mut calls := #[]
  for h in ctx.proofs do
    let p ← displayedProposition h
    terms := terms.push p
    vars := collectFVars vars p
    if let some (_, lhs, rhs) := p.eq? then
      for e in [lhs, rhs] do
        if (← equationCall? e).isSome then calls := calls.push e
  let mut indices : ExprStructMap Expr := {}
  if calls.isEmpty then return indices
  let env ← getEnv
  let scope ← getLCtx
  let mut positions ← dependentArguments terms
  for id in vars.fvarIds do
    let type ← zetaReduce (← id.getDecl).type
    if !(type.isApp || type.isForall) || (← isProp type) then continue
    positions := positions.push type
  for call in calls.qsort Expr.lt do
    for position in positions do
      let some index := position.find? fun e =>
        e.isApp && !e.hasLooseBVars &&
          (e.equal call || Kernel.isDefEqGuarded env scope e call) | continue
      -- An index and the call in its equation may have different spellings.
      -- Use a common representative without any propositional rewrites.
      let (key, _) ← callAtInputs { functionGraphs := true, shareSymbolicValues := true } call
      let key := if Kernel.isDefEqGuarded env scope key call then key else index
      indices := ((indices.insert ⟨call⟩ key).insert ⟨index⟩ key).insert ⟨key⟩ key
  return indices

private def selectedCalls (proofs : Array Expr) : MetaM (Array CallEquation) := do
  let mut calls := #[]
  for h in proofs do
    let some _ := (← displayedProposition h).eq? | continue
    let proof ← orientCallForSimp h
    let some (_, call, value) := (← inferType proof).eq? | continue
    if (← equationCall? call).isNone || (value.find? (·.equal call)).isSome then continue
    calls := calls.push ({ call, value, proof } : CallEquation)
  return calls.qsort fun a b =>
    if !a.call.equal b.call then Expr.lt a.call b.call
    else if a.value.isFVar != b.value.isFVar then a.value.isFVar
    else Expr.lt a.value b.value

/-- A simplifier can use `f y = z` after `f x = y`, even when the original
    equation read `f (first y x) = z`. Restate the equation at the inputs
    actually used. When changing an input requires a proof, supply it. -/
private def atInputs? (eq : CallEquation) (key value : Expr) (proofs : Array Expr) :
    MetaM (Option Expr) := do
  if eq.call.equal key && eq.value.equal value then return some eq.proof
  let q ← mkEq key value
  let proof ← if ← withNewMCtxDepth <| isDefEq (← inferType eq.proof) q then pure eq.proof else do
    let ev ← preparePredicateEvidence { proofs }
    if let some p ← proveByRefinement? ev q then pure p
    else if let some p ← proveByEqualities? ev key value then pure p
    -- A proof may enable a projection to compute. Relate the two calls,
    -- then reuse the original equation for the result.
    else
      let some left ← provePredicate? ev (← mkEq eq.call key) | return none
      let some right ← provePredicate? ev (← mkEq eq.value value) | return none
      mkEqTrans (← mkEqTrans (← mkEqSymm left) eq.proof) right
  return some (← checkInspectionProof q (← mkExpectedTypeHint proof q))

/-- A name for a computation that returns a local or a concrete scalar should
    denote the returned value. The equation still supplies a graph point. -/
private def returnedValue? (key value proof : Expr) : MetaM (Option Expr) := do
  unless value.isFVar do return none
  let result ← whnf key
  if result.equal value then return none
  unless result.isFVar || (!result.hasFVar && (← isPrimitiveLabelType (← inferType key)) &&
      (result.isLit || (← isConstructorApp result))) do return none
  let q ← mkEq value result
  return some (← checkInspectionProof q (← mkExpectedTypeHint (← mkEqSymm proof) q))

/-- If two descriptions of the same result use the same constructor, its
    corresponding fields agree. Ask Lean to justify each such identification. -/
private partial def equalResults (left right proof : Expr) : MetaM (Array Expr) := do
  if left.isFVar || right.isFVar || !left.getAppFn.equal right.getAppFn ||
      !(← isConstructorApp left) || !(← isConstructorApp right) then return #[proof]
  let ev ← preparePredicateEvidence { proofs := #[proof] }
  let rec fields (x y : Expr) : MetaM (Array Expr) := withIncRecDepth do
    if x.equal y then return #[]
    if x.isFVar || y.isFVar then
      unless ← isDefEqGuarded (← inferType x) (← inferType y) do return #[]
      let some p ← proveByEqualities? ev x y | return #[]
      return #[← checkInspectionProof (← mkEq x y) p]
    unless x.getAppFn.equal y.getAppFn && (← isConstructorApp x) do return #[]
    let mut aliases := #[]
    for a in ← dataArgsOf x, b in ← dataArgsOf y do aliases := aliases ++ (← fields a b)
    return aliases
  fields left right

/-- Each round uses the same index for all the inputs it computes. A new
    equation can supply an argument of a further call. Two equations at the
    same inputs identify their results by symmetry and transitivity. -/
def prepareCallEquations (ctx : InspectionContext) (base : WalkConfig)
    (observations : Array Expr) : MetaM (WalkConfig × Array Expr) := do
  let base := { base with indexCalls := ← callsInTypes ctx }
  let mut cfg ← contextWalkConfig ctx base observations
  let mut calls ← selectedCalls ctx.proofs
  if calls.isEmpty then return (cfg, #[])
  let structural ← ctx.unselectedProofs.filterM fun h => do
    return (← refinementOf? (← displayedProposition h)).isSome
  let mut extra := #[]
  let mut known : ExprStructMap (Expr × Expr) := {}
  let mut seen : Std.HashSet ExprStructEq := {}
  repeat
    let mut equations := cfg.equations
    let before := extra.size
    let mut identified := #[]
    let evidence := extra.reverse ++ ctx.proofs ++ structural
    for eq in calls do
      if cfg.indexCalls.contains ⟨eq.call⟩ then continue
      let (lhs, steps) ← callAtInputs cfg eq.call
      -- In k x = f (first y u), the call with a computed argument is on
      -- the right. The checker needs k x = f y to use a proof of f y = z.
      let (rhs, more) ← if eq.value.isApp then callAtInputs cfg eq.value
        else pure (eq.value, #[])
      let (eq, key, value) ← do
        let some (call, value) ← computedEquation? { cfg with equations := {} } lhs rhs
          | pure (eq, lhs, rhs)
        if call.equal lhs then pure (eq, call, value)
        else pure (⟨eq.value, eq.call, ← mkEqSymm eq.proof⟩, call, value)
      if cfg.indexCalls.contains ⟨eq.call⟩ then continue
      let q ← mkEq key value
      if seen.contains ⟨q⟩ then continue
      let some h ← atInputs? eq key value (evidence ++ steps ++ more) | continue
      seen := seen.insert ⟨q⟩
      unless eq.call.equal key && eq.value.equal value do extra := (extra ++ steps ++ more).push h
      unless value.fvarId?.any cfg.refinements.contains do
        if let some alias ← returnedValue? key value h then
          extra := extra.push alias
      if let some (other, prev) := known[(⟨key⟩ : ExprStructEq)]? then
        if !other.equal value then
          let alias ← mkEqTrans (← mkEqSymm prev) h
          let checked ← checkInspectionProof (← mkEq other value) alias
          identified := identified ++ (← equalResults other value checked)
      else
        known := known.insert ⟨key⟩ (value, h)
        if (← inputForWalk cfg key).equal key then
          equations := equations.insert ⟨key⟩ value
    -- A result can itself be a call. For instance, g y = f x and g y = z
    -- also determine the result of f x. Only new equations are processed.
    unless identified.isEmpty do
      extra := extra ++ identified
      calls := calls ++ (← selectedCalls identified)
    if before == extra.size && equations.size == cfg.equations.size then break
    if before != extra.size then
      cfg ← contextWalkConfig { ctx with proofs := ctx.proofs ++ extra } base observations
    cfg := { cfg with equations }
  return (cfg, extra)

end
end SpytialLean
