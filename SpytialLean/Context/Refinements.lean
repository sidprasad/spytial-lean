module

public meta import SpytialLean.Context
public meta import SpytialLean.Relationalizer

/-!
# Structural information available to a walk

An equation can describe the structure of a local, or give the result of a call.
Only the former supplies a replacement. Both remain available to relevance.
-/

namespace SpytialLean

open Lean Meta

public meta section

/-- Recover the proposition in the vocabulary in which its proof was built.
    Preparation normalizes propositions for matching; a consumer should still call
    `x < y` by its source relation `lt`, rather than exposing its reduction to
    `Nat.le (Nat.succ x) y`. -/
def displayedProposition (fact : Expr) : MetaM Expr :=
  do instantiateMVars (← inferType fact)

/-- In an equation between calls, one side can compute to the result
    of the other. The order used to prevent simp loops has no bearing on
    which side computes. Keep the original application for its graph. -/
def computedEquation? (cfg : WalkConfig) (lhs rhs : Expr) : MetaM (Option (Expr × Expr)) := do
  unless (← equationCall? lhs).isSome && (← equationCall? rhs).isSome do return none
  let result? (e : Expr) : MetaM (Option Expr) := do
    let key ← if cfg.equations.isEmpty then pure e else Prod.fst <$> callAtInputs cfg e
    let result ← inputForWalk cfg key
    return if key.equal result then none else some result
  match ← result? lhs, ← result? rhs with
  | some value, none => return some (rhs, value)
  | none, some value => return some (lhs, value)
  | _, _ => return none

/-- An equality that supplies visible structure for a local variable. An
    equation involving a named application remains a relation instead. -/
def refinementOf? (proposition : Expr) : MetaM (Option (FVarId × Expr)) := do
  let some (_, lhs, rhs) := proposition.eq? | return none
  let pick (id : FVarId) (other : Expr) : MetaM (Option (FVarId × Expr)) := do
    -- Numeral notation can survive simp as an OfNat application. Reduce the actual
    -- instance so a concrete numeral refines the root just like a raw literal.
    let other ← if other.isAppOfArity ``OfNat.ofNat 3 then whnf other else pure other
    if other.containsFVar id then return none
    if (← graphSide? other).isSome then return none
    return some (id, other)
  match lhs, rhs with
  | .fvar id, _ => pick id rhs
  | _, .fvar id => pick id lhs
  | _, _ => return none

/-- Local definitions determine a variable even when no proposition states an
    equality. -/
private def definitionalRefinements : MetaM (Array (FVarId × Expr)) := do
  let mut refinements := #[]
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail then continue
    if let some value := declaration.value? then
      let value ← instantiateMVars value
      unless value.containsFVar declaration.fvarId do
        refinements := refinements.push (declaration.fvarId, value)
  return refinements

/-- Primitive values keep their informative value labels (`3`, `true`, ...)
    when a refinement determines them. Names instead label structured values,
    whose constructor label describes shape rather than contextual identity. -/
private def primitiveLabelTypes : List Name :=
  [``Nat, ``String, ``Bool, ``Char, ``Int, ``Float, ``UInt8, ``UInt16,
    ``UInt32, ``UInt64, ``USize]

def isPrimitiveLabelType (ty : Expr) : MetaM Bool := do
  return (← typeHead? ty).any primitiveLabelTypes.contains

private abbrev Aliases := Std.HashMap FVarId (Array FVarId)

/-- Group names connected by explicit variable equalities. Sharing a result or a
literal does not by itself make two variables aliases. -/
private def aliasClasses (aliases : Aliases) : Array (Array FVarId) := Id.run do
  let mut seen : Std.HashSet FVarId := {}
  let mut classes := #[]
  for (x, _) in aliases do
    if seen.contains x then continue
    let mut members := #[x]
    seen := seen.insert x
    for i in [:aliases.size] do
      let some y := members[i]? | break
      for z in aliases.getD y #[] do
        if seen.contains z then continue
        members := members.push z
        seen := seen.insert z
    classes := classes.push members
  return classes

/-- Prefer a local definition, then a description of the value, then a bare
variable. As with atom labels, the nearest declaration breaks ties. -/
private def representative (members : Array FVarId) (fixed values : Std.HashMap FVarId Expr) :
    MetaM FVarId := do
  let priority := fun (x : FVarId) =>
    if fixed.contains x then 0 else if values.contains x then 1 else 2
  let mut best := members[0]!
  for x in members do
    if priority x < priority best ||
        (priority x == priority best && (← x.getDecl).index > (← best.getDecl).index) then
      best := x
  return best

/-- Choose a finite description for the walk. The relevance rules still see
every equation, including the descriptions not chosen here. -/
def contextWalkConfig (context : InspectionContext) (baseConfig : WalkConfig)
    (observations : Array Expr) : MetaM WalkConfig := do
  let mut fixed := baseConfig.refinements
  for (id, value) in ← definitionalRefinements do
    unless fixed.contains id do fixed := fixed.insert id value
  let mut refinements := fixed
  let mut aliases : Aliases := {}
  let mut terms := collectFVars {} context.root
  -- Reduction is the same before and after relevance selection. In particular,
  -- an equation used to compute a value need not be about the resulting value.
  for fact in context.proofs ++ context.unselectedProofs do
    let p ← displayedProposition fact
    terms := collectFVars terms p
    let some (id, value) ← refinementOf? p | continue
    if let .fvar other := value then
      aliases := aliases.insert id ((aliases.getD id #[]).push other)
      aliases := aliases.insert other ((aliases.getD other #[]).push id)
    else if !fixed.contains id then
      -- Use a structural order when a single name has several descriptions.
      if refinements[id]?.all (Expr.lt value) then
        refinements := refinements.insert id value
  for members in aliasClasses aliases do
    let owner ← representative members fixed refinements
    for id in members do
      if id != owner && !fixed.contains id then
        refinements := refinements.insert id (mkFVar owner)
  -- Keep an index and its equality when a represented term's type depends on it.
  -- Substituting the index alone would leave that term at the old type.
  unless refinements.isEmpty do
    let mut indices : CollectFVars.State := {}
    for id in terms.fvarIds do
      indices := collectFVars indices (← id.getDecl).type
    for index in (← indices.addDependencies).fvarIds do
      if (← index.getDecl).value?.isNone then refinements := refinements.erase index
  let candidateRefinements := refinements
  for (variableId, _) in candidateRefinements.toArray do
    if refinementIsCyclic candidateRefinements variableId then
      refinements := refinements.erase variableId
  return { baseConfig with
    refinements := refinements
    functionGraphs := true
    observations := observations
    shareSymbolicValues := true }

end
end SpytialLean
