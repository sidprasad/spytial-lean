module

public meta import SpytialLean.Context.Refinements
public meta import SpytialLean.Relevance

/-!
# Which way can an inspection follow a fact?

Classify each proposition once, before computing relevance. The argument of a
constructor is a field. A function's argument need not be a field of its result.
The distinction matters even when both facts are written as equations.
-/

namespace SpytialLean

open Lean Meta

public meta section

def negated? : Expr → Option Expr
  | .app (.const ``Not _) p | .forallE _ p (.const ``False _) _ => some p
  | .app (.app (.app (.const ``Ne us) ty) x) y => some (mkApp3 (mkConst ``Eq us) ty x y)
  | _ => none

/-- A constructed object is a whole in its own right. Scalars and enumeration
labels carry no structure for an inspection to follow. -/
private def isStructuredConstructor (e : Expr) : MetaM Bool := do
  let some ctor ← isConstructorApp? e | return false
  if ctor.numFields > 0 then return true
  let some shape ← TypeShape.ofInductive ctor.induct | return false
  return shape.ctors.any fun c => !c.fields.isEmpty

/-- Use the same description of a whole when testing inputs, classifying
equations, and looking up an atom. A field can itself have several names. -/
def constructedValue? (cfg : WalkConfig) (e : Expr) : MetaM (Option Expr) := do
  if ← isPrimitiveLabelType (← inferType e) then return none
  -- Compute fields before substituting local equations. Otherwise a proof
  -- used to compute a field can reconstruct the very input it came from
  -- and make unrelated facts about that input accessible.
  let original ← whnf e
  let e ← if ← isConstructorApp original then do
    let (key, _) ← callAtInputs { cfg with refinements := {}, equations := {} } original
    pure key
  else pure e
  let value ← whnf (substituteKnown cfg.refinements 8 e)
  unless ← isStructuredConstructor value do return none
  return some (← normalizeReferenceTerm value)

/-- Keep the name as well as the constructed value. An incidental closed scalar
can never connect two facts, even if two different locals have that value. -/
def insertDataTerm (cfg : WalkConfig) (root : Expr) (terms : Std.HashSet ExprStructEq)
    (term : Expr) : MetaM (Std.HashSet ExprStructEq) := do
  let mut terms := terms
  if term.hasFVar || term.hasMVar || term.equal root then terms := terms.insert ⟨term⟩
  if ← isConstructorApp term then
    if let some value ← constructedValue? cfg term then
      terms := (terms.insert ⟨term⟩).insert ⟨value⟩
  return terms

/-- The data accessible by inspecting a value, whether the programmer supplied
it or a fact did. Retain local names for fields. A computation gives access to
its result, even when some of its arguments disappear. -/
def termsFromValue (cfg : WalkConfig) (root value : Expr) (witnesses : WalkState) :
    MetaM (Std.HashSet ExprStructEq) := do
  let (_, state) ← (walkExpr { cfg with recordTerms := true } value).run witnesses
  let mut terms ← insertDataTerm cfg root {} value
  for (id, _) in state.fvarAtoms do terms := terms.insert ⟨mkFVar id⟩
  for (term, _) in state.observationTerms do
    terms ← insertDataTerm cfg root terms (← normalizeReferenceTerm term)
  for (_, term) in state.provenance do
    terms ← insertDataTerm cfg root terms (← normalizeReferenceTerm term)
  return terms

private structure ExpressionTerms where
  terms : Std.HashSet ExprStructEq := {}
  constructedInputs : Std.HashSet ExprStructEq := {}

/-- Follow the data in an expression. When a call takes a constructed value,
require that whole and stop there. Computing the argument may have discarded parts
of its source expression. For instance, the height of a rotated tree describes
the result of the rotation, without granting access to the old parent. -/
private partial def termsInExpression (cfg : WalkConfig) (root : Expr) (args : Array Expr)
    (asInput : Bool := false) : MetaM ExpressionTerms := do
  let rec visit (e : Expr) (input : Bool) : StateT ExpressionTerms MetaM Unit := do
    unless e.hasLooseBVars do
      let ty ← inferType e
      if ty.isSort then
        unless ← isProp e do return
      else
        if (← isProofArg e) || (← isClass? ty).isSome then return
        let terms ← insertDataTerm cfg root (← get).terms e
        modify fun s => { s with terms }
        if input then
          if let some value ← constructedValue? cfg e then
            let whole := ExprStructEq.mk value
            modify fun s => {
              terms := s.terms.insert whole
              constructedInputs := s.constructedInputs.insert whole }
            return
          -- A computed argument can be a variable, too. Follow its value
          -- without following arguments that disappeared.
          let value ← inputForWalk cfg e
          unless value.equal e do
            visit value false
            return
      unless e.isAppOfArity ``Eq 3 do
        if let some (_, arguments) ← graphSide? e then
          for arg in arguments do visit arg true
          return
    match e with
    | .forallE _ domain body _ => visit domain false; visit body false
    | .mdata _ body | .proj _ _ body => visit body input
    | _ => for arg in e.getAppArgs do visit arg false
  return (← (args.forM (visit · asInput)).run {}).2

/-- Use the same preallocated witnesses for the root and for each constructor
supplied by an equation. Reaching a constructed input is still a prerequisite. -/
def classifyFactWithWitnesses (cfg : WalkConfig) (root : Expr) (witnesses : WalkState)
    {K : Array Expr} (proof : {p // p ∈ K}) : MetaM (FactTerms K) := do
  let suppliedValue (value : Expr) : MetaM ExpressionTerms := do
    if ← isConstructorApp value then return { terms := ← termsFromValue cfg root value witnesses }
    termsInExpression cfg root #[value]
  let p ← normalizeReferenceTerm (← displayedProposition proof.val)
  let p ← do
    let some (_, lhs, rhs) := p.eq? | pure p
    let some (call, value) ← computedEquation? cfg lhs rhs | pure p
    mkEq call value
  let negation := negated? p
  let body := negation.getD p
  let args ← dataArgsOf body
  if let some (id, value) ← refinementOf? p then
    let fields ← suppliedValue value
    let descriptions ← insertDataTerm cfg root {⟨mkFVar id⟩} value
    return {
      proof, requiresAnyOf := descriptions.toArray,
      makesAccessible := fields.terms.insert ⟨mkFVar id⟩ }
  if let some (_, lhs, rhs) := p.eq? then
    let left := (← graphSide? lhs).isSome
    let right := (← graphSide? rhs).isSome
    if left != right then
      let (call, result) := if left then (lhs, rhs) else (rhs, lhs)
      let inputs ← termsInExpression cfg root #[call]
      let output ← suppliedValue result
      return {
        proof, requiresAnyOf := inputs.terms.toArray,
        requiresAllOf := (inputs.constructedInputs ∪ output.constructedInputs).toArray,
        makesAccessible := inputs.terms ∪ output.terms }
  if args.isEmpty then
    let mentions ← termsInExpression cfg root #[p]
    return { proof, requiresAnyOf := mentions.terms.toArray }
  -- Neither a negation nor a comparison of two constructors supplies a value.
  -- Any constructed arguments must already be accessible.
  let comparesConstructors := p.eq?.isSome && (← args.allM isConstructorApp)
  let inputsOnly := negation.isSome || comparesConstructors
  let data ← termsInExpression cfg root args (asInput := inputsOnly || body.eq?.isNone)
  return {
    proof, requiresAnyOf := data.terms.toArray,
    requiresAllOf := data.constructedInputs.toArray,
    makesAccessible := if inputsOnly then {} else data.terms }

/-- A structural equation can be entered from either whole, never just a field.
A function equation can be entered through the call or its inputs. A predicate
can be entered through any data argument. A negative fact may be relevant
without making any further term accessible. -/
def classifyFact (cfg : WalkConfig) (root : Expr) {K : Array Expr} (proof : {p // p ∈ K}) :
    MetaM (FactTerms K) :=
  classifyFactWithWitnesses cfg root {} proof

end
end SpytialLean
