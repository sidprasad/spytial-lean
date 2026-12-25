module

public meta import SpytialLean.InContext
public meta import SpytialLean.Reify
public import SpytialLean.InspectionCertificate

/-!
# Checking an actual inspection

Proof search can supply evidence. We still have to recover a Lean proposition from
the final row, using the same interpretation of each ID throughout the datum.
We check that proposition in the original context. In particular we never rerun
the walker to get an easier datum to certify.
-/

namespace SpytialLean

open Lean Meta

public meta register_option spytial.certifyInspection : Bool := {
  defValue := false
  descr := "kernel-check the root and every row of the emitted inspection"
}

namespace Inspection

meta section

private def pack (level : Level) (term : Expr) : MetaM Expr := do
  let type ← inferType term
  return mkApp2 (mkConst ``Value.of [level, ← getLevel type]) type term

private def prove (evidence : PredicateEvidence) (p : Expr) : MetaM Expr := do
  if let some (_, lhs, rhs) := p.eq? then
    if ← isDefEq lhs rhs then return ← mkEqRefl lhs
  if let some proof ← provePredicate? evidence p then return proof
  throwError "could not prove {p} using the retained evidence"

/-- Abstract the argument positions, including repeated occurrences, independently. -/
private def relation (level : Level) (types : List Expr) (body : Array Expr → MetaM Expr)
    (args : Array Expr := #[]) : MetaM Expr := do
  match types with
  | [] => return mkApp (mkConst ``Relation.result [level]) (← body args)
  | type :: types =>
    withLocalDeclD `x type fun x => do
      let rest ← relation level types body (args.push x)
      let arg := mkConst ``Relation.arg [level, ← getLevel type]
      return mkApp2 arg type (← mkLambdaFVars #[x] rest)

private abbrev Table := Std.HashMap String Expr

private def lookup (table : Table) (id : String) : MetaM Expr := do
  let some term := table[id]? | throwError "no interpretation for '{id}'"
  return term

private def record (table : Table) (id : String) (meaning : Expr) : MetaM Table := do
  if let some prior := table[id]? then
    unless ← isDefEq prior meaning do
      throwError "conflicting interpretations of '{id}'"
    return table
  return table.insert id meaning

/-- Keep the implicit parameters of the Lean head fixed. In a function graph the
last column is the result, so the proposition we must prove is an equality. -/
private def application (level : Level) (emitted : Array String) (table : Table) (app : Expr)
    (graph : Bool) (observed := false) : MetaM Table := do
  let positions ← if observed then do
    let some i ← observationArgumentIndex? app | pure #[]
    pure #[i]
  else dataArgumentIndexesOf app
  if positions.isEmpty then return table
  let original := app.getAppArgs
  let mut types ← positions.mapM fun i => inferType original[i]!
  if graph then types := types.push (← inferType app)
  let id ← headRelationId app.getAppFn (← types.mapM sigOfType)
  unless emitted.contains id do return table
  let meaning ← relation level types.toList fun args => do
    let mut terms := original
    for i in positions, x in args do terms := terms.set! i x
    let p := mkAppN app.getAppFn terms
    if graph then mkEq p args.back! else pure p
  record table id meaning

/-- A constructor ID can occur at several instantiations in the same datum.
Quantify over all its arguments, including the parameters. A field row also
identifies the selected argument with the reported child. -/
private def constructorRelation (level : Level) (ctor : Expr) (field? : Option Nat) :
    MetaM Expr := do
  forallTelescope (← inferType ctor) fun args owner => do
    let types ← field?.toList.mapM fun i => inferType args[i]!
    let mut body ← relation level (owner :: types) fun values => do
      let p ← mkEq values[0]! (mkAppN ctor args)
      let some i := field? | return p
      return mkAnd p (← mkEq args[i]! values[1]!)
    for x in args.reverse do
      let type ← inferType x
      let witness := mkConst ``Relation.witness [level, ← getLevel type]
      body := mkApp2 witness type (← mkLambdaFVars #[x] body)
    return body

private def constructorView? (term : Expr) :
    MetaM (Option (ConstructorVal × Expr × Array Expr)) := do
  let term ← whnf term
  let .const name _ := term.getAppFn | return none
  let some (.ctorInfo ci) := (← getEnv).find? name | return none
  let args := term.getAppArgs
  unless args.size == ci.numParams + ci.numFields do return none
  return some (ci, term.getAppFn, args)

private def structuralSymbols (level : Level) (view : LeanSelCtx) (atoms : Table) :
    MetaM Table := do
  let mut out : Table := {}
  let emitted := view.di.relations.map (·.id)
  for a in view.di.atoms do
    let term ← lookup atoms a.id
    let some (ci, ctor, _) ← constructorView? term | continue
    let type ← inferType term
    let id := constructorRelationId ci.name.toString
    if emitted.contains id then
      out ← record out id (← constructorRelation level ctor none)
    for i in [:ci.numFields] do
      let name := fieldRelName (shortName ci.name) (ctorDataBinderNames ci) i
      let key := fieldRelationId (← sigOfType type) name
      if emitted.contains key then
        out ← record out key (← constructorRelation level ctor (some (ci.numParams + i)))
  return out

private def symbols (level : Level) (view : LeanSelCtx) (atoms : Table)
    (observations predicates : Array Expr) : MetaM Table := do
  let emitted := view.di.relations.map (·.id)
  let mut out ← structuralSymbols level view atoms
  for proof in view.evidence.proofs do
    let p ← instantiateMVars (← inferType proof)
    let some shape ← propTupleShape? p | continue
    if let some (_, left, right) := p.eq? then
      if left.getAppFn.equal shape.head then
        out ← application level emitted out left true
        continue
      if right.getAppFn.equal shape.head then
        out ← application level emitted out right true
        continue
    out ← application level emitted out p false
  for (term, _) in view.evidence.terms do
    if (← graphSide? term).isSome then out ← application level emitted out term true
  let values ← view.di.atoms.mapM fun a => lookup atoms a.id
  for app in ← observationApplications observations values do
    out ← application level emitted out app true true
  for (predicate, index) in predicates.zipIdx do
    let domains := (← classifyLeanRel predicate).domains
    let id ← predicateObservationId predicate (← domains.mapM sigOfType) index
      (← predicateObservationName predicate)
    unless emitted.contains id do continue
    out ← record out id (← relation level domains.toList fun args => pure (mkAppN predicate args))
  return out

/-- An alias must denote the atom it shares. In particular identity keys alone do
not entitle us to substitute one Lean term for another. -/
private def representatives (view : LeanSelCtx) (evidence : PredicateEvidence) : MetaM Table := do
  let mut out := view.prov
  for (term, id) in view.evidence.terms do
    if let some prior := out[id]? then
      unless ← isDefEq term prior do
        discard <| prove evidence (← mkEq term prior)
    else
      out := out.insert id term
  return out

private def dictionary (type : Expr) (entries : Array (String × Expr)) : MetaM Expr := do
  let pairs ← entries.mapM fun (key, value) => mkAppM ``Prod.mk #[toExpr key, value]
  mkListLit (← mkAppM ``Prod #[mkConst ``String, type]) pairs.toList

/-- Consume the constructor witnesses, if any, then the columns in the order
they occur in the output. Only columns enter the list of interpreted values. -/
private def proveRow (level : Level) (evidence : PredicateEvidence) (meaning : Expr)
    (args : List Expr) : MetaM (Expr × Expr) := do
  let meaning := meaning.headBeta
  match args with
  | [] =>
    unless meaning.isAppOfArity ``Relation.result 1 do throwError "too few columns"
    let p := meaning.appArg!
    let proof ← if p.isAppOfArity ``And 2 then do
      mkAppM ``And.intro #[← prove evidence p.appFn!.appArg!, ← prove evidence p.appArg!]
    else prove evidence p
    let nil ← mkListLit (← mkAppM ``Option #[mkConst ``Value [level]]) []
    return (mkApp2 (mkConst ``Relation.result_intro [level]) p proof, nil)
  | x :: xs =>
    let witness := meaning.isAppOfArity ``Relation.witness 2
    unless witness || meaning.isAppOfArity ``Relation.arg 2 do throwError "too many columns"
    let type := meaning.appFn!.appArg!
    unless ← isDefEq type (← inferType x) do throwError "expected {type} at {x}"
    let rest := meaning.appArg!
    let (proof, tail) ← proveRow level evidence (mkApp rest x) xs
    if witness then
      let intro := mkConst ``Relation.witness_intro [level, ← getLevel type]
      return (mkApp5 intro type rest x tail proof, tail)
    let head ← mkSome (mkConst ``Value [level]) (← pack level x)
    return (mkApp5 (mkConst ``Relation.arg_intro [level, ← getLevel type]) type rest x tail proof,
      ← mkAppM ``List.cons #[head, tail])

private def every (proofs : Array Expr) : MetaM Expr :=
  mkAndIntroN (proofs.toList ++ [mkConst ``True.intro])

def check (subject : Expr) (d : RootedJsonDataInstance) (prov : Provenance)
    (retained : SelectorEvidence) (observations predicates : Array Expr) : MetaM Expr := do
  let view : LeanSelCtx := ⟨subject, d.data, prov, retained, d.root⟩
  let evidence ← preparePredicateEvidence view.evidence
  let atoms ← representatives view evidence
  let terms ← d.data.atoms.mapM fun a => lookup atoms a.id
  let mut level := Level.one
  for x in terms.push subject do
    level := mkLevelMax level (← getLevel (← inferType x))
  -- An observed predicate may have no rows and hence no atoms of its argument types.
  for p in predicates do
    for type in (← classifyLeanRel p).domains do
      level := mkLevelMax level (← getLevel type)
  level := level.normalize
  let relations ← symbols level view atoms observations predicates
  let values ← d.data.atoms.mapM fun a => do return (a.id, ← pack level (← lookup atoms a.id))
  let meanings ← d.data.relations.mapM fun r => do return (r.id, ← lookup relations r.id)
  let interp := mkApp2 (mkConst ``Interpretation.mk [level])
    (← dictionary (mkConst ``Value [level]) values)
    (← dictionary (mkConst ``Relation [level]) meanings)
  let datum := toExpr d
  let shape := mkApp2 (mkConst ``wellFormed [level]) datum interp
  unless ← isDefEqGuarded shape (mkConst ``Bool.true) do
    throwError "malformed atom or relation table, tuple signature, or root"
  let root ← lookup atoms d.root
  let same ← prove evidence (← mkEq root subject)
  let type ← inferType subject
  let rootProof := mkApp4 (mkConst ``Value.some_eq [level, ← getLevel type])
    type root subject same
  let rows ← d.data.relations.mapM fun r => do
    let meaning ← lookup relations r.id
    every (← r.tuples.mapM fun t => do
      let args ← t.atoms.toList.mapM (lookup atoms)
      let witnesses ← do
        if isConstructorId r.id || r.id.startsWith "lean:field:" then
          let x :: _ := args | throwError "missing owner"
          let some (_, _, fields) ← constructorView? x | throwError "no constructor for {x}"
          pure fields.toList
        else pure []
      return (← proveRow level evidence meaning (witnesses ++ args)).1)
  let input ← pack level subject
  let proof := mkApp6 (mkConst ``Certified.mk [level]) datum input interp
    (← mkEqRefl (mkConst ``Bool.true)) rootProof (← every rows)
  let claim := mkApp3 (mkConst ``Certified [level]) datum input interp
  checkInspectionProof claim proof

end

end Inspection

/-- Check this particular output in the caller's context. Any unrecognized
relation or unproved row fails the whole check. -/
public meta def certifyInspection (subject : Expr) (d : RootedJsonDataInstance)
    (prov : Provenance) (evidence : SelectorEvidence)
    (observations predicates : Array Expr := #[]) : MetaM Expr :=
  withoutModifyingState <| withNewMCtxDepth do
    try
      Inspection.check subject d prov evidence observations predicates
    catch ex =>
      throwError "spytial: could not certify this inspection\n{ex.toMessageData}"

/-- Return the Lean proof for a completed inspection in its original context. -/
public meta def ContextView.certify (view : ContextView) (subject : Expr)
    (observations predicates : Array Expr := #[]) : MetaM Expr :=
  certifyInspection subject ⟨view.inspection.root, view.data⟩ view.prov view.evidence
    observations predicates

end SpytialLean
