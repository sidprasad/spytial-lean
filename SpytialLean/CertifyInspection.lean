module

public meta import SpytialLean.InContext
public meta import SpytialLean.Reify
public import SpytialLean.InspectionCertificate
meta import SpytialLean.InspectionCertificate

/-!
# Checking an actual inspection

We check that each row says something true about the terms its atoms stand for.
The walker has already told us which function, predicate, constructor or field the
row describes. We need the context for proofs, never to guess the relation.
-/

namespace SpytialLean

open Lean Meta

public meta register_option spytial.certifyInspection : Bool := {
  defValue := false
  descr := "kernel-check the root, rows and coverage of the emitted inspection"
}

namespace Inspection

meta section

private def pack (level : Level) (term : Expr) : MetaM Expr := do
  let type ← inferType term
  return mkApp2 (mkConst ``Value.of [level, ← getLevel type]) type term

/-- A hypothesis can name an observation by the call we wrote, while its row uses
the computed result. Transport that hypothesis along the proved argument equalities. -/
private def transport? (evidence : PredicateEvidence) (p : Expr) : MetaM (Option Expr) := do
  for (fact, proof) in evidence.facts do
    unless fact.getAppFn.equal p.getAppFn && fact.getAppNumArgs == p.getAppNumArgs do continue
    let candidate ← observing? do
      let mut same ← mkEqRefl fact.getAppFn
      for x in fact.getAppArgs, y in p.getAppArgs do
        let eq ← if ← isDefEq x y then mkEqRefl x else do
          let some h ← provePredicate? evidence (← mkEq x y) | failure
          pure h
        same ← mkCongr same eq
      checkPredicateProof p (← mkEqMP same proof)
    if candidate.isSome then return candidate
  return none

private def prove (evidence : PredicateEvidence) (p : Expr) : MetaM Expr := do
  if let some (_, lhs, rhs) := p.eq? then
    if ← isDefEq lhs rhs then return ← mkEqRefl lhs
  if let some proof ← provePredicate? evidence p then return proof
  -- The inspection may have unfolded a local definition before using a hypothesis.
  let expanded ← zetaReduce p
  unless expanded.equal p do
    if let some proof ← provePredicate? evidence expanded then return proof
  if let some proof ← transport? evidence p then return proof
  -- A closed predicate can compute by its Decidable instance. Check the proof,
  -- even when the table itself was produced by compiled evaluation.
  unless p.hasFVar || p.hasMVar do
    if let some proof ← observing? (do checkPredicateProof p (← mkDecideProof p)) then
      return proof
  if p.isAppOf ``LE.le || p.isAppOf ``LT.lt then
    if let .proved proof ← proveArithmetic (evidence.facts.map Prod.snd) p then return proof
  throwError "could not prove {p} using the retained evidence"

private def column (level : Level) (type : Expr) (body : Expr → MetaM Expr) : MetaM Expr :=
  withLocalDeclD `x type fun x => do
    let rest ← body x
    let arg := mkConst ``Relation.arg [level, ← getLevel type]
    return mkApp2 arg type (← mkLambdaFVars #[x] rest)

/-- Bind the columns of a constructor, field or finite table. -/
private def relation (level : Level) (types : List Expr) (body : Array Expr → MetaM Expr)
    (args : Array Expr := #[]) : MetaM Expr := do
  match types with
  | [] => return mkApp (mkConst ``Relation.result [level]) (← body args)
  | type :: types =>
    column level type fun x => relation level types body (args.push x)

/-- Read the type of each argument after applying the earlier ones. In particular,
a later column can depend on the value of an earlier column in this same row. -/
private def application (level : Level) (fn : Expr) (args : List Argument) (graph : Bool) :
    MetaM Expr := do
  match args with
  | .fixed x :: rest => application level (mkApp fn x) rest graph
  | .column :: rest =>
    let .forallE _ type _ _ ← whnf (← inferType fn)
      | throwError "too many input columns for {fn}"
    column level type fun x => application level (mkApp fn x) rest graph
  | [] =>
    if graph then relation level [← inferType fn] fun xs => mkEq fn.headBeta xs[0]!
    else return mkApp (mkConst ``Relation.result [level]) fn.headBeta

/-- Constructor arguments supply the witnesses for both membership and field rows.
They include the type parameters, so a field can occur at several instantiations. -/
private def withConstructor (level : Level) (ctor : Expr)
    (body : Array Expr → Expr → MetaM Expr) : MetaM Expr := do
  forallTelescope (← inferType ctor) fun args owner => do
    let mut p ← body args owner
    for x in args.reverse do
      let type ← inferType x
      let witness := mkConst ``Relation.witness [level, ← getLevel type]
      p := mkApp2 witness type (← mkLambdaFVars #[x] p)
    return p

private def call (fn : Expr) (args : Array Expr) (function : Bool) : MetaM Expr := do
  if function then mkEq (mkAppN fn args.pop).headBeta args.back!
  else return (mkAppN fn args).headBeta

/-- Quote the meaning we saved when we drew the relation. There is no search for a
predicate with a matching name or a proposition that might have generated this row. -/
private def quoteMeaning (level : Level) : RelationMeaning → MetaM Expr
  | .predicate p args => application level p args false
  | .function f args => application level f args true
  | .constructor ctor =>
    withConstructor level ctor fun args owner =>
      relation level [owner] fun xs => mkEq xs[0]! (mkAppN ctor args)
  | .field ctor i =>
    withConstructor level ctor fun args owner => do
      relation level [owner, ← inferType args[i]!] fun xs => do
        return mkAnd (← mkEq xs[0]! (mkAppN ctor args)) (← mkEq args[i]! xs[1]!)
  | .scrutinee e i arg => do
    -- For a match that is stuck we know which term it inspects at each position.
    relation level [← inferType e, mkConst ``Nat, ← inferType arg] fun xs => do
      return mkAnd (← mkEq xs[0]! e)
        (mkAnd (← mkEq xs[1]! (toExpr i)) (← mkEq xs[2]! arg))
  | .table none owner types function =>
    relation level (owner :: types.toList) fun xs => call xs[0]! (xs.extract 1 xs.size) function
  | .table (some (ctor, i)) _ types function =>
    withConstructor level ctor fun args owner => do
      -- A field's domain may refer to the constructor parameters bound above.
      let arity := if function then types.size - 1 else types.size
      forallBoundedTelescope (← inferType args[i]!) (some arity) (whnfType := true)
          fun inputs range => do
        let domains ← inputs.mapM inferType
        let columns := if function then domains.push range else domains
        relation level (owner :: columns.toList) fun xs => do
          return mkAnd (← mkEq xs[0]! (mkAppN ctor args))
            (← call args[i]! (xs.extract 1 xs.size) function)

private def columnTypes : RelationMeaning → MetaM (Array Expr)
  | .predicate f _ | .function f _ => return #[← inferType f]
  | .table _ owner ds _ => return ds.push owner
  | .constructor _ | .field .. | .scrutinee .. => return #[]

/-- A field may occur on several constructors of one datatype. A matching
display label on two unrelated types is insufficient. -/
private def fieldName? : RelationMeaning → MetaM (Option (Name × String))
  | .field ctor i | .table (some (ctor, i)) .. => do
    let info ← getConstInfoCtor ctor.constName!
    let name := fieldRelName (shortName info.name) (ctorDataBinderNames info) (i - info.numParams)
    return some (info.induct, name)
  | _ => pure none

private def quoteRelation (level : Level) (r : JsonRelation) (entries : List Declaration) :
    MetaM Expr := do
  let first :: rest := entries | throwError "no Lean meaning for relation '{r.name}'"
  unless first.id == r.id do throwError "the ID of relation '{r.name}' changed"
  let mut p ← quoteMeaning level first.meaning
  for entry in rest do
    unless entry.id == r.id do throwError "the ID of relation '{r.name}' changed"
    let q ← quoteMeaning level entry.meaning
    if ← isDefEq p q then continue
    unless (first.meaning, entry.meaning) matches (.scrutinee .., .scrutinee ..) do
      let field ← fieldName? first.meaning
      unless field.isSome && field == (← fieldName? entry.meaning) do
        throwError "the rows of '{r.name}' refer to different Lean relations"
    p := mkApp2 (mkConst ``Relation.union [level]) q p
  return p

private abbrev Atoms := Std.HashMap String AtomMeaning

private def lookup (atoms : Atoms) (id : String) : MetaM AtomMeaning := do
  let some atom := atoms[id]? | throwError "no Lean term for atom '{id}'"
  return atom

private def quoteEntries (type meaning : Expr) (entries : List (Expr × Expr)) : MetaM Expr := do
  let pairs ← entries.mapM fun (key, value) => mkAppM ``Prod.mk #[key, value]
  mkListLit (← mkAppM ``Prod #[type, meaning]) pairs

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

private def proveTuple (level : Level) (evidence : PredicateEvidence)
    (args : List AtomMeaning) (p : Expr) : MetaM (Expr × Expr) := do
  match p with
  | .app (.app (.const ``Relation.union _) left) right =>
    if let some (proof, xs) ← observing? (proveTuple level evidence args left) then
      return (mkApp3 (mkConst ``Or.inl) (mkApp left xs) (mkApp right xs) proof, xs)
    let (proof, xs) ← proveTuple level evidence args right
    return (mkApp3 (mkConst ``Or.inr) (mkApp left xs) (mkApp right xs) proof, xs)
  | _ =>
    let witnesses ← do
      if p.isAppOfArity ``Relation.witness 2 then
        let owner :: _ := args | throwError "missing constructor"
        pure owner.arguments.toList
      else pure []
    proveRow level evidence p (witnesses ++ args.map (·.term))

private def every (proofs : Array Expr) : MetaM Expr :=
  mkAndIntroN (proofs.toList ++ [mkConst ``True.intro])

/-- Check the root and row proofs against the exact projection sent to the widget. -/
private def check (subject : Expr) (result : InspectionResult) :
    MetaM (RootedJsonDataInstance × Expr) := do
  let d := result.output
  let projected := d.project
  -- Give a short diagnostic before building the proof. The kernel checks this
  -- condition again by reduction when it checks Certified.mk below.
  unless validData projected do
    throwError "check the root, the atom and relation IDs, and the types of the columns"
  let evidence ← preparePredicateEvidence result.evidence
  let mut atoms : Atoms := {}
  let mut level ← getLevel (← inferType subject)
  for (a, term?) in d.atoms do
    let some atom := term? | throwError "no Lean term for atom '{a.label}'"
    atoms := atoms.insert a.id atom
    level := mkLevelMax level (← getLevel (← inferType atom.term))
  -- An empty relation may have no atoms of its argument types.
  for (_, declarations) in d.relations do
    for entry in declarations do
      for type in ← columnTypes entry.meaning do
        level := mkLevelMax level (← getLevel type)
  level := (mkLevelMax .one level).normalize

  -- Identity keys alone never justify substituting one Lean term for another.
  for (term, id) in result.evidence.terms do
    if let some atom := atoms[id]? then
      unless ← isDefEq term atom.term do
        discard <| prove evidence (← mkEq term atom.term)

  let values ← d.atoms.mapM fun (a, _) => do
    return (toExpr a, ← pack level (← lookup atoms a.id).term)
  let meanings ← d.relations.mapM fun (r, ds) => do
    return (r, ← quoteRelation level r ds)
  let value := mkConst ``Value [level]
  let rel := mkConst ``Relation [level]
  let output := mkApp5 (mkConst ``Datum.mk [level, level]) value rel (toExpr d.root)
    (← quoteEntries (mkConst ``JsonAtom) value values)
    (← quoteEntries (mkConst ``JsonRelation) rel (meanings.map fun (r, p) => (toExpr r, p)))
  let datum := toExpr projected
  let root := (← lookup atoms d.root).term
  let same ← prove evidence (← mkEq root subject)
  let type ← inferType subject
  let rootProof := mkApp4 (mkConst ``Value.some_eq [level, ← getLevel type])
    type root subject same
  let rows ← meanings.toArray.mapM fun (r, meaning) => do
    every (← r.tuples.mapM fun t => do
      let args ← t.atoms.toList.mapM (lookup atoms)
      try
        return (← proveTuple level evidence args meaning).1
      catch ex =>
        throwError "could not justify a row of '{r.name}'\n{ex.toMessageData}")
  let input ← pack level subject
  let proof := mkApp7 (mkConst ``Certified.mk [level]) datum input output
    (← mkEqRefl datum) (← mkEqRefl (mkConst ``Bool.true)) rootProof (← every rows)
  let claim := mkApp3 (mkConst ``Certified [level]) datum input output
  return (projected, ← checkInspectionProof claim proof)

end

end Inspection

private meta def InspectionResult.certifiedProjection (result : InspectionResult) (subject : Expr) :
    MetaM (RootedJsonDataInstance × Expr) :=
  withoutModifyingState <| withNewMCtxDepth do
    try
      Inspection.check subject result
    catch ex =>
      throwError "spytial: could not certify this inspection\n{ex.toMessageData}"

/-- Check the root and every row using the meanings recorded by this walk. -/
public meta def InspectionResult.certify (result : InspectionResult) (subject : Expr) :
    MetaM Expr := do
  return (← result.certifiedProjection subject).2

/-- Prove coverage for the inputs to this walk, independently of soundness. -/
public meta def InspectionResult.certifyCoverage (result : InspectionResult) : MetaM Expr := do
  let q := result.inputs
  unless q.check result.data do
    throwError "spytial: missing a field, fact or observation in the emitted datum"
  let inputs := mkApp4 (mkConst ``Inspection.Inputs.mk) (toExpr q.fields) (toExpr q.tables)
    (toExpr q.facts) (toExpr q.applications)
  let data := toExpr result.data
  let proof := mkApp3 (mkConst ``Inspection.coverage) data inputs (← mkEqRefl (mkConst ``true))
  checkInspectionProof (mkApp2 (mkConst ``Inspection.Covers) data inputs) proof

/-- All display commands use this projection. When checking is enabled we return
the very data whose root and rows the kernel checked in the original context. -/
public meta def InspectionResult.projectForDisplay (result : InspectionResult) (subject : Expr) :
    MetaM RootedJsonDataInstance := do
  if spytial.certifyInspection.get (← getOptions) then
    discard <| result.certifyCoverage
    return (← result.certifiedProjection subject).1
  return result.output.project

end SpytialLean
