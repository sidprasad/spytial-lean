module

public import SpytialLean
meta import Lean.Util.CollectAxioms

open Lean Meta SpytialLean

namespace InspectionCertificateTest

private meta def checkAxioms (name : Name) : MetaM Unit := do
  let axioms ← collectAxioms name
  unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "unexpected axioms in {name}: {axioms}"

#eval show MetaM Unit from do
  for name in #[``RelationalizerCore.Graph.project_finish,
      ``Inspection.coverage, ``Inspection.observation_inputs, ``Inspection.AtomId.lookup_eq,
      ``Inspection.AtomId.nodup_key, ``Inspection.Certified.row,
      ``Inspection.Certified.atom_defined] do
    checkAxioms name

private meta def inspectTerm (term : Expr) (observations predicates : Array Expr := #[]) :
    MetaM ContextView := do
  let (_, some view) ← inspectInContext term {} { simplify := true } observations predicates
    | throwError "no inspection"
  return view

private meta def checked (subject : Expr) (view : ContextView)
    (proof? : Option Expr := none) : MetaM Unit := do
  let proof ← match proof? with
    | some proof => pure proof
    | none => view.certify subject
  let type ← inferType proof
  unless type.isAppOfArity ``Inspection.Certified 3 do throwError "unexpected certificate type"
  let datum := toExpr (⟨view.inspection.root, view.data⟩ : RootedJsonDataInstance)
  let subjectType ← inferType subject
  let level := type.getAppFn.constLevels!.head!
  let value := mkApp2 (mkConst ``Inspection.Value.of [level, ← getLevel subjectType])
    subjectType subject
  unless (← isDefEq type.getAppArgs[0]! datum) && (← isDefEq type.getAppArgs[1]! value) do
    throwError "proof does not mention the emitted datum and requested subject"
  checkWithKernel proof
  let coverage ← view.certifyCoverage
  let claim ← inferType coverage
  unless claim.isAppOfArity ``Inspection.Covers 2 &&
      (← isDefEq claim.getAppArgs[0]! (toExpr view.data)) do
    throwError "coverage proof refers to another datum"
  checkWithKernel coverage
  withoutModifyingEnv do
    let closed ← mkLambdaFVars (← getLCtx).getFVars proof
    checkAxioms (← mkAuxLemma [] (← inferType closed) closed)

-- A vacuous interpretation would validate the same tuples. Check the actual predicate.
private def binary {α : Type} (r : α → α → Prop) : Inspection.Relation.{1} :=
  Inspection.Relation.arg.{1,1} fun x =>
    Inspection.Relation.arg.{1,1} fun y => Inspection.Relation.result (r x y)

private meta def checkMeaning (subject : Expr) (view : ContextView) (expected : Expr)
    (i : Nat := 0) : MetaM Unit := do
  let proof ← view.certify subject
  let interp := (← inferType proof).getAppArgs[2]!
  let id := toExpr view.data.relations[i]!.id
  let actual := mkApp2 (mkConst ``Inspection.Interpretation.holds [.one]) interp id
  unless ← isDefEq actual expected do
    throwError "wrong interpretation of {id}"

private meta def rejected (subject : Expr) (view : ContextView) : MetaM Unit := do
  if (← observing? (view.certify subject)).isSome then
    throwError "certified a corrupted inspection"

-- Losing an answer can leave the root and every remaining row sound.
private meta def incomplete (subject : Expr) (view : ContextView) : MetaM Unit := do
  discard <| view.certify subject
  withOptions (spytial.certifyInspection.set · true) do
    if (← observing? (view.projectForDisplay subject)).isSome then
      throwError "displayed an inspection with a missing answer"

private meta def changeRelations (view : ContextView) (f : JsonRelation → JsonRelation) :
    ContextView :=
  { view with output.relations := view.output.relations.map fun (r, ps) => (f r, ps) }

private meta def modifyRows (view : ContextView) (f : JsonTuple → JsonTuple) : ContextView :=
  changeRelations view fun r => { r with tuples := r.tuples.map f }

-- Even an undirected path of drawn edges is too strong a requirement.
-- The disjunction connects x to y for relevance. It gives no positive row.
-- The R facts about u and v share a relation name with the one about y.
#eval show MetaM Unit from do
  withLocalDeclD `α (mkSort .one) fun α => do
  withLocalDeclD `x α fun x => do
  withLocalDeclD `y α fun y => do
  withLocalDeclD `z α fun z => do
  withLocalDeclD `u α fun u => do
  withLocalDeclD `v α fun v => do
  withLocalDeclD `P (← mkArrow α (mkSort .zero)) fun p => do
  withLocalDeclD `R (← mkArrow α (← mkArrow α (mkSort .zero))) fun r => do
  withLocalDeclD `away (mkApp2 r u v) fun away => do
  withLocalDeclD `back (mkApp2 r v u) fun back => do
  withLocalDeclD `far (mkApp2 r z y) fun far => do
  withLocalDeclD `link (mkApp2 (mkConst ``Or) (mkApp p x) (mkApp p y)) fun link => do
    let (_, some view) ← inspectInContext x | throwError "no rooted view"
    unless view.context.proofs == #[far, link] do
      throwError "unexpected selection or order: {view.inspection.facts}"
    let #[relation] := view.data.relations | throwError "unexpected disjunct or missing fact"
    let #[row] := relation.tuples | throwError "the disconnected cycle got in"
    unless relation.name == "R" && !row.atoms.contains view.inspection.root do
      throwError "the root needn't occur in the only justified row"
    checked x view
    incomplete x { view with output.relations := [] }
    let (_, some full) ← inspectInContext x {} { rootOnly := false }
      | throwError "no unfiltered view"
    unless full.context.proofs == #[away, back, far, link] &&
        full.data.relations.size == 1 && full.data.relations[0]!.tuples.size == 3 do
      throwError "rootOnly := false lost a fact or asserted a disjunct"
    checked x full
    -- An inspection of a proof prepares evidence from the proof itself.
    let pair ← mkAppM ``And.intro #[far, away]
    let (_, some proof) ← inspectInContext pair | throwError "no proof view"
    unless proof.context.proofs.size == 2 && proof.data.relations.any
        (fun rel => rel.id == relation.id && rel.tuples.size == 2) do
      throwError "root filtering dropped a consequence of the inspected proof"
    checked pair proof

-- The original proofs remain in the context for every failure below.
#eval show MetaM Unit from do
  withLocalDeclD `α (mkSort .one) fun α => do
  withLocalDeclD `x α fun x => do
  withLocalDeclD `y α fun y => do
  withLocalDeclD `z α fun z => do
  withLocalDeclD `R (← mkArrow α (← mkArrow α (mkSort .zero))) fun r => do
  withLocalDeclD `h (mkApp2 r x y) fun _ => do
  withLocalDeclD `k (mkApp2 r y z) fun _ => do
  withLocalDeclD `j (mkApp2 r x z) fun _ => do
    let view ← inspectTerm x
    unless view.data.relations.size == 1 && view.data.relations[0]!.tuples.size == 3 do
      throwError "expected three rows, including two answers at the same input"
    checked x view
    checkMeaning x view (← mkAppM ``binary #[r])
    -- Selector data is unnecessary. Erasing the meanings instead leaves identical JSON
    -- and the very same proofs in scope, but there is no longer anything to certify.
    checked x { view with prov := {}, evidence.terms := #[] }
    let noTerms := { view with output.atoms := view.output.atoms.map (·.1, none) }
    let noRelations := { view with output.relations := view.output.relations.map (·.1, []) }
    for missing in [noTerms, noRelations] do
      unless toJson missing.data == toJson view.data do throwError "the projection changed"
      rejected x missing
    withLocalDeclD `S (← inferType r) fun s => do
      let other := Inspection.RelationMeaning.predicate s [.column, .column]
      let id := view.data.relations[0]!.id
      let foreign : Inspection.Declaration := ⟨id, other⟩
      rejected x { view with output.relations := view.output.relations.map fun (r, _) =>
        (r, [foreign]) }
      rejected x { view with output.relations := view.output.relations.map fun (r, ps) =>
        (r, foreign :: ps) }
    -- Soundness allows fewer answers and several atoms with the same denotation.
    incomplete x (changeRelations view fun r => { r with tuples := r.tuples.take 1 })
    let extra := { view.data.atoms[0]! with id := "extra" }
    let more := view.output.atoms ++ [(extra, some ⟨x, #[]⟩)]
    checked x { view with output.atoms := more }
    rejected z view
    rejected x (modifyRows view fun t => { t with atoms := t.atoms.reverse })
    rejected x (modifyRows view fun t => { t with atoms := t.atoms.set! 0 "missing" })
    rejected x (modifyRows view fun t => { t with types := #[] })
    rejected x (changeRelations view fun r => { r with types := #["other", "other"] })
    rejected x { view with output.atoms := view.output.atoms ++ view.output.atoms }
    rejected x (changeRelations view fun r => { r with id := "unknown" })
    rejected x { view with evidence.terms := view.evidence.terms.push (z, view.inspection.root) }
    -- Names may change while IDs stay fixed.
    checked x (changeRelations view fun r => { r with name := "renamed" })

-- The type of the second column varies with the first.
set_option spytial.certifyInspection true in
example (_n : Nat) (_x : Fin (_n + 1)) (R : (n : Nat) → Fin (n + 1) → Prop)
    (_h : R _n _x) : True := by
  spytial _n
  trivial

-- Only the local context at the call site may justify a row.
#eval show MetaM Unit from do
  let nat := mkConst ``Nat
  withLocalDeclD `x nat fun x => do
  withLocalDeclD `P (← mkArrow nat (mkSort .zero)) fun p => do
    let view ← withLocalDeclD `h (mkApp p x) fun _ => inspectTerm x
    rejected x view

-- Change a field target without changing its type, arity or any evidence.
#eval show MetaM Unit from do
  let a := toExpr (2 : Nat)
  let b := toExpr (7 : Nat)
  let subject ← mkAppM ``Prod.mk #[a, b]
  let view ← inspectTerm subject
  checked subject view
  incomplete subject { view with
    output.relations := view.output.relations.filter (·.1.id != fieldRelationId "Prod" "fst") }
  let some (_, other) := view.evidence.terms.find? (·.1.equal b)
    | throwError "missing second projection"
  let changed := modifyRows view fun t =>
    if t.atoms.size == 2 then { t with atoms := t.atoms.set! 1 other } else t
  rejected subject changed

-- Check the conclusion of a forward rule at the original input. Merely
-- certifying the result would also pass if preparation dropped the row.
#eval show MetaM Unit from do
  let nat := mkConst ``Nat
  let pred ← mkArrow nat (mkSort .zero)
  withLocalDeclD `x nat fun x => do
  withLocalDeclD `P pred fun p => do
  withLocalDeclD `Q pred fun q => do
  let sum ← mkAppM ``Nat.add #[toExpr (0 : Nat), x]
  withLocalDeclD `h (mkApp p sum) fun h => do
  let ruleType ← withLocalDeclD `n nat fun n => do
    mkForallFVars #[n] (← mkArrow (mkApp p n) (mkApp q n))
  withLocalDeclD `rule ruleType fun rule => do
    let (_, some view) ← inspectInContext x {} { simplify := true, hypotheses := #[rule] }
      | throwError "no inspection"
    let id ← headRelationId q #["Nat"]
    let some derived := view.data.relations.find? (·.id == id)
      | throwError "no derived relation"
    unless derived.tuples.any (·.atoms == #[view.inspection.root]) do
      throwError "missing the derived property of the original input"
    let proof ← view.certify x
    unless proof.containsFVar rule.fvarId! && proof.containsFVar h.fvarId! do
      throwError "the certificate must depend on the rule and the original hypothesis"
    checked x view (some proof)

-- No rows and no proofs to recover the predicate from.
#eval show MetaM Unit from do
  let nat := mkConst ``Nat
  withLocalDeclD `x nat fun x => do
  withLocalDeclD `R (← mkArrow nat (← mkArrow nat (mkSort .zero))) fun r => do
    let view ← inspectTerm x #[] #[r]
    unless view.data.relations.size == 1 && view.data.relations[0]!.tuples.isEmpty do
      throwError "expected one empty observed predicate"
    checked x view
    incomplete x { view with output.relations := [] }
    checkMeaning x view (← mkAppM ``binary #[r])

-- A stuck match can inspect terms of different types. Moving an argument to
-- the other position leaves the column types intact but changes the claim.
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `b (mkConst ``Bool) fun b => do
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let flag ← Lean.Elab.Term.exprToSyntax b
    let num ← Lean.Elab.Term.exprToSyntax n
    let stx ← `(match $flag:term, $num:term with | true, 0 => 0 | _, _ => 1)
    let term ← Lean.Elab.Term.elabTermEnsuringType stx (some (mkConst ``Nat))
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let term ← instantiateMVars term
    let view ← inspectExpr term
    let some r := view.data.relations.find? (·.name == "scrutinee")
      | throwError "missing scrutinees"
    let #[first, second] := r.tuples | throwError "expected two scrutinees"
    checkWithKernel (← view.certify term)
    let moved := { second with atoms := second.atoms.set! 1 first.atoms[1]! }
    let move (rel : JsonRelation) :=
      if rel.id == r.id then { rel with tuples := #[first, moved] } else rel
    let changed := { view with output.relations := view.output.relations.map (Prod.map move id) }
    if (← observing? (changed.certify term)).isSome then
      throwError "accepted a wrong scrutinee position"

public def offset (n x : Nat) := n + x

-- An argument already supplied stays fixed, even when it equals the observed input.
#eval show MetaM Unit from do
  let nat := mkConst ``Nat
  let subject := toExpr (2 : Nat)
  let observers ← #[2, 4].mapM fun n => do
    let arg ← mkFreshExprMVar (some nat)
    pure (mkApp2 (mkConst ``offset) (toExpr n) arg)
  let view ← inspectTerm subject observers
  let #[r, s] := view.data.relations | throwError "the two observations were merged"
  unless r.id != s.id && r.name == s.name do throwError "wrong observation IDs or names"
  unless r.tuples[0]!.atoms[1]! != s.tuples[0]!.atoms[1]! do
    throwError "one observation reused the other's answer"
  checked subject view
  incomplete subject { view with output.relations := view.output.relations.take 1 }
  let pair ← mkAppM ``Prod.mk #[subject, toExpr (3 : Nat)]
  let both ← inspectTerm pair #[observers[0]!]
  let some obs := both.data.relations.find? (·.name == r.name)
    | throwError "missing observation on pair"
  unless obs.tuples.size == 2 do throwError "expected one answer for each input"
  checked pair both
  incomplete pair (changeRelations both fun rel =>
    if rel.id == obs.id then { rel with tuples := rel.tuples.take 1 } else rel)
  rejected subject (modifyRows view fun t => { t with atoms := t.atoms.reverse })
  withLocalDeclD `x nat fun x => do
  withLocalDeclD `y nat fun y => do
    for (row, i) in view.data.relations.zipIdx do
      let #[tuple] := row.tuples | throwError "expected one answer per observation"
      let some (_, some value) := view.output.atoms.find? (·.1.id == tuple.atoms[1]!)
        | throwError "missing result"
      let n : Nat := if ← isDefEq value.term (toExpr (4 : Nat)) then 2 else 4
      let p ← mkEq (mkApp2 (mkConst ``offset) (toExpr n) x) y
      checkMeaning subject view (← mkAppM ``binary #[← mkLambdaFVars #[x, y] p]) i

-- Check the command and tactic boundaries, including function and predicate tables.
set_option spytial.certifyInspection true

#spytial 3 observing [offset 2, offset 4]

example (_x : Nat) : True := by
  spytial _x observing [offset 2, offset 4]
  trivial

private inductive Shape where
  | first (key : Nat)
  | second (key : Nat)

private abbrev State := Nat → Nat
private structure Holder where
  state : State

private structure Box (α β : Type) where
  call : α → β
  test : α → Prop

local instance : SpytialIdentity Shape := .asWritten
local instance : SpytialIdentity (Shape × Shape) := .asWritten
local instance : SpytialIdentity Holder := .asWritten
local instance : SpytialIdentity (Box Bool Nat) := .asWritten

private meta def pairField (view : ContextView) (name : String) : MetaM String := do
  let some field := view.data.relations.find? (·.id == fieldRelationId "Prod" name)
    | throwError "missing {name}"
  let some row := field.tuples.find? (·.atoms[0]! == view.inspection.root)
    | throwError "missing {name} at the root"
  return row.atoms[1]!

-- A field has a source variable even after we learn its value. The row
-- justified by the predicate must refer to the very atom reached by fst.
private meta def checkFieldFact (root : Expr) (view : ContextView) (predName : String) :
    MetaM String := do
  let some pred := view.data.relations.find? (·.name == predName)
    | throwError "lost the fact about the field"
  let id ← pairField view "fst"
  unless pred.tuples.size == 1 && pred.tuples[0]!.atoms == #[id] do
    throwError "the predicate and the field refer to different atoms"
  checked root view
  return id

#eval show MetaM Unit from do
  let nat := mkConst ``Nat
  let seven := mkRawNatLit 7
  let pred ← mkArrow nat (mkSort .zero)
  withLocalDeclD `x nat fun x => do
  withLocalDeclD `y nat fun y => do
  withLocalDeclD `z nat fun z => do
  withLocalDeclD `P pred fun p => do
  withLocalDeclD `Q pred fun q => do
  withLocalDeclD `px (mkApp p x) fun _ => do
  withLocalDeclD `qz (mkApp q z) fun _ => do
  withLocalDeclD `q7 (mkApp q seven) fun _ => do
  withLocalDeclD `hz (← mkEq z seven) fun _ => do
    let root ← mkAppM ``Prod.mk #[x, y]
    discard <| checkFieldFact root (← inspectTerm root) "P"
    withLocalDeclD `pair (← inferType root) fun pair => do
    withLocalDeclD `hp (← mkEq pair root) fun _ => do
      discard <| checkFieldFact pair (← inspectTerm pair) "P"
    for eq in [← mkEq x seven, ← mkEq seven x] do
      withLocalDeclD `hx eq fun _ => do
        for simplify in [false, true] do
          let (status, some view) ← inspectInContext root {} { simplify }
            | throwError "no inspection of the pair"
          let first ← checkFieldFact root view "P"
          unless view.data.atoms.any (fun a => a.id == first && a.label == "7") do
            throwError "lost the known field value"
          if status.truncated || view.context.proofs.size != 2 ||
              view.data.relations.any (·.name == "Q") then
            throwError "a shared numeral connected unrelated facts"
        for call in [mkApp2 (mkConst ``offset) (mkRawNatLit 1) x, mkApp (mkConst ``Nat.succ) x] do
          let combined ← mkAppM ``Prod.mk #[x, call]
          let view ← inspectTerm combined
          discard <| checkFieldFact combined view "P"
          let second ← pairField view "snd"
          unless view.data.atoms.any (fun a => a.id == second && a.label == "8") do
            throwError "the other field should still compute with the known value"
        -- A fact can also refer to the root by its value.
        let ctor := mkConst ``Shape.first
        withLocalDeclD `S (← mkArrow (mkConst ``Shape) (mkSort .zero)) fun s => do
        withLocalDeclD `hs (mkApp s (mkApp ctor seven)) fun _ => do
          let subject := mkApp ctor x
          let concrete ← inspectTerm subject
          let some fact := concrete.data.relations.find? (·.name == "S")
            | throwError "missing the fact about the refined root"
          unless fact.tuples[0]!.atoms == #[concrete.inspection.root] do
            throwError "the computed constructor got a second atom"
          checked subject concrete
        -- With structural identity the two equal parents share an atom.
        -- Both field variables must still contribute their own facts.
        let nested ← mkAppM ``Prod.mk #[← mkAppM ``Option.some #[z], ← mkAppM ``Option.some #[x]]
        let shared ← inspectTerm nested
        unless (← pairField shared "fst") == (← pairField shared "snd") do
          throwError "refining fields disabled structural sharing"
        for name in ["P", "Q"] do
          unless shared.data.relations.any (·.name == name) do
            throwError "lost {name} when two equal parents shared an atom"
        checked nested shared

-- Distinct variables can even have identical concrete shapes. Follow
-- the source of each field, preserving occurrence identity.
#eval show MetaM Unit from do
  let shape := mkConst ``Shape
  let same := mkApp (mkConst ``Shape.first) (mkRawNatLit 4)
  withLocalDeclD `x shape fun x => do
  withLocalDeclD `y shape fun y => do
  withLocalDeclD `P (← mkArrow shape (mkSort .zero)) fun p => do
  withLocalDeclD `hx (← mkEq x same) fun _ => do
  withLocalDeclD `hy (← mkEq y same) fun _ => do
  withLocalDeclD `px (mkApp p x) fun _ => do
    let root ← mkAppM ``Prod.mk #[x, y]
    let view ← inspectTerm root
    let first ← checkFieldFact root view "P"
    if (← pairField view "snd") == first ||
        (view.data.atoms.filter (·.type == "Shape")).size != 2 then
      throwError "wrong number of occurrences for the two refined variables"

#spytial (Shape.first 2, Shape.second 4)
#spytial (Holder.mk Nat.succ)
#spytial (Box.mk (fun b : Bool => if b then 1 else 0) (fun b => b = true))
#spytial (fun b : Bool => if b then 1 else 0)

private inductive Seen : Nat → Nat → Prop where
  | zero (x : Nat) : Seen 0 x

#spytial (some (some 3) : Option (Option Nat))
#spytial [[1, 2], [3]]
#spytial 3 observing [offset 2, Seen 0]
#spytial.proof True.intro

example (α : Type u) (β : Type v) (x : α) (y : β) (R : α → β → Prop) (_h : R x y) :
    True := by
  spytial (x, y)
  trivial

example (x y : Nat) (R : Nat → Nat → Prop) (_h : ∃ w, R x w ∧ R w y) : True := by
  spytial x
  trivial

-- A raw drawing remains available with checking off. With checking on, every display
-- boundary must reject it before printing any data or creating a widget.
public structure RawDrawing where
  value : Nat

public meta def drawRaw : CustomRelationalizer := fun _ _ => do
  let (id, s) := (← get).freshId
  set <| s.addAtom { id, type := "RawDrawing", label := "custom" }
  return id

spytial_relationalizer RawDrawing drawRaw

set_option spytial.certifyInspection false in
#spytial (RawDrawing.mk 1)

/--
error: spytial: could not certify this inspection
no Lean term for atom 'custom'
-/
#guard_msgs in
#spytial (RawDrawing.mk 1)

example : True := by
  fail_if_success spytial (RawDrawing.mk 1)
  fail_if_success spytial.datum (RawDrawing.mk 1)
  trivial

end InspectionCertificateTest
