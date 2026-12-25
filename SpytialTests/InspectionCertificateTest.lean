module

import SpytialLean
meta import Lean.Util.CollectAxioms

open Lean Meta SpytialLean

namespace InspectionCertificateTest

private meta def checkAxioms (name : Name) : MetaM Unit := do
  let axioms ← collectAxioms name
  unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "unexpected axioms in {name}: {axioms}"

#eval show MetaM Unit from do
  for name in #[``Inspection.Certified.row, ``Inspection.Certified.atom_defined,
      ``Inspection.Certified.query, ``Inspection.Certified.query_from_root] do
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
  let value := mkApp2 (mkConst ``Inspection.Value.of [.one, .one]) (← inferType subject) subject
  unless (← isDefEq type.getAppArgs[0]! datum) && (← isDefEq type.getAppArgs[1]! value) do
    throwError "proof does not mention the emitted datum and requested subject"
  checkWithKernel proof
  withoutModifyingEnv do
    let closed ← mkLambdaFVars (← getLCtx).getFVars proof
    checkAxioms (← mkAuxLemma [] (← inferType closed) closed)

-- A vacuous interpretation would validate the same tuples. Check the actual predicate.
private def binary {α : Type} (r : α → α → Prop) : Inspection.Relation.{1} :=
  Inspection.Relation.arg.{1,1} fun x =>
    Inspection.Relation.arg.{1,1} fun y => Inspection.Relation.result (r x y)

private meta def checkMeaning (subject : Expr) (view : ContextView) (expected : Expr) :
    MetaM Unit := do
  let proof ← view.certify subject
  let interp := (← inferType proof).getAppArgs[2]!
  let id := toExpr view.data.relations[0]!.id
  let actual := mkApp2 (mkConst ``Inspection.Interpretation.holds [.one]) interp id
  unless ← isDefEq actual expected do
    throwError "wrong interpretation of {id}"

private meta def rejected (subject : Expr) (view : ContextView) : MetaM Unit := do
  if (← observing? (view.certify subject)).isSome then
    throwError "certified a corrupted inspection"

private meta def modifyRows (view : ContextView) (f : JsonTuple → JsonTuple) : ContextView :=
  { view with data.relations := view.data.relations.map fun r =>
      { r with tuples := r.tuples.map f } }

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
    -- Soundness allows fewer answers and several atoms with the same denotation.
    checked x { view with data.relations := view.data.relations.map fun r =>
      { r with tuples := r.tuples.take 1 } }
    let extra := { view.data.atoms[0]! with id := "extra" }
    checked x { view with
      data.atoms := view.data.atoms.push extra
      prov := view.prov.insert extra.id x }
    rejected z view
    rejected x (modifyRows view fun t => { t with atoms := t.atoms.reverse })
    rejected x (modifyRows view fun t => { t with atoms := t.atoms.set! 0 "missing" })
    rejected x (modifyRows view fun t => { t with types := #[] })
    rejected x { view with data.relations := view.data.relations.map fun r =>
      { r with types := #["other", "other"] } }
    rejected x { view with data.atoms := view.data.atoms.push view.data.atoms[0]! }
    rejected x { view with data.relations := view.data.relations.map fun r =>
      { r with id := "unknown" } }
    rejected x { view with evidence.terms := view.evidence.terms.push (z, view.inspection.root) }
    -- Names may change while IDs stay fixed.
    checked x { view with data.relations := view.data.relations.map fun r =>
      { r with name := "renamed" } }

#eval show MetaM Unit from do
  let nat := mkConst ``Nat
  withLocalDeclD `x nat fun x => do
  withLocalDeclD `y nat fun y => do
  withLocalDeclD `f (← mkArrow nat nat) fun f => do
  withLocalDeclD `h (← mkEq (mkApp f x) y) fun _ => do
    let view ← inspectTerm x
    checked x view
    let graph ← mkLambdaFVars #[x, y] (← mkEq (mkApp f x) y)
    checkMeaning x view (← mkAppM ``binary #[graph])
    rejected x (modifyRows view fun t => { t with atoms := t.atoms.reverse })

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
  let some (_, other) := view.evidence.terms.find? (·.1.equal b)
    | throwError "missing second projection"
  let changed := modifyRows view fun t =>
    if t.atoms.size == 2 then { t with atoms := t.atoms.set! 1 other } else t
  rejected subject changed

-- A field exposed by a proved equality and a contextual row must compose
-- through the very same ID. Certify the original subject after that refinement.
#eval show MetaM Unit from do
  let nat := mkConst ``Nat
  withLocalDeclD `p (← mkAppM ``Prod #[nat, nat]) fun p => do
  withLocalDeclD `x nat fun x => do
  withLocalDeclD `y nat fun y => do
  withLocalDeclD `z nat fun z => do
  withLocalDeclD `R (← mkArrow nat (← mkArrow nat (mkSort .zero))) fun r => do
  withLocalDeclD `h (← mkEq p (← mkAppM ``Prod.mk #[x, y])) fun _ => do
  withLocalDeclD `k (mkApp2 r y z) fun _ => do
    let view ← inspectTerm p
    let id ← headRelationId r #["Nat", "Nat"]
    let some field := view.data.relations.find? (·.id == fieldRelationId "Prod" "snd")
      | throwError "missing field"
    let some fact := view.data.relations.find? (·.id == id) | throwError "missing fact"
    let [parent, child] := field.tuples[0]!.atoms.toList | throwError "expected a binary field"
    unless parent == view.inspection.root && fact.tuples[0]!.atoms[0]! == child do
      throwError "the field and the proved relation do not join at the same atom"
    checked p view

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

-- Check the actual command and tactic boundaries.
public def offset (n x : Nat) := n + x

-- The default command can emit this data. Both captures use one relation ID.
#spytial 3 observing [offset 2, offset 4]

set_option spytial.certifyInspection true

/--
error: spytial: could not certify this inspection
conflicting interpretations of 'lean:head:["const","InspectionCertificateTest.offset","Nat","Nat"]'
-/
#guard_msgs in
#spytial 3 observing [offset 2, offset 4]

example (_x : Nat) : True := by
  fail_if_success spytial _x observing [offset 2, offset 4]
  fail_if_success spytial.datum _x observing [offset 2, offset 4]
  trivial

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

end InspectionCertificateTest
