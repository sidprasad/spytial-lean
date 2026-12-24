module

public import SpytialLean
public meta import Lean.Util.CollectAxioms

open SpytialLean
namespace ValueFragmentTest

public structure Entry where
  name : String
  count : Nat
  deriving SpytialIdentity, SpytialReify, FirstOrder, LosslessIdentity

-- A schema must keep the declared universe even when there is no value to infer it from.
public structure Tagged (α : Type u) where
  mark : PUnit.{u+1}
  payload : α
  deriving SpytialReify, FirstOrder

public structure Marker where
  mark : PUnit
  deriving SpytialReify, FirstOrder

example : FirstOrder (Tagged Marker) := inferInstance

-- Scoped constructor names can share a final component, even with identical fields.
public inductive Scoped where
  | a.mk (x : Nat)
  | b.mk (x : Nat)
  | «escaped.mk» (x : Nat)
  deriving SpytialReify, FirstOrder

set_option autoImplicit false in
public inductive Trivalent.{u} (α : Type u) where
  | tip (value : α)
  | tri (l m r : Trivalent α)
  deriving SpytialReify, FirstOrder

local instance : LosslessIdentity (Trivalent Scoped) := by spytial_lossless

example (t : Trivalent Scoped) : reify (Structural.relationalizeCandidate t) = .ok t :=
  FirstOrder.reconstruction t (LosslessIdentity.coherent t)

public inductive Tree (α : Type u) where
  | empty
  | branch (left : Tree α) (item : α) (right : Tree α)
  deriving SpytialReify, FirstOrder

local instance : LosslessIdentity (Tree Entry) := by spytial_lossless
local instance : LosslessIdentity (List (List Nat)) := by spytial_lossless

example (t : Tree Entry) : reify (Structural.relationalizeCandidate t) = .ok t :=
  FirstOrder.reconstruction t (LosslessIdentity.coherent t)

example (xss : List (List Nat)) : reify (Structural.relationalizeCandidate xss) = .ok xss :=
  FirstOrder.reconstruction xss (LosslessIdentity.coherent xss)

open ValueFragment in
example (x : Entry) : HasType (.ctor "ValueFragmentTest.Entry.mk" [.string x.name, .nat x.count])
    (FirstOrder.schema (α := Entry)) :=
  ⟨StructuralExposure.nodeOf x, by
    cases x
    exact .ctor (fs := [("name", some .string), ("count", some .nat)]) rfl
      (.cons (by simp) (.string _) (.cons (by simp) (.nat _) .nil))⟩

private def sample := [Entry.mk "a" 7, Entry.mk "a" 7]
private def datum := Structural.relationalizeCandidate sample

#guard datum.data.atoms.size == 6
private def expected (d : RootedJsonDataInstance) : Bool :=
  match ValueFragment.reify (FirstOrder.schema (α := List Entry)) d with
  | .ok (.ctor "List.cons" [.ctor "ValueFragmentTest.Entry.mk" [.string "a", .nat 7],
      .ctor "List.cons" [.ctor "ValueFragmentTest.Entry.mk" [.string "a", .nat 7],
        .ctor "List.nil" []]]) => true
  | _ => false

#guard expected datum
#guard expected { datum with data.atoms := datum.data.atoms.map fun a =>
  if a.type == "Nat" || a.type == "String" then a else { a with label := "x" } }
#guard !expected { datum with data.relations := #[] }

section
open ValueFragment

-- No Lean instances or facts about an output datum enter this proof.
private def chain : Ty := .data "Chain"
  [("Chain.stop", []), ("Chain.link", [("item", some .nat), ("next", none)])]

example (i : Nat) :
    ∃ n, Typing chain (.ctor "Chain.link" [.nat i, .ctor "Chain.stop" []]) n ∧
      ValueFragment.reify chain (RelationalizerCore.walk (StructuralEncoding.Node.asWritten n)) =
        .ok (.ctor "Chain.link" [.nat i, .ctor "Chain.stop" []]) := by
  apply HasType.reconstructible
  exact accepts_iff.mp (by simp [chain, accepts, acceptsArgs, List.lookup])

-- The source check uses only declarations and values, including the order of constructor arguments.
private def listNat := FirstOrder.schema (α := List Nat)
#guard accepts listNat (.ctor "List.cons" [.nat 3, .ctor "List.nil" []])
#guard !accepts listNat (.ctor "List.cons" [.string "3", .ctor "List.nil" []])
#guard !accepts listNat (.ctor "List.cons" [.nat 3])
#guard !accepts listNat (.ctor "List.cons" [.ctor "List.nil" [], .nat 3])
#guard !accepts listNat (.ctor "Other.nil" [])
#guard !accepts .nat (.string "3")
#guard !accepts (.data "Bad" [("Bad.mk", [("x", some .nat), ("x", some .nat)])])
  (.ctor "Bad.mk" [.nat 1, .nat 2])

-- Two field names can lead to the same child. Repeating one name in the schema would
-- silently read the first component twice, even when the second component differs.
private def pair := FirstOrder.schema (α := Nat × Nat)
private def repeated : Ty := .data "Prod" [("Prod.mk", [("fst", some .nat), ("fst", some .nat)])]
private def shared := Structural.relationalizeCandidate (7, 7)

#guard shared.data.atoms.size == 2
#guard (ValueFragment.reify pair shared).isOk
-- The two paths can share the child. Each needs exactly two levels of recursion.
#guard !(readAt shared.data 1 pair shared.root).isOk
#guard (readAt shared.data 2 pair shared.root).isOk
#guard (readAt shared.data 12 pair shared.root).isOk
#guard !(ValueFragment.reify repeated shared).isOk
#guard !(ValueFragment.reify repeated (Structural.relationalizeCandidate (7, 8))).isOk
#guard !(ValueFragment.reify (.data "List"
  [("List.cons", [("head", some repeated), ("tail", none)]), ("List.nil", [])])
    (Structural.relationalizeCandidate [(7, 8)])).isOk

example {v : Value} (h : ValueFragment.reify pair shared = .ok v) : HasType v pair :=
  hasType_iff_reifiable.mpr ⟨shared, h⟩

-- Structures with a proof field have separate reification rules.
example : True := by
  fail_if_success have : FirstOrder (Fin 4) := inferInstance
  trivial
end

#eval show Lean.MetaM Unit from do
  for name in #[``ValueFragment.accepts_iff, ``ValueFragment.reconstruction,
      ``ValueFragment.Typing.read_iff, ``ValueFragment.readAt_iff,
      ``ValueFragment.Typing.readAt_iff_depth, ``StructuralEncoding.Node.representsAt_iff_depth,
      ``ValueFragment.reify_iff, ``ValueFragment.hasType_iff_reifiable,
      ``ValueFragment.HasType.reconstructible, ``FirstOrder.reconstruction] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected axiom in {name}: {axioms}"

end ValueFragmentTest
