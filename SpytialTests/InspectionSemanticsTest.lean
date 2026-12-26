module

import SpytialLeanInspectionSemantics
meta import SpytialLeanInspectionSemantics.Relevance
meta import Lean.Util.CollectAxioms

namespace SpytialLean.Semantics.InspectionTest

private abbrev L : Language Unit where
  Constructor := Empty
  result := Empty.elim
  binders := Empty.elim
  role := Empty.elim
  Op := Unit
  params _ := []
  opResult _ := ()
  Var _ := Nat

private def base : Signature Unit := ⟨Unit, fun _ => [()]⟩
private def sem : Semantics Unit L base (fun _ => True) where
  Carrier _ := Nat
  constructor c := nomatch c
  operation _ _ := 0
  var x _ _ := x
  holds _ _ _ := True

private def claim (n : Nat) : Proposition L base := .relation () (.cons (.var n) .nil)
private def snapshot : ContextEvidence sem Unit := ⟨id, [claim 0], true⟩
private def program : Program L := ⟨fun _ _ => none⟩
private def plan : InspectionPlan sem program snapshot (.var 0 : Term L ()) where
  exposures :=
    [⟨.var 0, .evaluation, .evaluation (Eval.var (program := program) (sort := ()) 0)⟩]
  tuples := [⟨claim 0, sem.relationTuple () (.cons (.var 0) .nil), List.Mem.head _, rfl⟩]

-- All these propositions hold everywhere. Only one was retained.
example (n : Nat) : (claim 0).fact sem = (claim (n+1)).fact sem ∧
    claim (n+1) ∉ snapshot.facts := by
  refine ⟨rfl, fun member => ?_⟩
  cases List.mem_singleton.mp member

-- A finite plan really can be complete for a truncated snapshot.
example : plan.Complete := by
  constructor
  · rintro ⟨v, src, h⟩
    cases h with
    | evaluation ev => cases ev; exact List.Mem.head _
    | proof known => cases List.mem_singleton.mp known
  · rintro ⟨q, t, known, decoded⟩
    obtain rfl := List.mem_singleton.mp known
    cases Option.some.inj decoded
    exact List.Mem.head _
  · simp

example : ¬ ({ plan with tuples := [] }).Complete := by
  intro complete
  have impossible := complete.tuples (plan.tuples.head (by decide))
  cases impossible

example : ¬ plan.Complete [⟨(), .nil⟩] := by
  intro complete
  have impossible := complete.observations ⟨⟨(), .nil⟩, _, .stuck .nil rfl⟩ (List.Mem.head _)
  cases impossible

end SpytialLean.Semantics.InspectionTest

namespace SpytialLean.Inspection.RelevanceTest

-- The only route to 2 goes through 1. The ineligible shortcut to 3
-- mustn't let the isolated cycle in, and we preserve order and multiplicity.
private def candidates : List (Candidate Nat Nat) :=
  [⟨2, [2, 1], true⟩, ⟨3, [0, 3], false⟩, ⟨4, [3, 4], true⟩,
   ⟨5, [4, 3], true⟩, ⟨1, [1, 0], true⟩, ⟨2, [2, 1], true⟩]

#guard Candidate.proofs [0] candidates == [2, 1, 2]
#guard Candidate.proofs [3] candidates == [4, 5]
#guard Candidate.proofs [] candidates == []
#guard Candidate.proofs [0, 4] candidates == [2, 4, 5, 1, 2]

-- Row selection comes last. A fact used to draw a value or without a
-- positive interpretation can still be a necessary link.
private def describe (proof : Nat) : Fact Nat :=
  ⟨proof == 1, if proof == 4 then none else some proof⟩

#guard Fact.rows ((Candidate.proofs [0] candidates).map describe) == [2, 2]
#guard Fact.rows ((Candidate.proofs [3] candidates).map describe) == [5]

end SpytialLean.Inspection.RelevanceTest

open SpytialLean.Semantics SpytialLean.Inspection in
#eval show Lean.MetaM Unit from do
  for name in #[``reported_tuple_holds_in_context, ``inspect_contains_every_observation,
      ``inspect_contains_every_exposure, ``inspect_contains_every_decoded_tuple,
      ``Candidate.selected_iff, ``Fact.rooted_row_iff] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected axiom in {name}: {axioms}"
