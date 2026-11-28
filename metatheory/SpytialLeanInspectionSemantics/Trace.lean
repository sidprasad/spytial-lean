module

public import SpytialLeanInspectionSemantics.InspectionResult

public section

/-! # Compatibility with the former name `Trace`

The result type and its definitions live in `InspectionResult`. This module also supports
existing proofs that import `Trace` or use its constructors, fields, and lemmas by name.
-/

namespace SpytialLean.Semantics

-- Keep the type abbreviation separate from the namespace of old lemmas so that dot notation
-- on a value annotated with `Trace` resolves to the fields of `InspectionResult`.
namespace FormerNames
@[deprecated InspectionResult (since := "2026-11-28")] abbrev Trace := @InspectionResult
end FormerNames

export FormerNames (Trace)

namespace InspectionResult

@[deprecated TuplesHoldInContext (since := "2026-11-28")] abbrev Sound := @TuplesHoldInContext
@[deprecated withoutOrigins (since := "2026-11-28")] abbrev erase := @withoutOrigins

end InspectionResult

namespace Trace

export InspectionResult (mk rec recOn casesOn noConfusion noConfusionType
  atoms tuples origins tuplesHaveOrigins tuplesUseAtoms
  empty ofAtom ofTuple union unions type_correct origin_ofTuple origin_union origin_union_self
  ContainedIn containedIn_union_left containedIn_union_right containedIn_unions_of_mem
  same_tuple_keeps_both_origins sound_ofAtom sound_ofTuple sound_union sound_unions Sound erase)

namespace mk
export InspectionResult.mk (inj injEq)
end mk

namespace ContainedIn
export InspectionResult.ContainedIn (mk rec recOn casesOn atoms tuples origins refl trans)
end ContainedIn

abbrev erase_containedIn := @InspectionResult.containedIn_withoutOrigins
abbrev erase_ofAtom := @InspectionResult.withoutOrigins_ofAtom
abbrev erase_ofTuple := @InspectionResult.withoutOrigins_ofTuple
abbrev erase_union := @InspectionResult.withoutOrigins_union
abbrev erase_union_self := @InspectionResult.withoutOrigins_union_self
abbrev sound_iff_erase := @InspectionResult.tuplesHold_iff_withoutOrigins

end Trace

abbrev Instance.tag := @Instance.withOrigin
abbrev Instance.erase_tag := @Instance.withoutOrigins_withOrigin
abbrev Instance.sound_tag := @Instance.sound_withOrigin
abbrev Semantics.structuralTrace := @Semantics.structuralResult
abbrev Semantics.structuralTrace_sound := @Semantics.structuralResult_tuples_hold
abbrev Semantics.erase_structuralTrace := @Semantics.withoutOrigins_structuralResult
abbrev Semantics.erase_structuralTrace_of_denotes :=
  @Semantics.withoutOrigins_structuralResult_of_denotes

end SpytialLean.Semantics
