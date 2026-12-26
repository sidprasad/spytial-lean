module

public import Lean

public section

namespace SpytialLean.Semantics

universe u v

/-- Worlds compatible with the assumptions at an inspection site. -/
abbrev Context (World : Type u) := World → Prop

/-- The meaning of a proposition in a world. -/
abbrev Fact (World : Type u) := World → Prop

@[expose] def Entails (context : Context World) (fact : Fact World) : Prop :=
  ∀ world, context world → fact world

end SpytialLean.Semantics
