import SpytialLean

/-!
# Why a secret guard changes the proof of noninterference

A command relates initial and final stores. An observer sees only the low bit.
Two runs of a conditional may take different branches when the guard reads the high bit.
Even if each branch separately satisfies noninterference, which theorem relates the
output of one branch to the output of the other?

This isolates the high-guard case of Tobias Nipkow's Isabelle/HOL
[Sec_Typing.noninterference](https://isabelle.in.tum.de/library/HOL/HOL-IMP/Sec_Typing.html).
We assume confinement of each branch directly and work with two bits and arbitrary
execution relations. All claims compare terminating runs.
-/

namespace InformationFlow

structure Store where
  low : Bool
  high : Bool

abbrev Command := Store → Store → Prop

def LowEq (s t : Store) : Prop := s.low = t.low

def Noninterfering (p : Command) : Prop :=
  ∀ ⦃s t s' t'⦄, LowEq s t → p s s' → p t t' → LowEq s' t'

/-- A command run under a secret guard must preserve the public bit. -/
def Confined (p : Command) : Prop := ∀ ⦃s s'⦄, p s s' → LowEq s s'

def secretIf (p q : Command) : Command := fun s u =>
  (s.high = true ∧ p s u) ∨ (s.high = false ∧ q s u)

/-- Two different commands can run in the two columns. The dashed edges record low agreement. -/
theorem across_branches {p q : Command} (hp : Confined p) (hq : Confined q)
    {s t s' t' : Store} (inputs : LowEq s t) (left : p s s') (right : q t t') :
    LowEq s' t' := by
  -- Only input agreement is drawn. Neither command has two runs to compare.
  spytial s with [
    orientation p + q directlyBelow,
    orientation LowEq - (p + q) + ~p.LowEq.q directlyRight,
    edgeStyle LowEq (lineStyle "#00796b" dashed)
  ] titled "Different branches"
  have first : LowEq s s' := hp left
  have second : LowEq t t' := hq right
  -- Read the path from s' to t'. The left agreement must be used backwards.
  spytial s with [
    orientation p + q directlyBelow,
    orientation LowEq - (p + q) + ~p.LowEq.q directlyRight,
    edgeStyle LowEq (lineStyle "#00796b" dashed)
  ] titled "After confinement"
  exact Eq.trans (Eq.symm first) (Eq.trans inputs second)

theorem noninterference {p q : Command} (hp : Confined p) (hq : Confined q) :
    Noninterfering (secretIf p q) := by
  intro s t s' t' inputs left right
  rcases left with ⟨_, l⟩ | ⟨_, l⟩ <;> rcases right with ⟨_, r⟩ | ⟨_, r⟩
  · exact across_branches hp hp inputs l r
  · exact across_branches hp hq inputs l r
  · exact across_branches hq hp inputs l r
  · exact across_branches hq hq inputs l r

/-! ## Control

Each branch writes a public constant. Choosing between the two constants leaks the secret.
-/

def write (b : Bool) : Command := fun s u => u = { s with low := b }

theorem write_noninterfering (b : Bool) : Noninterfering (write b) := by
  intro s t s' t' _ left right
  rw [show s' = _ from left, show t' = _ from right]
  rfl

theorem leak : ¬ Noninterfering (secretIf (write true) (write false)) := by
  intro secure
  have agree := secure (s := ⟨false, true⟩) (t := ⟨false, false⟩)
    (s' := ⟨true, true⟩) (t' := ⟨false, false⟩) rfl (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩)
  exact Bool.noConfusion agree

end InformationFlow
