import SpytialLean

/-!
# Which square supplies the next lift?

The elementwise version of mathlib's `CategoryTheory.Limits.pasteHorizIsPullback`
([v4.33.0](https://github.com/leanprover-community/mathlib4/blob/v4.33.0/Mathlib/CategoryTheory/Limits/Shapes/Pullback/Pasting.lean#L91-L105)).
Here the objects are types and the maps are functions. Each inspection starts at `x₃`.
The arrows are applications of those functions to elements in the proof.
-/

open SpytialLean

namespace PullbackDemo

/-- A square commutes and each compatible pair has a unique preimage. -/
structure IsPullback {X X' Y Y' : Type} (f : X → X') (i : X → Y) (j : X' → Y')
    (g : Y → Y') : Prop where
  comm : ∀ x, j (f x) = g (i x)
  lift : ∀ x' y, j x' = g y → ∃ x, f x = x' ∧ i x = y
  ext : ∀ {x x'}, f x = f x' → i x = i x' → x = x'

/-- Pasting two pullback squares along their common vertical map gives a pullback. -/
theorem pasteHoriz {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Type}
    {f₁ : X₁ → X₂} {f₂ : X₂ → X₃} {i₁ : X₁ → Y₁} {i₂ : X₂ → Y₂} {i₃ : X₃ → Y₃}
    {g₁ : Y₁ → Y₂} {g₂ : Y₂ → Y₃}
    (left : IsPullback f₁ i₁ i₂ g₁) (right : IsPullback f₂ i₂ i₃ g₂) :
    IsPullback (f₂ ∘ f₁) i₁ i₃ (g₂ ∘ g₁) := by
  constructor
  · intro x
    simp only [Function.comp_apply, right.comm, left.comm]
  · intro x₃ y₁ outer
    let y₂ := g₁ y₁
    let y₃ := g₂ y₂
    change i₃ x₃ = y₃ at outer

    -- Both routes end at y₃. The right square can lift x₃ and y₂ together.
    spytial x₃ with [
      orientation g₁ + g₂ right, align g₁ + g₂ horizontal,
      orientation i₃ below, align i₃ vertical
    ]
    obtain ⟨x₂, hx₂, hy₂⟩ := right.lift x₃ y₂ outer

    -- The new edge i₂ ends at g₁ y₁. Its proof hy₂ is exactly what the left lift needs.
    spytial x₃ with [
      orientation f₂ + g₁ + g₂ right, align f₂ + g₁ + g₂ horizontal,
      orientation i₂ + i₃ below, align i₂ + i₃ vertical
    ]
    obtain ⟨x₁, hx₁, hy₁⟩ := left.lift x₂ y₁ hy₂

    -- Follow the top row from x₁ to x₃ to read off the composite equation.
    spytial x₃ with [
      orientation f₁ + f₂ + g₁ + g₂ right, align f₁ + f₂ + g₁ + g₂ horizontal,
      orientation i₁ + i₂ + i₃ below, align i₁ + i₂ + i₃ vertical
    ]
    exact ⟨x₁, (congrArg f₂ hx₁).trans hx₂, hy₁⟩
  · intro a b hf hi
    apply left.ext _ hi
    apply right.ext hf
    rw [left.comm, left.comm, hi]

end PullbackDemo
