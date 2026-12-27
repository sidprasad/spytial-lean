module

public meta import SpytialLean
import all ProofWidgets.Demos.Venn

/-!
# Set inclusion with ProofWidgets and Spytial

The first proof is the example from `ProofWidgets.Demos.Venn`. Place the
cursor on `spytial R` and shift-click the three hypotheses for the
ProofWidgets panel. Spytial starts at R and follows the connected facts.

An arrow records a proved inclusion. The box for a set groups its label
with the subsets reachable by following arrows backwards. Thus R is inside
U even though there is no direct arrow from R to U. Separate boxes say
nothing about disjointness, and nesting does not imply proper inclusion.
-/

open SpytialLean ProofWidgets

namespace VennProofWidgets

-- Order only pairs with no reverse path, since A ⊆ B and B ⊆ A can both hold.
example {R S T U : Set Nat} :
    S ⊆ U → T ⊆ U → R ⊆ S → R ⊆ U := by
  with_panel_widgets [VennDisplay]
    intro h₁ h₂ h₃
    spytial R with [
      group *~Subset region noLabels,
      orientation Subset - ~^Subset above,
      atomStyle (borderStyle "#155e75" 2) (fillStyle "#ecfeff")
    ]
    exact fun n h => h |> h₃ |> h₁

-- Select h in the first panel, then h₁ and h₂ after obtain. The stock
-- presenter recognizes top-level inclusions. Spytial can already draw the
-- two arrows through one unnamed witness at the first inspection.
example {A B : Set Nat} (h : ∃ M, A ⊆ M ∧ M ⊆ B) : A ⊆ B := by
  with_panel_widgets [VennDisplay]
    spytial A with [
      group *~Subset region noLabels,
      orientation Subset - ~^Subset above,
      atomStyle (borderStyle "#155e75" 2) (fillStyle "#ecfeff")
    ]
    obtain ⟨M, h₁, h₂⟩ := h
    spytial A with [
      group *~Subset region noLabels,
      orientation Subset - ~^Subset above,
      atomStyle (borderStyle "#155e75" 2) (fillStyle "#ecfeff")
    ]
    exact fun n hn => hn |> h₁ |> h₂

-- A witness is available, but neither alternative follows on its own.
-- There is no Subset relation to lay out until the proof splits on the disjunction.
example {A B : Set Nat} (h : ∃ M, A ⊆ M ∨ M ⊆ B) :
    (∃ M, A ⊆ M) ∨ (∃ M, M ⊆ B) := by
  with_panel_widgets [VennDisplay]
    spytial A with [atomStyle (borderStyle "#155e75" 2) (fillStyle "#ecfeff")]
    obtain ⟨M, hM | hM⟩ := h
    · exact .inl ⟨M, hM⟩
    · exact .inr ⟨M, hM⟩

-- Repeating the binder name does not supply a common intermediate set.
-- Inspect both endpoints so that relevance retains both connected components.
set_option spytial.identity.auto false in
example {A B : Set Nat} (h₁ : ∃ M, A ⊆ M) (h₂ : ∃ M, M ⊆ B) :
    ∃ S T, A ⊆ S ∧ T ⊆ B := by
  spytial (A, B) with [hideAtom Prod, orientation Subset above]
  obtain ⟨S, hS⟩ := h₁
  obtain ⟨T, hT⟩ := h₂
  exact ⟨S, T, hS, hT⟩

end VennProofWidgets
