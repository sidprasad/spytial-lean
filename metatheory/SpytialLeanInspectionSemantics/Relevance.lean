module

public import Init.Data.List.Lemmas

public section

/-!
# Which facts belong to the value I inspected?

We inspect one value. The root terms are the term we asked to inspect and
the symbolic parts we found in it. An eligible fact belongs if it mentions
one of these terms or shares a term with a fact that already belongs. A
group of facts that only refer to one another has no way in.

We ask this question about the facts proof search actually gave us. We can
answer it exactly even if the search stopped early. We decide which of
these facts get a row only after we've worked out which ones belong.
-/

namespace SpytialLean.Inspection

/-- [Spytial](../../SpytialLean/InContext.lean) gives us a proof, the data terms
it mentions, and whether it is eligible. A fact about a different recursive
value can be ineligible even if the two values share parts. -/
structure Candidate (Evidence : Type u) (Term : Type v) where
  proof : Evidence
  terms : List Term
  eligible : Bool

namespace Candidate

variable {E : Type u} {T : Type v} [BEq T]

/-- Compare the terms in two facts after expanding local aliases and known values. -/
def sharesTerm (seen next : List T) : Bool := next.any seen.contains

theorem sharesTerm_iff {seen next : List T} :
    sharesTerm seen next ↔ ∃ t ∈ next, ∃ s ∈ seen, t == s := by
  simp only [sharesTerm, List.any_eq_true, List.contains_iff_exists_mem_beq]

/-- A finite chain of eligible facts from the root. Only the terms in common
matter here. A term can occur in any argument of a relation. -/
inductive Connected (rootTerms : List T) (facts : List (Candidate E T)) :
    Candidate E T → Prop where
  | direct {f} (mem : f ∈ facts) (ok : f.eligible)
      (touch : sharesTerm rootTerms f.terms) : Connected rootTerms facts f
  | through {f g} (prev : Connected rootTerms facts f) (mem : g ∈ facts) (ok : g.eligible)
      (touch : sharesTerm f.terms g.terms) : Connected rootTerms facts g

private def touches (roots : List T) (f : Candidate E T) : Bool :=
  f.eligible && sharesTerm roots f.terms

private theorem smaller {facts : List (Candidate E T)} {roots : List T}
    (found : facts.filter (touches roots) ≠ []) :
    (facts.filter fun f => !touches roots f).length < facts.length := by
  obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ found
  obtain ⟨mem, hit⟩ := List.mem_filter.mp hf
  exact List.length_filter_lt_length_iff_exists.mpr ⟨f, mem, by simp [hit]⟩

/-- Each pass takes all facts that meet the current terms. A nonempty pass
strictly decreases the number of remaining facts. No search budget is needed. -/
private def reached (roots : List T) (facts : List (Candidate E T)) : List T :=
  let parts := facts.partition (touches roots)
  if _h : parts.1 = [] then roots
  else roots ++ reached (parts.1.flatMap Candidate.terms) parts.2
termination_by facts.length
decreasing_by
  simp only [parts, List.partition_eq_filter_filter] at _h ⊢
  exact smaller (facts := facts) (roots := roots) _h

variable {roots : List T} {facts : List (Candidate E T)} {f : Candidate E T}

private theorem shares_flatMap :
    sharesTerm (facts.flatMap Candidate.terms) f.terms ↔
      ∃ g ∈ facts, sharesTerm g.terms f.terms := by
  simp only [sharesTerm, List.contains_flatMap, List.any_eq_true]
  constructor
  · rintro ⟨t, mem, g, hg, found⟩
    exact ⟨g, hg, t, mem, found⟩
  · rintro ⟨g, hg, t, mem, found⟩
    exact ⟨t, mem, g, hg, found⟩

/-- We can remove the facts that mention the current terms and start again
from their terms. Every longer chain has to go through one of them. -/
private theorem step :
    Connected roots facts f ↔
      (f ∈ facts ∧ touches roots f) ∨
      Connected ((facts.filter (touches roots)).flatMap Candidate.terms)
        (facts.filter fun x => !touches roots x) f := by
  constructor
  · intro path
    induction path with
    | direct mem ok touch =>
      exact .inl ⟨mem, by simp [touches, ok, touch]⟩
    | @through a b _ mem ok touch ih =>
      by_cases hit : touches roots b
      · exact .inl ⟨mem, hit⟩
      right
      have left : b ∈ facts.filter (fun x => !touches roots x) :=
        List.mem_filter.mpr ⟨mem, by simp [hit]⟩
      rcases ih with ⟨before, first⟩ | more
      · exact .direct left ok (shares_flatMap.mpr
          ⟨a, List.mem_filter.mpr ⟨before, first⟩, touch⟩)
      · exact .through more left ok touch
  · rintro (⟨mem, hit⟩ | path)
    · simp only [touches, Bool.and_eq_true] at hit
      exact .direct mem hit.1 hit.2
    induction path with
    | direct mem ok touch =>
      obtain ⟨a, ha, link⟩ := shares_flatMap.mp touch
      obtain ⟨before, hit⟩ := List.mem_filter.mp ha
      simp only [touches, Bool.and_eq_true] at hit
      exact .through (.direct before hit.1 hit.2) (List.mem_filter.mp mem).1 ok link
    | through _ mem ok touch ih => exact .through ih (List.mem_filter.mp mem).1 ok touch

private theorem touches_append {more : List T} :
    touches (roots ++ more) f = (touches roots f || touches more f) := by
  rw [Bool.eq_iff_iff]
  simp only [touches, sharesTerm, List.any_eq_true, List.contains_append, Bool.or_eq_true,
    Bool.and_eq_true, and_or_left, exists_or]

private theorem reached_iff (roots : List T) (facts : List (Candidate E T))
    (f : Candidate E T) :
    f ∈ facts ∧ touches (reached roots facts) f ↔ Connected roots facts f := by
  rw [reached]
  simp only [List.partition_eq_filter_filter]
  by_cases empty : facts.filter (touches roots) = []
  · rw [dif_pos empty]
    refine ⟨fun hit => step.mpr (.inl hit), ?_⟩
    intro path
    induction path with
    | direct mem ok touch =>
      exact ⟨mem, by simp [touches, ok, touch]⟩
    | @through a _ _ _ _ _ ih =>
      have h : a ∈ facts.filter (touches roots) := List.mem_filter.mpr ih
      simp [empty] at h
  · rw [dif_neg empty, touches_append, step,
      ← reached_iff _ (facts.filter fun x => !touches roots x) f]
    simp only [Bool.or_eq_true, List.mem_filter, Bool.not_eq_true']
    cases touches roots f <;> simp [Function.comp_def]
termination_by facts.length
decreasing_by exact smaller (facts := facts) (roots := roots) empty

/-- Filter the original list so the order of discovery never changes the order of the proofs. -/
def select (rootTerms : List T) (facts : List (Candidate E T)) : List (Candidate E T) :=
  let terms := reached rootTerms facts
  facts.filter (touches terms)

/-- This is the selector used by an inspection in a Lean context. -/
theorem selected_iff {rootTerms : List T} :
    f ∈ select rootTerms facts ↔ Connected rootTerms facts f := by
  rw [select, List.mem_filter, reached_iff]

/-- To show that a fact stays out, we can give a whole group of facts that
stays out. Its eligible members miss all the root terms. Every eligible
fact that could connect them is in the group too. -/
theorem omitted_iff {rootTerms : List T} :
    f ∉ select rootTerms facts ↔
      ∃ outside : Candidate E T → Prop, outside f ∧
        ∀ g ∈ facts, g.eligible → outside g →
          ¬ sharesTerm rootTerms g.terms ∧
          ∀ h ∈ facts, h.eligible → sharesTerm h.terms g.terms → outside h := by
  rw [selected_iff]
  constructor
  · intro missing
    refine ⟨fun g => ¬ Connected rootTerms facts g, missing, ?_⟩
    intro g mem ok out
    exact ⟨fun hit => out (.direct mem ok hit),
      fun _ _ _ hit prev => out (.through prev mem ok hit)⟩
  · rintro ⟨outside, out, isolated⟩ path
    induction path with
    | direct mem ok touch => exact (isolated _ mem ok out).1 touch
    | through prev mem ok hit ih =>
      apply ih
      apply (isolated _ mem ok out).2 _ _ _ hit
      · cases prev <;> assumption
      · cases prev <;> assumption

/-- The proofs passed on to relationalization, in their original order. -/
def proofs (rootTerms : List T) (facts : List (Candidate E T)) : List E :=
  (select rootTerms facts).map Candidate.proof

theorem proof_iff {rootTerms : List T} {proof : E} :
    proof ∈ proofs rootTerms facts ↔
      ∃ g, Connected rootTerms facts g ∧ g.proof = proof := by
  simp only [proofs, List.mem_map, selected_iff]

end Candidate

/-- A fact can describe the value of a variable. Even if we could write
the equality as a row, we already used it to draw the value. -/
structure Fact (Row : Type v) where
  suppliesValue : Bool
  row? : Option Row

namespace Fact

variable {R : Type v}

/-- The rows contributed directly by facts. Computation and observations
can independently give us rows, including some of these same rows. -/
def rows (inputs : List (Fact R)) : List R :=
  inputs.filterMap fun f => if f.suppliesValue then none else f.row?

theorem row_iff {inputs : List (Fact R)} {row : R} :
    row ∈ rows inputs ↔ ∃ g ∈ inputs, g.suppliesValue = false ∧ g.row? = some row := by
  simp only [rows, List.mem_filterMap]
  apply exists_congr
  intro g
  cases g.suppliesValue <;> simp

/-- Which facts get a row when inspecting a value? Given the row descriptions
for the selected proofs, we need both a chain to the value and a row we can
draw. Intermediate facts in the chain needn't have rows of their own. -/
theorem rooted_row_iff {E : Type u} {T : Type w} [BEq T] {rootTerms : List T}
    {facts : List (Candidate E T)} {row : R} {describe : E → Fact R} :
    row ∈ rows ((Candidate.proofs rootTerms facts).map describe) ↔
      ∃ g, Candidate.Connected rootTerms facts g ∧
        (describe g.proof).suppliesValue = false ∧ (describe g.proof).row? = some row := by
  rw [row_iff]
  simp only [Candidate.proofs, List.map_map, List.mem_map, Candidate.selected_iff]
  constructor
  · rintro ⟨_, ⟨g, path, rfl⟩, claim⟩
    exact ⟨g, path, claim⟩
  · rintro ⟨g, path, claim⟩
    exact ⟨_, ⟨g, path, rfl⟩, claim⟩

end Fact

end SpytialLean.Inspection
