module

public import Lean

/-!
# Relevance

Terms are accessible and facts are relevant. To decide whether a fact is
relevant, ask which terms are already accessible. A relevant fact can itself
make more terms accessible. The programmer supplies one term. Its known
structure determines the initially accessible terms.
-/

namespace SpytialLean

open Lean

public meta section

/-- One fact, retaining the original proof in the finite collection K. -/
structure FactTerms (K : Array Expr) where
  proof : {p // p ∈ K}
  /-- At least one of these terms must be accessible. -/
  requiresAnyOf : Array ExprStructEq
  /-- Every one of these terms must also be accessible. -/
  requiresAllOf : Array ExprStructEq := #[]
  /-- A relevant fact makes these terms accessible. Some may already be accessible. -/
  makesAccessible : Std.HashSet ExprStructEq := {}

/-- The initially accessible terms and the facts available for this inspection. -/
structure ContextTerms (K : Array Expr) where
  roots : Std.HashSet ExprStructEq
  facts : Array (FactTerms K)

variable {K : Array Expr}

mutual
  /-- A term is accessible initially or through a relevant fact. -/
  inductive Accessible (t : ContextTerms K) : ExprStructEq → Prop where
    | root {x} (seed : t.roots.contains x) : Accessible t x
    | via {x f} (fact : Relevant t f) (added : f.makesAccessible.contains x) : Accessible t x

  /-- Relevance is inductive. A fact cannot justify its own prerequisites. -/
  inductive Relevant (t : ContextTerms K) : FactTerms K → Prop where
    | fact {f x} (mem : f ∈ t.facts) (source : x ∈ f.requiresAnyOf)
        (reached : Accessible t x) (required : ∀ y ∈ f.requiresAllOf, Accessible t y) : Relevant t f
end

namespace Relevance

def accessible (t : ContextTerms K) (known : List (FactTerms K)) (x : ExprStructEq) : Bool :=
  t.roots.contains x || known.any (·.makesAccessible.contains x)

def step (t : ContextTerms K) (known : List (FactTerms K)) : List (FactTerms K) :=
  let reached := accessible t known
  t.facts.toList.filter fun f => f.requiresAnyOf.any reached && f.requiresAllOf.all reached

/-- Reconsider every fact when new terms become accessible. Each growing round
adds at least one fact from K, so this needs no independent search budget. -/
def close (t : ContextTerms K) (known : List (FactTerms K)) : List (FactTerms K) :=
  let next := step t known
  if known.length < next.length then close t next else known
termination_by t.facts.size - known.length
decreasing_by
  have bound : (step t known).length ≤ t.facts.size := by
    unfold step
    rw [← Array.length_toList (xs := t.facts)]
    apply List.length_filter_le
  change t.facts.size - next.length < t.facts.size - known.length
  change next.length ≤ t.facts.size at bound
  omega

end Relevance

/-- The least collection of relevant facts, returned in the input's order. -/
def relevantFacts (t : ContextTerms K) : Array (FactTerms K) :=
  (Relevance.close t []).toArray

end
end SpytialLean
