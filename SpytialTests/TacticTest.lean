import SpytialLean

open SpytialLean

/-! # Tactic-position smoke tests

Command coverage proves nothing about the tactics: `#spytial`* atoms tokenize
via the symbol path (`#` cannot begin an identifier), while the tactics are
subject to identifier lexing — see `spytialProofKw`. These tests elaborate
every tactic surface headlessly; a parse or elaboration failure fails the
build. -/

open Lean Elab Tactic in
/-- Show tuples by label, along with empty relations and isolated atoms. These
    fixtures use distinct labels and a single column signature per relation. -/
local elab "show_datum_rows " site:tactic : tactic => do
  let (_, messages) ← withCapturedMessages (evalTactic site)
  let [message] := messages | throwErrorAt site "expected one datum, got {messages.map (·.data)}"
  unless message.severity == .information do throwErrorAt site message.data
  let json ← ofExcept (Json.parse (← message.data.toString))
  let data : JsonDataInstance ← ofExcept (fromJson? json)
  let mut rows := []
  let mut referenced : Std.HashSet String := {}
  for relation in data.relations do
    if relation.tuples.isEmpty then rows := s!"{relation.name} (empty)" :: rows
    for tuple in relation.tuples do
      let atoms ← tuple.atoms.mapM fun id => do
        let some atom := data.atoms.find? (·.id == id) | throwErrorAt site "missing atom {id}"
        return atom
      unless tuple.types == relation.types && tuple.types == atoms.map (·.type) do
        throwErrorAt site "wrong types in {relation.name}"
      for id in tuple.atoms do referenced := referenced.insert id
      let args := ", ".intercalate (atoms.map (·.label)).toList
      rows := s!"{relation.name}({args})" :: rows
  for atom in data.atoms do
    unless referenced.contains atom.id do rows := s!"{atom.label} : {atom.type} (isolated)" :: rows
  logInfo ("\n".intercalate rows.mergeSort)

inductive TEven : Nat → Prop where
  | zero : TEven 0
  | add_two : TEven n → TEven (n + 2)

theorem teven_four : TEven 4 := .add_two (.add_two .zero)

-- data tactic on a global
example : True := by
  spytial [1, 2, 3]
  trivial

-- data tactic on a local hypothesis (widget payloads don't count as
-- references, so the unused-variable linter would fire spuriously)
set_option linter.unusedVariables false in
example (xs : List Nat) : True := by
  spytial xs
  trivial

-- data tactic with an inline spec
example : True := by
  spytial [1, 2, 3] with [hideAtom Nat]
  trivial

-- proof tactic on a global
example : True := by
  spytial.proof teven_four
  trivial

-- proof tactic on a local hypothesis
set_option linter.unusedVariables false in
example (h : TEven 4) : True := by
  spytial.proof h
  trivial

-- proof tactic with an inline spec
example : True := by
  spytial.proof teven_four with [hideAtom Nat]
  trivial

-- the tactics see hypotheses introduced by earlier tactics (withMainContext)
set_option linter.unusedVariables false in
example : ∀ n : Nat, True := by
  intro n
  spytial n
  trivial

set_option linter.unusedVariables false in
example : ∀ h : TEven 4, True := by
  intro h
  spytial.proof h
  trivial

-- context knowledge: an equation refines the subject in place
set_option linter.unusedVariables false in
example (xs : List Nat) (h : xs = [1]) : True := by
  spytial xs
  trivial

-- context knowledge after intro
set_option linter.unusedVariables false in
example : ∀ a b : Nat, a < b → True := by
  intro a b h
  spytial a
  trivial

-- ops elaborate against the merged scope: subject type plus positive fact
-- vocabulary
set_option linter.unusedVariables false in
example (a b : Nat) (h : a < b) : True := by
  spytial a with [edgeStyle lt (lineStyle "blue")]
  trivial

-- ∧ splits: both halves draw
set_option linter.unusedVariables false in
example (a b : Nat) (h : a < b ∧ b < a) : True := by
  spytial a
  trivial

-- `fyi` supplies a proved rule: symmetry proves the reverse arrow
set_option linter.unusedVariables false in
example {α : Type} (R : α → α → Prop) (x y : α)
    (h : R x y) (hs : ∀ a b, R a b → R b a) : True := by
  spytial x fyi [hs]
  trivial

set_option linter.unusedVariables false in
example {α : Type} (R : α → α → Prop) (x y : α)
    (h : R x y) (hs : ∀ a b, R a b → R b a) : True := by
  spytial.datum x fyi [hs]
  trivial

-- disjunctions are accepted but deliberately contribute no knowledge
set_option linter.unusedVariables false in
example (n : Nat) (h : n = 1 ∨ n = 2) (h2 : n ≠ 1) : True := by
  spytial n
  trivial

-- existentials: the witness is a hole
set_option linter.unusedVariables false in
example {R : Nat → Nat → Prop} (a : Nat) (h : ∃ b, R a b) : True := by
  spytial a
  trivial

-- Both exclusions last one inspection. The explicitly supplied h is also excluded.
set_option linter.unusedVariables false in
/--
info: {"relations": [], "atoms": [{"type": "Nat", "label": "x", "id": "atom_0"}]}
---
warning: spytial: inconsistent context; no datum produced
-/
#guard_msgs in
example (x : Nat) (h : x = 7) (bad : False) : x = 7 := by
  spytial.datum x nvm [bad, h] fyi [h]
  spytial.datum x
  exact h

-- Excluding one source still admits the same fact from another local declaration.
set_option linter.unusedVariables false in
/-- warning: spytial: inconsistent context; see the inspection for conflicts and counterfactuals -/
#guard_msgs in
example (x : Nat) (h other : False) : False := by
  spytial x nvm [h]
  exact other

-- Exclusion also takes precedence for a forward rule with implicit parameters.
set_option linter.unusedVariables false in
/-- warning: spytial: inconsistent context; see the inspection for conflicts and counterfactuals -/
#guard_msgs in
example (x : Nat) (P : Nat → Prop) (hx : P x) (step : ∀ {n}, P n → False) : False := by
  spytial x fyi [step] nvm [step]
  spytial x fyi [step]
  exact step hx

/-- error: 'nvm' expects the name of a local declaration -/
#guard_msgs in
example (x : Nat) : True := by
  spytial x nvm [Nat.zero]
  trivial

set_option linter.unusedVariables false in
example (xs : List Nat) (h : ∃ y, xs = [y, y]) : True := by
  spytial xs
  trivial

-- observations apply named data functions over the represented active domain
set_option linter.unusedVariables false in
/-- info: measure(x, ¿x?) -/
#guard_msgs in
example (measure : Nat → Nat) (x : Nat) : True := by
  show_datum_rows spytial.datum x observing [measure]
  trivial

def twice (x : Nat) : Nat := x * 2

-- Arithmetic around an observation is drawn inside one value's label. The
-- named heads around it (`lt`, `twice`) still enter the checked selector scope.
set_option linter.unusedVariables false in
example (a b : Nat) (h : twice a < 2 * twice b + 1) : True := by
  spytial a observing [twice] with [
    edgeStyle lt (lineStyle "blue"),
    edgeStyle twice (lineStyle "red")
  ]
  trivial

/--
info: {"relations":
 [{"types": ["Nat", "Nat"],
   "tuples": [{"types": ["Nat", "Nat"], "atoms": ["atom_0", "atom_1"]}],
   "name": "twice",
   "id": "lean:head:[\"const\",\"twice\",\"Nat\",\"Nat\"]"}],
 "atoms":
 [{"type": "Nat", "label": "3", "id": "atom_0"},
  {"type": "Nat", "label": "6", "id": "atom_1"}]}
-/
#guard_msgs in
#spytial.datum 3 observing [twice]

universe u v

inductive ObservationBox (α : Type u) (β : α → Type v) : Type (max u v) where
  | mk

def observationBox : ObservationBox String (fun _ => Nat) := .mk

def dependentMeasure {α : Type u} {β : α → Type v} (_ : ObservationBox α β) : Nat := 1

/- Observation templates are instantiated independently for each value, so
   dependent implicit parameters and universe levels are inferred from that value. -/
/--
info: {"relations":
 [{"types": ["ObservationBox"],
   "tuples": [{"types": ["ObservationBox"], "atoms": ["atom_0"]}],
   "name": "ObservationBox_mk",
   "id": "lean:ctor:ObservationBox.mk"},
  {"types": ["ObservationBox", "Nat"],
   "tuples":
   [{"types": ["ObservationBox", "Nat"], "atoms": ["atom_0", "atom_1"]}],
   "name": "dependentMeasure",
   "id":
   "lean:head:[\"const\",\"dependentMeasure\",\"ObservationBox\",\"Nat\"]"}],
 "atoms":
 [{"type": "ObservationBox", "label": "mk", "id": "atom_0"},
  {"type": "Nat", "label": "1", "id": "atom_1"}]}
-/
#guard_msgs in
#spytial.datum observationBox observing [dependentMeasure]

#spytial 3 observing [twice] with [attribute twice]

-- The observer's domain, not the selected root's type, determines where it
-- applies. `twice` observes the Nat inside this pair without having to accept
-- the pair itself.
set_option linter.unusedVariables false in
example (n : Nat) (flag : Bool) : True := by
  spytial (n, flag) observing [twice]
  trivial

-- Only the requested observation enters the layout vocabulary, not the
-- arithmetic used to implement it. This also checks observing inside a def.
def observedNext (n : Nat) : Nat := n + 1

run_elab
  Lean.Meta.withLocalDeclD `n (Lean.mkConst ``Nat) fun _ => do
    let .ok op := Lean.Parser.runParserCategory (← Lean.getEnv) `spytial_op "attribute observedNext"
      | throwError "could not parse observation layout"
    discard <| spytialPayloadProps (Lean.mkIdent `n)
      (some #[⟨op⟩]) {} #[Lean.mkIdent ``observedNext]

def inspectNext (n : Nat) : Nat := by
  spytial n observing [observedNext] with [attribute observedNext]
  exact n + 1

-- `let`/`have` can retain assigned type and universe metavariables in the local
-- context. Both observation certificates and predicate certificates must instantiate
-- those declarations before kernel checking. Neither path may warn or reject the proof.
#guard_msgs in
example (n : Nat) : observedNext (observedNext n) = n + 2 := by
  let next := observedNext n
  have hnext : next = n + 1 := rfl
  have htwice : observedNext next = n + 2 := by simp only [hnext, observedNext]
  spytial next observing [observedNext] with [
    attribute observedNext,
    atomStyle lean (fun value : Nat => observedNext value = n + 2) (fillStyle "green")
  ]
  exact htwice

/-- info: twice(3, 6) -/
#guard_msgs in
example : True := by
  show_datum_rows spytial.datum 3 observing [twice]
  trivial

-- observation relations are available to the ordinary use-site specification
set_option linter.unusedVariables false in
example (measure : Nat → Nat) (x : Nat) : True := by
  spytial x observing [measure] with [attribute measure]
  trivial

set_option linter.unusedVariables false in
example {R : Nat → Nat → Prop} (measure : Nat → Nat) (x y : Nat)
    (h : R x y) (symmetric : ∀ a b, R a b → R b a) : True := by
  spytial x observing [measure] fyi [symmetric] with [attribute measure]
  trivial

-- Predicates contribute proved tuples over existing atoms in both entry points.
set_option linter.unusedVariables false in
#guard_msgs in
example (P : Nat → Prop) (x : Nat) (hx : P x) : True := by
  spytial x observing [P]
  trivial

def Positive (x : Nat) : Prop := 0 < x

#guard_msgs in
#spytial 3 observing [Positive]

inductive Observation.IsZero : Nat → Prop where
  | zero : Observation.IsZero 0

-- Introducing a fact adds a tuple to the same qualified relation used by the layout.
example (x : Nat) : Observation.IsZero x → Observation.IsZero x := by
  spytial x observing [Observation.IsZero] with [hideField «Observation.IsZero»]
  intro hx
  spytial x observing [Observation.IsZero] with [hideField «Observation.IsZero»]
  exact hx

-- ordinary negative or unsupported knowledge is silent
set_option linter.unusedVariables false in
example (n : Nat) (h : n ≠ 0) : True := by
  spytial n
  trivial

-- the caller can supply an explicit context preparation forward rule
set_option linter.unusedVariables false in
example {α : Type} (R : α → α → Prop) (x y : α)
    (h : R x y) (symmetric : ∀ a b, R a b → R b a) : True := by
  spytial x fyi [symmetric]
  trivial

set_option linter.unusedVariables false in
example {α : Type} (R : α → α → Prop) (x y : α)
    (h : R x y) (symmetric : ∀ a b, R a b → R b a) : True := by
  spytial x fyi [symmetric] with [edgeStyle R (lineStyle "blue")]
  trivial

-- all three clauses in order
set_option linter.unusedVariables false in
example {R : Nat → Nat → Prop} (measure : Nat → Nat) (x y : Nat)
    (h : R x y) (symmetric : ∀ a b, R a b → R b a) : True := by
  spytial x observing [measure] fyi [symmetric] with [attribute measure]
  trivial

-- datum tactic, with and without an explicit rule
set_option linter.unusedVariables false in
example (a b : Nat) (h : a < b) : True := by
  spytial.datum a
  trivial

set_option linter.unusedVariables false in
example {α : Type} (R : α → α → Prop) (x y : α)
    (h : R x y) (symmetric : ∀ a b, R a b → R b a) : True := by
  spytial.datum x fyi [symmetric]
  trivial

-- a use-site `with [...]` can splice the type's attached spec
structure SpliceBox where
  contents : Nat

spytial_spec SpliceBox [hideAtom Nat]

set_option linter.unusedVariables false in
example (b : SpliceBox) : True := by
  spytial b with [..]
  trivial

-- `fyi` rejects a term that proves nothing
set_option linter.unusedVariables false in
/--
error: 'fyi' expects a hypothesis: a proof of a Prop-typed statement, but this term has type Nat
-/
#guard_msgs in
example (x n : Nat) (h : x < n) : True := by
  spytial.datum x fyi [n]
  trivial

-- a witness occurring inside the refined subject keeps the existential binder `¿y?`
set_option linter.unusedVariables false in
/--
info: {"relations":
 [{"types": ["List"],
   "tuples": [{"types": ["List"], "atoms": ["atom_4"]}],
   "name": "List_nil",
   "id": "lean:ctor:List.nil"},
  {"types": ["List", "List"],
   "tuples": [{"types": ["List", "List"], "atoms": ["atom_1", "atom_2"]}],
   "name": "=",
   "id": "lean:head:[\"const\",\"Eq\",\"List\",\"List\"]"},
  {"types": ["List", "List"],
   "tuples":
   [{"types": ["List", "List"], "atoms": ["atom_3", "atom_4"]},
    {"types": ["List", "List"], "atoms": ["atom_2", "atom_3"]}],
   "name": "tail",
   "id": "lean:field:List:tail"},
  {"types": ["List", "Nat"],
   "tuples":
   [{"types": ["List", "Nat"], "atoms": ["atom_2", "atom_0"]},
    {"types": ["List", "Nat"], "atoms": ["atom_3", "atom_0"]}],
   "name": "head",
   "id": "lean:field:List:head"},
  {"types": ["List"],
   "tuples":
   [{"types": ["List"], "atoms": ["atom_2"]},
    {"types": ["List"], "atoms": ["atom_3"]}],
   "name": "List_cons",
   "id": "lean:ctor:List.cons"}],
 "atoms":
 [{"type": "Nat", "label": "¿y?", "id": "atom_0"},
  {"type": "List", "label": "xs", "id": "atom_1"},
  {"type": "List", "label": "cons", "id": "atom_2"},
  {"type": "List", "label": "cons", "id": "atom_3"},
  {"type": "List", "label": "nil", "id": "atom_4"}]}
-/
#guard_msgs in
example (xs : List Nat) (h : ∃ y, xs = [y, y]) : True := by
  spytial.datum xs
  trivial

-- witness binders remain meaningful while anonymous results use neutral labels
set_option linter.unusedVariables false in
/--
info: Reach(¿x?)
edge(s, ¿u?)
next(s, ¿x?)
-/
#guard_msgs in
example {α : Type} (edge : α → α → Prop) (Reach : α → Prop) (next : α → α) (s : α)
    (route : ∃ u, edge s u) (h : Reach (next s)) : True := by
  show_datum_rows spytial.datum s
  trivial

structure ArgumentGraph (V : Type u) where
  Adj : V → V → Prop

inductive ArgumentWalk {V : Type u} (G : ArgumentGraph V) : V → V → Type u where
  | nil (v : V) : ArgumentWalk G v v

opaque ArgumentWalk.bypass {V : Type u} {G : ArgumentGraph V} {u v : V}
    (p : ArgumentWalk G u v) : ArgumentWalk G u v := p

inductive ArgumentWalk.IsPath {V : Type u} {G : ArgumentGraph V} {u v : V} :
    ArgumentWalk G u v → Prop where
  | intro (p : ArgumentWalk G u v) : p.IsPath

/- Parameters determined by the explicit walk's type are elaboration plumbing,
   not separate columns of either the function graph or its result predicate. -/
set_option linter.unusedVariables false in
/--
info: IsPath(¿x?)
bypass(p, ¿x?)
-/
#guard_msgs in
example {V : Type u} {G : ArgumentGraph V} {u v : V} (p : ArgumentWalk G u v)
    (h : (ArgumentWalk.bypass p).IsPath) : True := by
  show_datum_rows spytial.datum p
  trivial

/- A projection's structure argument is semantic ownership, not elaboration
   plumbing: dropping `G` would merge edges belonging to distinct graphs. -/
set_option linter.unusedVariables false in
/-- info: Adj(G, u, v) -/
#guard_msgs in
example {V : Type u} (G : ArgumentGraph V) (u v : V) (h : G.Adj u v) : True := by
  show_datum_rows spytial.datum u
  trivial

inductive ImplicitTagged {tag : Nat} : Nat → Prop where
  | intro (value : Nat) : ImplicitTagged (tag := tag) value

/- An independent implicit value still distinguishes applications and remains
   a column. -/
set_option linter.unusedVariables false in
/-- info: ImplicitTagged(tag, value) -/
#guard_msgs in
example (tag value : Nat) (h : ImplicitTagged (tag := tag) value) : True := by
  show_datum_rows spytial.datum value
  trivial

inductive FamilyTagged {α : Type u} (β : α → Type v) : Nat → Prop where
  | intro (value : Nat) : FamilyTagged β value

/- Type families are elaboration-level arguments even when explicitly bound. -/
set_option linter.unusedVariables false in
/-- info: FamilyTagged(value) -/
#guard_msgs in
example {α : Type u} (β : α → Type v) (value : Nat) (h : FamilyTagged β value) : True := by
  show_datum_rows spytial.datum value
  trivial

section PredicateOperands

-- As in ProofWidgets.Demos.Venn, sets are predicates. Keep the same root
-- before and after naming the intermediate set, with no direct A-to-B edge.
local instance : HasSubset (Nat → Prop) := ⟨fun A B => ∀ n, A n → B n⟩

/--
info: Subset(A, ¿M?)
Subset(¿M?, B)
---
info: Subset(A, M)
Subset(M, B)
-/
#guard_msgs in
example (A B : Nat → Prop) (h : ∃ M, A ⊆ M ∧ M ⊆ B) : A ⊆ B := by
  show_datum_rows spytial.datum A
  obtain ⟨M, h₁, h₂⟩ := h
  show_datum_rows spytial.datum A
  exact fun n hn => h₂ n (h₁ n hn)

/-- info: A : Nat → Prop (isolated) -/
#guard_msgs in
example (A B : Nat → Prop) (_h : A ⊆ B ∨ B ⊆ A) : True := by
  show_datum_rows spytial.datum A
  trivial

-- A relation parameter like step in Demos.Confluence still contributes no column.
/-- info: Steps(x, y) -/
#guard_msgs in
example (Steps : (Nat → Nat → Prop) → Nat → Nat → Prop)
    (step : Nat → Nat → Prop) (x y : Nat) (_h : Steps step x y) : True := by
  show_datum_rows spytial.datum x
  trivial

end PredicateOperands

-- Two predicates sharing a short name retain their separate identities and all tuples.
namespace ArityFoo
inductive Adj : Nat → Nat → Prop where
  | intro (x y : Nat) : Adj x y
end ArityFoo
namespace ArityBar
inductive Adj : Nat → Nat → Nat → Prop where
  | intro (x y z : Nat) : Adj x y z
end ArityBar

set_option linter.unusedVariables false in
/--
info: {"relations":
 [{"types": ["Nat", "Nat"],
   "tuples": [{"types": ["Nat", "Nat"], "atoms": ["atom_0", "atom_1"]}],
   "name": "Adj",
   "id": "lean:head:[\"const\",\"ArityFoo.Adj\",\"Nat\",\"Nat\"]"},
  {"types": ["Nat", "Nat", "Nat"],
   "tuples":
   [{"types": ["Nat", "Nat", "Nat"], "atoms": ["atom_0", "atom_1", "atom_2"]}],
   "name": "Adj",
   "id": "lean:head:[\"const\",\"ArityBar.Adj\",\"Nat\",\"Nat\",\"Nat\"]"}],
 "atoms":
 [{"type": "Nat", "label": "x", "id": "atom_0"},
  {"type": "Nat", "label": "y", "id": "atom_1"},
  {"type": "Nat", "label": "z", "id": "atom_2"}]}
-/
#guard_msgs in
example (x y z : Nat) (h₁ : ArityFoo.Adj x y) (h₂ : ArityBar.Adj x y z) : True := by
  spytial.datum x
  trivial

-- the simp engine splits a same-constructor equation into field equalities,
-- so the refinement draws `a` as `c`
set_option linter.unusedVariables false in
/--
info: {"relations": [], "atoms": [{"type": "Nat", "label": "c", "id": "atom_0"}]}
-/
#guard_msgs in
example (a b c d : Nat) (h : (a, b) = (c, d)) : True := by
  spytial.datum a
  trivial

-- the tactic tabulates a closed enumerable function field exactly as
-- `#spytial` does
inductive TabQ where
  | q0 | q1 | q2
  deriving Repr

structure TabStep where
  step : TabQ → TabQ

instance : SpytialIdentity TabStep := .asWritten

def tabStepVal : TabStep :=
  ⟨fun q => match q with | .q0 => .q1 | .q1 => .q2 | .q2 => .q0⟩

/--
info: {"relations":
 [{"types": ["TabQ"],
   "tuples": [{"types": ["TabQ"], "atoms": ["atom_3"]}],
   "name": "TabQ_q2",
   "id": "lean:ctor:TabQ.q2"},
  {"types": ["TabStep", "TabQ", "TabQ"],
   "tuples":
   [{"types": ["TabStep", "TabQ", "TabQ"],
     "atoms": ["atom_0", "atom_1", "atom_2"]},
    {"types": ["TabStep", "TabQ", "TabQ"],
     "atoms": ["atom_0", "atom_2", "atom_3"]},
    {"types": ["TabStep", "TabQ", "TabQ"],
     "atoms": ["atom_0", "atom_3", "atom_1"]}],
   "name": "step",
   "id": "lean:field:TabStep:step"},
  {"types": ["TabStep"],
   "tuples": [{"types": ["TabStep"], "atoms": ["atom_0"]}],
   "name": "TabStep_mk",
   "id": "lean:ctor:TabStep.mk"},
  {"types": ["TabQ"],
   "tuples": [{"types": ["TabQ"], "atoms": ["atom_1"]}],
   "name": "TabQ_q0",
   "id": "lean:ctor:TabQ.q0"},
  {"types": ["TabQ"],
   "tuples": [{"types": ["TabQ"], "atoms": ["atom_2"]}],
   "name": "TabQ_q1",
   "id": "lean:ctor:TabQ.q1"}],
 "atoms":
 [{"type": "TabStep", "label": "mk", "id": "atom_0"},
  {"type": "TabQ", "label": "q0", "id": "atom_1"},
  {"type": "TabQ", "label": "q1", "id": "atom_2"},
  {"type": "TabQ", "label": "q2", "id": "atom_3"}]}
-/
#guard_msgs in
#spytial.datum tabStepVal

set_option linter.unusedVariables false in
/--
info: TabQ_q0(q0)
TabQ_q1(q1)
TabQ_q2(q2)
TabStep_mk(mk)
step(mk, q0, q1)
step(mk, q1, q2)
step(mk, q2, q0)
-/
#guard_msgs in
example : True := by
  show_datum_rows spytial.datum tabStepVal
  trivial

/-! ## Raw Lean selectors in tactic position

The knowledge walk keeps the term behind each atom. These tests pin closed
evaluation and the whole-value restriction; KnowledgeSelectorTest also covers
predicate resolution from evidence about symbolic terms. -/

section WireSpec
open Lean Meta Elab Tactic

/-- Tactic analog of LeanSelectorTest's `#wire_spec`: print the `cndSpec` the
    widget receives, so a golden pins what a raw Lean selector resolved to in
    tactic mode. -/
syntax (name := spytialWireSpecTac) "spytial_wire_spec " term
  (" with " "[" spytial_op,*,? "]")? : tactic

syntax (name := spytialProgrammaticBaselineTac) "spytial_programmatic_baseline " term : tactic

@[tactic spytialWireSpecTac]
def elabSpytialWireSpecTac : Tactic := fun stx => do
  let ops? := if stx[2].getNumArgs == 0 then none
    else some (stx[2][2].getSepArgs.map fun op => (⟨op⟩ : TSyntax `spytial_op))
  let props ← withMainContext do
    let subject ← Term.elabTerm stx[1] none
    Term.synthesizeSyntheticMVarsNoPostponing
    Prod.fst <$> spytialInContextProps (← instantiateMVars subject) ops?
  logInfo (match props.getObjValD "cndSpec" with
    | .str spec => spec
    | j => toString j)

/-- Exercise the public API with an observation and no explicit hypotheses. -/
@[tactic spytialProgrammaticBaselineTac]
def elabSpytialProgrammaticBaselineTac : Tactic := fun stx => do
  withMainContext do
    let subject ← Term.elabTerm stx[1] none
    Term.synthesizeSyntheticMVarsNoPostponing
    let subject ← instantiateMVars subject
    discard <| spytialInContextProps subject none {} #[] #[subject]

end WireSpec

-- The programmatic API keeps simp enabled when its caller supplies no hypotheses.
set_option linter.unusedVariables false in
/-- error: spytial: inconsistent context -/
#guard_msgs in
example (h : (some 1 : Option Nat) = none) : True := by
  spytial_programmatic_baseline 0

-- a predicate runs on the values the refinement established
set_option linter.unusedVariables false in
set_option spytial.source false in
/-- info: {"constraints": [{"hideAtom": {"selector": "``atom_1`"}}]} -/
#guard_msgs in
example (xs : List Nat) (h : xs = [1]) : True := by
  spytial_wire_spec xs with [hideAtom lean (fun n : Nat => n == 1)]
  trivial

-- the real tactic surface accepts the same selector
set_option linter.unusedVariables false in
example (xs : List Nat) (h : xs = [1]) : True := by
  spytial xs with [hideAtom lean (fun n : Nat => n == 1)]
  trivial

-- The inequality alone establishes neither endpoint to be zero.
set_option linter.unusedVariables false in
set_option spytial.source false in
/-- info: {"constraints": [{"hideAtom": {"selector": "none"}}]} -/
#guard_msgs in
example (a b : Nat) (h : a < b) : True := by
  spytial_wire_spec a with [hideAtom lean (fun n : Nat => n == 0)]
  trivial

-- a `Spytial.Sel` receives the refined subject as the whole value
def listElems : Spytial.Sel (List Nat) Nat := ⟨fun xs => xs⟩

set_option linter.unusedVariables false in
set_option spytial.source false in
/-- info: {"constraints": [{"hideAtom": {"selector": "``atom_1`"}}]} -/
#guard_msgs in
example (xs : List Nat) (h : xs = [1]) : True := by
  spytial_wire_spec xs with [hideAtom lean (listElems)]
  trivial

-- … and is refused when the context does not determine the value
set_option linter.unusedVariables false in
/--
error: a `Spytial.Sel` runs on the whole value being drawn, but the context does not determine that value; a predicate selects among the individually known values instead
-/
#guard_msgs in
example (xs : List Nat) : True := by
  spytial xs with [hideAtom lean (listElems)]
  trivial

-- an attached spec's lean selector resolves in tactic mode too
structure SelCrate where
  contents : Nat

-- stamp off at declaration: the stored stamp would put this file's own line
-- number in the golden
set_option spytial.source false in
spytial_spec SelCrate [hideAtom lean (fun n : Nat => n == 5)]

set_option linter.unusedVariables false in
set_option spytial.source false in
/-- info: {"constraints": [{"hideAtom": {"selector": "``atom_1`"}}]} -/
#guard_msgs in
example (c : SelCrate) (h : c = ⟨5⟩) : True := by
  spytial_wire_spec c
  trivial

-- A default styles the function graph wherever an inspection supplies tuples.
set_option spytial.source false in
spytial_spec Nat [attribute twice (textStyle large)]

/--
info: {"directives":
 [{"attribute": {"textStyle": {"size": "large"}, "field": "twice"}}]}
-/
#guard_msgs in
#spytial.spec (3 : Nat) with [..]

open Lean in
run_elab
  let n ← `(3)
  let hasTwice (props : Json) : Except String Bool := do
    let data : JsonDataInstance ← fromJson? (← props.getObjVal? "dataInstance")
    return data.relations.any (·.name == "twice")
  let plain ← spytialPayloadProps n
  let observed ← spytialPayloadProps n (observerSyntaxes := #[← `(twice)])
  unless plain.getObjValD "cndSpec" == observed.getObjValD "cndSpec" &&
      !(← Lean.ofExcept (hasTwice plain)) && (← Lean.ofExcept (hasTwice observed)) do
    throwError "expected one shared layout and a twice tuple only when observed"

open String (length) in
/-- error: unknown relation 'length'; vocabulary of 'Nat': Nat, scrutinee -/
#guard_msgs in
spytial_spec Nat [attribute length]
