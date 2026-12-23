module

public import SpytialLeanInspectionSemantics.Correctness

public section

/-!
# What can a reader infer from several edges?

An inspection can omit facts. Nevertheless, every pair returned by a positive binary
query still belongs to its answer in every compatible world.
For a join, the two premises use the *same* intermediate atom. For closure, the proof
transports the entire finite path. Neither step requires distinct atoms to stay distinct.

This is a semantics for resolved relation symbols. It does not interpret the selector
parser, display labels, layout, or operators such as difference and cardinality.
-/

namespace SpytialLean.Semantics

universe u v w x y

/-- A positive fragment of binary relational algebra. Each endpoint has a sort. -/
public inductive Query {Ty : Type u} (σ : Signature.{u, v} Ty) : Ty → Ty → Type (max u v)
  | edge {a b} (r : σ.Relation) (columns : σ.columns r = [a, b]) : Query σ a b
  | id {a} : Query σ a a
  | union {a b} (p q : Query σ a b) : Query σ a b
  | inter {a b} (p q : Query σ a b) : Query σ a b
  | converse {a b} (p : Query σ a b) : Query σ b a
  | join {a b c} (p : Query σ a b) (q : Query σ b c) : Query σ a c
  | plus {a} (p : Query σ a a) : Query σ a a

namespace Query

variable {Ty : Type u} {σ : Signature.{u, v} Ty} {A : Ty → Type w} {B : Ty → Type x}
  {a b : Ty}

/-- Binary relations, indexed by the column types of their resolved symbols. -/
public abbrev Edges (σ : Signature Ty) (A : Ty → Type w) :=
  ∀ {a b}, (r : σ.Relation) → σ.columns r = [a, b] → A a → A b → Prop

/-- Interpret the same expression over reported atoms or over values in a world. -/
@[expose] public def eval (edges : Edges σ A) :
    {a b : Ty} → Query σ a b → A a → A b → Prop
  | _, _, .edge r h, s, t => edges r h s t
  | _, _, .id, s, t => s = t
  | _, _, .union p q, s, t => eval edges p s t ∨ eval edges q s t
  | _, _, .inter p q, s, t => eval edges p s t ∧ eval edges q s t
  | _, _, .converse p, s, t => eval edges p t s
  | _, _, .join p q, s, t => ∃ m, eval edges p s m ∧ eval edges q m t
  | _, _, .plus p, s, t => Relation.TransGen (eval edges p) s t

/-- Every sort-preserving map that preserves edges preserves positive answers. -/
public theorem map {source : Edges σ A} {target : Edges σ B}
    (f : ∀ {i}, A i → B i)
    (edgeMap : ∀ {i j} r h (s : A i) (t : A j), source r h s t → target r h (f s) (f t))
    (q : Query σ a b) {s : A a} {t : A b} (answer : q.eval source s t) :
    q.eval target (f s) (f t) := by
  induction q with
  | edge r h => exact edgeMap r h s t answer
  | id => exact congrArg f answer
  | union _ _ ih₁ ih₂ => exact Or.imp ih₁ ih₂ answer
  | inter _ _ ih₁ ih₂ => exact ⟨ih₁ answer.1, ih₂ answer.2⟩
  | converse _ ih => exact ih answer
  | join _ _ ih₁ ih₂ =>
    obtain ⟨m, h₁, h₂⟩ := answer
    exact ⟨f m, ih₁ h₁, ih₂ h₂⟩
  | plus p ih =>
    simp only [eval] at answer ⊢
    induction answer with
    | single step => exact .single (ih step)
    | tail _ step path => exact .tail path (ih step)

end Query

/-- Use a binary symbol at its declared column types. -/
@[expose] public def Arguments.pair {Ty : Type u} {A : Ty → Type v} {columns : List Ty}
    {a b : Ty} (h : columns = [a, b]) (s : A a) (t : A b) : Arguments A columns :=
  h.symm ▸ (Arguments.cons s (.cons t .nil))

private theorem Arguments.map_pair {Ty : Type u} {A : Ty → Type v} {B : Ty → Type w}
    {columns : List Ty} {a b : Ty} (f : ∀ {i}, A i → B i)
    (h : columns = [a, b]) (s : A a) (t : A b) :
    (Arguments.pair h s t).map f = Arguments.pair h (f s) (f t) := by
  subst columns
  rfl

section

variable {World : Type w} {Ty : Type u} {σ : Signature Ty} {Γ : Context World}
  {M : Model World σ} {a b : Ty}

/-- Quantification in a finite answer ranges over atoms of this particular inspection. -/
public abbrev Instance.Node (d : Instance Γ M) (i : Ty) :=
  {x : Atom Γ M i // TypedAtom.mk i x ∈ d.atoms}

/-- The binary part of the reported instance. -/
@[expose] public def Instance.edges (d : Instance Γ M) : Query.Edges σ d.Node :=
  fun r h s t => Tuple.mk r (.pair h s.val t.val) ∈ d.tuples

/-- The binary part of the model at a given assignment. -/
@[expose] public def Model.edges (model : Model World σ) (world : World) :
    Query.Edges σ model.Carrier :=
  fun r h s t => model.holds world r (.pair h s t)

/-- Evaluating every atom in the same world preserves all positive answers. -/
public theorem Instance.Sound.query {d : Instance Γ M} (sound : d.Sound)
    (q : Query σ a b) {s : d.Node a} {t : d.Node b} (answer : q.eval d.edges s t)
    (world : World) (compatible : Γ world) :
    q.eval (M.edges world) (s.val world compatible) (t.val world compatible) := by
  refine Query.map (fun x => x.val world compatible) ?_ q answer
  intro i j r h l k present
  have holds := sound ⟨r, .pair h l.val k.val⟩ present world compatible
  unfold Tuple.Holds at holds
  simp only [Arguments.map_pair] at holds
  exact holds

/-- A path of observed inclusions proves inclusion between its endpoints. More generally,
this works for any symbol whose interpretation is transitive in the world in question. -/
public theorem Instance.Sound.path {d : Instance Γ M} (sound : d.Sound)
    (r : σ.Relation) (cols : σ.columns r = [a, a]) {s t : d.Node a}
    (path : Relation.TransGen (d.edges r cols) s t)
    (world : World) (compatible : Γ world)
    (trans : ∀ {x y z}, M.edges world r cols x y → M.edges world r cols y z →
      M.edges world r cols x z) :
    M.edges world r cols (s.val world compatible) (t.val world compatible) := by
  have steps : Relation.TransGen (M.edges world r cols) _ _ :=
    sound.query (.plus (.edge r cols)) (s := s) (t := t) path world compatible
  generalize t.val world compatible = endpoint at steps ⊢
  induction steps with
  | single edge => exact edge
  | tail _ edge ih => exact trans ih edge

end

/-- A query answer from any partial plan holds in every subsequent proof state whose
assignments satisfy the original hypotheses. Re-running search need not rediscover it. -/
public theorem reported_query_holds_in_context
    {World : Type w} {Ty : Type u} {L : Language.{u, v} Ty} {base : Signature Ty}
    {Γ : Context World} {sem : Semantics World L base Γ}
    {program : Program L} {KnowledgeRoot : Type x}
    {knowledge : ContextEvidence World KnowledgeRoot} {sort a b : Ty}
    {expression : Term L sort}
    (plan : InspectionPlan sem program knowledge expression)
    (facts : knowledge.Sound Γ) (rules : sem.Implements program)
    (q : Query (base.withFields L) a b)
    {Future : Type y} (Δ : Context Future) (forget : Future → World)
    (strengthens : ∀ w, Δ w → Γ (forget w)) :
    let d := (inspect sem program knowledge expression plan).erase
    ∀ (s : d.Node a) (t : d.Node b), q.eval d.edges s t →
      ∀ w (h : Δ w), q.eval (sem.model.edges (forget w))
        (s.val (forget w) (strengthens w h)) (t.val (forget w) (strengthens w h)) := by
  intro d s t answer world h
  have sound : d.Sound := inspect_sound plan facts rules
  exact sound.query q answer (forget world) (strengthens world h)

end SpytialLean.Semantics
