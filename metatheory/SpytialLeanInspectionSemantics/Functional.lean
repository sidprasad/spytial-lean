module

public import SpytialLeanInspectionSemantics.Query

public section

/-!
# When have we determined the answer?

If an inspection gives us one answer, can there be others? Counting answers in
the inspection tells us very little. We might simply have omitted the others.

Sometimes the *meaning* of the relation rules out a second answer. For a constructor
field this follows from injectivity of the constructor. For the graph of an operation
it follows from the interpretation of the operation as a function. In either case,
as soon as we have one answer we know all the answers at that input.
-/

namespace SpytialLean.Semantics

universe u v w

section Queries

variable {Ty : Type u} {σ : Signature.{u, v} Ty} {A : Ty → Type w} {a b c : Ty}

/-- In the given interpretation, each input determines at most one output. -/
@[expose] def Query.Functional (q : Query σ a b) (edges : Edges σ A) : Prop :=
  ∀ ⦃s t t'⦄, q.eval edges s t → q.eval edges s t' → t = t'

theorem Query.Functional.id (edges : Edges σ A) :
    (Query.id (a := a)).Functional edges := by
  intro s t t' h k
  exact Eq.trans (Eq.symm h) k

/-- Field selection can be iterated to arbitrary depth. -/
theorem Query.Functional.join {edges : Edges σ A} {p : Query σ a b} {q : Query σ b c}
    (first : p.Functional edges) (second : q.Functional edges) :
    (p.join q).Functional edges := by
  rintro s t t' ⟨m, h, k⟩ ⟨m', h', k'⟩
  cases first h h'
  exact second k k'

private theorem Arguments.At.unique {is : List Ty} {args : Arguments A is}
    {pos : Nat} {x y : A a} (left : args.At pos x) (right : args.At pos y) : x = y := by
  induction left with
  | here => cases right; rfl
  | there _ ih => cases right with | there tail => exact ih tail

end Queries

variable {World : Type w} {Ty : Type u} {Γ : Context World} {a b : Ty}
  {L : Language.{u, v} Ty} {base : Signature Ty} {sem : Semantics World L base Γ}

/-- An injective constructor determines the value at each argument position. -/
theorem Semantics.field_functional (sem : Semantics World L base Γ) (f : Field L)
    (inj : Function.Injective (sem.constructor f.constructor)) (world : World) :
    (Query.edge (σ := base.withFields L) (.inr (.field f)) rfl).Functional
      (sem.model.edges world) := by
  intro owner x y hx hy
  obtain ⟨xs, ownX, atX⟩ := hx
  obtain ⟨ys, ownY, atY⟩ := hy
  cases inj (ownX.symm.trans ownY)
  exact atX.unique atY

/-- A unary operation also gives a functional edge, whether its result is computed or proved. -/
theorem Semantics.graph_functional (sem : Semantics World L base Γ) (f : L.Op)
    (unary : L.params f = [a]) (world : World) :
    (Query.edge (σ := base.withFields L) (.inr (.graph f))
      (show L.params f ++ [L.opResult f] = [a, L.opResult f] by rw [unary]; rfl)).Functional
        (sem.model.edges world) := by
  intro s t t' h h'
  have unique {is : List Ty} (op : Arguments sem.Carrier is → sem.Carrier (L.opResult f))
      (eq : is = [a]) (cols : is ++ [L.opResult f] = [a, L.opResult f])
      (left : op (Arguments.pair cols s t).init = (Arguments.pair cols s t).last)
      (right : op (Arguments.pair cols s t').init = (Arguments.pair cols s t').last) : t = t' := by
    subst is
    exact left.symm.trans right
  exact unique (sem.operation f) unary _ h h'

/-- At this input the answer determines the entire set of outputs, even though the
inspection may omit arbitrarily many other tuples. -/
theorem Instance.Sound.answer_iff {σ : Signature Ty} {M : Model World σ}
    {d : Instance Γ M} (sound : d.Sound) (q : Query σ a b)
    {s : d.Node a} {t : d.Node b} (answer : q.eval d.edges s t)
    (world : World) (h : Γ world) (unique : q.Functional (M.edges world)) (y : M.Carrier b) :
    q.eval (M.edges world) (s.val world h) y ↔ t.val world h = y := by
  have holds := sound.query q answer world h
  exact ⟨fun other => unique holds other, fun eq => eq ▸ holds⟩

/-- Agreement is a consequence of soundness and functionality. The two inspections
need only supply the same input in the world in question. -/
theorem Instance.Sound.agree {σ : Signature Ty} {M : Model World σ}
    {d d' : Instance Γ M} (left : d.Sound) (right : d'.Sound)
    (q : Query σ a b) {s : d.Node a} {s' : d'.Node a} {t : d.Node b} {t' : d'.Node b}
    (answer : q.eval d.edges s t) (answer' : q.eval d'.edges s' t')
    (world : World) (h : Γ world) (unique : q.Functional (M.edges world))
    (same : s.val world h = s'.val world h) :
    t.val world h = t'.val world h := by
  rw [← left.answer_iff q answer world h unique, same]
  exact right.query q answer' world h

end SpytialLean.Semantics
