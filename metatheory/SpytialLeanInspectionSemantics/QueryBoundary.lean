module

public import SpytialLeanInspectionSemantics.Query

public section

/-!
# Why positive answers?

There are two possible assignments to x. The inspection records R(x, false).
Both R and S hold everywhere. At the assignment x = false, two different
contextual atoms denote the same value.
-/

namespace SpytialLean.Semantics.QueryBoundary

@[expose] def σ : Signature Unit := ⟨Bool, fun _ => [(), ()]⟩
@[expose] def model : Model Bool σ := ⟨fun _ => Bool, fun _ _ _ => True⟩
@[expose] def Γ : Context Bool := fun _ => True

@[expose] def x : Atom Γ model () := fun w _ => w
@[expose] def zero : Atom Γ model () := fun _ _ => false
@[expose] def data : Instance Γ model :=
  .ofTuple ⟨true, .cons x (.cons zero .nil)⟩

@[expose] def left : data.Node () := ⟨x, List.Mem.head _⟩
@[expose] def right : data.Node () := ⟨zero, List.Mem.tail _ (List.Mem.head _)⟩

@[expose] def R : Query σ () () := .edge true rfl
@[expose] def S : Query σ () () := .edge false rfl

/-- R − S can select a pair in sound data even though it selects nothing in the model. -/
theorem difference_counterexample :
    data.Sound ∧ R.eval data.edges left right ∧ ¬ S.eval data.edges left right ∧
      ∀ w (s t : Bool), ¬ (R.eval (model.edges w) s t ∧ ¬ S.eval (model.edges w) s t) := by
  refine ⟨Instance.sound_ofTuple _ (fun _ _ => trivial), rfl, ?_, ?_⟩
  · intro present
    have eq : false = true := congrArg Tuple.relation
      (show (⟨false, .cons x (.cons zero .nil)⟩ : Tuple σ (Atom Γ model)) =
        ⟨true, .cons x (.cons zero .nil)⟩ from present)
    contradiction
  · exact fun _ _ _ h => h.2 trivial

/-- Distinct nodes need not be unequal in every compatible assignment. -/
theorem distinct_nodes_can_coincide :
    data.Sound ∧ left ≠ right ∧ left.val false trivial = right.val false trivial := by
  refine ⟨Instance.sound_ofTuple _ (fun _ _ => trivial), ?_, rfl⟩
  intro eq
  have impossible : true = false :=
    congrArg (fun node : data.Node () => node.val true trivial) eq
  contradiction

/-- Projecting away a parameter on each edge does not give a single parameter for a path.
For example, Steps R x y and Steps S y z can share y but use different relations. -/
theorem projection_counterexample :
    ∃ step : Bool → Nat → Nat → Prop,
      (∃ r, step r 0 1) ∧ (∃ r, step r 1 2) ∧ ¬ ∃ r, step r 0 1 ∧ step r 1 2 := by
  refine ⟨fun r i j => i = r.toNat ∧ j = i + 1, ⟨false, rfl, rfl⟩, ⟨true, rfl, rfl⟩, ?_⟩
  rintro ⟨r, ⟨h, _⟩, ⟨k, _⟩⟩
  exact Nat.zero_ne_one (h.trans k.symm)

end SpytialLean.Semantics.QueryBoundary
