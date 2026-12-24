module

public import SpytialLean.LosslessIdentity

namespace SpytialLean

/-- Follow the named fields and run the ordinary decoder with the fuel remaining at that depth. -/
@[expose] public def reifyFieldPath {α : Type u} [SpytialReify α] (datum : RootedJsonDataInstance)
    (path : List String) : Except ReifyError α :=
  (path.foldlM datum.data.child datum.root).bind fun root =>
    SpytialReify.decodeAt datum.data root (datum.data.atoms.size + 1 - path.length)

@[simp] public theorem reifyFieldPath_nil {α : Type u} [SpytialReify α]
    (datum : RootedJsonDataInstance) : reifyFieldPath (α := α) datum [] = reify datum := rfl

namespace StructuralEncoding.Node

open RelationalizerCore

/-- Look up a field path in the exposed source value. -/
@[expose] public def fieldAt? (node : Node T V) (path : List String) : Option (Node T V) :=
  path.foldlM (fun parent name => (fields parent).lookup name) node

/-- A structural node exposes its literal or constructor and one edge per field. -/
public theorem representsAt_succ_iff {datum : JsonDataInstance} {root : String} {fuel : Nat}
    {identity : Identity T V} {type : String} {head : Head} {children : List (String × Node T V)} :
    representsAt datum root (fuel + 1) (.value identity type head children) = true ↔
      headRepresents datum root type head true = true ∧
      ∀ field ∈ children, ∃ id, datum.child root field.1 = .ok id ∧
        representsAt datum id fuel field.2 = true := by
  have child_iff (field : String × Node T V) :
      datum.childRepresentsWith root field.1 (fun id _ => representsAt datum id fuel field.2)
          field.2 = true ↔
        ∃ id, datum.child root field.1 = .ok id ∧ representsAt datum id fuel field.2 = true := by
    unfold JsonDataInstance.childRepresentsWith
    cases datum.child root field.1 <;> simp
  cases head with
  | literal =>
    cases found : datum.expectAtom root type <;>
      simp [representsAt, headRepresents, found, List.all_eq_true, child_iff]
  | ctor =>
    simp [representsAt, headRepresents, JsonDataInstance.constructorRepresents_iff,
      List.all_eq_true, child_iff]

private theorem followFields_represents {datum : JsonDataInstance} {node target : Node T V}
    {path : List String} {root : String} {fuel : Nat}
    (atPath : fieldAt? node path = some target)
    (represented : representsAt datum root fuel node = true) :
    ∃ id, path.foldlM datum.child root = .ok id ∧
      representsAt datum id (fuel - path.length) target = true := by
  induction path generalizing root node fuel with
  | nil =>
      cases Option.some.inj atPath
      exact ⟨root, rfl, by simpa using represented⟩
  | cons name rest ih =>
      cases node with | value identity type label children =>
      cases fuel with
      | zero => simp [representsAt] at represented
      | succ fuel =>
          cases next : children.lookup name with
          | none => simp [fieldAt?, List.foldlM_cons, fields, next] at atPath
          | some child =>
              obtain ⟨before, after, order, _⟩ := List.lookup_eq_some_iff.mp next
              have member : (name, child) ∈ children := by simp [order]
              obtain ⟨childId, edge, childRep⟩ := (representsAt_succ_iff.mp represented).2 _ member
              have tailPath : fieldAt? child rest = some target := by
                simpa [fieldAt?, List.foldlM_cons, fields, next] using atPath
              obtain ⟨id, reached, subvalue⟩ := ih tailPath childRep
              exact ⟨id, by simp [List.foldlM_cons, edge, reached, Bind.bind, Except.bind],
                by simpa using subvalue⟩

end StructuralEncoding.Node

/-!
# What survives below the root?

One way to inspect part of a value is to reconstruct the whole value and then project
out the part of interest. Can we reverse the order? Follow the field relations in the
datum first, then decode just the value we reach.

The path theorem says that these two orders agree. The second needs a decoder only at
the destination. In particular, we can use it even when we have no decoder for the
enclosing structure.
-/

namespace Structural

open StructuralEncoding StructuralExposure

variable {α : Type u} {β : Type v}
  [SpytialReify α] [StructuralReification α] [ValueIdentity α] [StructuralExposure α]
  [SpytialReify β] [StructuralReification β] [ValueIdentity β] [StructuralExposure β]

/-- Following the path in any representation suffices, independently of how it was built. -/
public theorem reify_fieldPath_of_represents {datum : RootedJsonDataInstance}
    {node : RelationalizerCore.Node IdentityKey IdentityKey} {path : List String} {part : β}
    (represented : Node.representsAt datum.data datum.root (datum.data.atoms.size + 1) node = true)
    (atPath : Node.fieldAt? node path = some (nodeOf part)) :
    reifyFieldPath datum path = .ok part := by
  obtain ⟨id, reached, subvalue⟩ := Node.followFields_represents atPath represented
  unfold reifyFieldPath
  rw [reached]
  exact StructuralReification.decodeAt_complete (representsAt_of_node subvalue)

/-- Sharing need only preserve this particular value. -/
public theorem reify_fieldPath_of_coherent (value : α) {path : List String} {part : β}
    (coherent : Node.Coherent (nodeOf value))
    (atPath : Node.fieldAt? (nodeOf value) path = some (nodeOf part)) :
    reifyFieldPath (relationalizeCandidate value) path = .ok part :=
  reify_fieldPath_of_represents
    (walk_coherent_represents _ (nodeOf_wellFormed value) coherent) atPath

/-- Keeping occurrences separate removes the sharing premise, also for nested paths. -/
public theorem reify_fieldPath_asWritten (value : α) {path : List String} {part : β}
    (atPath : Node.fieldAt? (nodeOf value) path = some (nodeOf part)) :
    reifyFieldPath (relationalizeAsWritten value) path = .ok part :=
  reify_fieldPath_of_represents (walk_asWritten_represents _ (nodeOf_wellFormed value)) atPath

/-- If a path selects a typed subvalue in the source, reifying that path in the enclosing
lossless build returns the subvalue. This includes the empty path and paths to shared atoms. -/
public theorem reify_fieldPath [LosslessIdentity α] (value : α) {path : List String} {part : β}
    (atPath : StructuralEncoding.Node.fieldAt? (StructuralExposure.nodeOf value) path =
      some (StructuralExposure.nodeOf part)) :
    reifyFieldPath (relationalizeCandidate value) path = .ok part :=
  reify_fieldPath_of_coherent value (LosslessIdentity.coherent value) atPath

/-- Distinct values of the same losslessly exposed type have distinct rooted encodings. -/
public theorem relationalizeCandidate_injective [LosslessIdentity α] :
    Function.Injective (relationalizeCandidate (alpha := α)) := by
  intro x y same
  have equal := congrArg (reify (α := α)) same
  simpa only [reify_relationalize_of_lossless, Except.ok.injEq] using equal

end Structural
end SpytialLean
