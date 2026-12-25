module

public import SpytialLean.Types

public section

/-!
# What did the expression walker actually emit?

A proof of the source proposition leaves a question open. Did the walker put the
right atoms in the right columns of the right relation?

We interpret the IDs of a single rooted datum in the original Lean context. Each
atom has one value, shared across all occurrences, and each relation has one meaning,
shared across all rows. This lets us state the obligation on the output directly.
Neither a record of how the walker ran nor a successful second walk is evidence for it.
-/

namespace SpytialLean.Inspection

/-- A Lean term with its type. Labels play no part in the interpretation. -/
structure Value.{u} where
  type : Sort u
  term : type

/-- A single datum can contain terms from different universes. -/
@[expose] def Value.of.{u,v} {α : Sort v} (x : α) : Value.{max u v 1} :=
  ⟨PULift.{u,v} α, PULift.up x⟩

theorem Value.some_eq.{u,v} {α : Sort v} {x y : α} (eq : x = y) :
    some (Value.of.{u,v} x) = some (Value.of.{u,v} y) := by rw [eq]

abbrev Relation.{u} := List (Option Value.{u}) → Prop

namespace Relation

/-- A relation on no more columns requires the resulting Lean proposition. -/
@[expose] def result.{u} (p : Prop) : Relation.{u} := fun xs => xs = [] ∧ p

/-- A constructor's parameters and fields may determine the column types. They
are witnesses to the row even if we have no column for them. -/
@[expose] def witness.{u,v} {α : Sort v} (rest : α → Relation.{u}) : Relation.{u} :=
  fun xs => ∃ x, rest x xs

theorem witness_intro.{u,v} {α : Sort v} (rest : α → Relation.{u}) (x : α) {xs}
    (proof : rest x xs) : witness rest xs :=
  ⟨x, proof⟩

/-- A typed column. The next argument must be exactly the term assigned to this ID. -/
@[expose] def arg.{u,v} {α : Sort v} (rest : α → Relation.{max u v 1}) :
    Relation.{max u v 1} := fun xs =>
  ∃ x : α, ∃ tail, xs = some (Value.of.{u,v} x) :: tail ∧ rest x tail

theorem result_intro.{u} {p : Prop} (proof : p) : result.{u} p [] := ⟨rfl, proof⟩

theorem arg_intro.{u,v} {α : Sort v} (rest : α → Relation.{max u v 1}) (x : α) {tail}
    (proof : rest x tail) : arg.{u,v} rest (some (Value.of.{u,v} x) :: tail) :=
  ⟨x, tail, rfl, proof⟩

@[simp] theorem result_nil.{u} {p : Prop} : result.{u} p [] ↔ p := by simp [result]

@[simp] theorem arg_cons.{u,v} {α : Sort v} (rest : α → Relation.{max u v 1}) (x : α)
    (tail : List (Option Value.{max u v 1})) :
    arg.{u,v} rest (some (Value.of.{u,v} x) :: tail) ↔ rest x tail := by
  refine ⟨?_, arg_intro.{u,v} rest x⟩
  rintro ⟨y, ys, eq, proof⟩
  cases eq
  exact proof

end Relation

/-- Both dictionaries are part of the statement the kernel checks. -/
structure Interpretation.{u} where
  atoms : List (String × Value.{u})
  relations : List (String × Relation.{u})

@[expose] def Interpretation.atom (I : Interpretation) (id : String) : Option Value :=
  I.atoms.lookup id

@[expose] def Interpretation.holds (I : Interpretation) (id : String) : Relation :=
  (I.relations.lookup id).getD (fun _ => False)

/-- Check the dictionaries against the output, including the root, the order and
types of the columns, and references to atoms. -/
@[expose] def wellFormed (d : RootedJsonDataInstance) (I : Interpretation) : Bool :=
  let atoms := d.data.atoms.toList.map JsonAtom.id
  let relations := d.data.relations.toList.map JsonRelation.id
  decide atoms.Nodup && decide relations.Nodup && atoms.contains d.root &&
  (I.atoms.map Prod.fst == atoms) && (I.relations.map Prod.fst == relations) &&
  d.data.relations.toList.all fun r =>
    -- Graph.addTuple retains the first signature. Polymorphic fields can have
    -- several instantiations, so check each tuple against its own atom types.
    (r.tuples.toList.head?.all fun t => t.types.toList == r.types.toList) &&
    r.tuples.toList.all fun t =>
      t.types.size == r.types.size && t.atoms.size == t.types.size &&
      (t.atoms.toList.zip t.types.toList).all fun (id, ty) =>
        d.data.atoms.toList.any fun a => a.id == id && a.type == ty

/-- A conjunction over the actual rows, so a proof can be built one row at a time. -/
@[expose] def Every {α : Type} (p : α → Prop) : List α → Prop
  | [] => True
  | x :: xs => p x ∧ Every p xs

private theorem Every.of_mem {α : Type} {p : α → Prop} {xs : List α}
    (all : Every p xs) {x : α} (mem : x ∈ xs) : p x := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with rfl | inside
    · exact all.1
    · exact ih all.2 inside

/-- A certificate covers the selected input and every tuple of the emitted datum.
It says nothing about tuples the inspection omitted. -/
structure Certified (d : RootedJsonDataInstance) (input : Value) (I : Interpretation) : Prop where
  shape : wellFormed d I = true
  root : I.atom d.root = some input
  rows : Every (fun r => Every (fun t => I.holds r.id (t.atoms.toList.map I.atom))
    r.tuples.toList) d.data.relations.toList

/-- An atom in the datum always denotes a value, including an isolated atom. -/
theorem Certified.atom_defined {d : RootedJsonDataInstance} {input : Value} {I : Interpretation}
    (cert : Certified d input I) {id : String} (found : id ∈ d.data.atoms.toList.map JsonAtom.id) :
    (I.atom id).isSome := by
  have shape := cert.shape
  simp only [wellFormed, Bool.and_eq_true, beq_iff_eq] at shape
  rw [← shape.1.1.2] at found
  obtain ⟨pair, mem, rfl⟩ := List.mem_map.mp found
  exact List.lookup_isSome_iff.mpr ⟨pair, mem, by simp⟩

/-- The obligation for an arbitrary reported tuple, in the context of this inspection. -/
theorem Certified.row {d : RootedJsonDataInstance} {input : Value} {I : Interpretation}
    (cert : Certified d input I) {r : JsonRelation} (found : r ∈ d.data.relations.toList)
    {t : JsonTuple} (present : t ∈ r.tuples.toList) :
    I.holds r.id (t.atoms.toList.map I.atom) :=
  (cert.rows.of_mem found).of_mem present

end SpytialLean.Inspection
