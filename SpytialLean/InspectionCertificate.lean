module

public import SpytialLean.InspectionDatum

public section

/-!
# What does a row of the diagram say?

A proof of the source proposition leaves a question open. Did the walker put the
right atoms in the right columns of the right relation?

An atom stands for a Lean term. A relation tells us what to prove about the terms
in a row. We keep those meanings when building the diagram. Can we still use the
proofs once the widget has just the IDs? This is what `Datum.Justified.sound` gives us.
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

/-- A shared field or a scrutinee can come from any one of its recorded sources. -/
@[expose] def union (p q : Relation.{u}) : Relation.{u} := fun xs => p xs ∨ q xs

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
  AtomId.lookup I.atoms id

@[expose] def Interpretation.holds (I : Interpretation) (id : String) : Relation :=
  (I.relations.lookup id).getD (fun _ => False)

/-- Check the IDs, root, column types and references to atoms on the projected data alone. -/
@[expose] def validData (d : RootedJsonDataInstance) : Bool :=
  let atoms := d.data.atoms.toList.map JsonAtom.id
  let relations := d.data.relations.toList.map JsonRelation.id
  let types := d.data.atoms.toList.map fun a => (a.id, a.type)
  decide (atoms.map AtomId.key).Nodup && decide relations.Nodup && atoms.contains d.root &&
  d.data.relations.toList.all fun r =>
    -- Graph.addTuple retains the first signature. Polymorphic fields can have
    -- several instantiations, so check each tuple against its own atom types.
    (r.tuples.toList.head?.all fun t => t.types.toList == r.types.toList) &&
    r.tuples.toList.all fun t =>
      t.types.size == r.types.size && t.atoms.size == t.types.size &&
      (t.atoms.toList.zip t.types.toList).all fun (id, ty) =>
        AtomId.lookup types id == some ty

/-- Are we interpreting exactly the atoms and relations we sent to the widget? -/
@[expose] def wellFormed (d : RootedJsonDataInstance) (I : Interpretation) : Bool :=
  (I.atoms.map Prod.fst == d.data.atoms.toList.map JsonAtom.id) &&
  (I.relations.map Prod.fst == d.data.relations.toList.map JsonRelation.id) && validData d

/-- A conjunction over the actual rows, so a proof can be built one row at a time. -/
@[expose] def Every {α : Type u} (p : α → Prop) : List α → Prop
  | [] => True
  | x :: xs => p x ∧ Every p xs

private theorem Every.of_mem {α : Type u} {p : α → Prop} {xs : List α}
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
  rw [← shape.1.1] at found
  obtain ⟨pair, mem, rfl⟩ := List.mem_map.mp found
  rw [Interpretation.atom, AtomId.lookup_eq]
  exact List.lookup_isSome_iff.mpr ⟨pair, mem, by simp⟩

/-- The obligation for an arbitrary reported tuple, in the context of this inspection. -/
theorem Certified.row {d : RootedJsonDataInstance} {input : Value} {I : Interpretation}
    (cert : Certified d input I) {r : JsonRelation} (found : r ∈ d.data.relations.toList)
    {t : JsonTuple} (present : t ∈ r.tuples.toList) :
    I.holds r.id (t.atoms.toList.map I.atom) :=
  (cert.rows.of_mem found).of_mem present

/-! ## Does the projection preserve what we proved?

We prove each row using the predicate stored with that relation.
The reader sees just its ID. The step we owe the reader is that looking up the
ID recovers that very predicate. Only the keys of the table have to be distinct.
-/

variable {d : Datum Value.{u} Relation.{u}} {input : Value.{u}}

@[expose] def Datum.interpretation (d : Datum Value.{u} Relation.{u}) : Interpretation.{u} where
  atoms := d.atoms.map fun (a, x) => (a.id, x)
  relations := d.relations.map fun (r, p) => (r.id, p)

/-- Projection and interpretation always have exactly the same IDs, in the same order. -/
@[simp] theorem Datum.wellFormed_project (d : Datum Value.{u} Relation.{u}) :
    wellFormed d.project d.interpretation = validData d.project := by
  simp [wellFormed, project, interpretation, Function.comp_def]

/-- The obligation at a relation uses its own predicate directly, before projection. -/
structure Datum.Justified (d : Datum Value.{u} Relation.{u}) (input : Value.{u}) : Prop where
  shape : validData d.project = true
  root : d.interpretation.atom d.root = some input
  rows : Every (fun (r, p) => Every (fun t => p (t.atoms.toList.map d.interpretation.atom))
    r.tuples.toList) d.relations

private theorem lookup_entry {α : Type u} {entries : List (String × α)}
    (distinct : (entries.map Prod.fst).Nodup) {k : String} {v : α} (mem : (k, v) ∈ entries) :
    entries.lookup k = some v := by
  induction entries with
  | nil => simp at mem
  | cons pair entries ih =>
    obtain ⟨key, value⟩ := pair
    simp only [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp mem with eq | rest
    · cases eq
      simp
    · have different : k ≠ key := by
        rintro rfl
        exact distinct.1 (List.mem_map.mpr ⟨_, rest, rfl⟩)
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr different, ih distinct.2 rest]

private theorem Datum.Justified.keys (h : d.Justified input) :
    (d.interpretation.atoms.map Prod.fst).Nodup ∧
    (d.interpretation.relations.map Prod.fst).Nodup := by
  have shape := h.shape
  simp only [validData, Bool.and_eq_true, decide_eq_true_eq, AtomId.nodup_key] at shape
  simpa [Datum.interpretation, Datum.project, Function.comp_def] using shape.1.1

/-- Every occurrence of an atom refers to the value we kept with that atom. -/
theorem Datum.Justified.atom (h : d.Justified input)
    {a : JsonAtom} {x : Value.{u}} (mem : (a, x) ∈ d.atoms) :
    d.interpretation.atom a.id = some x := by
  rw [Interpretation.atom, AtomId.lookup_eq]
  exact lookup_entry h.keys.1 (List.mem_map.mpr ⟨_, mem, rfl⟩)

/-- A row read by ID has exactly the meaning we used to prove it. -/
theorem Datum.Justified.meaning (h : d.Justified input)
    {r : JsonRelation} {p : Relation.{u}} (mem : (r, p) ∈ d.relations) :
    d.interpretation.holds r.id = p := by
  have found : (r.id, p) ∈ d.interpretation.relations := List.mem_map.mpr ⟨_, mem, rfl⟩
  rw [Interpretation.holds, lookup_entry h.keys.2 found]
  rfl

private theorem Every.of_forall_mem {α : Type u} {p : α → Prop} {xs : List α}
    (h : ∀ x ∈ xs, p x) : Every p xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨h _ List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-- Erasing the Lean information preserves soundness of the actual rooted output. -/
theorem Datum.Justified.sound (h : d.Justified input) :
    Certified d.project input d.interpretation := by
  refine ⟨by rw [Datum.wellFormed_project, h.shape], h.root, Every.of_forall_mem ?_⟩
  intro r mem
  obtain ⟨⟨r, p⟩, entry, rfl⟩ := List.mem_map.mp mem
  rw [h.meaning entry]
  exact h.rows.of_mem entry

end SpytialLean.Inspection
