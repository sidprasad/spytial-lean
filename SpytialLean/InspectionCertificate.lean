module

public import SpytialLean.InspectionDatum

public section

/-!
# What does a row of the diagram say?

A proof of the source proposition leaves a question open. Did the walker put the
right atoms in the right columns of the right relation?

An atom stands for a Lean term. A relation tells us what to prove about the terms
in a row. We keep the terms and predicates together with the data we draw. We ask
Lean to check the root and each row using the IDs in the projection itself.
`Certified.row` lets us use that proof for a row we read from the diagram.
-/

namespace SpytialLean

/-- Does the relation contain this particular row of atoms? Different proofs
of the row give the reader the same information. -/
@[expose] def JsonDataInstance.HasRow (data : JsonDataInstance) (id : String)
    (atoms : Array String) : Prop :=
  ∃ r ∈ data.relations, r.id = id ∧ ∃ t ∈ r.tuples, t.atoms = atoms

namespace Inspection

/-! The kernel reduces these lookups for every reference. Most IDs share a prefix.
Comparing bytes from the end is cheaper. The next lemmas show that this gives
ordinary string lookup and the usual check for duplicate IDs. -/
namespace AtomId

@[expose] def key (x : String) := x.toByteArray.data.toList.reverse.map UInt8.toNat

theorem key_inj {s t : String} : key s = key t ↔ s = t := by
  simp only [key, List.map_inj_right (fun _ _ => UInt8.toNat_inj.mp),
    List.reverse_inj, Array.toList_inj]
  cases s
  cases t
  simp
  exact ⟨ByteArray.ext, congrArg ByteArray.data⟩

theorem map_inj {xs ys : List String} : xs.map key = ys.map key ↔ xs = ys :=
  List.map_inj_right (fun _ _ => key_inj.mp)

theorem key_beq (s t : String) : (key s == key t) = (s == t) := by
  rw [Bool.eq_iff_iff]
  simp [key_inj]

@[expose] def lookup {α : Type u} (xs : List (String × α)) (id : String) : Option α :=
  (xs.map fun (name, x) => (key name, x)).lookup (key id)

@[simp] theorem lookup_eq {α : Type u} (entries : List (String × α)) (s : String) :
    lookup entries s = entries.lookup s := by
  unfold lookup
  induction entries with
  | nil => rfl
  | cons entry xs ih =>
    cases entry
    simp [List.lookup_cons, key_beq, ih]

theorem nodup_key (xs : List String) : (xs.map key).Nodup ↔ xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.nodup_cons, List.mem_map, key_inj, ih]

end AtomId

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

end Relation

/-- The same datum, with the terms and predicates interpreted by Lean. -/
abbrev Interpretation.{u} := Datum Value.{u} Relation.{u}

@[expose] def Interpretation.atom (I : Interpretation) (id : String) : Option Value :=
  AtomId.lookup (I.atoms.map fun (a, x) => (a.id, x)) id

@[expose] def Interpretation.holds (I : Interpretation) (id : String) : Relation :=
  (AtomId.lookup (I.relations.map fun (r, p) => (r.id, p)) id).getD (fun _ => False)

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
  projected : I.project = d
  shape : validData d = true
  root : I.atom d.root = some input
  rows : Every (fun r => Every (fun t => I.holds r.id (t.atoms.toList.map I.atom))
    r.tuples.toList) d.data.relations.toList

section

variable {d : RootedJsonDataInstance} {input : Value} {I : Interpretation}
  (cert : Certified d input I)

include cert

/-- Even an isolated atom in the projection denotes a value. -/
theorem Certified.atom_defined {id : String} (found : id ∈ d.data.atoms.toList.map JsonAtom.id) :
    (I.atom id).isSome := by
  rw [← cert.projected] at found
  simp only [Datum.project, List.toList_toArray, List.map_map, List.mem_map] at found
  obtain ⟨⟨a, x⟩, mem, rfl⟩ := found
  rw [Interpretation.atom, AtomId.lookup_eq]
  exact List.lookup_isSome_iff.mpr ⟨(a.id, x), List.mem_map.mpr ⟨_, mem, rfl⟩, by simp⟩

/-- Any row read from the output holds of the Lean terms assigned to its atoms. -/
theorem Certified.row {id : String} {ids : Array String} (row : d.data.HasRow id ids) :
    I.holds id (ids.toList.map I.atom) := by
  obtain ⟨r, hr, rfl, t, ht, rfl⟩ := row
  exact (cert.rows.of_mem (x := r) (by simpa using hr)).of_mem (x := t) (by simpa using ht)

end

/-! ## Did we leave anything out? -/

/-- The three questions are independent of the proofs of the rows we did find. -/
structure Covers (d : JsonDataInstance) (q : Inputs) : Prop where
  field : ∀ {id owner}, (id, owner) ∈ q.fields → (id, some owner) ∉ q.tables →
    ∃ child, d.HasRow id #[owner, child]
  fact : ∀ {id args}, (id, args) ∈ q.facts → d.HasRow id args
  observation : ∀ {id args}, (id, args) ∈ q.applications →
    ∃ result, d.HasRow id (args.push result)
  table : ∀ {id owner}, (id, owner) ∈ q.tables → ∃ r ∈ d.relations, r.id = id

@[expose] def Inputs.answers (d : JsonDataInstance) (id : String) (args : Array String) :=
  d.relations.toList.any fun r => r.id == id && r.tuples.toList.any fun t =>
    match t.atoms.toList.reverse with
    | [] => false
    | _ :: xs => xs.map AtomId.key == args.toList.reverse.map AtomId.key

private theorem answered {d : JsonDataInstance} {id : String} {args : Array String}
    (h : Inputs.answers d id args) : ∃ x, d.HasRow id (args.push x) := by
  simp only [Inputs.answers, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨r, hr, rfl, t, ht, matchRow⟩ := h
  split at matchRow
  · contradiction
  · rename_i x xs eq
    refine ⟨x, r, by simpa using hr, rfl, t, by simpa using ht, ?_⟩
    apply Array.ext'
    apply List.reverse_inj.mp
    simp [eq, AtomId.map_inj.mp (eq_of_beq matchRow)]

@[expose] def Inputs.check (q : Inputs) (d : JsonDataInstance) : Bool :=
  (q.fields.all fun f => q.tables.contains (f.1, some f.2) || Inputs.answers d f.1 #[f.2]) &&
  (q.facts.all fun f => d.relations.toList.any fun r =>
    r.id == f.1 && r.tuples.toList.any fun t =>
      t.atoms.toList.map AtomId.key == f.2.toList.map AtomId.key) &&
  (q.applications.all fun a => Inputs.answers d a.1 a.2) &&
  (q.tables.all fun t => d.relations.toList.any fun r => r.id == t.1)

/-- Check the finite inputs against the final projection, after all row sharing. -/
theorem coverage {d : JsonDataInstance} {q : Inputs} (ok : q.check d) : Covers d q := by
  simp only [Inputs.check, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    List.contains_iff_mem, beq_iff_eq, AtomId.map_inj, Array.toList_inj] at ok
  obtain ⟨⟨⟨fields, facts⟩, apps⟩, tables⟩ := ok
  constructor
  · intro id owner hf ordinary
    exact answered (args := #[owner]) ((fields _ hf).resolve_left ordinary)
  · intro id args hf
    obtain ⟨r, hr, eq, t, ht, row⟩ := facts _ hf
    exact ⟨r, by simpa using hr, eq, t, by simpa using ht, row⟩
  · exact fun ha => answered (apps _ ha)
  · intro id owner ht
    obtain ⟨r, hr, eq⟩ := tables _ ht
    exact ⟨r, by simpa using hr, eq⟩

end Inspection

end SpytialLean
