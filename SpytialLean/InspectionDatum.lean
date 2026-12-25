module

public import SpytialLean.RelationalizerCore

public section

/-!
# What do we send to the widget?

When we add an atom or a relation we also keep its meaning in Lean. We can
then ask Lean for a proof about the diagram. The widget only needs the atoms
and relations. `Datum.project` drops the meanings and keeps the order of the rows.
-/

namespace SpytialLean.Inspection

structure Datum (α : Type u) (ρ : Type v) where
  root : String
  atoms : List (JsonAtom × α)
  relations : List (JsonRelation × ρ)

/-- The only information the renderer needs. Preserve the order of atoms, relations and columns. -/
@[expose] def Datum.project (d : Datum α ρ) : RootedJsonDataInstance :=
  ⟨d.root, ⟨⟨d.atoms.map Prod.fst⟩, ⟨d.relations.map Prod.fst⟩⟩⟩

/-- Changing how we store the Lean terms and predicates leaves the diagram data alone. -/
@[expose] def Datum.map (d : Datum α ρ) (atom : α → β) (rel : ρ → σ) : Datum β σ :=
  ⟨d.root, d.atoms.map (Prod.map id atom), d.relations.map (Prod.map id rel)⟩

@[simp] theorem Datum.project_map (d : Datum α ρ) (atom : α → β) (rel : ρ → σ) :
    (d.map atom rel).project = d.project := by
  simp [map, project, Function.comp_def]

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

end SpytialLean.Inspection

namespace SpytialLean.RelationalizerCore

/-- Pair the atoms and relations with their meanings in the order the graph gives them. -/
@[expose] def Graph.finish (g : Graph) (root : String) (atom : String → α) (rel : String → ρ) :
    Inspection.Datum α ρ where
  root := root
  atoms := g.atoms.toList.map fun a => (a, atom a.id)
  relations := g.relations.toArray.toList.map fun (id, r) =>
    (⟨id, r.name, r.types, r.tuples⟩, rel id)

/-- This is the very datum used by the structural reconstruction proofs. -/
theorem Graph.project_finish (g : Graph) (root : String) (atom : String → α) (rel : String → ρ) :
    (g.finish root atom rel).project = ⟨root, g.toDataInstance⟩ := by
  simp [finish, Inspection.Datum.project, toDataInstance, Function.comp_def]
  apply Array.ext'
  simp

end SpytialLean.RelationalizerCore
