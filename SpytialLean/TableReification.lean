module

public import SpytialLean.RelationalizerCore
public import SpytialLean.ReifyCore

namespace SpytialLean

/-- Select one owner's rows by the qualified relation ID. The registered empty relation is
observable: a missing table is an error, whereas a present, empty predicate is always false. -/
@[expose] public def JsonDataInstance.tableRows (datum : JsonDataInstance) (owner field : String) :
    Except ReifyError (List JsonTuple) := do
  let atom ← datum.atom owner
  let id := fieldRelationId atom.type field
  unless datum.relations.any (·.id == id) do
    return ← reifyError s!"reify: missing table '{field}'"
  let rows := (datum.fieldTuples atom.type field).filter (fun row => row.atoms[0]? == some owner)
  for row in rows do
    unless row.types.size == row.atoms.size do
      return ← reifyError s!"reify: invalid column types in table '{field}'"
    for (column, type) in row.atoms.toList.zip row.types.toList do
      discard <| datum.expectAtom column type
  return rows

namespace TableReification

open RelationalizerCore

/-- Read the input of a unary table using the ordinary reifier for its domain type.
Multi-argument tables use a reader for the whole ordered list of input columns. -/
public def unary {ι : Type u} [SpytialReify ι] (datum : JsonDataInstance) (fuel : Nat) :
    List String → Except ReifyError ι
  | [id] => SpytialReify.decodeAt datum id fuel
  | _ => reifyError "reify: expected one table input"

private def functionEntry (readArgs : List String → Except ReifyError ι)
    (readResult : String → Except ReifyError β) (row : JsonTuple) : Except ReifyError (ι × β) :=
  let columns := row.atoms.toList.tail
  match columns.getLast? with
  | none => reifyError "reify: missing function result column"
  | some result => (readArgs columns.dropLast).bind fun args =>
      (readResult result).map fun value => (args, value)

private def totalFunction [DecidableEq ι] (domain : List ι) (covers : ∀ x, x ∈ domain)
    (entries : List (ι × β)) : Except ReifyError (ι → β) :=
  if (entries.map Prod.fst).Nodup then
    if total : ∀ x ∈ domain, (entries.lookup x).isSome = true then
      .ok fun x => (entries.lookup x).get (total x (covers x))
    else reifyError "reify: missing function input"
  else reifyError "reify: duplicate function input"

/-- Reconstruct a finite function, including a function on the empty domain. Only the domain
enumeration and the schema for its columns are supplied by the caller. -/
public def reifyFunction {ι : Type u} {β : Type v} [DecidableEq ι] [SpytialReify β]
    (datum : JsonDataInstance) (owner field : String) (fuel : Nat)
    (domain : List ι) (covers : ∀ x, x ∈ domain) (readArgs : List String → Except ReifyError ι) :
    Except ReifyError (ι → β) :=
  (datum.tableRows owner field).bind fun rows =>
    (rows.mapM (functionEntry readArgs (fun id => SpytialReify.decodeAt datum id fuel))).bind
      (totalFunction domain covers)

/-- Interpret a completely tabulated predicate by membership in its positive rows. -/
public def reifyPredicate {ι : Type u} (datum : JsonDataInstance) (owner field : String)
    (readArgs : List String → Except ReifyError ι) : Except ReifyError (ι → Prop) :=
  (datum.tableRows owner field).bind fun rows =>
    (rows.mapM fun row => readArgs row.atoms.toList.tail).map fun positive x => x ∈ positive

private theorem mapM_entries {encode : ι → σ} {read : σ → Except ReifyError β} {f : ι → β}
    (points : List ι) (each : ∀ x ∈ points, read (encode x) = .ok (f x)) :
    (points.map encode).mapM read = .ok (points.map f) := by
  induction points with
  | nil => rfl
  | cons x xs ih =>
      simp [List.mapM_cons, each x (by simp), ih (fun y h => each y (by simp [h])),
        Bind.bind, Pure.pure, Except.bind, Except.pure]

private theorem lookup_point [DecidableEq ι] (f : ι → β) (points : List ι) {x : ι}
    (present : x ∈ points) : (points.map fun p => (p, f p)).lookup x = some (f x) := by
  induction points with
  | nil => simp at present
  | cons p ps ih =>
      by_cases same : x = p
      · simp [same]
      · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr same,
          ih ((List.mem_cons.mp present).resolve_left same)]

/-- Inverse of data tabulation. Each row is the tuple emitted by the walker's data rule.
The recursive premises only decode its input columns and result atom. -/
public theorem reifyFunction_tabulation {ι : Type u} {β : Type v} [DecidableEq ι] [SpytialReify β]
    {datum : JsonDataInstance} {owner field : String} {fuel : Nat}
    (domain : List ι) (covers : ∀ x, x ∈ domain) (unique : domain.Nodup)
    (f : ι → β) (inputs : ι → Array String) (result : ι → String) (types : Array String)
    (readArgs : List String → Except ReifyError ι)
    (emitted : datum.tableRows owner field = .ok (domain.map fun x =>
      functionTuple owner (inputs x) (result x) types))
    (args : ∀ x ∈ domain, readArgs (inputs x).toList = .ok x)
    (results : ∀ x ∈ domain, SpytialReify.decodeAt datum (result x) fuel = .ok (f x)) :
    reifyFunction datum owner field fuel domain covers readArgs = .ok f := by
  have entries := mapM_entries (encode := fun x => functionTuple owner (inputs x) (result x) types)
    (read := functionEntry readArgs (fun id => SpytialReify.decodeAt datum id fuel))
    (f := fun x => (x, f x)) domain (fun x member => by
      simp [functionEntry, functionTuple, args x member, results x member, Except.bind, Except.map])
  have total (x : ι) : ((domain.map fun p => (p, f p)).lookup x).isSome = true := by
    rw [lookup_point f domain (covers x)]
    rfl
  simp only [reifyFunction, emitted, Except.bind, entries, totalFunction]
  have keys : ((domain.map fun p => (p, f p)).map Prod.fst).Nodup := by
    simpa [List.map_map, Function.comp_def] using unique
  rw [if_pos keys, dif_pos (fun x _ => total x)]
  congr 1
  funext x
  simp [lookup_point f domain (covers x)]

/-- Inverse of predicate tabulation. Only true points need atoms, even when every point is false. -/
public theorem reifyPredicate_tabulation {ι : Type u} {datum : JsonDataInstance} {owner field : String}
    (domain : List ι) (covers : ∀ x, x ∈ domain) (p : ι → Prop) [DecidablePred p]
    (inputs : ι → Array String) (types : Array String) (readArgs : List String → Except ReifyError ι)
    (emitted : datum.tableRows owner field = .ok ((domain.filter p).map fun x =>
      predicateTuple owner (inputs x) types))
    (args : ∀ x ∈ domain, p x → readArgs (inputs x).toList = .ok x) :
    reifyPredicate datum owner field readArgs = .ok p := by
  have entries := mapM_entries (encode := fun x => predicateTuple owner (inputs x) types)
    (read := fun row => readArgs row.atoms.toList.tail) (f := id) (domain.filter p)
    (fun x member => by
      obtain ⟨mem, yes⟩ := List.mem_filter.mp member
      simpa [predicateTuple] using args x mem (of_decide_eq_true yes))
  simp only [reifyPredicate, emitted, Except.bind, entries, List.map_id, Except.map]
  congr 1
  funext x
  exact propext (by simp [covers x])

end TableReification

/-- A root lambda owns its table under `maps`. Use this decoder with the target domain and a
reader for its input columns, e.g. `TableReification.unary` for a single binder. -/
@[expose, instance_reducible] public def SpytialReify.ofFunctionTable {ι : Type u} {β : Type v}
    [DecidableEq ι] [SpytialReify β]
    (domain : List ι) (covers : ∀ x, x ∈ domain)
    (readArgs : JsonDataInstance → Nat → List String → Except ReifyError ι) : SpytialReify (ι → β) where
  reifyAt datum root fuel :=
    TableReification.reifyFunction datum root "maps" fuel domain covers (readArgs datum fuel)

/-- A root predicate uses the same owner and field, with one row per true input. -/
@[expose, instance_reducible] public def SpytialReify.ofPredicateTable {ι : Type u}
    (readArgs : JsonDataInstance → Nat → List String → Except ReifyError ι) : SpytialReify (ι → Prop) where
  reifyAt datum root fuel := TableReification.reifyPredicate datum root "maps" (readArgs datum fuel)

end SpytialLean
