module

public import SpytialLean.RelationalizerCore
public import SpytialLean.ReifyCore
import all SpytialLean.StructuralEncoding
import Std.Data.HashMap.Lemmas

namespace SpytialLean

/-- Validate the tuple-local type signatures against the atoms. -/
@[expose] public def JsonDataInstance.validTableRow (datum : JsonDataInstance) (row : JsonTuple) : Bool :=
  row.types.size == row.atoms.size &&
    (row.atoms.toList.zip row.types.toList).all fun (id, type) => (datum.expectAtom id type).isOk

/-- A field relation is registered per type. With no rows for this owner, only a sole owner
of that type can claim an empty table. Otherwise the walker may have skipped this owner. -/
@[expose] public def JsonDataInstance.tableRows (datum : JsonDataInstance) (owner field : String) :
    Except ReifyError (List JsonTuple) := do
  let atom ← datum.atom owner
  let relations := datum.relations.toList.filter (·.id == fieldRelationId atom.type field)
  if relations.isEmpty then return ← reifyError s!"reify: missing table '{field}'"
  let rows := (relations.flatMap (·.tuples.toList)).filter (fun row => row.atoms[0]? == some owner)
  if rows.isEmpty && datum.atoms.any (fun a => a.type == atom.type && a.id != owner) then
    return ← reifyError s!"reify: empty table '{field}' has ambiguous ownership"
  unless rows.all datum.validTableRow do return ← reifyError s!"reify: invalid table '{field}'"
  return rows

namespace TableReification

open RelationalizerCore

/-- Conditions on the graph before writing a fresh owner's table. Column signatures must
describe existing atoms. Empty tables need an unambiguous owner in the ordinary datum. -/
public structure Writable (graph : Graph) (owner : JsonAtom) (field : String)
    (rows : List JsonTuple) : Prop where
  ownerAtom : graph.toDataInstance.atom owner.id = .ok owner
  fresh : ∀ rel, graph.relations[fieldRelationId owner.type field]? = some rel →
    ∀ row ∈ rel.tuples.toList, row.atoms[0]? ≠ some owner.id
  owned : ∀ row ∈ rows, row.atoms[0]? = some owner.id
  typed : ∀ row ∈ rows, graph.toDataInstance.validTableRow row = true
  unambiguous : rows = [] → graph.atoms.any (fun a => a.type == owner.type && a.id != owner.id) = false

/-- Reading the production table write recovers precisely the rows supplied for this owner. -/
public theorem tableRows_writeTable (g : Graph) (owner : JsonAtom) (field : String)
    (types : Array String) (rows : List JsonTuple) (ready : Writable g owner field rows) :
    (g.writeTable owner.type field types rows.toArray).toDataInstance.tableRows owner.id field =
      .ok rows := by
  let id := fieldRelationId owner.type field
  let prior := g.relations.getD id { name := field, types, tuples := #[] }
  let out := g.writeTable owner.type field types rows.toArray
  have found : out.relations[id]? = some { prior with tuples := prior.tuples ++ rows.toArray } := by
    simp [out, Graph.writeTable, id, prior]
  have old : prior.tuples.toList.filter (fun row => row.atoms[0]? == some owner.id) = [] := by
    cases h : g.relations[id]? with
    | none => simp [prior, Std.HashMap.getD_eq_getD_getElem?, h]
    | some rel =>
      simp only [prior, Std.HashMap.getD_eq_getD_getElem?, h, Option.getD_some]
      exact List.filter_eq_nil_iff.mpr fun r m => by simpa using ready.fresh rel h r m
  have current : rows.filter (fun r => r.atoms[0]? == some owner.id) = rows :=
    List.filter_eq_self.mpr fun r m => by simp [ready.owned r m]
  have atoms : out.toDataInstance.atom owner.id = .ok owner := ready.ownerAtom
  have valid : rows.all out.toDataInstance.validTableRow = true := List.all_eq_true.mpr ready.typed
  have empty : (rows.isEmpty && out.atoms.any (fun a => a.type == owner.type && a.id != owner.id)) = false := by
    cases rows with
    | nil => exact ready.unambiguous rfl
    | cons => rfl
  change out.toDataInstance.tableRows owner.id field = _
  unfold JsonDataInstance.tableRows
  rw [atoms]
  have selected := StructuralEncoding.relation_filter_of_get found
  dsimp only [id] at selected
  simp only [Bind.bind, Except.bind]
  rw [selected]
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Array.toList_append,
    List.filter_append, old, current, List.nil_append]
  rw [show out.toDataInstance.atoms = out.atoms from rfl, empty, valid]
  rfl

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

private def totalFunction [DecidableEq ι] [DecidableEq β] (domain : List ι) (covers : ∀ x, x ∈ domain)
    (entries : List (ι × β)) : Except ReifyError (ι → β) :=
  if ∀ row ∈ entries, entries.lookup row.1 = some row.2 then
    if total : ∀ x ∈ domain, (entries.lookup x).isSome = true then
      .ok fun x => (entries.lookup x).get (total x (covers x))
    else reifyError "reify: missing function input"
  else reifyError "reify: conflicting function results"

/-- Reconstruct a finite function, including a function on the empty domain. Only the domain
enumeration and the schema for its columns are supplied by the caller. -/
public def reifyFunction {ι : Type u} {β : Type v} [DecidableEq ι] [DecidableEq β] [SpytialReify β]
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
public theorem reifyFunction_of_rows {ι : Type u} {β : Type v} [DecidableEq ι] [DecidableEq β] [SpytialReify β]
    {datum : JsonDataInstance} {owner field : String} {fuel : Nat}
    (domain : List ι) (covers : ∀ x, x ∈ domain)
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
  have consistent : ∀ row ∈ domain.map (fun p => (p, f p)),
      (domain.map fun p => (p, f p)).lookup row.1 = some row.2 := by
    intro row h
    obtain ⟨x, member, rfl⟩ := List.mem_map.mp h
    exact lookup_point f domain member
  rw [if_pos consistent, dif_pos (fun x _ => total x)]
  congr 1
  funext x
  simp [lookup_point f domain (covers x)]

/-- Inverse of predicate tabulation. Only true points need atoms, even when every point is false. -/
public theorem reifyPredicate_of_rows {ι : Type u} {datum : JsonDataInstance} {owner field : String}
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

/-- Building the graph of a total finite function and then reading it recovers the function.
The recursive premises concern the input and result atoms at each point. -/
public theorem reifyFunction_writeTable [DecidableEq ι] [DecidableEq β] [SpytialReify β]
    (graph : Graph) (owner : JsonAtom) (field : String) (types : Array String)
    (domain : List ι) (covers : ∀ x, x ∈ domain) (f : ι → β)
    (inputs : ι → Array String) (result : ι → String) (fuel : Nat)
    (readArgs : JsonDataInstance → List String → Except ReifyError ι) :
    let rows := domain.map fun x => functionTuple owner.id (inputs x) (result x) types
    let points := domain.map fun x => (inputs x, result x)
    let datum := (graph.writeFunctionTable owner.id owner.type field types points.toArray).toDataInstance
    Writable graph owner field rows →
    (∀ x ∈ domain, readArgs datum (inputs x).toList = .ok x) →
    (∀ x ∈ domain, SpytialReify.decodeAt datum (result x) fuel = .ok (f x)) →
    reifyFunction datum owner.id field fuel domain covers (readArgs datum) = .ok f := by
  intro rows points datum ready args results
  have emitted := tableRows_writeTable graph owner field types rows ready
  have eqRows : datum.tableRows owner.id field = .ok rows := by
    simpa [datum, points, rows, Graph.writeFunctionTable, List.map_toArray,
      List.map_map, Function.comp_def] using emitted
  exact reifyFunction_of_rows domain covers f inputs result types _ eqRows args results

/-- Writing a predicate's positive points and reading their extension recovers the predicate. -/
public theorem reifyPredicate_writeTable (graph : Graph) (owner : JsonAtom) (field : String)
    (types : Array String) (domain : List ι) (covers : ∀ x, x ∈ domain)
    (p : ι → Prop) [DecidablePred p] (inputs : ι → Array String)
    (readArgs : JsonDataInstance → List String → Except ReifyError ι) :
    let rows := (domain.filter p).map fun x => predicateTuple owner.id (inputs x) types
    let positive := (domain.filter p).map inputs
    let datum := (graph.writePredicateTable owner.id owner.type field types positive.toArray).toDataInstance
    Writable graph owner field rows →
    (∀ x ∈ domain, p x → readArgs datum (inputs x).toList = .ok x) →
    reifyPredicate datum owner.id field (readArgs datum) = .ok p := by
  intro rows positive datum ready args
  have emitted := tableRows_writeTable graph owner field types rows ready
  have eqRows : datum.tableRows owner.id field = .ok rows := by
    simpa [datum, positive, rows, Graph.writePredicateTable, List.map_toArray,
      List.map_map, Function.comp_def] using emitted
  exact reifyPredicate_of_rows domain covers p inputs types _ eqRows args

end TableReification

/-- A root lambda owns its table under `maps`. Use this decoder with the target domain and a
reader for its input columns, e.g. `TableReification.unary` for a single binder. -/
@[expose, instance_reducible] public def SpytialReify.ofFunctionTable {ι : Type u} {β : Type v}
    [DecidableEq ι] [DecidableEq β] [SpytialReify β]
    (rootType : String) (domain : List ι) (covers : ∀ x, x ∈ domain)
    (readArgs : JsonDataInstance → Nat → List String → Except ReifyError ι) : SpytialReify (ι → β) where
  reifyAt datum root fuel := (datum.expectAtom root rootType).bind fun _ =>
    TableReification.reifyFunction datum root "maps" fuel domain covers (readArgs datum fuel)

/-- A root predicate uses the same owner and field, with one row per true input. -/
@[expose, instance_reducible] public def SpytialReify.ofPredicateTable {ι : Type u}
    (rootType : String) (readArgs : JsonDataInstance → Nat → List String → Except ReifyError ι) :
    SpytialReify (ι → Prop) where
  reifyAt datum root fuel := (datum.expectAtom root rootType).bind fun _ =>
    TableReification.reifyPredicate datum root "maps" (readArgs datum fuel)

end SpytialLean
