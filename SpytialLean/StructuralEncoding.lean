module

public import SpytialLean.ReifyCore
public import SpytialLean.RelationalizerCore
import Std.Data.HashMap.Lemmas
import Std.Data.String.ToNat

namespace SpytialLean.StructuralEncoding

open SpytialLean.RelationalizerCore

/-!
# Correctness of relationalization without sharing

`walk_asWritten_represents` proves that each occurrence in a well-formed value retains its
literal or unique constructor membership and its named fields. The proof tracks fresh atom IDs,
unique field targets and preservation of earlier tuples as the datum grows. It also shows
that the final atom count bounds the recursion depth needed to read the value.

`Graph.addFreshNode` specifies the recursive case. `Engine.addNode_asWritten` connects that
specification to the implementation, so the theorem applies directly to `RelationalizerCore.walk`.
-/

theorem filter_key_eq_singleton {α β : Type} [BEq β] [LawfulBEq β]
    (key : α → β) (xs : List α) (x : α)
    (nodup : (xs.map key).Nodup) (mem : x ∈ xs) :
    xs.filter (fun y => key y == key x) = [x] := by
  induction xs with
  | nil => simp at mem
  | cons head tail ih =>
      simp only [List.map_cons, List.nodup_cons] at nodup
      rcases nodup with ⟨headFresh, tailNodup⟩
      simp only [List.mem_cons] at mem
      rcases mem with rfl | tailMem
      · simp only [beq_self_eq_true, List.filter_cons_of_pos]
        have noMatch : tail.filter (fun y => key y == key x) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y yMem
          simp only [Bool.not_eq_true, beq_eq_false_iff_ne]
          intro equal
          apply headFresh
          rw [← equal]
          exact List.mem_map_of_mem yMem
        simp [noMatch]
      · have keyNe : key head ≠ key x := by
          intro equal
          apply headFresh
          rw [equal]
          exact List.mem_map_of_mem tailMem
        simp [keyNe, ih tailNodup tailMem]

theorem atom_ok_of_mem {datum : JsonDataInstance} {atom : JsonAtom}
    (nodup : (datum.atoms.toList.map JsonAtom.id).Nodup)
    (mem : atom ∈ datum.atoms.toList) :
    datum.atom atom.id = .ok atom := by
  unfold JsonDataInstance.atom
  rw [filter_key_eq_singleton JsonAtom.id datum.atoms.toList atom nodup mem]

private def relationOfEntry (entry : String × RelationData) : JsonRelation :=
  { id := entry.1, name := entry.2.name, types := entry.2.types, tuples := entry.2.tuples }

theorem relation_filter_of_get {graph : Graph} {id : String} {relation : RelationData}
    (found : graph.relations[id]? = some relation) :
    (graph.toDataInstance.relations.toList.filter (fun relation => relation.id == id)) =
      [{ id, name := relation.name, types := relation.types, tuples := relation.tuples }] := by
  have member : (id, relation) ∈ graph.relations.toList := by
    simpa [Std.HashMap.mem_toList_iff_getElem?_eq_some] using found
  have nodup : (graph.relations.toList.map fun entry => entry.1).Nodup := by
    simpa [Std.HashMap.map_fst_toList_eq_keys] using graph.relations.nodup_keys
  have filtered := filter_key_eq_singleton (fun entry => entry.1)
    graph.relations.toList (id, relation) nodup member
  simp only [Graph.toDataInstance, Array.toList_map, Std.HashMap.toList_toArray]
  change (List.map relationOfEntry graph.relations.toList).filter
    (fun relation => relation.id == id) = [_]
  rw [List.filter_map]
  change List.map relationOfEntry
    (graph.relations.toList.filter (fun entry => entry.1 == id)) = [_]
  rw [filtered]
  rfl

theorem child_ok_of_mem {graph : Graph}
    {owner child field ownerType childType ownerLabel childLabel : String}
    {relation : RelationData}
    (atomNodup : (graph.atoms.toList.map JsonAtom.id).Nodup)
    (ownerMem : { id := owner, type := ownerType, label := ownerLabel } ∈ graph.atoms.toList)
    (childMem : { id := child, type := childType, label := childLabel } ∈ graph.atoms.toList)
    (relationFound : graph.relations[fieldRelationId ownerType field]? = some relation)
    (ownerNodup : (relation.tuples.toList.map fun tuple => tuple.atoms[0]?).Nodup)
    (tupleMem : { atoms := #[owner, child], types := #[ownerType, childType] } ∈
      relation.tuples.toList) :
    graph.toDataInstance.child owner field = .ok child := by
  have ownerOk : graph.toDataInstance.atom owner =
      .ok { id := owner, type := ownerType, label := ownerLabel } :=
    by simpa [Graph.toDataInstance] using
      atom_ok_of_mem (datum := graph.toDataInstance) atomNodup ownerMem
  have childOk : graph.toDataInstance.atom child =
      .ok { id := child, type := childType, label := childLabel } :=
    by simpa [Graph.toDataInstance] using
      atom_ok_of_mem (datum := graph.toDataInstance) atomNodup childMem
  have relationFilter := relation_filter_of_get relationFound
  have tupleFilter := filter_key_eq_singleton (fun tuple => tuple.atoms[0]?)
    relation.tuples.toList { atoms := #[owner, child], types := #[ownerType, childType] }
    ownerNodup tupleMem
  have tupleFilter' : relation.tuples.toList.filter (fun tuple => tuple.atoms[0]? == some owner) =
      [{ atoms := #[owner, child], types := #[ownerType, childType] }] := by
    simpa using tupleFilter
  unfold JsonDataInstance.child
  simp_all [JsonDataInstance.fieldTuples, Bind.bind, Pure.pure, Except.bind, Except.pure]

namespace Node

mutual
  @[expose] public def asWritten : Node typeKey valueKey → Node typeKey valueKey
    | .value _ type label fields => .value .asWritten type label (asWrittenFields fields)

  @[expose] public def asWrittenFields : List (String × Node typeKey valueKey) →
      List (String × Node typeKey valueKey)
    | [] => []
    | (name, child) :: fields => (name, asWritten child) :: asWrittenFields fields
end

mutual
  /-- Number of nodes on a longest root-to-leaf path, counting both endpoints. -/
  @[expose] public def depth : Node typeKey valueKey → Nat
    | .value _ _ _ fields => depthFields fields + 1

  @[expose] public def depthFields : List (String × Node typeKey valueKey) → Nat
    | [] => 0
    | (_, child) :: fields => max (depth child) (depthFields fields)
end

mutual
  def count : Node typeKey valueKey → Nat
    | .value _ _ _ fields => countFields fields + 1

  def countFields : List (String × Node typeKey valueKey) → Nat
    | [] => 0
    | (_, child) :: fields => count child + countFields fields + 1
end

mutual
  def atomCount : Node typeKey valueKey → Nat
    | .value _ _ _ fields => atomCountFields fields + 1

  def atomCountFields : List (String × Node typeKey valueKey) → Nat
    | [] => 0
    | (_, child) :: fields => atomCount child + atomCountFields fields
end

mutual
  theorem depth_le_atomCount (node : Node typeKey valueKey) :
      depth node ≤ atomCount node := by
    cases node with
    | value identity type label fields =>
        simp only [depth, atomCount]
        exact Nat.add_le_add_right (depthFields_le_atomCountFields fields) 1

  theorem depthFields_le_atomCountFields
      (fields : List (String × Node typeKey valueKey)) :
      depthFields fields ≤ atomCountFields fields := by
    cases fields with
    | nil => simp [depthFields, atomCountFields]
    | cons field fields =>
        rcases field with ⟨name, child⟩
        simp only [depthFields, atomCountFields]
        have childLe := depth_le_atomCount child
        have fieldsLe := depthFields_le_atomCountFields fields
        exact Nat.max_le.mpr ⟨by omega, by omega⟩
end

def fieldNames : Node typeKey valueKey → List String
  | .value _ _ _ fields => fields.map Prod.fst

mutual
  @[expose] public def WellFormed : Node typeKey valueKey → Prop
    | .value _ _ _ fields => FieldsWellFormed fields

  @[expose] public def FieldsWellFormed : List (String × Node typeKey valueKey) → Prop
    | [] => True
    | (name, child) :: fields =>
        name ∉ fields.map Prod.fst ∧ WellFormed child ∧ FieldsWellFormed fields
end

@[expose] public def headRepresents (datum : JsonDataInstance) (root type : String)
    (head : Head) (fields : Bool) : Bool :=
  match head with
  | .ctor _ name => datum.constructorRepresents root type name fields
  | .literal text =>
    match datum.expectAtom root type with
    | .error _ => false
    | .ok atom => atom.label == text && fields

@[expose] public def representsAt (datum : JsonDataInstance) (root : String) :
    Nat → Node typeKey valueKey → Bool
  | 0, _ => false
  | fuel + 1, .value _ type label fields =>
      headRepresents datum root type label <|
        fields.all fun (name, child) =>
          datum.childRepresentsWith root name
            (fun childRoot _ => representsAt datum childRoot fuel child) child
termination_by fuel => fuel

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

private theorem depthFields_le_iff {fields : List (String × Node T V)} {k : Nat} :
    depthFields fields ≤ k ↔ ∀ field ∈ fields, depth field.2 ≤ k := by
  induction fields with
  | nil => simp [depthFields]
  | cons field fields ih =>
    cases field
    simp [depthFields, Nat.max_le, ih]

/-- Once we know that an atom represents a node, its depth is the exact amount of
recursion needed to check it. Each field starts with the same remaining allowance. -/
public theorem representsAt_iff_depth {d : JsonDataInstance} {a : String} {k : Nat}
    {n : Node T V} (represented : representsAt d a k n = true) (m : Nat) :
    representsAt d a m n = true ↔ depth n ≤ m := by
  induction k generalizing a n m with
  | zero => simp [representsAt] at represented
  | succ k ih =>
    cases n with | value identity type head fields =>
    cases m with
    | zero => simp [representsAt, depth]
    | succ m =>
      obtain ⟨valid, children⟩ := representsAt_succ_iff.mp represented
      rw [representsAt_succ_iff, and_iff_right valid, depth, Nat.succ_le_succ_iff,
        depthFields_le_iff]
      apply forall_congr'
      intro field
      apply forall_congr'
      intro member
      obtain ⟨child, found, rep⟩ := children field member
      simp only [found, Except.ok.injEq, exists_eq_left', ih rep m]

end Node

def atomId (index : Nat) : String := s!"atom_{index}"

theorem atomId_injective : Function.Injective atomId := by
  intro left right equality
  apply (Nat.repr_inj).mp
  exact (String.append_right_inj "atom_").mp equality

def tupleOwner? (tuple : JsonTuple) : Option String := tuple.atoms[0]?

def fieldTuple (owner child ownerType childType : String) : JsonTuple :=
  { atoms := #[owner, child], types := #[ownerType, childType] }

/-- The empty list also describes an absent structural relation. -/
def Graph.rows (graph : Graph) (id : String) : List JsonTuple :=
  (graph.relations[id]?.map (·.tuples.toList)).getD []

theorem Graph.rows_of_get {id : String} (found : graph.relations[id]? = some rel) :
    rows graph id = rel.tuples.toList := by simp [rows, found]

theorem Graph.mem_rows {id : String} :
    t ∈ rows graph id ↔ ∃ rel, graph.relations[id]? = some rel ∧ t ∈ rel.tuples.toList := by
  cases h : graph.relations[id]? <;> simp [rows, h]

theorem Graph.rows_addTuple {id : String} :
    rows (graph.addTuple name types t id) key =
      rows graph key ++ (if id = key then [t] else []) := by
  by_cases h : id = key
  · subst key
    cases found : graph.relations[id]? <;>
      simp [rows, Graph.addTuple, Std.HashMap.getD_eq_getD_getElem?, found]
  · simp [rows, Graph.addTuple, Std.HashMap.getElem?_insert, h]

def Graph.FieldFree (graph : Graph) (owner id : String) : Prop :=
  some owner ∉ (rows graph id).map tupleOwner?

def Graph.HasId (graph : Graph) (id : String) : Prop :=
  ∃ atom, atom ∈ graph.atoms.toList ∧ atom.id = id

/-- A constructor fact includes the absence of competing memberships for this owner. -/
def Graph.Marks (graph : Graph) (root type : String) : Head → Prop
  | .literal _ => True
  | .ctor _ ctor => ∀ key t, isConstructorId key = true → tupleOwner? t = some root →
      (t ∈ rows graph key ↔
        key = constructorRelationId ctor ∧ t = { atoms := #[root], types := #[type] })

/-- Adding fields or allocating another atom preserves both positive rows and
the uniqueness of the constructor at every existing atom. -/
structure Graph.Subgraph (smaller larger : Graph) : Prop where
  atoms : ∀ atom, atom ∈ smaller.atoms.toList → atom ∈ larger.atoms.toList
  tuples : ∀ id t, t ∈ rows smaller id → t ∈ rows larger id
  marks : ∀ root type head, HasId smaller root →
    Marks smaller root type head → Marks larger root type head

structure Graph.Valid (graph : Graph) : Prop where
  atomIdsNodup : (graph.atoms.toList.map JsonAtom.id).Nodup
  atomIdsBelow : ∀ atom ∈ graph.atoms.toList,
    ∃ index, index < graph.nextId ∧ atom.id = atomId index
  relationOwnersNodup : ∀ id, ((rows graph id).map tupleOwner?).Nodup
  relationOwnersBelow : ∀ id owner, some owner ∈ (rows graph id).map tupleOwner? →
    ∃ index, index < graph.nextId ∧ owner = atomId index

theorem Graph.Valid.empty : Valid ({} : Graph) := by
  constructor <;> simp [rows]

theorem Graph.Valid.oldId_ne_fresh {id : String} (valid : Valid graph)
    (old : HasId graph id) : id ≠ atomId graph.nextId := by
  rintro equality
  rcases old with ⟨atom, atomMem, atomIdEq⟩
  rcases valid.atomIdsBelow atom atomMem with ⟨index, indexLt, belowEq⟩
  have : index = graph.nextId := atomId_injective (belowEq.symm.trans (atomIdEq.trans equality))
  omega

theorem Graph.Valid.fresh_free (valid : Valid graph) (key : String) :
    FieldFree graph (atomId graph.nextId) key := by
  intro member
  obtain ⟨index, lt, eq⟩ := valid.relationOwnersBelow key _ member
  have := atomId_injective eq
  omega

theorem Graph.Valid.addTuple {id : String} {atom : JsonAtom} (valid : Valid graph)
    (free : FieldFree graph atom.id id) (mem : atom ∈ graph.atoms.toList)
    (owner : tupleOwner? t = some atom.id) :
    Valid (graph.addTuple name types t id) := by
  refine ⟨valid.atomIdsNodup, valid.atomIdsBelow, ?_, ?_⟩
  · intro key
    rw [rows_addTuple]
    split
    · subst key
      simpa [List.nodup_append, valid.relationOwnersNodup, owner, FieldFree] using free
    · simpa using valid.relationOwnersNodup key
  · intro key queried member
    rw [rows_addTuple, List.map_append, List.mem_append] at member
    rcases member with old | new
    · exact valid.relationOwnersBelow _ _ old
    · split at new <;> simp [owner] at new
      subst queried
      exact valid.atomIdsBelow atom mem

theorem Graph.Valid.addField (valid : Valid graph)
    (free : FieldFree graph owner (fieldRelationId ownerType name))
    (mem : { id := owner, type := ownerType, label := ownerLabel } ∈ graph.atoms.toList) :
    Valid (graph.addField name owner ownerType child childType) :=
  valid.addTuple free mem rfl

theorem Graph.FieldFree.addField_of_id_ne (free : FieldFree graph protectedOwner target)
    (different : fieldRelationId ownerType addedName ≠ target) :
    FieldFree (graph.addField addedName owner ownerType child childType) protectedOwner target := by
  simpa [FieldFree, Graph.addField, rows_addTuple, different] using free

theorem Graph.FieldFree.addField_of_owner_ne (free : FieldFree graph protectedOwner target)
    (different : owner ≠ protectedOwner) :
    FieldFree (graph.addField addedName owner ownerType child childType) protectedOwner target := by
  unfold FieldFree at *
  rw [Graph.addField, rows_addTuple]
  split <;> simp [free, tupleOwner?, Ne.symm different, different] at *

def Graph.allocateAtom (graph : Graph) (type : String) (head : Head) : String × Graph :=
  let (id, graph) := graph.freshId
  (id, graph.addStructuralAtom { id, type, label := head.label } head)

theorem Graph.Valid.allocateBare (valid : Valid graph) :
    let (id, next) := graph.freshId
    Valid (next.addAtom { id, type, label }) := by
  dsimp [Graph.freshId, Graph.addAtom]
  refine ⟨?_, ?_, valid.relationOwnersNodup, ?_⟩
  · change ((graph.atoms.push _).toList.map JsonAtom.id).Nodup
    rw [Array.toList_push, List.map_append, List.nodup_append]
    refine ⟨valid.atomIdsNodup, by simp, ?_⟩
    intro old oldMem new newMem
    obtain ⟨atom, mem, eq⟩ := List.mem_map.mp oldMem
    simp only [List.map_singleton, List.mem_singleton] at newMem
    subst new
    exact valid.oldId_ne_fresh ⟨atom, mem, eq⟩
  · intro atom atomMem
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at atomMem
    change ∃ index, index < graph.nextId + 1 ∧ atom.id = atomId index
    rcases atomMem with old | rfl
    · obtain ⟨i, lt, eq⟩ := valid.atomIdsBelow _ old
      exact ⟨i, by omega, eq⟩
    · exact ⟨graph.nextId, by omega, rfl⟩
  · intro key owner mem
    obtain ⟨i, lt, eq⟩ := valid.relationOwnersBelow key owner mem
    exact ⟨i, Nat.lt_succ_of_lt lt, eq⟩

theorem Graph.allocate_rows :
    rows (allocateAtom graph type head).2 key = rows graph key ++
      match head with
      | .literal _ => []
      | .ctor _ ctor => if constructorRelationId ctor = key then
          [{ atoms := #[atomId graph.nextId], types := #[type] }] else [] := by
  cases head with
  | literal => simp [allocateAtom, Graph.addStructuralAtom, rows, Graph.addAtom, Graph.freshId]
  | ctor => exact rows_addTuple

/-- Allocation establishes the head fact and leaves all fields of the new owner free. -/
theorem Graph.Valid.allocateAtom (valid : Valid graph) :
    let (id, larger) := allocateAtom graph type head
    Valid larger ∧ { id, type, label := head.label } ∈ larger.atoms.toList ∧
      Marks larger id type head ∧ Subgraph graph larger ∧
      larger.atoms.size = graph.atoms.size + 1 ∧
      (∀ name, FieldFree larger id (fieldRelationId type name)) ∧
      (∀ root key, HasId graph root → FieldFree graph root key → FieldFree larger root key) := by
  let larger := (SpytialLean.StructuralEncoding.Graph.allocateAtom graph type head).2
  let root := atomId graph.nextId
  let atom : JsonAtom := { id := root, type, label := head.label }
  have atoms : larger.atoms = graph.atoms.push atom := by cases head <;> rfl
  have mem : atom ∈ larger.atoms.toList := by simp [atoms]
  -- Only the fresh owner can acquire a new row.
  have old (id key) (oldId : HasId graph id) (t : JsonTuple) (own : tupleOwner? t = some id) :
      t ∈ rows larger key ↔ t ∈ rows graph key := by
    unfold larger
    rw [allocate_rows, List.mem_append]
    refine or_iff_left_of_imp fun member => ?_
    cases head with
    | literal => contradiction
    | ctor _ ctor =>
      by_cases eq : constructorRelationId ctor = key <;> simp [eq] at member
      subst t
      exact False.elim (valid.oldId_ne_fresh oldId (Option.some.inj own.symm))
  refine ⟨?_, mem, ?_, ⟨?_, ?_, ?_⟩, by change larger.atoms.size = _; simp [atoms], ?_, ?_⟩
  · cases head with
    | literal => exact valid.allocateBare
    | ctor name _ =>
      apply (valid.allocateBare (type := type) (label := name)).addTuple
        (atom := {id := root, type, label := name})
      · exact valid.fresh_free _
      · simp [Graph.addAtom, root, atomId]
      · rfl
  · change Marks larger root type head
    cases head with
    | literal => trivial
    | ctor _ ctor =>
      intro key t _ owner
      have absent : t ∉ rows graph key := fun member =>
        valid.fresh_free key (List.mem_map.mpr ⟨t, member, owner⟩)
      unfold larger
      rw [allocate_rows]
      by_cases eq : constructorRelationId ctor = key
      · simp [eq, absent, root]
      · simp [eq, Ne.symm eq, absent]
  · intro a member
    change a ∈ larger.atoms.toList
    simp [atoms, member]
  · intro key t member
    change t ∈ rows larger key
    unfold larger
    rw [allocate_rows]
    exact List.mem_append_left _ member
  · intro id ty h oldId marked
    cases h with
    | literal => trivial
    | ctor =>
      intro key t ns owner
      exact (old id key oldId t owner).trans (marked key t ns owner)
  · intro name
    change FieldFree larger (atomId graph.nextId) (fieldRelationId type name)
    unfold larger FieldFree
    rw [allocate_rows]
    have free := valid.fresh_free (fieldRelationId type name)
    cases head with
    | literal => simpa [FieldFree] using free
    | ctor _ ctor =>
      have ne : constructorRelationId ctor ≠ fieldRelationId type name := by
        intro h
        simpa using congrArg isConstructorId h
      simpa [ne, FieldFree] using free
  · intro id key oldId free member
    obtain ⟨t, mem, owner⟩ := List.mem_map.mp member
    exact free (List.mem_map.mpr ⟨t, (old id key oldId t owner).mp mem, owner⟩)

def nodeTypeName : Node typeKey valueKey → String
  | .value _ type _ _ => type

theorem Graph.Subgraph.hasId {id : String} (subgraph : Subgraph smaller larger) :
    HasId smaller id → HasId larger id := by
  rintro ⟨atom, atomMem, atomIdEq⟩
  exact ⟨atom, subgraph.1 atom atomMem, atomIdEq⟩

theorem Graph.addField_contains (graph : Graph)
    (name owner ownerType child childType : String) :
    fieldTuple owner child ownerType childType ∈
      rows (graph.addField name owner ownerType child childType) (fieldRelationId ownerType name) := by
  simp [Graph.addField, rows_addTuple, fieldTuple]

mutual
  /- A proof-only specification for the occurrence-preserving behavior of the shared engine. -/
  def Graph.addFreshNode (graph : Graph) :
      Node typeKey valueKey → String × Graph
    | .value _ type label fields =>
        let (root, graph) := SpytialLean.StructuralEncoding.Graph.allocateAtom graph type label
        (root, SpytialLean.StructuralEncoding.Graph.addFreshFields graph root type fields)

  def Graph.addFreshFields (graph : Graph) (owner ownerType : String) :
      List (String × Node typeKey valueKey) → Graph
    | [] => graph
    | (name, child) :: fields =>
        let (childRoot, graph) := SpytialLean.StructuralEncoding.Graph.addFreshNode graph child
        let graph := graph.addField name owner ownerType childRoot (nodeTypeName child)
        SpytialLean.StructuralEncoding.Graph.addFreshFields graph owner ownerType fields
end

mutual
  inductive Graph.Encodes {typeKey : Type u} {valueKey : Type v} (graph : Graph) :
      String → Node typeKey valueKey → Prop where
    | value
        (atomMem : { id := root, type, label := Head.label label } ∈ graph.atoms.toList)
        (mark : Marks graph root type label)
        (fieldsEncoded : EncodesFields graph root type fields) :
        Encodes graph root (.value identity type label fields)

  inductive Graph.EncodesFields {typeKey : Type u} {valueKey : Type v} (graph : Graph) :
      String → String → List (String × Node typeKey valueKey) → Prop where
    | nil : EncodesFields graph root ownerType []
    | cons
        (tupleMem : fieldTuple root childRoot ownerType (nodeTypeName child) ∈
          rows graph (fieldRelationId ownerType name))
        (childEncoded : Encodes graph childRoot child)
        (fieldsEncoded : EncodesFields graph root ownerType fields) :
        EncodesFields graph root ownerType ((name, child) :: fields)
end

theorem Node.count_lt_countFields_cons (name : String) (child : Node typeKey valueKey)
    (fields : List (String × Node typeKey valueKey)) :
    count child < countFields ((name, child) :: fields) := by
  simp [countFields]
  omega

theorem Node.countFields_lt_countFields_cons (name : String) (child : Node typeKey valueKey)
    (fields : List (String × Node typeKey valueKey)) :
    countFields fields < countFields ((name, child) :: fields) := by
  simp [countFields]
  omega

theorem Graph.Subgraph.refl (graph : Graph) : Subgraph graph graph :=
  ⟨fun _ => id, fun _ _ => id, fun _ _ _ _ => id⟩

theorem Graph.Subgraph.trans (first : Subgraph small middle) (second : Subgraph middle large) :
    Subgraph small large :=
  ⟨fun _ mem => second.atoms _ (first.atoms _ mem),
   fun key t mem => second.tuples key t (first.tuples key t mem),
   fun root type head old mark =>
     second.marks root type head (first.hasId old) (first.marks root type head old mark)⟩

theorem Graph.Subgraph.addField :
    Subgraph graph (graph.addField name owner ownerType child childType) := by
  refine ⟨fun _ => id, ?_, ?_⟩
  · intro key t mem
    rw [Graph.addField, rows_addTuple]
    exact List.mem_append_left _ mem
  · intro root type head _ mark
    cases head with
    | literal => trivial
    | ctor _ ctor =>
      intro key t ns own
      have ne : fieldRelationId ownerType name ≠ key := by
        rintro rfl
        simp at ns
      simpa only [Graph.addField, rows_addTuple, if_neg ne, List.append_nil] using
        mark key t ns own

theorem Graph.mem_constructorRows {id : String} :
    (id, t) ∈ graph.toDataInstance.constructorRows root ↔
      isConstructorId id = true ∧ tupleOwner? t = some root ∧ t ∈ rows graph id := by
  simp only [JsonDataInstance.constructorRows, Graph.toDataInstance, Array.toList_map,
    Std.HashMap.toList_toArray, List.mem_flatMap, List.mem_filter, List.mem_map, mem_rows,
    beq_iff_eq, Prod.mk.injEq, tupleOwner?]
  constructor
  · rintro ⟨_, ⟨⟨⟨key, rel⟩, found, rfl⟩, ns⟩, _, ⟨mem, own⟩, rfl, rfl⟩
    exact ⟨ns, own, rel, Std.HashMap.mem_toList_iff_getElem?_eq_some.mp found, mem⟩
  · rintro ⟨ns, own, rel, found, mem⟩
    exact ⟨_, ⟨⟨(id, rel), Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr found, rfl⟩, ns⟩, t, ⟨mem, own⟩, rfl, rfl⟩

theorem Graph.Marks.read (mark : Marks graph root type (.ctor short ctor))
    (found : graph.toDataInstance.expectAtom root type = .ok atom) :
    graph.toDataInstance.constructorAt root type = .ok (constructorRelationId ctor) := by
  let row : JsonTuple := { atoms := #[root], types := #[type] }
  let id := constructorRelationId ctor
  have mem : (id, row) ∈ graph.toDataInstance.constructorRows root :=
    mem_constructorRows.mpr ⟨isConstructorId_ctor _, rfl,
      (mark id row (isConstructorId_ctor _) rfl).mpr ⟨rfl, rfl⟩⟩
  have unique : ∀ p ∈ graph.toDataInstance.constructorRows root, p = (id, row) := by
    rintro ⟨key, t⟩ member
    obtain ⟨ns, owner, tuple⟩ := mem_constructorRows.mp member
    obtain ⟨rfl, rfl⟩ := (mark key t ns owner).mp tuple
    rfl
  have all : (graph.toDataInstance.constructorRows root).all (fun (key, t) =>
      key == id && t.atoms.toList == [root] && t.types.toList == [type]) = true := by
    rw [List.all_eq_true]
    intro p member
    simp [unique p member, row]
  cases eq : graph.toDataInstance.constructorRows root with
  | nil => simp [eq] at mem
  | cons p ps =>
    have hp := unique p (by simp [eq])
    subst p
    rw [eq] at all
    simp only [JsonDataInstance.constructorAt, found, eq, Bind.bind, Except.bind, all,
      if_true, Pure.pure, Except.pure]
    rfl

mutual
theorem Graph.Encodes.mono (subgraph : Subgraph small large) :
    Encodes small root node → Encodes large root node := by
  intro encoded
  cases encoded with
  | value atomMem mark fieldsEncoded =>
      exact .value (subgraph.1 _ atomMem)
        (subgraph.marks _ _ _ ⟨_, atomMem, rfl⟩ mark) (EncodesFields.mono subgraph fieldsEncoded)
  termination_by _ => Node.count node
  decreasing_by simp_all [Node.count] <;> omega

theorem Graph.EncodesFields.mono (subgraph : Subgraph small large) :
    EncodesFields small root ownerType fields → EncodesFields large root ownerType fields := by
  intro encoded
  cases encoded with
  | nil => exact .nil
  | cons tupleMem childEncoded fieldsEncoded =>
      exact .cons (subgraph.tuples _ _ tupleMem) (Encodes.mono subgraph childEncoded)
        (EncodesFields.mono subgraph fieldsEncoded)
  termination_by _ => Node.countFields fields
  decreasing_by
    all_goals
      simp only [Node.countFields]
      omega
end

mutual
  theorem Graph.Encodes.representsAt
      {typeKey : Type u} {valueKey : Type v} {graph : Graph} {root : String}
      {node : Node typeKey valueKey} {fuel : Nat}
      (valid : Valid graph) (encoded : Encodes graph root node)
      (enoughFuel : Node.depth node ≤ fuel) :
      Node.representsAt graph.toDataInstance root fuel node = true := by
    cases node with
    | value identity type label fields =>
        cases encoded with
        | value atomMem mark fieldsEncoded =>
            cases fuel with
            | zero => simp [Node.depth] at enoughFuel
            | succ fuel =>
                have ownerOk : graph.toDataInstance.atom root =
                    .ok { id := root, type, label := label.label } := by
                  simpa [Graph.toDataInstance] using
                    atom_ok_of_mem (datum := graph.toDataInstance)
                      valid.atomIdsNodup atomMem
                have fieldsEnough : Node.depthFields fields ≤ fuel := by
                  simpa [Node.depth] using enoughFuel
                have fieldsRepresent :=
                  EncodesFields.representsAt valid atomMem fieldsEncoded fieldsEnough
                have found : graph.toDataInstance.expectAtom root type =
                    .ok { id := root, type, label := label.label } := by
                  simp [JsonDataInstance.expectAtom, ownerOk, Bind.bind, Pure.pure, Except.bind, Except.pure]
                cases label with
                | literal => simp [Node.representsAt, Node.headRepresents, found, Head.label, fieldsRepresent]
                | ctor name _ =>
                  rw [Node.representsAt, Node.headRepresents]
                  exact JsonDataInstance.constructorRepresents_iff.mpr
                    ⟨Graph.Marks.read mark found, fieldsRepresent⟩

  theorem Graph.EncodesFields.representsAt
      {typeKey : Type u} {valueKey : Type v} {graph : Graph}
      {root ownerType ownerLabel : String}
      {fields : List (String × Node typeKey valueKey)} {fuel : Nat}
      (valid : Valid graph)
      (ownerMem : { id := root, type := ownerType, label := ownerLabel } ∈ graph.atoms.toList)
      (encoded : EncodesFields graph root ownerType fields)
      (enoughFuel : Node.depthFields fields ≤ fuel) :
      fields.all (fun (name, child) =>
        graph.toDataInstance.childRepresentsWith root name
          (fun childRoot (_ : Node typeKey valueKey) =>
            Node.representsAt graph.toDataInstance childRoot fuel child) child) =
        true := by
    cases fields with
    | nil => simp
    | cons field fields =>
        rcases field with ⟨name, child⟩
        cases encoded with
        | cons member childEncoded fieldsEncoded =>
            obtain ⟨relation, relationFound, tupleMem⟩ := Graph.mem_rows.mp member
            cases child with
            | value childIdentity childType childLabel childFields =>
                cases childEncoded with
                | value childMem childMark childFieldsEncoded =>
                    have childOk :=
                      child_ok_of_mem valid.atomIdsNodup ownerMem childMem relationFound
                        (by rw [← Graph.rows_of_get relationFound]; exact valid.relationOwnersNodup _) tupleMem
                    have childEnough : Node.depth
                        (.value childIdentity childType childLabel childFields) ≤ fuel := by
                      simpa [Node.depthFields] using Nat.le_trans (Nat.le_max_left _ _) enoughFuel
                    have tailEnough : Node.depthFields fields ≤ fuel := by
                      exact Nat.le_trans (Nat.le_max_right _ _) enoughFuel
                    have childRepresents := Encodes.representsAt valid
                      (.value childMem childMark childFieldsEncoded) childEnough
                    have fieldsRepresent :=
                      EncodesFields.representsAt valid ownerMem fieldsEncoded tailEnough
                    simp_all [JsonDataInstance.childRepresentsWith]
end

def Graph.PreservesOldFieldFree (before after : Graph) : Prop :=
  ∀ (owner name : String), SpytialLean.StructuralEncoding.Graph.HasId before owner →
    FieldFree before owner name → FieldFree after owner name

mutual
  theorem Graph.addFreshNode_correct
      {typeKey : Type u} {valueKey : Type v} {graph : Graph}
      {node : Node typeKey valueKey}
      (valid : Valid graph) (wellFormed : Node.WellFormed node) :
      let (root, after) := SpytialLean.StructuralEncoding.Graph.addFreshNode graph node
      Valid after ∧ Subgraph graph after ∧ Encodes after root node ∧
        after.atoms.size = graph.atoms.size + Node.atomCount node ∧
        PreservesOldFieldFree graph after := by
    cases node with
    | value identity type label fields =>
        change Node.FieldsWellFormed fields at wellFormed
        unfold SpytialLean.StructuralEncoding.Graph.addFreshNode
        generalize allocation :
          SpytialLean.StructuralEncoding.Graph.allocateAtom graph type label = allocated
        rcases allocated with ⟨root, afterAtom⟩
        have allocationFacts := valid.allocateAtom (type := type) (head := label)
        rw [allocation] at allocationFacts
        rcases allocationFacts with
          ⟨afterAtomValid, rootMem, mark, allocationSubgraph, atomSizeEq, free, preserve⟩
        have fieldsFree : ∀ name ∈ fields.map Prod.fst,
            FieldFree afterAtom root (fieldRelationId type name) := fun name _ => free name
        have fieldsFacts :=
          Graph.addFreshFields_correct afterAtomValid rootMem wellFormed fieldsFree
        rcases fieldsFacts with
          ⟨afterValid, fieldsSubgraph, fieldsEncoded, fieldsSize, fieldsPreserve⟩
        refine ⟨afterValid, allocationSubgraph.trans fieldsSubgraph, ?_, ?_, ?_⟩
        · exact .value (fieldsSubgraph.1 _ rootMem)
            (fieldsSubgraph.marks _ _ _ ⟨_, rootMem, rfl⟩ mark) fieldsEncoded
        · simp only [Node.atomCount]
          omega
        · intro oldOwner name oldHasId oldFree
          have oldFreeAfterAtom := preserve oldOwner name oldHasId oldFree
          have oldHasAfterAtom := allocationSubgraph.hasId oldHasId
          have rootEq : root = atomId graph.nextId := by
            have equality := congrArg Prod.fst allocation
            simpa [SpytialLean.StructuralEncoding.Graph.allocateAtom, Graph.freshId,
              atomId] using equality.symm
          have oldNeRoot : oldOwner ≠ root := by
            rw [rootEq]
            exact valid.oldId_ne_fresh oldHasId
          exact fieldsPreserve oldOwner name oldHasAfterAtom oldFreeAfterAtom (.inl oldNeRoot)

  theorem Graph.addFreshFields_correct
      {typeKey : Type u} {valueKey : Type v} {graph : Graph}
      {owner ownerType ownerLabel : String}
      {fields : List (String × Node typeKey valueKey)}
      (valid : Valid graph)
      (ownerMem : { id := owner, type := ownerType, label := ownerLabel } ∈ graph.atoms.toList)
      (wellFormed : Node.FieldsWellFormed fields)
      (fieldsFree : ∀ name ∈ fields.map Prod.fst,
        FieldFree graph owner (fieldRelationId ownerType name)) :
      let after := SpytialLean.StructuralEncoding.Graph.addFreshFields graph owner ownerType fields
      Valid after ∧ Subgraph graph after ∧ EncodesFields after owner ownerType fields ∧
        after.atoms.size = graph.atoms.size + Node.atomCountFields fields ∧
        (∀ (oldOwner name : String), SpytialLean.StructuralEncoding.Graph.HasId graph oldOwner →
          FieldFree graph oldOwner name →
          (oldOwner ≠ owner ∨ name ∉ fields.map (fun f => fieldRelationId ownerType f.1)) →
          FieldFree after oldOwner name) := by
    cases fields with
    | nil =>
        simp only [SpytialLean.StructuralEncoding.Graph.addFreshFields, Node.atomCountFields]
        exact ⟨valid, Graph.Subgraph.refl graph, .nil, rfl,
          fun _ _ _ free _ => free⟩
    | cons field fields =>
        rcases field with ⟨fieldName, child⟩
        change fieldName ∉ fields.map Prod.fst ∧
          Node.WellFormed child ∧ Node.FieldsWellFormed fields at wellFormed
        rcases wellFormed with ⟨fieldNameFresh, childWellFormed, fieldsWellFormed⟩
        have fieldFree := fieldsFree fieldName (by simp)
        have childFacts := Graph.addFreshNode_correct valid childWellFormed
        generalize childRun :
          SpytialLean.StructuralEncoding.Graph.addFreshNode graph child = childResult
          at childFacts ⊢
        rcases childResult with ⟨childRoot, afterChild⟩
        rcases childFacts with
          ⟨afterChildValid, childSubgraph, childEncoded, childSize, childPreserve⟩
        have ownerHasId : SpytialLean.StructuralEncoding.Graph.HasId graph owner :=
          ⟨{ id := owner, type := ownerType, label := ownerLabel }, ownerMem, rfl⟩
        have ownerMemAfterChild := childSubgraph.1 _ ownerMem
        have fieldFreeAfterChild := childPreserve owner
          (fieldRelationId ownerType fieldName) ownerHasId fieldFree
        let afterField := afterChild.addField fieldName owner ownerType childRoot
          (nodeTypeName child)
        have afterFieldValid : Valid afterField := by
          exact afterChildValid.addField fieldFreeAfterChild ownerMemAfterChild
        have fieldSubgraph : Subgraph afterChild afterField := by
          exact Graph.Subgraph.addField
        have ownerMemAfterField :
            { id := owner, type := ownerType, label := ownerLabel } ∈ afterField.atoms.toList :=
          fieldSubgraph.1 _ ownerMemAfterChild
        have remainingFree : ∀ name ∈ fields.map Prod.fst,
            FieldFree afterField owner (fieldRelationId ownerType name) := by
          intro name nameMem
          have before := childPreserve owner (fieldRelationId ownerType name) ownerHasId
            (fieldsFree name (by simp [nameMem]))
          apply before.addField_of_id_ne
          intro equality
          have same := fieldRelationId_injective ownerType equality
          apply fieldNameFresh
          simpa [same] using nameMem
        have remainingFacts := Graph.addFreshFields_correct afterFieldValid ownerMemAfterField
          fieldsWellFormed remainingFree
        rcases remainingFacts with
          ⟨afterValid, remainingSubgraph, remainingEncoded, remainingSize,
            remainingPreserve⟩
        have totalSubgraph : Subgraph graph
            (SpytialLean.StructuralEncoding.Graph.addFreshFields
              afterField owner ownerType fields) :=
          childSubgraph.trans (fieldSubgraph.trans remainingSubgraph)
        have edge := Graph.addField_contains afterChild fieldName owner ownerType childRoot
          (nodeTypeName child)
        have afterMem := remainingSubgraph.tuples _ _ edge
        have childEncodedAfter : Encodes
            (SpytialLean.StructuralEncoding.Graph.addFreshFields
              afterField owner ownerType fields) childRoot child :=
          childEncoded.mono (fieldSubgraph.trans remainingSubgraph)
        simp only [SpytialLean.StructuralEncoding.Graph.addFreshFields, childRun]
        refine ⟨afterValid, totalSubgraph,
          .cons afterMem childEncodedAfter remainingEncoded, ?_, ?_⟩
        · simp only [Node.atomCountFields]
          change (SpytialLean.StructuralEncoding.Graph.addFreshFields
              afterField owner ownerType fields).atoms.size =
            graph.atoms.size + (Node.atomCount child + Node.atomCountFields fields)
          have afterFieldAtoms : afterField.atoms.size = afterChild.atoms.size := by
            simp [afterField, Graph.addField, Graph.addTuple]
          omega
        · intro oldOwner name oldHasId oldFree allowed
          have freeAfterChild := childPreserve oldOwner name oldHasId oldFree
          have oldHasAfterChild := childSubgraph.hasId oldHasId
          have freeAfterField : FieldFree afterField oldOwner name := by
            rcases allowed with ownerDifferent | nameUnused
            · exact freeAfterChild.addField_of_owner_ne ownerDifferent.symm
            · apply freeAfterChild.addField_of_id_ne
              intro equality
              apply nameUnused
              simp [equality]
          have oldHasAfterField := fieldSubgraph.hasId oldHasAfterChild
          apply remainingPreserve oldOwner name oldHasAfterField freeAfterField
          rcases allowed with ownerDifferent | nameUnused
          · exact .inl ownerDifferent
          · exact .inr (fun member => nameUnused (by simp [member]))
end

mutual
  theorem Engine.addNode_asWritten [BEq typeKey] [Hashable typeKey]
      [BEq valueKey] [Hashable valueKey]
      (engine : Engine typeKey valueKey) (node : Node typeKey valueKey) :
      engine.addNode (Node.asWritten node) =
        let (root, graph) := SpytialLean.StructuralEncoding.Graph.addFreshNode engine.graph node
        (root, { engine with graph }) := by
    cases node with
    | value identity type label fields =>
        simp only [Node.asWritten, Engine.addNode, Engine.intern, Engine.find?,
          Graph.freshId, Engine.register,
          SpytialLean.StructuralEncoding.Graph.addFreshNode,
          SpytialLean.StructuralEncoding.Graph.allocateAtom]
        exact congrArg (fun result => (s!"atom_{engine.graph.nextId}", result))
          (Engine.addFields_asWritten
            { engine with
              graph := (engine.graph.freshId.2).addStructuralAtom {
                id := s!"atom_{engine.graph.nextId}", type, label := label.label } label }
            s!"atom_{engine.graph.nextId}" type fields)

  theorem Engine.addFields_asWritten [BEq typeKey] [Hashable typeKey]
      [BEq valueKey] [Hashable valueKey]
      (engine : Engine typeKey valueKey) (owner ownerType : String)
      (fields : List (String × Node typeKey valueKey)) :
      engine.addFields owner ownerType (Node.asWrittenFields fields) =
        { engine with
          graph := SpytialLean.StructuralEncoding.Graph.addFreshFields
            engine.graph owner ownerType fields } := by
    cases fields with
    | nil => simp [Node.asWrittenFields, Graph.addFreshFields]
    | cons field fields =>
        rcases field with ⟨name, child⟩
        simp only [Node.asWrittenFields, Engine.addFields_cons]
        rw [Engine.addNode_asWritten]
        generalize childRun :
          SpytialLean.StructuralEncoding.Graph.addFreshNode engine.graph child = childResult
        rcases childResult with ⟨childRoot, afterChild⟩
        simp only
        rw [Engine.addFields_asWritten]
        simp only [SpytialLean.StructuralEncoding.Graph.addFreshFields, childRun]
        cases child <;> rfl
end

theorem walk_asWritten_eq [BEq typeKey] [Hashable typeKey]
    [BEq valueKey] [Hashable valueKey] (node : Node typeKey valueKey) :
    RelationalizerCore.walk (Node.asWritten node) =
      let (root, graph) := SpytialLean.StructuralEncoding.Graph.addFreshNode ({} : Graph) node
      { root, data := graph.toDataInstance } := by
  unfold RelationalizerCore.walk
  rw [Engine.addNode_asWritten]
  rfl

public theorem walk_asWritten_represents [BEq typeKey] [Hashable typeKey]
    [BEq valueKey] [Hashable valueKey] (node : Node typeKey valueKey)
    (wellFormed : Node.WellFormed node) :
    let datum := RelationalizerCore.walk (Node.asWritten node)
    Node.representsAt datum.data datum.root (datum.data.atoms.size + 1) node = true := by
  rw [walk_asWritten_eq]
  generalize run : SpytialLean.StructuralEncoding.Graph.addFreshNode ({} : Graph) node = result
  rcases result with ⟨root, graph⟩
  have facts := Graph.addFreshNode_correct Graph.Valid.empty wellFormed
  rw [run] at facts
  rcases facts with ⟨valid, subgraph, encoded, atomSize, preserves⟩
  apply encoded.representsAt valid
  change Node.depth node ≤ graph.atoms.size + 1
  have depthLe := Node.depth_le_atomCount node
  simp at atomSize
  omega

end SpytialLean.StructuralEncoding
