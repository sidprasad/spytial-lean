module

public import SpytialLean.StructuralExposure
import all SpytialLean.ReifyCore

public section

namespace SpytialLean.ValueFragment

open RelationalizerCore StructuralEncoding

/-!
# The first-order fragment of Lean values

`Ty` describes a type after instantiating its parameters. A field is either a direct recursive
occurrence (`none`) or a previously described type (`some τ`). A structure has one constructor.
`Value` contains the source literals and qualified constructor applications, in argument order.
The rules of `Typing` assign a type to a value and describe its exposure to the relationalizer.
They mention neither a datum nor a decoder. Identity annotations may be chosen independently
at every occurrence. The sharing hypothesis enters only when occurrences are merged.
-/

inductive Ty where
  | nat
  | string
  | data (name : String) (ctors : List (String × List (String × Option Ty)))

abbrev Fields := List (String × Option Ty)
abbrev Constructors := List (String × Fields)
abbrev Occurrence := Node IdentityKey IdentityKey

inductive Value where
  | nat (n : Nat)
  | string (s : String)
  | ctor (name : String) (args : List Value)

/-- Select a declared constructor by its qualified relation ID. -/
@[expose] def select (cs : Constructors) (id : String) : Option (String × Fields) :=
  cs.find? fun c => constructorRelationId c.1 == id

mutual
  inductive Typing : Ty → Value → Occurrence → Prop where
    | nat (n : Nat) {key} : Typing .nat (.nat n) (.value key "Nat" (.literal n.repr) [])
    | string (s : String) {key} :
        Typing .string (.string s) (.value key "String" (.literal ("\"" ++ s ++ "\"")) [])
    | ctor {type cs name fs args children key label}
        (declared : List.lookup name cs = some fs)
        (fields : Arguments (.data type cs) fs args children) :
        Typing (.data type cs) (.ctor name args) (.value key type (.ctor label name) children)

  inductive Arguments : Ty → Fields → List Value → List (String × Occurrence) → Prop where
    | nil : Arguments self [] [] []
    | cons {self : Ty} {field : String} {ty : Option Ty} {fs : Fields} {x xs child children}
        (fresh : field ∉ fs.map Prod.fst)
        (head : Typing (ty.getD self) x child)
        (tail : Arguments self fs xs children) :
        Arguments self ((field, ty) :: fs) (x :: xs) ((field, child) :: children)
end

/-- Introduction rules for deriving typing witnesses by induction on a Lean value. -/
theorem typedCtor {type cs name fs children key label}
    (declared : List.lookup name cs = some fs)
    (fields : ∃ xs, Arguments (.data type cs) fs xs children) :
    ∃ v, Typing (.data type cs) v (.value key type (.ctor label name) children) := by
  obtain ⟨xs, h⟩ := fields
  exact ⟨_, .ctor declared h⟩

theorem typedCons {self field ty fs child children}
    (fresh : field ∉ (fs : Fields).map Prod.fst)
    (head : ∃ x, Typing ((ty : Option Ty).getD self) x child)
    (tail : ∃ xs, Arguments self fs xs children) :
    ∃ xs, Arguments self ((field, ty) :: fs) xs ((field, child) :: children) := by
  obtain ⟨x, hx⟩ := head
  obtain ⟨xs, hxs⟩ := tail
  exact ⟨_, .cons fresh hx hxs⟩

/-- Admission depends only on the literal and constructor rules. -/
@[expose] def HasType (v : Value) (τ : Ty) : Prop := ∃ node, Typing τ v node

mutual
  /-- Decide the source grammar directly from a declaration and a value. -/
  @[expose] def accepts : Ty → Value → Bool
    | .nat, .nat _ | .string, .string _ => true
    | .data type cs, .ctor name xs =>
      match cs.lookup name with
      | none => false
      | some fs => acceptsArgs (.data type cs) fs xs
    | _, _ => false

  @[expose] def acceptsArgs (self : Ty) : Fields → List Value → Bool
    | [], [] => true
    | (name, t) :: fs, x :: xs =>
      decide (name ∉ fs.map Prod.fst) && accepts (t.getD self) x && acceptsArgs self fs xs
    | _, _ => false
end

mutual
  theorem Typing.accepted {τ v n} (h : Typing τ v n) : accepts τ v = true := by
    cases h with
    | nat | string => simp [accepts]
    | ctor declared fields => simpa [accepts, declared] using fields.accepted

  theorem Arguments.accepted {self fs xs ns} (h : Arguments self fs xs ns) :
      acceptsArgs self fs xs = true := by
    cases h with
    | nil => simp [acceptsArgs]
    | cons fresh head tail => simp [acceptsArgs, fresh, head.accepted, tail.accepted]
end

mutual
  theorem typeOfAccepted (τ : Ty) (v : Value) (h : accepts τ v = true) : HasType v τ := by
    cases v with
    | nat n =>
      cases τ <;> simp [accepts] at h
      exact ⟨_, .nat (key := .asWritten) n⟩
    | string s =>
      cases τ <;> simp [accepts] at h
      exact ⟨_, .string (key := .asWritten) s⟩
    | ctor name xs =>
      cases τ with
      | nat | string => simp [accepts] at h
      | data type cs =>
        simp only [accepts] at h
        split at h
        · contradiction
        · rename_i fs declared
          obtain ⟨_, fields⟩ := argsOfAccepted (.data type cs) fs xs h
          exact ⟨_, .ctor (key := .asWritten) (label := name) declared fields⟩

  theorem argsOfAccepted (self : Ty) (fs : Fields) (xs : List Value)
      (h : acceptsArgs self fs xs = true) : ∃ ns, Arguments self fs xs ns := by
    cases xs with
    | nil =>
      cases fs <;> simp [acceptsArgs] at h
      exact ⟨_, .nil⟩
    | cons x xs =>
      cases fs with
      | nil => simp [acceptsArgs] at h
      | cons field fs =>
        rcases field with ⟨name, t⟩
        simp only [acceptsArgs, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨_, head⟩ := typeOfAccepted (t.getD self) x h.1.2
        obtain ⟨_, tail⟩ := argsOfAccepted self fs xs h.2
        exact ⟨_, .cons h.1.1 head tail⟩
end

theorem accepts_iff {τ v} : accepts τ v = true ↔ HasType v τ :=
  ⟨typeOfAccepted τ v, fun ⟨_, h⟩ => h.accepted⟩

mutual
  theorem Typing.wellFormed {τ v n} (h : Typing τ v n) : Node.WellFormed n := by
    cases h with
    | nat | string => exact True.intro
    | ctor _ fields => exact fields.wellFormed.2

  theorem Arguments.wellFormed {self fs args children} (h : Arguments self fs args children) :
      children.map Prod.fst = fs.map Prod.fst ∧ Node.FieldsWellFormed children := by
    cases h with
    | nil => exact ⟨rfl, trivial⟩
    | cons fresh head tail =>
      obtain ⟨names, wf⟩ := tail.wellFormed
      exact ⟨by simp [names], by simpa only [names] using fresh, head.wellFormed, wf⟩
end

/-- We follow each field by name. Reading a repeated name twice would invent an
argument that the source typing rules could never have admitted. -/
@[expose] def readArgs (d : JsonDataInstance) (root : String) (self : Ty)
    (read : Ty → String → Except ReifyError Value) : Fields → Except ReifyError (List Value)
  | [] => .ok []
  | (name, t) :: fs => do
    if name ∈ fs.map Prod.fst then
      return ← reifyError s!"reify: repeated field '{name}' in constructor schema"
    let x ← d.decodeChildWith root name (read (t.getD self))
    return x :: (← readArgs d root self read fs)

/-- Only the expected type, datum, atom and remaining recursion depth are available here. -/
@[expose] def readAt (d : JsonDataInstance) : Nat → Ty → String → Except ReifyError Value
  | 0, _, _ => reifyError "reify: decoder fuel exhausted"
  | _ + 1, .nat, a => do
    let atom ← d.expectAtom a "Nat"
    let some n := parseNatLabel? atom.label | reifyError "reify: invalid natural"
    if atom.label == n.repr then return .nat n else reifyError "reify: noncanonical natural"
  | _ + 1, .string, a => do
    let atom ← d.expectAtom a "String"
    let some s := unquoteLabel? atom.label | reifyError "reify: invalid string"
    if atom.label == "\"" ++ s ++ "\"" then return .string s else reifyError "reify: invalid string"
  | k + 1, .data type cs, a => do
    let id ← d.constructorAt a type
    let some (name, fs) := select cs id | reifyError "reify: unknown constructor"
    return .ctor name (← readArgs d a (.data type cs) (readAt d k) fs)

/-- Reify a value in the given first-order type using the ordinary rooted entry point. -/
@[expose] def reify (τ : Ty) (datum : RootedJsonDataInstance) : Except ReifyError Value :=
  @SpytialLean.reify Value ⟨fun d a k => readAt d k τ a⟩ datum

private theorem select_iff {name id : String} {cs : Constructors} {fs : Fields} :
    select cs id = some (name, fs) ↔
      constructorRelationId name = id ∧ cs.lookup name = some fs := by
  by_cases eq : constructorRelationId name = id
  · subst id
    simp [select, List.find?_eq_some_iff_append, List.lookup_eq_some_iff,
      constructorRelationId, ne_comm]
  · simp [select, List.find?_eq_some_iff_append, eq]

private theorem readCtor_iff {cs : Constructors} {name fs}
    (declared : List.lookup name cs = some fs)
    (d : JsonDataInstance) (type a : String) (k : Nat) (xs : List Value) :
    readAt d (k + 1) (.data type cs) a = .ok (.ctor name xs) ↔
      d.constructorAt a type = .ok (constructorRelationId name) ∧
      readArgs d a (.data type cs) (readAt d k) fs = .ok xs := by
  cases found : d.constructorAt a type with
  | error => simp [readAt, found, Bind.bind, Except.bind]
  | ok id =>
    by_cases eq : id = constructorRelationId name
    · subst id
      have declared := select_iff.mpr ⟨rfl, declared⟩
      cases h : readArgs d a (.data type cs) (readAt d k) fs <;>
        simp [readAt, found, declared, h, Bind.bind, Except.bind, Pure.pure, Except.pure]
    · cases sel : select cs id with
      | none => simp [readAt, found, sel, eq, Bind.bind, Except.bind, reifyError]
      | some p =>
        obtain ⟨other, fields⟩ := p
        have different : other ≠ name := by
          intro same
          subst other
          exact eq (select_iff.mp sel).1.symm
        cases h : readArgs d a (.data type cs) (readAt d k) fields <;>
          simp [readAt, found, sel, eq, different, h, Bind.bind, Except.bind, Pure.pure,
            Except.pure]

private theorem readCons_iff {d : JsonDataInstance} {a field : String} {self : Ty}
    {t : Option Ty} {k : Nat} {fs : Fields} {x : Value} {xs : List Value}
    (fresh : field ∉ fs.map Prod.fst) :
    readArgs d a self (readAt d k) ((field, t) :: fs) = .ok (x :: xs) ↔
    (∃ b, d.child a field = .ok b ∧ readAt d k (t.getD self) b = .ok x) ∧
      readArgs d a self (readAt d k) fs = .ok xs := by
  cases edge : d.child a field with
  | error => simp [readArgs, fresh, JsonDataInstance.decodeChildWith, edge, Bind.bind, Except.bind]
  | ok b =>
    cases child : readAt d k (t.getD self) b <;>
      cases tail : readArgs d a self (readAt d k) fs <;>
        simp [readArgs, fresh, JsonDataInstance.decodeChildWith, edge, child, tail,
          Bind.bind, Except.bind, Pure.pure, Except.pure]

mutual
  /-- Reification agrees with the structural interpretation at every atom, even in a datum
  containing unrelated relations or shared subvalues. -/
  theorem Typing.read_iff {τ v n} (h : Typing τ v n) (d : JsonDataInstance) (a : String) (k : Nat) :
      readAt d k τ a = .ok v ↔ Node.representsAt d a k n = true := by
    cases k with
    | zero => simp [readAt, reifyError, Node.representsAt]
    | succ k =>
      cases h with
      | nat x =>
        cases found : d.expectAtom a "Nat" with
        | error => simp [readAt, Node.representsAt, Node.headRepresents, found, Bind.bind, Except.bind]
        | ok atom =>
          by_cases eq : atom.label = x.repr
          · simp [readAt, Node.representsAt, Node.headRepresents, found, eq, Bind.bind,
              Except.bind, Pure.pure, Except.pure]
          · cases parsed : parseNatLabel? atom.label <;>
              simp [readAt, Node.representsAt, Node.headRepresents, found, parsed, eq, Bind.bind,
                Except.bind, Pure.pure, Except.pure, reifyError] <;>
              split <;> simp_all
            exact fun e => eq (congrArg Nat.repr e)
      | string s =>
        cases found : d.expectAtom a "String" with
        | error => simp [readAt, Node.representsAt, Node.headRepresents, found, Bind.bind, Except.bind]
        | ok atom =>
          by_cases eq : atom.label = "\"" ++ s ++ "\""
          · simp [readAt, Node.representsAt, Node.headRepresents, found, eq, Bind.bind,
              Except.bind, Pure.pure, Except.pure, unquoteLabel?]
          · cases parsed : unquoteLabel? atom.label <;>
              simp [readAt, Node.representsAt, Node.headRepresents, found, parsed, eq, Bind.bind,
                Except.bind, Pure.pure, Except.pure, reifyError] <;>
              split <;> simp_all
      | ctor declared fields =>
        rw [readCtor_iff declared, Node.representsAt, Node.headRepresents,
          JsonDataInstance.constructorRepresents_iff, fields.read_iff]

  theorem Arguments.read_iff {self fs xs children} (h : Arguments self fs xs children)
      (d : JsonDataInstance) (a : String) (k : Nat) :
      readArgs d a self (readAt d k) fs = .ok xs ↔
      (children.all fun (field, n) => d.childRepresentsWith a field
        (fun b _ => Node.representsAt d b k n) n) = true := by
    cases h with
    | nil => simp [readArgs]
    | cons fresh head tail =>
      rw [readCons_iff fresh, List.all_cons, Bool.and_eq_true, tail.read_iff]
      apply and_congr_left'
      simp only [head.read_iff, JsonDataInstance.childRepresentsWith]
      split <;> simp_all
end

private theorem readArgs_accepted {d : JsonDataInstance} {self : Ty} {a : String} {k : Nat}
    (sound : ∀ {τ b x}, readAt d k τ b = .ok x → accepts τ x = true)
    {fs : Fields} {xs : List Value} (read : readArgs d a self (readAt d k) fs = .ok xs) :
    acceptsArgs self fs xs = true := by
  induction fs generalizing xs with
  | nil =>
    simp [readArgs] at read
    subst xs
    rfl
  | cons field fs ih =>
    obtain ⟨name, ty⟩ := field
    by_cases fresh : name ∈ fs.map Prod.fst
    · simp [readArgs, fresh, reifyError] at read
    cases edge : d.child a name with
    | error => simp [readArgs, fresh, JsonDataInstance.decodeChildWith, edge, Bind.bind,
        Except.bind] at read
    | ok b =>
      cases child : readAt d k (ty.getD self) b <;>
        cases tail : readArgs d a self (readAt d k) fs <;>
        simp [readArgs, fresh, JsonDataInstance.decodeChildWith, edge, child, tail, Bind.bind,
          Except.bind, Pure.pure, Except.pure] at read
      subst xs
      simp [acceptsArgs, fresh, sound child, ih tail]

/-!
## What did we learn if reification succeeded?

The round trip starts with a value and tells us that we can get it back. When
reading a datum we do not have that value in hand. In particular, we cannot start
the proof with a typing derivation for it. We recover the derivation from the read
itself, then use `Typing.read_iff` to say exactly what the datum had to contain.
-/

/-- Successful reads always produce a well-typed value, even for a hand-written declaration
or a datum that did not come from the walker. -/
theorem readAt_accepted {d : JsonDataInstance} {k : Nat} {τ : Ty} {a : String} {v : Value}
    (read : readAt d k τ a = .ok v) : accepts τ v = true := by
  induction k generalizing τ a v with
  | zero => simp [readAt, reifyError] at read
  | succ k ih =>
    cases τ with
    | nat | string =>
      simp only [readAt, Bind.bind, Except.bind, Pure.pure, Except.pure, reifyError] at read
      split at read <;> try contradiction
      split at read <;> try contradiction
      split at read <;> cases read <;> rfl
    | data type cs =>
      simp only [readAt, Bind.bind, Except.bind, Pure.pure, Except.pure, reifyError] at read
      split at read <;> try contradiction
      split at read <;> try contradiction
      rename_i id name fs found
      split at read <;> try contradiction
      rename_i xs args
      cases read
      simpa [accepts, (select_iff.mp found).2] using readArgs_accepted ih args

/-- Exact characterization at any atom and fuel, with no prior typing premise. -/
theorem readAt_iff {d : JsonDataInstance} {k : Nat} {τ : Ty} {a : String} {v : Value} :
    readAt d k τ a = .ok v ↔ ∃ n, Typing τ v n ∧ Node.representsAt d a k n = true := by
  constructor
  · intro read
    obtain ⟨n, typed⟩ := accepts_iff.mp (readAt_accepted read)
    exact ⟨n, typed, (typed.read_iff d a k).mp read⟩
  · rintro ⟨n, typed, represented⟩
    exact (typed.read_iff d a k).mpr represented

/-- A rooted read succeeds exactly when the datum represents a derivation of that value. -/
theorem reify_iff {τ : Ty} {d : RootedJsonDataInstance} {v : Value} :
    reify τ d = .ok v ↔
      ∃ n, Typing τ v n ∧ Node.representsAt d.data d.root (d.data.atoms.size + 1) n = true :=
  readAt_iff

/-- How deep must the decoder go? On any representation of this value, it succeeds
precisely when it can follow a longest field path down to and including its leaf. -/
theorem Typing.readAt_iff_depth {τ v n} (h : Typing τ v n) {d : JsonDataInstance}
    {a : String} {k : Nat} (read : readAt d k τ a = .ok v) (m : Nat) :
    readAt d m τ a = .ok v ↔ Node.depth n ≤ m :=
  (h.read_iff d a m).trans (Node.representsAt_iff_depth ((h.read_iff d a k).mp read) m)

/-- Reconstruction for every derivation in the fragment, with the selected sharing policy.
There are no assumptions about a Lean type class, output check or successful decoding. -/
theorem reconstruction {τ v n} (h : Typing τ v n) (sharing : Node.Coherent n) :
    reify τ (walk n) = .ok v :=
  (h.read_iff _ _ _).mpr (walk_coherent_represents n h.wellFormed sharing)

/-- Keeping every occurrence gives a representation for every well-typed value. -/
theorem HasType.reconstructible {v τ} (h : HasType v τ) :
    ∃ n, Typing τ v n ∧ reify τ (walk (Node.asWritten n)) = .ok v := by
  obtain ⟨n, typed⟩ := h
  exact ⟨n, typed, (typed.read_iff _ _ _).mpr (walk_asWritten_represents n typed.wellFormed)⟩

/-- The source grammar describes exactly the range of successful reads. -/
theorem hasType_iff_reifiable {τ : Ty} {v : Value} :
    HasType v τ ↔ ∃ d, reify τ d = .ok v := by
  constructor
  · intro h
    obtain ⟨_, _, read⟩ := h.reconstructible
    exact ⟨_, read⟩
  · rintro ⟨d, read⟩
    obtain ⟨n, typed, _⟩ := reify_iff.mp read
    exact ⟨n, typed⟩

section LeanValues

variable {α : Type u} [SpytialReify α] [StructuralReification α] [ValueIdentity α]
  [StructuralExposure α]

/-- Transfer a successful fragment reading to the registered Lean decoder on the very same
datum. The registered decoder may also accept other spellings. -/
theorem Typing.reify_lean {τ v} {x : α} (h : Typing τ v (StructuralExposure.nodeOf x))
    {d : RootedJsonDataInstance} (read : reify τ d = .ok v) :
    SpytialLean.reify d = .ok x :=
  reify_of_structurallyRepresents (StructuralExposure.representsAt_of_node
    ((h.read_iff d.data d.root (d.data.atoms.size + 1)).mp read))

end LeanValues

end SpytialLean.ValueFragment

namespace SpytialLean

open ValueFragment

/-- Every exposure of this Lean type has a derivation at one fixed first-order type.
A declaration supplies only its schema and typing proof. -/
class FirstOrder (α : Type u) [SpytialReify α] [StructuralReification α] [ValueIdentity α]
    [StructuralExposure α] where
  schema : Ty
  typed : ∀ x : α, ∃ v, Typing schema v (StructuralExposure.nodeOf x)

instance [ValueIdentity Nat] : FirstOrder Nat where
  schema := .nat
  typed x := ⟨_, .nat x⟩

instance [ValueIdentity String] : FirstOrder String where
  schema := .string
  typed x := ⟨_, .string x⟩

theorem FirstOrder.reconstruction {α : Type u} [SpytialReify α] [StructuralReification α]
    [ValueIdentity α] [StructuralExposure α] [FirstOrder α] (x : α)
    (sharing : StructuralEncoding.Node.Coherent (StructuralExposure.nodeOf x)) :
    SpytialLean.reify (Structural.relationalizeCandidate x) = .ok x := by
  obtain ⟨_, h⟩ := FirstOrder.typed x
  exact h.reify_lean (ValueFragment.reconstruction h sharing)

end SpytialLean
