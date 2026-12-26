module

public import SpytialLean.RelationalizerCore
meta import SpytialLean.Types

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

/--
What should I find if I look in the datum? For a field or a function
application I only know the input. For a fact I know all the columns.
A table can have no positive rows and still has to be there.
-/
structure Inputs where
  fields : List (String × String) := []
  tables : List (String × Option String) := []
  facts : List (String × Array String) := []
  applications : List (String × Array String) := []

/-- Take the data binders from the exposure, before visiting any of the children. -/
@[expose] def Inputs.constructor (q : Inputs) (owner type ctor : String) (names : List String) :
    Inputs :=
  { q with
    fields := (names.map fun name => (fieldRelationId type name, owner)) ++ q.fields
    facts := (constructorRelationId ctor, #[owner]) :: q.facts }

/-- Choose an input from each column, in column order. -/
@[expose] def points : List (List α) → List (List α)
  | [] => [[]]
  | col :: rest =>
    let tails := points rest
    col.flatMap fun x => tails.map (x :: ·)

/-- A predicate observation asks once about each choice of a represented atom
in each column. Proof search may leave any of these questions open. -/
theorem observation_inputs {α : Type u} {columns : List (List α)} {xs : List α} :
    xs ∈ points columns ↔
      xs.length = columns.length ∧ ∀ pair ∈ xs.zip columns, pair.1 ∈ pair.2 := by
  induction columns generalizing xs with
  | nil => simp [points]
  | cons col rest ih =>
    cases xs <;> simp [points, ih, and_comm, and_left_comm, and_assoc]

end SpytialLean.Inspection

namespace SpytialLean.RelationalizerCore

/-- Pair the atoms and relations with their meanings in the order the graph gives them. -/
@[expose] def Graph.finish (g : Graph) (root : String) (atom : String → α) (rel : String → ρ) :
    Inspection.Datum α ρ :=
  let d := g.toDataInstance
  ⟨root, d.atoms.toList.map fun a => (a, atom a.id),
    d.relations.toList.map fun r => (r, rel r.id)⟩

/-- This is the very datum used by the structural reconstruction proofs. -/
theorem Graph.project_finish (g : Graph) (root : String) (atom : String → α) (rel : String → ρ) :
    (g.finish root atom rel).project = ⟨root, g.toDataInstance⟩ := by
  simp [finish, Inspection.Datum.project, Function.comp_def]

end SpytialLean.RelationalizerCore

end

namespace SpytialLean.Inspection

open Lean Meta

public meta section

/-- Which term does this atom stand for? If we opened a constructor, keep its
arguments as well. They will witness the constructor and field rows. -/
structure AtomMeaning where
  term : Expr
  arguments : Array Expr := #[]

/-- An argument can be fixed in the Lean call or supplied by a column of a row. -/
inductive Argument where
  | fixed (term : Expr)
  | column
  deriving BEq, Inhabited

/-- What would it mean for a row to hold? The predicate or function already has
its captured arguments fixed. A field position counts from the beginning of
the constructor application, including the type parameters. -/
inductive RelationMeaning where
  | predicate (predicate : Expr) (args : List Argument)
  | function (fn : Expr) (args : List Argument)
  | constructor (ctor : Expr)
  | field (ctor : Expr) (position : Nat)
  | scrutinee (matcher : Expr) (position : Nat) (argument : Expr)
  | table (field? : Option (Expr × Nat)) (owner : Expr) (columns : Array Expr) (function : Bool)
  deriving BEq, Inhabited

/-- Save argument positions, not just their values. Two equal arguments can be
independent columns, or one can be fixed and the other a column. -/
def RelationMeaning.application (app : Expr) (positions : Array Nat) (graph : Bool) :
    RelationMeaning :=
  let args := app.getAppArgs.zipIdx.toList.map fun (arg, i) =>
    if positions.contains i then Argument.column else .fixed arg
  if graph then .function app.getAppFn args else .predicate app.getAppFn args

/-- Merging two tuples must not lose the fact that their sources may disagree.
Keep the declarations for one ID until Lean can compare them in the original context. -/
structure Declaration where
  id : String
  meaning : RelationMeaning
  deriving BEq

/-- The walker builds these two tables as it allocates atoms and emits rows. -/
structure Meanings where
  atoms : Std.HashMap String AtomMeaning := {}
  relations : Std.HashMap String (List Declaration) := {}

def Meanings.atom (m : Meanings) (id : String) (term : Expr) (arguments : Array Expr := #[]) :
    Meanings :=
  { m with atoms := m.atoms.insertIfNew id ⟨term, arguments⟩ }

def Declaration.add (ds : List Declaration) (id : String) (meaning : RelationMeaning) :
    List Declaration :=
  let decl := { id, meaning : Declaration }
  if ds.contains decl then ds else decl :: ds

def Meanings.declare (m : Meanings) (id : String) (meaning : RelationMeaning) : Meanings :=
  let entries := Declaration.add (m.relations.getD id []) id meaning
  { m with relations := m.relations.insert id entries }

/-- The constructor and field names come from the very declaration we opened. -/
def Meanings.openConstructor (m : Meanings) (id : String) (term ctor : Expr)
    (arguments : Array Expr) : Meanings :=
  let m := { m with atoms := m.atoms.insert id ⟨term, arguments⟩ }
  m.declare (constructorRelationId ctor.constName!.toString) (.constructor ctor)

/-- An extension can draw an atom or relation without specifying a Lean meaning.
Such an entry is visible in the projection and blocks certification. -/
abbrev Output := Datum (Option AtomMeaning) (List Declaration)

end

end SpytialLean.Inspection
