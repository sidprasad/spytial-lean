module

public meta import SpytialLean.InspectionDatum
public meta import SpytialLean.TypeShape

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

def Meanings.finish (m : Meanings) (graph : RelationalizerCore.Graph) (root : String) : Output :=
  graph.finish root (fun id => m.atoms[id]?) (fun id => m.relations.getD id [])

end

end SpytialLean.Inspection
