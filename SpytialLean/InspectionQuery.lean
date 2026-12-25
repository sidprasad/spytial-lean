module

public import SpytialLean.InspectionCertificate
public import SpytialLeanInspectionSemantics.Query

public section

/-!
# Reading across the rows of a certified inspection

There is no need to reconstruct an abstract inspection plan. We can use the
positive-query theorem directly. Its map sends the ID of an atom in the output
to the Lean value assigned to that ID in the certificate.
-/

namespace SpytialLean.Inspection

open Semantics

/-- The binary vocabulary uses resolved relation IDs. Each value carries its own Lean type. -/
@[expose] def vocabulary : Signature Unit := ⟨String, fun _ => [(), ()]⟩

/-- Restrict quantification to IDs occurring in this datum. -/
abbrev Node (d : RootedJsonDataInstance) :=
  {id : String // id ∈ d.data.atoms.toList.map JsonAtom.id}

@[expose] def edges (d : RootedJsonDataInstance) : Query.Edges vocabulary (fun _ => Node d) :=
  fun id _ a b => ∃ r ∈ d.data.relations.toList, r.id = id ∧
    ∃ t ∈ r.tuples.toList, t.atoms.toList = [a.val, b.val]

@[expose] def Interpretation.edges (I : Interpretation) :
    Query.Edges vocabulary (fun _ => Value) :=
  fun id _ a b => I.holds id [some a, some b]

variable {d : RootedJsonDataInstance} {input : Value} {I : Interpretation}
  (cert : Certified d input I)

/-- Every intermediate node in a query has a value in the same dictionary. -/
@[expose] def Certified.value (a : Node d) : Value :=
  (I.atom a.val).get (cert.atom_defined a.property)

theorem Certified.atom_value (a : Node d) : I.atom a.val = some (cert.value a) :=
  (Option.some_get (cert.atom_defined a.property)).symm

/-- An answer in the actual output holds of the corresponding Lean terms. -/
theorem Certified.query (q : Query vocabulary () ()) {s t : Node d}
    (answer : q.eval (edges d) s t) :
    q.eval I.edges (cert.value s) (cert.value t) := by
  refine Query.map (A := fun _ => Node d) (B := fun _ => Value)
    (fun x => cert.value x) ?_ q answer
  rintro _ _ _ _ a b ⟨r, found, rfl, t, present, pair⟩
  have holds := cert.row found present
  rw [pair, List.map_cons, List.map_cons, cert.atom_value a, cert.atom_value b] at holds
  exact holds

/-- Starting at the root lets us conclude something about the term we inspected,
even if computation or a proved equality changed its representative. -/
theorem Certified.query_from_root (q : Query vocabulary () ()) {s t : Node d}
    (atRoot : s.val = d.root) (answer : q.eval (edges d) s t) :
    q.eval I.edges input (cert.value t) := by
  have root := cert.atom_value s
  rw [atRoot, cert.root] at root
  have holds := cert.query q answer
  rw [← Option.some.inj root] at holds
  exact holds

end SpytialLean.Inspection
