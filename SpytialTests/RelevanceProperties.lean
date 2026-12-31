module

public import SpytialLean.Identity
meta import SpytialLean.InContext

/-! # Generated checks for relevance and the resulting tuples

Enumerate every function on three elements and every starting element. Compute
the orbit and the third iterate directly from the table of indices.
Cross five independent choices for each case (27 × 3 × 32 inspections).
A failure reports the entire function table and the choices needed to replay it.
-/

open SpytialLean Lean Meta

namespace RelevanceProperties

private inductive T where | last | wrap (v : T)
private inductive U where | tag | other
private structure Pair where
  left : U
  right : U

private def first (x _ : T) := x
private opaque f : T → T := id
private opaque g : T → U := fun _ => .tag
private opaque P : T → Prop := fun _ => True
private opaque Q : U → Prop := fun _ => True
private opaque R : U → Prop := fun _ => True

private meta def t := mkConst ``T

private meta def rows (v : ContextView) (name : String) : Array (Array String) :=
  ((v.data.relations.filter (·.name == name)).flatMap (·.tuples)).map (·.atoms)

private meta def label (v : ContextView) (id : String) : String :=
  ((v.data.atoms.find? (·.id == id)).map (·.label)).getD id

private meta structure Variant where
  reverseEquation : Bool
  reverseProofs : Bool
  observe : Bool
  alias : Bool
  fields : Bool
  deriving Repr

-- The value of g is deliberately unknown. Its two uses should still refer
-- to the same atom, including when they are fields of the inspected value.
private meta def checkMap (table : Array Nat) (opts : Variant) : MetaM Unit := do
  let n := table.size
  let step := fun i => table[i]!
  let fn := fun a => mkApp (mkConst ``f) a
  let first := fun a b => mkApp2 (mkConst ``first) a b
  let vars := (Array.range n).map fun i => (Name.mkSimple s!"x{i}", t)
  withLocalDeclsDND (vars.push (`alias, t)) fun xs => do
    let hyps ← (Array.range n).mapM fun i => do
      let call := fn (first xs[i]! xs[((i + 1) % n)]!)
      let y := xs[step i]!
      let ty ← if opts.reverseEquation then mkEq y call else mkEq call y
      pure (Name.mkSimple s!"h{i}", ty)
    withLocalDeclsDND hyps fun eqs => do
      for s in [:n] do
        let x := xs[s]!
        let i := step s
        let k := step (step i)
        -- A component has at most n distinct elements.
        let mut reach := #[s]
        for _ in [:n] do
          let next := step reach.back!
          unless reach.contains next do reach := reach.push next
        let nested := fn (fn (fn x))
        let result := mkApp (mkConst ``g) nested
        let other := mkApp (mkConst ``g) xs[k]!
        let root := if opts.fields then mkApp2 (mkConst ``Pair.mk) result other else x
        withLocalDeclD `aliasEq (← mkEq (fn x) xs[n]!) fun aliasEq => do
        withLocalDeclD `p (mkApp (mkConst ``P) nested) fun p => do
        withLocalDeclD `q (mkApp (mkConst ``Q) result) fun q => do
        withLocalDeclD `r (mkApp (mkConst ``R) other) fun r => do
          let extra := if opts.alias then #[aliasEq, p, q, r] else #[p, q, r]
          let supplied := if opts.reverseProofs then (eqs ++ extra).reverse else eqs ++ extra
          let ctx : InspectionContext := {
            root, proofs := supplied, scope := ← getLCtx, localInstances := ← getLocalInstances }
          let obs := if opts.observe then #[fn x] else #[]
          let note := s!"f = {table}, start {s}, {repr opts}"
          let (_, some v) ← (try inspectPreparedContext root ctx {} {} obs #[] catch err =>
            throwError "{note} {err.toMessageData}") | throwError "no diagram {note}"
          let expected := supplied.filter fun h =>
            extra.contains h || reach.any (fun l => eqs[l]! == h)
          unless v.context.proofs == expected do throwError "wrong selection {note}"
          -- The inspected local takes precedence over a later alias.
          let name := fun l =>
            if opts.alias && l == i && (opts.fields || i != s) then "alias" else s!"x{l}"
          let wanted := reach.map fun l => #[name l, name (step l)]
          let actual := (rows v "f").map fun row => row.map (label v)
          unless actual.size == wanted.size && wanted.all actual.contains do
            throwError "rows {note} expected {wanted}, got {actual}"
          let #[#[z]] := rows v "P" | throwError "lost P {note}"
          let #[#[a, b]] := rows v "g"
            | throwError "expected one g result {note}, got {rows v "g"}"
          unless label v z == name k && a == z && rows v "Q" == #[#[b]] &&
              rows v "R" == #[#[b]] &&
              v.data.atoms.size == reach.size + (if opts.fields then 2 else 1) do
            throwError "wrong result {note}, P {label v z}, g {label v a}"
          if opts.fields then
            unless rows v "left" == #[#[v.inspection.root, b]] &&
                rows v "right" == #[#[v.inspection.root, b]] do
              throwError "fields disagree on the result of g, {note}"

-- Independent tables run in parallel. Report failures in table order,
-- beginning with the constant function and its fixed point.
set_option maxHeartbeats 4000000 in
#eval show Lean.Elab.TermElabM Unit from do
  let n := 3
  let results ← MetaM.par' <| (List.range (n^n)).map fun mask => do
    let table := (Array.range n).map fun i => (mask / (n^i)) % n
    for flags in [:32] do
      checkMap table {
        reverseEquation := flags.testBit 0, reverseProofs := flags.testBit 1
        observe := flags.testBit 2, alias := flags.testBit 3, fields := flags.testBit 4 }
    if let some err := (← Core.getMessageLog).toList.find? (·.severity == .error) then
      throwError "f = {table}, {err.data}"
  for result in results do
    if let .error err := result then throw err

-- A call can have an unknown result even when its inputs are completely
-- determined. With no equations for f or g, vary the discarded argument
-- independently of the two inputs. Equal inputs share one result. Distinct
-- variables remain distinct in the absence of any evidence relating them.
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclsDND #[(`x, t), (`y, t), (`z, t)] fun xs => do
    for a in xs do
      for b in xs do
        for dropped in xs do
          let left := mkApp (mkConst ``g) (mkApp2 (mkConst ``first) a dropped)
          let right := mkApp (mkConst ``g) b
          let root := mkApp2 (mkConst ``Pair.mk) left right
          let (_, some v) ← inspectInContext root | throwError "no pair for {root}"
          let #[#[_, l]] := rows v "left" | throwError "missing first field of {root}"
          let #[#[_, r]] := rows v "right" | throwError "missing second field of {root}"
          unless (l == r) == a.equal b &&
              (rows v "g").size == (if a.equal b then 1 else 2) do
            throwError "wrong sharing for {root}"

private opaque edge : T → T → Prop := fun _ _ => True
private opaque other : T → T → Prop := fun _ _ => False

-- All 64 directed graphs on three distinct vertices without self-loops.
-- A predicate connects its endpoints in both directions but its tuple still
-- has an order. A negated predicate may be selected without adding an edge.
set_option maxHeartbeats 3000000 in
#eval show Lean.Elab.TermElabM Unit from do
  let pairs := #[(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]
  withLocalDeclsDND #[(`x, t), (`y, t), (`z, t)] fun xs => do
    let labels := #["x", "y", "z"]
    for mask in [:64] do
      let edges := pairs.zipIdx.filterMap fun (p, i) => if mask.testBit i then some p else none
      let adjacent := fun i j => edges.contains (i, j) || edges.contains (j, i)
      let declarations := (edges ++ pairs).zipIdx.map fun ((i, j), k) =>
        let p := if k < edges.size then mkApp2 (mkConst ``edge) xs[i]! xs[j]!
          else mkNot (mkApp2 (mkConst ``other) xs[i]! xs[j]!)
        (Name.mkSimple s!"h{k}", p)
      withLocalDeclsDND declarations fun proofs => do
        for s in [:3] do
          -- Every simple path on three vertices has at most two edges.
          let reaches := fun i => s == i || adjacent s i ||
            (Array.range 3).any fun j => adjacent s j && adjacent j i
          let expected := ((edges ++ pairs).zip proofs).filterMap fun ((i, j), h) =>
            if reaches i || reaches j then some h else none
          let ctx : InspectionContext := {
            root := xs[s]!, proofs, scope := ← getLCtx, localInstances := ← getLocalInstances }
          let (_, some v) ← inspectPreparedContext xs[s]! ctx {} {} #[] #[]
            | throwError "no diagram for start {s}, edges {edges}"
          let wanted := edges.filterMap fun (i, j) =>
            if reaches i then some #[labels[i]!, labels[j]!] else none
          let actual := (rows v "edge").map fun row => row.map (label v)
          unless v.context.proofs == expected && (rows v "other").isEmpty &&
              actual.size == wanted.size && wanted.all actual.contains &&
              v.data.atoms.size == ((Array.range 3).filter reaches).size do
            throwError "wrong component for start {s}, edges {edges}, got {actual}"

end RelevanceProperties
