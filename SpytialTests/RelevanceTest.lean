module

public import SpytialLean.Identity
meta import SpytialLean.InContext

open SpytialLean Lean Meta

/-! # Relevance in a fixed proof context

Vary the order of the available proofs, keeping the local declarations fixed.
Check both the selected evidence and the checked datum it produces.
-/

namespace RelevanceTest

private inductive T where
  | endPoint
  | wrap (field : T)

private meta def t : Expr := mkConst ``T
private meta def wrap (a : Expr) : Expr := mkApp (mkConst ``T.wrap) a

private meta def rows (v : ContextView) (name : String) : Array (Array String) :=
  ((v.data.relations.filter (·.name == name)).flatMap (·.tuples)).map (·.atoms)

/-- All six permutations of three facts. -/
private meta def orders (a b c : Expr) : Array (Array Expr) :=
  #[#[a, b, c], #[a, c, b], #[b, a, c], #[b, c, a], #[c, a, b], #[c, b, a]]

private meta def checkSelection (x : Expr) (facts keep : Array Expr)
    (observations : Array Expr := #[]) : MetaM ContextView := do
  let i : InspectionContext := {
    root := x, proofs := facts, scope := ← getLCtx, localInstances := ← getLocalInstances }
  let (_, some view) ← inspectPreparedContext x i {} {} observations #[] | throwError "no datum"
  let expected := facts.filter fun h => keep.any (·.equal h)
  unless view.context.proofs == expected do
    throwError "Expected {expected}, selected {view.context.proofs} from {facts}"
  return view

-- Knowing a field does not give access to every object with that field.
-- A function result can supply the missing object. The predicate then applies,
-- even if it was examined first. The new field can itself lead to more facts.
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x t fun x => do
  withLocalDeclD `a t fun a => do
  withLocalDeclD `f (← mkArrow t t) fun f => do
  withLocalDeclD `R (← mkArrow t (← mkArrow t (mkSort .zero))) fun R => do
  withLocalDeclD `S (← mkArrow t (mkSort .zero)) fun S => do
  withLocalDeclD `p (mkApp2 R x (wrap a)) fun p => do
  withLocalDeclD `q (mkApp S a) fun q => do
    let _ ← checkSelection x #[p, q] #[]
    let _ ← checkSelection a #[p, q] #[q]
    for equality in [← mkEq (mkApp f x) (wrap a), ← mkEq (wrap a) (mkApp f x)] do
      withLocalDeclD `h equality fun h => do
        for facts in orders h p q do
          let v ← checkSelection x facts facts
          unless rows v "R" == rows v "f" && (rows v "R").size == 1 &&
              (rows v "S").size == 1 do
            throwError "the predicate and the function must share their endpoints"
        let _ ← checkSelection (wrap a) #[h, q] #[q]
        pure ()

-- A field reached through a result should expose exactly the same values as
-- that field at the root. Reduction introduces a constructor and drops an input.
private def computedField (a _ : T) : T := .wrap a

#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x t fun x => do
  withLocalDeclD `a t fun a => do
  withLocalDeclD `b t fun b => do
  withLocalDeclD `f (← mkArrow t t) fun f => do
  withLocalDeclD `P (← mkArrow t (mkSort .zero)) fun P => do
  withLocalDeclD `field (mkApp P (wrap a)) fun field => do
  withLocalDeclD `discarded (mkApp P b) fun discarded => do
    let computed := mkApp2 (mkConst ``computedField) a b
    for result in [wrap (wrap a), wrap computed] do
      let _ ← checkSelection result #[field, discarded] #[field]
      withLocalDeclD `shape (← mkEq x result) fun shape => do
        let _ ← checkSelection x #[shape, field, discarded] #[shape, field]
        pure ()
      let call := mkApp f x
      for eq in [← mkEq call result, ← mkEq result call] do
        withLocalDeclD `h eq fun h => do
          for facts in orders h field discarded do
            let v ← checkSelection x facts #[h, field]
            let #[#[_, outer]] := rows v "f" | throwError "expected one function result"
            let #[#[inner]] := rows v "P" | throwError "expected one predicate on the field"
            unless (rows v "field").contains #[outer, inner] do
              throwError "the predicate and the computed field must refer to the same atom"

-- A single object can have several descriptions. The connection to the
-- inspected object can go through an alias. Use the same atom for both ends.
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x t fun x => do
  withLocalDeclD `y t fun y => do
  withLocalDeclD `a t fun a => do
  withLocalDeclD `R (← mkArrow t (← mkArrow t (mkSort .zero))) fun R => do
  withLocalDeclD `p (mkApp2 R x (wrap a)) fun p => do
  withLocalDeclD `alias (← mkEq y x) fun alias => do
  withLocalDeclD `shape (← mkEq (wrap a) y) fun shape => do
    for facts in orders alias shape p do
      let v ← checkSelection x facts facts
      unless rows v "R" == #[#[v.inspection.root, v.inspection.root]] &&
          v.data.atoms.size == 2 && (rows v "=").isEmpty do
        throwError "the alias and its description must refer to the root"

-- An alias in a field counts even when the two terms for the whole are
-- written differently. The shape equation is relevant on its own.
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x t fun x => do
  withLocalDeclD `a t fun a => do
  withLocalDeclD `b t fun b => do
  withLocalDeclD `P (← mkArrow t (mkSort .zero)) fun P => do
  withLocalDeclD `alias (← mkEq a b) fun alias => do
  withLocalDeclD `shape (← mkEq x (wrap a)) fun shape => do
    let _ ← checkSelection (wrap b) #[alias, shape] #[alias, shape]
    let _ ← checkSelection b #[alias, shape] #[alias]
    for (root, arg) in [(x, wrap b), (wrap b, x)] do
      withLocalDeclD `p (mkApp P arg) fun p => do
        let facts := #[p, shape, alias]
        let v ← checkSelection root facts facts
        unless rows v "P" == #[#[v.inspection.root]] && v.data.atoms.size == 2 do
          throwError "the two descriptions should share the root"

-- Composing x = wrap a with a = b must also justify the tuple at wrap b.
-- Leave a = b in the local context but omit its proof in the control case.
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x t fun x => do
  withLocalDeclD `y t fun y => do
  withLocalDeclD `a t fun a => do
  withLocalDeclD `b t fun b => do
  withLocalDeclD `R (← mkArrow t (← mkArrow t (mkSort .zero))) fun R => do
  withLocalDeclD `alias (← mkEq x y) fun alias => do
  withLocalDeclD `shape (← mkEq x (wrap a)) fun shape => do
  withLocalDeclD `field (← mkEq a b) fun field => do
  withLocalDeclD `p (mkApp2 R x (wrap b)) fun p => do
    let _ ← checkSelection (wrap a) #[alias, shape, p] #[alias, shape]
    let facts := #[alias, shape, field, p]
    let v ← checkSelection (wrap a) facts facts
    unless rows v "R" == #[#[v.inspection.root, v.inspection.root]] do
      throwError "the evidence must justify both endpoints at the root"

-- A computation can use a fact without making that fact relevant. A proof
-- about the input must not reintroduce it when inspecting the result.
private def peel : T → T
  | .wrap a => a
  | .endPoint => .endPoint

#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x t fun x => do
  withLocalDeclD `a t fun a => do
  withLocalDeclD `P (← mkArrow t (mkSort .zero)) fun P => do
  withLocalDeclD `shape (← mkEq x (wrap (wrap a))) fun shape => do
  withLocalDeclD `before (mkApp P x) fun before => do
    let call := mkApp (mkConst ``peel) x
    withLocalDeclD `after (mkApp P call) fun after => do
      for root in [← whnf call, wrap a] do
        let v ← checkSelection root #[before, after, shape] #[after]
        unless rows v "P" == #[#[v.inspection.root]] && v.data.atoms.size == 2 do
          throwError "the original input was drawn alongside the result"

-- A local equality can enable a field computation without making its input
-- part of the result. The same rule applies at the root and through a fact.
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x t fun x => do
  withLocalDeclD `a t fun a => do
  withLocalDeclD `b t fun b => do
  withLocalDeclD `f (← mkArrow t t) fun f => do
  withLocalDeclD `P (← mkArrow t (mkSort .zero)) fun P => do
  withLocalDeclD `shape (← mkEq a (wrap (wrap b))) fun shape => do
  withLocalDeclD `before (mkApp P a) fun before => do
  withLocalDeclD `after (mkApp P (wrap b)) fun after => do
    let result := wrap (mkApp (mkConst ``peel) a)
    withLocalDeclD `h (← mkEq (mkApp f x) result) fun h => do
      let _ ← checkSelection x #[before, after, shape, h] #[after, h]
      let _ ← checkSelection result #[before, after, shape, h] #[after]
      pure ()

-- Both predicate and function inputs can compute to an existing value. Only that
-- value connects the fact to other facts, even when a local equation enabled the step.
private def first (a _ : T) : T := a
local instance : Add T := ⟨first⟩

#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x t fun x => do
  withLocalDeclD `a t fun a => do
  withLocalDeclD `b t fun b => do
  withLocalDeclD `f (← mkArrow t t) fun f => do
  withLocalDeclD `P (← mkArrow t (mkSort .zero)) fun P => do
  withLocalDeclD `R (← mkArrow t (← mkArrow t (mkSort .zero))) fun R => do
  withLocalDeclD `pa (mkApp P a) fun pa => do
  withLocalDeclD `pb (mkApp P b) fun pb => do
  withLocalDeclD `shape (← mkEq b (wrap a)) fun shape => do
    let dropped := mkApp2 (mkConst ``first) a b
    let overloaded ← mkAppM ``HAdd.hAdd #[a, b]
    let field := mkApp (mkConst ``peel) b
    let nested := mkApp2 (mkConst ``first) field b
    for (arg, extra) in [(dropped, #[]), (overloaded, #[]), (field, #[shape]), (nested, #[shape])] do
      let _ ← checkSelection arg (#[pa, pb] ++ extra) #[pa]
      withLocalDeclD `rel (mkApp2 R x arg) fun rel => do
        let facts := #[pa, pb, rel] ++ extra
        let v ← checkSelection x facts #[pa, rel]
        let #[#[_, target]] := rows v "R" | throwError "missing predicate tuple"
        unless rows v "P" == #[#[target]] && v.data.atoms.size == 2 do
          throwError "expected a single predicate endpoint"
        if arg.equal nested then
          -- Leave the equation in scope, but withdraw it as evidence for the tuple.
          let other := v.context.unselectedProofs.filter fun h => !h.equal shape
          let missing := { v with context := { v.context with unselectedProofs := other } }
          if (← observing? (missing.check (← getEnv) v.context.scope x)).isSome then
            throwError "accepted the computed endpoint without the equation that justifies it"
        if extra.isEmpty then discard <| checkSelection b facts #[pb]
      let call := mkApp f arg
      for equation in [← mkEq call x, ← mkEq x call] do
        withLocalDeclD `eq equation fun eq => do
          let facts := #[pa, pb, eq] ++ extra
          let v ← checkSelection a facts #[pa, eq]
          let #[#[source, _]] := rows v "f" | throwError "missing function tuple"
          unless source == v.inspection.root && v.data.atoms.size == 2 do
            throwError "expected the computed argument at the root"
          let observed ← checkSelection a facts #[pa, eq] #[mkApp f a]
          let fromRoot := (rows observed "f").filter (·[0]? == some observed.inspection.root)
          let #[#[_, result]] := fromRoot | throwError "expected one result of f at the root"
          unless observed.data.atoms.any (fun atom => atom.id == result && atom.label == "x") do
            throwError "observation lost the known result of f"
          if extra.isEmpty then discard <| checkSelection b facts #[pb]
    -- A predicate can use a result before the equation supplies it. The two
    -- facts may also use different expressions for the same input.
    let localName := mkLet `v t dropped (mkBVar 0)
    for (arg, root, extra) in [(nested, a, #[shape]), (localName, a, #[]), (b, wrap a, #[shape])] do
      let call := mkApp f root
      withLocalDeclD `use (mkApp2 R root call) fun use => do
      withLocalDeclD `eq (← mkEq x (mkApp f arg)) fun eq => do
        for pair in [#[use, eq], #[eq, use]] do
          for obs in [#[], #[call]] do
            let facts := pair ++ extra
            let shared ← checkSelection root facts (if arg.equal b then facts else pair) obs
            let #[row] := rows shared "R" | throwError "missing predicate on a known result"
            let fromRoot := (rows shared "f").filter (·[0]? == some shared.inspection.root)
            unless fromRoot == #[row] do
              throwError "the predicate and equation must share the result of f"
    -- Explicitly observing peel keeps the call. Its constructed input must
    -- then be accessible in its own right. The field a alone is insufficient.
    let arg := mkApp (mkConst ``peel) (wrap a)
    withLocalDeclD `rel (mkApp2 R x arg) fun rel => do
      let ctx : InspectionContext := {
        root := a, proofs := #[rel], scope := ← getLCtx, localInstances := ← getLocalInstances }
      let plain ← contextTerms ctx {} #[]
      let observed ← contextTerms ctx {} #[mkConst ``peel]
      unless (relevantFacts plain).size == 1 && (relevantFacts observed).isEmpty do
        throwError "expected only the unobserved call to reduce to its field"

-- A negative fact can concern either argument without making the other
-- accessible. Keep its evidence even though it contributes no positive tuple.
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x t fun x => do
  withLocalDeclD `y t fun y => do
  withLocalDeclD `f (← mkArrow t t) fun f => do
  withLocalDeclD `P (← mkArrow t (mkSort .zero)) fun P => do
  withLocalDeclD `R (← mkArrow t (← mkArrow t (mkSort .zero))) fun R => do
  withLocalDeclD `px (mkApp P x) fun px => do
  withLocalDeclD `py (mkApp P y) fun py => do
    let call := mkApp f x
    for p in [mkNot (mkApp2 R x y), mkNot (← mkEq call y), ← mkAppM ``Ne #[call, y],
              ← mkAppM ``Ne #[x, y]] do
      withLocalDeclD `h p fun h => do
        for (root, localFact) in [(x, px), (y, py)] do
          let v ← checkSelection root #[px, h, py] #[h, localFact]
          unless v.data.atoms.size == 1 && rows v "P" == #[#[v.inspection.root]] do
            throwError "a negative fact introduced a disconnected value"

-- A constructed argument has to be accessible even in a negative fact.
-- In a comparison of two constructors neither side supplies the other.
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x t fun x => do
  withLocalDeclD `a t fun a => do
  withLocalDeclD `b t fun b => do
  withLocalDeclD `R (← mkArrow t (← mkArrow t (mkSort .zero))) fun R => do
    let left := wrap a
    let right := wrap b
    for p in [mkNot (mkApp2 R x left), mkNot (← mkEq x left), ← mkAppM ``Ne #[left, x]] do
      withLocalDeclD `h p fun h => do
        let _ ← checkSelection x #[h] #[]
        let _ ← checkSelection a #[h] #[]
        let v ← checkSelection left #[h] #[h]
        unless v.data.atoms.size == 2 do throwError "the other argument became accessible"
    for p in [← mkEq left right, mkNot (← mkEq right left), ← mkAppM ``Ne #[left, right]] do
      withLocalDeclD `h p fun h => do
        let _ ← checkSelection a #[h] #[]
        let _ ← checkSelection left #[h] #[]
        let _ ← checkSelection (← mkAppM ``Prod.mk #[left, right]) #[h] #[h]
        pure ()

-- A constructor passed as a function does not yet supply a constructed value.
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x t fun x => do
  withLocalDeclD `R (← mkArrow t (← mkArrow (← mkArrow t t) (mkSort .zero))) fun R => do
  withLocalDeclD `p (mkApp2 R x (mkConst ``T.wrap)) fun p => do
    let v ← checkSelection x #[p] #[p]
    unless (rows v "R").size == 1 do
      throwError "a constructor used as a function should require no whole"

-- No fact can supply its own prerequisites. Every constructed input matters,
-- including a nonrecursive structure.
private structure Box where
  item : Nat

#eval show Lean.Elab.TermElabM Unit from do
  let nat := mkConst ``Nat
  let box := mkConst ``Box
  withLocalDeclD `x nat fun x => do
  withLocalDeclD `y nat fun y => do
  withLocalDeclD `R (← mkArrow box (← mkArrow box (mkSort .zero))) fun R => do
    let a := mkApp (mkConst ``Box.mk) x
    let b := mkApp (mkConst ``Box.mk) y
    withLocalDeclD `p (mkApp2 R a b) fun p => do
      let _ ← checkSelection a #[p] #[]
      let _ ← checkSelection x #[p] #[]
      let _ ← checkSelection (← mkAppM ``Prod.mk #[a, b]) #[p] #[p]
      pure ()

-- Refining a field to a literal keeps the field accessible. An unrelated
-- variable with the same value does not become accessible.
#eval show Lean.Elab.TermElabM Unit from do
  let nat := mkConst ``Nat
  withLocalDeclD `x nat fun x => do
  withLocalDeclD `y nat fun y => do
  withLocalDeclD `P (← mkArrow nat (mkSort .zero)) fun P => do
  withLocalDeclD `hx (← mkEq x (mkRawNatLit 7)) fun hx => do
  withLocalDeclD `hy (← mkEq y (mkRawNatLit 7)) fun hy => do
  withLocalDeclD `px (mkApp P x) fun px => do
  withLocalDeclD `py (mkApp P y) fun py => do
    let pair ← mkAppM ``Prod.mk #[x, mkRawNatLit 0]
    let v ← checkSelection pair #[py, px, hy, hx] #[px, hx]
    unless rows v "P" == (rows v "fst").map (·.extract 1 2) && (rows v "P").size == 1 do
      throwError "the predicate should name the first field"
    -- Substitution alone cannot evaluate this call. Its argument is still accessible.
    withLocalDeclD `g (← mkArrow nat t) fun g => do
      let _ ← checkSelection (wrap (mkApp g x)) #[py, px, hy, hx] #[px, hx]
      pure ()

-- The same map as equations and as a binary predicate. From x the orbit is x, y, z.
-- The incoming branch from w meets it at z. A separate fixed point stays out either way.
private opaque next : T → T := id
private def edge (a b : T) : Prop := next a = b

example (a b : T) : edge a b = (next a = b) := rfl

#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x t fun x => do
  withLocalDeclD `y t fun y => do
  withLocalDeclD `z t fun z => do
  withLocalDeclD `w t fun w => do
  withLocalDeclD `u t fun u => do
  let links := #[(`uu, u, u), (`wz, w, z), (`zz, z, z), (`yz, y, z), (`xy, x, y)]
  for (predicate, reverse) in [(false, false), (false, true), (true, false)] do
    let decls ← links.mapM fun (name, a, b) => do
      let prop ← if predicate then pure (mkApp2 (mkConst ``edge) a b)
        else if reverse then mkEq b (mkApp (mkConst ``next) a)
        else mkEq (mkApp (mkConst ``next) a) b
      return (name, prop)
    withLocalDeclsDND decls fun facts => do
      let #[_, wz, zz, yz, xy] := facts | unreachable!
      -- Check the classification assumed by FunctionFacts and PredicateFacts.
      let ctx : InspectionContext := {
        root := x, proofs := facts, scope := ← getLCtx, localInstances := ← getLocalInstances }
      let table ← contextTerms ctx {} #[]
      unless table.roots.size == 1 && table.roots.contains ⟨x⟩ do
        throwError "expected just x as the initial term"
      unless table.facts.size == links.size do throwError "missing classified facts"
      for row in table.facts, (_, a, b) in links do
        let call := mkApp (mkConst ``next) a
        let keys := if predicate then #[a, b] else #[a, call]
        let inputs := keys.map ExprStructEq.mk
        unless row.requiresAllOf.isEmpty && inputs.all row.requiresAnyOf.contains &&
            row.requiresAnyOf.all inputs.contains do
          throwError "unexpected inputs for {← inferType row.proof.val}"
        let outputs := inputs.push ⟨b⟩
        unless outputs.all row.makesAccessible.contains &&
            row.makesAccessible.toArray.all outputs.contains do
          throwError "unexpected outputs for {← inferType row.proof.val}"
      let component := #[xy, yz, zz, wz]
      let v ← checkSelection x facts (if predicate then component else #[xy, yz, zz])
      let _ ← checkSelection z facts (if predicate then component else #[zz])
      unless predicate do
        let fixed ← checkSelection z facts #[zz] #[mkApp (mkConst ``next) z]
        let id := fixed.inspection.root
        unless rows fixed "next" == #[#[id, id]] do
          throwError "observing a fixed point should produce one loop"
      let name := if predicate then "edge" else "next"
      let pairs := (rows v name).map fun row => row.map fun id =>
        ((v.data.atoms.find? (·.id == id)).map (·.label)).getD id
      let orbit := #[#["x", "y"], #["y", "z"], #["z", "z"]]
      let expected := if predicate then orbit.push #["w", "z"] else orbit
      unless pairs.size == expected.size && expected.all pairs.contains do
        throwError "Expected {expected} in {name}, got {pairs}"

-- Inspect the endpoints as well as the selected proofs. A graph can contain
-- all the right facts and still put a predicate on a second, unknown result.
private meta def label (v : ContextView) (id : String) : String :=
  ((v.data.atoms.find? (·.id == id)).map (·.label)).getD id

private meta def resultOf (v : ContextView) (name source : String) : MetaM String := do
  let #[#[_, result]] := (rows v name).filter (·[0]? == some source)
    | throwError "expected one {name} result at {label v source}, got {rows v name}"
  return result

-- Both calls have known results. Reducing the second input must also supply
-- the evidence needed to check P z.
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x t fun x => do
  withLocalDeclD `y t fun y => do
  withLocalDeclD `z t fun z => do
  withLocalDeclD `f (← mkArrow t t) fun f => do
  withLocalDeclD `P (← mkArrow t (mkSort .zero)) fun P => do
  let fx := mkApp f x
  withLocalDeclD `a (← mkEq fx y) fun a => do
  withLocalDeclD `p (mkApp P (mkApp f fx)) fun p => do
    for arg in [y, mkApp2 (mkConst ``first) y x] do
      withLocalDeclD `b (← mkEq (mkApp f arg) z) fun b => do
        for facts in [#[p, b, a], #[a, b, p]] do
          for obs in [#[], #[fx]] do
            let v ← checkSelection x facts facts obs
            let mid ← resultOf v "f" v.inspection.root
            let target ← resultOf v "f" mid
            unless label v mid == "y" && label v target == "z" &&
                rows v "P" == #[#[target]] do
              throwError "expected x → y → z and P on z"

-- Two equations for the same input identify their results. Neither their
-- order nor the spelling of the input determines the predicate's endpoint.
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `a t fun a => do
  withLocalDeclD `b t fun b => do
  withLocalDeclD `x t fun x => do
  withLocalDeclD `y t fun y => do
  withLocalDeclD `f (← mkArrow t t) fun f => do
  withLocalDeclD `P (← mkArrow t (mkSort .zero)) fun P => do
  let fa := mkApp f a
  withLocalDeclD `hx (← mkEq fa x) fun hx => do
  withLocalDeclD `hy (← mkEq (mkApp f (mkApp2 (mkConst ``first) a b)) y) fun hy => do
  withLocalDeclD `p (mkApp P fa) fun p => do
    for facts in orders hx hy p do
      let v ← checkSelection a facts facts
      let target ← resultOf v "f" v.inspection.root
      unless label v target == "y" && rows v "P" == #[#[target]] do
        throwError "both equations should share the nearest local y"

private def byIf (c : Bool) (a b : T) := if c then a else b
private def byMatch (c : Bool) (a b : T) := match c with
  | true => a
  | false => b

-- The arguments of a blocked call remain accessible. Once the guard is
-- known, only the selected branch contributes to the result.
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `c (mkConst ``Bool) fun c => do
  withLocalDeclD `x t fun x => do
  withLocalDeclD `a t fun a => do
  withLocalDeclD `b t fun b => do
  withLocalDeclD `R (← mkArrow t (← mkArrow t (mkSort .zero))) fun R => do
    for fn in [``byIf, ``byMatch] do
      let call := mkApp3 (mkConst fn) c a b
      withLocalDeclD `h (mkApp2 R x call) fun h => do
        for root in [c, a, b] do
          let v ← checkSelection root #[h] #[h]
          let #[#[_, result]] := rows v "R" | throwError "missing blocked call"
          let #[#[guard, yes, no, out]] := rows v fn.getString!
            | throwError "missing source arguments of {fn}"
          unless out == result && [guard, yes, no].contains v.inspection.root do
            throwError "the blocked call lost its connection to the root"
        for (value, keep, drop) in [(``true, a, b), (``false, b, a)] do
          withLocalDeclD `hc (← mkEq c (mkConst value)) fun hc => do
            let v ← checkSelection keep #[hc, h] #[h]
            let #[#[_, target]] := rows v "R" | throwError "missing selected branch"
            unless target == v.inspection.root do throwError "wrong branch"
            discard <| checkSelection drop #[hc, h] #[]

-- At the root and in a predicate, a Boolean coerced to a proposition by
-- Lean's elaborator is still the guard. Its two spellings have one result.
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `c (mkConst ``Bool) fun c => do
  withLocalDeclD `a t fun a => do
  withLocalDeclD `b t fun b => do
  withLocalDeclD `x t fun x => do
  withLocalDeclD `P (← mkArrow t (mkSort .zero)) fun P => do
    let choice ← mkAppM ``ite #[← mkEq c (mkConst ``true), a, b]
    let call ← mkAppM ``cond #[c, a, b]
    let (_, some v) ← inspectInContext choice | throwError "missing Boolean choice"
    let #[#[guard, _, _, out]] := rows v "cond" | throwError "missing guard at the root"
    unless label v guard == "c" && out == v.inspection.root do
      throwError "lost the guard at the root"
    withLocalDeclD `h (← mkEq choice x) fun h => do
    withLocalDeclD `p (mkApp P call) fun p => do
      for facts in [#[h, p], #[p, h]] do
        let view ← checkSelection c facts facts
        let #[#[source, _, _, result]] := rows view "cond" | throwError "expected one choice"
        unless source == view.inspection.root && rows view "P" == #[#[result]] &&
            label view result == "x" do
          throwError "the two spellings of a Boolean choice should agree"

private def inc (n : Nat) := n + 1
private def firstNat (a _ : Nat) := a

-- Giving a name to a closed computation must preserve the concrete result.
#eval show Lean.Elab.TermElabM Unit from do
  let nat := mkConst ``Nat
  let n := mkRawNatLit 7
  let call := mkApp (mkConst ``inc) n
  withLocalDeclD `x nat fun x => do
  withLocalDeclD `R (← mkArrow nat (← mkArrow nat (mkSort .zero))) fun R => do
  withLocalDeclD `h (mkApp2 R n call) fun h => do
  withLocalDeclD `hx (← mkEq call x) fun hx => do
    for facts in [#[h], #[h, hx], #[hx, h]] do
      for obs in [#[], #[call]] do
        let v ← checkSelection n facts facts obs
        let target ← resultOf v "R" v.inspection.root
        unless label v target == "8" do throwError "lost computed result 8"
        if facts.contains hx || !obs.isEmpty then
          unless (← resultOf v "inc" v.inspection.root) == target do
            throwError "the equation and predicate should share 8"

-- A number can be a field or a projection, just like any other value.
#eval show Lean.Elab.TermElabM Unit from do
  let nat := mkConst ``Nat
  withLocalDeclD `x nat fun x => do
  withLocalDeclD `a nat fun a => do
  withLocalDeclD `b nat fun b => do
  withLocalDeclD `R (← mkArrow nat (← mkArrow nat (mkSort .zero))) fun R => do
  withLocalDeclD `P (← mkArrow nat (mkSort .zero)) fun P => do
  withLocalDeclD `h (mkApp2 R x (mkApp2 (mkConst ``firstNat) a b)) fun h => do
  withLocalDeclD `hb (mkApp P b) fun hb => do
  withLocalDeclD `ha (← mkEq a (mkRawNatLit 7)) fun ha => do
    let v ← checkSelection x #[h, hb, ha] #[h, ha]
    let target ← resultOf v "R" v.inspection.root
    unless label v target == "7" && v.data.atoms.size == 2 do
      throwError "a discarded input contributed to the datum"
    withLocalDeclD `g (← mkArrow nat nat) fun g => do
      let gx := mkApp g x
      withLocalDeclD `p (mkApp P (mkApp2 (mkConst ``firstNat) gx b)) fun p => do
        for obs in [#[], #[gx]] do
          let v ← checkSelection x #[p, hb] #[p] obs
          let out ← resultOf v "g" v.inspection.root
          unless rows v "P" == #[#[out]] do throwError "lost the symbolic number g x"

-- The argument of g can itself require a proof to compute. The structural
-- equality is needed to justify the answer, but is not a displayed fact.
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x t fun x => do
  withLocalDeclD `y t fun y => do
  withLocalDeclD `z t fun z => do
  withLocalDeclD `b t fun b => do
  withLocalDeclD `f (← mkArrow t t) fun f => do
  withLocalDeclD `g (← mkArrow t t) fun g => do
  withLocalDeclD `P (← mkArrow t (mkSort .zero)) fun P => do
  withLocalDeclD `shape (← mkEq b (wrap y)) fun shape => do
  withLocalDeclD `inner (← mkEq (mkApp f x) y) fun inner => do
  withLocalDeclD `outer (← mkEq (mkApp g (mkApp (mkConst ``peel) b)) z) fun outer => do
  withLocalDeclD `h (mkApp P (mkApp g (mkApp f x))) fun h => do
    let facts := #[h, outer, inner]
    for obs in [#[], #[mkApp f x, mkApp g x]] do
      let v ← checkSelection x (facts.push shape) facts obs
      let mid ← resultOf v "f" v.inspection.root
      let out ← resultOf v "g" mid
      unless rows v "P" == #[#[out]] && label v out == "z" do
        throwError "lost the result of a composition"

-- Opposite spellings of the same equality must not set the simplifier looping.
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x t fun x => do
  withLocalDeclD `y t fun y => do
  withLocalDeclD `f (← mkArrow t t) fun f => do
  withLocalDeclD `g (← mkArrow t t) fun g => do
  withLocalDeclD `P (← mkArrow t (mkSort .zero)) fun P => do
  let fx := mkApp f x
  let gy := mkApp g y
  withLocalDeclD `a (← mkEq fx gy) fun a => do
  withLocalDeclD `b (← mkEq gy fx) fun b => do
  withLocalDeclD `p (mkApp P fx) fun p => do
    for facts in [#[a, b, p], #[p, b, a]] do
      for obs in [#[], #[fx, gy]] do
        let v ← checkSelection x facts facts obs
        let out ← resultOf v "f" v.inspection.root
        let some other := v.data.atoms.find? (·.label == "y") | throwError "missing y"
        unless (← resultOf v "g" other.id) == out && rows v "P" == #[#[out]] do
          throwError "two spellings of an equation gave different results"
    withLocalDeclD `z t fun z => do
    withLocalDeclD `known (← mkEq gy z) fun known => do
      for facts in [#[a, known, p], #[p, known, b]] do
        let v ← checkSelection x facts facts
        let out ← resultOf v "f" v.inspection.root
        unless label v out == "z" && rows v "P" == #[#[out]] do
          throwError "the known result of g should also be the result of f"

-- Alias cycles identify arguments without introducing a rewrite loop.
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x t fun x => do
  withLocalDeclD `y t fun y => do
  withLocalDeclD `z t fun z => do
  withLocalDeclD `w t fun w => do
  withLocalDeclD `f (← mkArrow t t) fun f => do
  withLocalDeclD `P (← mkArrow t (mkSort .zero)) fun P => do
  withLocalDeclD `xy (← mkEq x y) fun xy => do
  withLocalDeclD `yx (← mkEq y x) fun yx => do
  withLocalDeclD `yz (← mkEq y z) fun yz => do
  withLocalDeclD `zx (← mkEq z x) fun zx => do
  withLocalDeclD `h (← mkEq (mkApp f x) w) fun h => do
  withLocalDeclD `p (mkApp P (mkApp f y)) fun p => do
    for facts in [#[xy, yx, h, p], #[p, h, zx, yz, xy]] do
      let v ← checkSelection x facts facts
      let out ← resultOf v "f" v.inspection.root
      unless label v out == "w" && rows v "P" == #[#[out]] do
        throwError "aliases of x should give the same result"

private opaque indexed (n : Nat) (w : Fin n) : Nat := w.val
private def bound (f : Nat → Nat) (x : Nat) := f x
private abbrev Index (f : Nat → Nat) (x : Nat) := Fin (f x)

-- An index of a dependent argument must keep its original type.
#eval show Lean.Elab.TermElabM Unit from do
  let nat := mkConst ``Nat
  withLocalDeclD `x nat fun x => do
  withLocalDeclD `y nat fun y => do
  withLocalDeclD `z nat fun z => do
  withLocalDeclD `f (← mkArrow nat nat) fun f => do
  let fx := mkApp f x
  let other := mkApp f (mkApp2 (mkConst ``firstNat) x z)
  let alias := mkApp2 (mkConst ``bound) f x
  let fin := mkApp (mkConst ``Fin)
  let named := mkApp2 (mkConst ``Index) f x
  for (ty, index, call) in [(fin fx, fx, fx), (fin fx, fx, other), (fin other, other, fx),
      (named, fx, fx), (fin alias, fx, fx), (fin fx, alias, fx)] do
    withLocalDeclD `w ty fun w => do
    withLocalDeclD `h (← mkEq call y) fun h => do
    withLocalDeclD `eq (← mkEq (mkApp2 (mkConst ``indexed) index w) z) fun eq => do
      for facts in [#[h, eq], #[eq, h]] do
        let v ← checkSelection x facts facts
        let target ← resultOf v "f" v.inspection.root
        let #[#[arg, _, out]] := rows v "indexed" | throwError "missing indexed application"
        unless arg == target && label v out == "z" && (rows v "=").size == 1 do
          throwError "substituted a dependent index in {ty}, {index}, {call}"

-- Constructor descriptions of the same result must also share the field.
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x t fun x => do
  withLocalDeclD `a t fun a => do
  withLocalDeclD `b t fun b => do
  withLocalDeclD `f (← mkArrow t t) fun f => do
  withLocalDeclD `P (← mkArrow t (mkSort .zero)) fun P => do
  withLocalDeclD `l (← mkEq (mkApp f x) (wrap a)) fun l => do
  withLocalDeclD `r (← mkEq (wrap b) (mkApp f x)) fun r => do
  withLocalDeclD `p (mkApp P a) fun p => do
    for facts in orders l r p do
      let v ← checkSelection x facts facts
      let target ← resultOf v "f" v.inspection.root
      let field ← resultOf v "field" target
      unless rows v "P" == #[#[field]] && v.data.atoms.size == 3 do
        throwError "two descriptions of the same field should share its atom"

-- An equality can identify two observation results without giving either a
-- value. Their label must not depend on which argument the walk visits first.
#eval show Lean.Elab.TermElabM Unit from do
  let list := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
  withLocalDeclD `a list fun a => do
  withLocalDeclD `b list fun b => do
  withLocalDeclD `c list fun c => do
  let la ← mkAppM ``List.length #[a]
  let lb ← mkAppM ``List.length #[b]
  -- As in `observing [List.length]`, the template is polymorphic.
  let length ← mkConstWithFreshMVarLevels ``List.length
  let (args, _, _) ← forallMetaTelescopeReducing (← inferType length)
  for (lhs, rhs) in [(la, lb), (lb, la)] do
    withLocalDeclD `h (← mkEq lhs rhs) fun h => do
      for (x, y) in [(a, b), (b, a)] do
        let root ← mkAppM ``Prod.mk #[x, ← mkAppM ``Prod.mk #[y, c]]
        let v ← checkSelection root #[h] #[h] #[mkAppN length args]
        let #[#[_, u], #[_, w]] := (rows v "length").filter (fun row =>
          ["a", "b"].contains (label v row[0]!)) | throwError "missing lengths"
        unless u == w && v.inspection.generatedAtoms.contains u &&
            v.inspection.placeholders == #[label v u] &&
            v.data.atoms.any (·.label == "c.length") do
          throwError "expected one shared unknown length for {root}, got {v.data.atoms.map (·.label)}"

-- Supply just the proofs in question. In particular, these checks do not
-- depend on a forward rule deriving any additional equalities.
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x t fun x => do
  withLocalDeclD `y t fun y => do
  withLocalDeclD `z t fun z => do
  withLocalDeclD `f (← mkArrow t t) fun f => do
  withLocalDeclD `g (← mkArrow t t) fun g => do
  withLocalDeclD `k (← mkArrow t t) fun k => do
    let fx := mkApp f x
    let gy := mkApp g y
    withLocalDeclD `same (← mkEq fx gy) fun same => do
      for (known, other) in [(fx, gy), (gy, fx)] do
        withLocalDeclD `out (← mkEq known z) fun out => do
          let root ← mkAppM ``Prod.mk #[mkApp k other, mkApp k z]
          for facts in [#[same, out], #[out, same]] do
            let v ← checkSelection root facts facts
            let left ← resultOf v "fst" v.inspection.root
            unless (← resultOf v "snd" v.inspection.root) == left && (rows v "k").size == 1 do
              throwError "two results for k z after {known} = z"

-- Computing a projection can require a proof. The equation at the computed
-- input must remain available to other calls, including explicit observations.
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x t fun x => do
  withLocalDeclD `y t fun y => do
  withLocalDeclD `z t fun z => do
  withLocalDeclD `f (← mkArrow t t) fun f => do
  withLocalDeclD `g (← mkArrow t t) fun g => do
  withLocalDeclD `P (← mkArrow t (mkSort .zero)) fun P => do
    let fx := mkApp f x
    let gy := mkApp g y
    let call := mkApp g (mkApp (mkConst ``peel) fx)
    withLocalDeclD `a (← mkEq fx (wrap y)) fun a => do
    withLocalDeclD `b (← mkEq call z) fun b => do
    withLocalDeclD `p (mkApp P gy) fun p => do
      for facts in [#[a, b, p], #[p, b, a]] do
        for obs in [#[], #[gy]] do
          let v ← checkSelection x facts facts obs
          let parent ← resultOf v "f" v.inspection.root
          let field ← resultOf v "field" parent
          let out ← resultOf v "g" field
          unless label v out == "z" && rows v "P" == #[#[out]] do
            throwError "expected g y = z and P z after computing peel (f x)"

-- A computation in a field does not change the identity of the constructor.
-- Its field alone is still insufficient to make the whole accessible.
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x t fun x => do
  withLocalDeclD `y t fun y => do
  withLocalDeclD `z t fun z => do
  withLocalDeclD `R (← mkArrow t (← mkArrow t (mkSort .zero))) fun R => do
    let computed := wrap (mkApp2 (mkConst ``first) z x)
    for (root, input) in [(wrap z, computed), (computed, wrap z)] do
      withLocalDeclD `r (mkApp2 R input y) fun r => do
        let v ← checkSelection root #[r] #[r]
        let target ← resultOf v "R" v.inspection.root
        unless label v target == "y" && v.data.atoms.size == 3 do
          throwError "expected one constructor with its field and the other endpoint"
        let _ ← checkSelection z #[r] #[]
        pure ()

-- The result of one call may itself contain a call at a computed input.
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x t fun x => do
  withLocalDeclD `y t fun y => do
  withLocalDeclD `z t fun z => do
  withLocalDeclD `u t fun u => do
  withLocalDeclD `f (← mkArrow t t) fun f => do
  withLocalDeclD `k (← mkArrow t t) fun k => do
  withLocalDeclD `P (← mkArrow t (mkSort .zero)) fun P => do
    let kx := mkApp k x
    let fy := mkApp f (mkApp2 (mkConst ``first) y u)
    withLocalDeclD `b (← mkEq (mkApp f y) z) fun b => do
      for (value, arg) in [(fy, kx), (wrap fy, mkApp (mkConst ``peel) kx)] do
        withLocalDeclD `a (← mkEq kx value) fun a => do
        withLocalDeclD `p (mkApp P arg) fun p => do
          for facts in [#[a, b, p], #[p, b, a]] do
            let v ← checkSelection x facts facts
            let #[#[out]] := rows v "P" | throwError "missing predicate"
            unless label v out == "z" do throwError "expected P z after {kx} = {value}"
      let root ← mkAppM ``Prod.mk #[wrap (mkApp f y), wrap z]
      let v ← checkSelection root #[b] #[b]
      unless (← resultOf v "fst" v.inspection.root) == (← resultOf v "snd" v.inspection.root) do
        throwError "the same constructed value received two atoms"

-- When only one side of an equation computes, it supplies the result of
-- the other call, whichever way around the equality was written.
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x t fun x => do
  withLocalDeclD `y t fun y => do
  withLocalDeclD `z t fun z => do
  withLocalDeclD `f (← mkArrow t t) fun f => do
  withLocalDeclD `P (← mkArrow t (mkSort .zero)) fun P => do
    let fy := mkApp f y
    let result := mkApp2 (mkConst ``first) x z
    withLocalDeclD `p (mkApp P fy) fun p => do
    withLocalDeclD `discarded (mkApp P z) fun discarded => do
      for (l, r) in [(fy, result), (result, fy)] do
        withLocalDeclD `h (← mkEq l r) fun h => do
          let facts := #[p, h, discarded]
          for obs in [#[], #[fy]] do
            let v ← checkSelection y facts #[p, h] obs
            let out ← resultOf v "f" v.inspection.root
            unless label v out == "x" && rows v "P" == #[#[out]] && (rows v "first").isEmpty do
              throwError "expected only f y = x and P x"
          let _ ← checkSelection z facts #[discarded]
          pure ()

-- Observing one application can supply the common result before the
-- equation is visited. Its other application must still contribute a row.
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x t fun x => do
  withLocalDeclD `y t fun y => do
  withLocalDeclD `z t fun z => do
  withLocalDeclD `f (← mkArrow t t) fun f => do
  withLocalDeclD `g (← mkArrow t t) fun g => do
    let fx := mkApp f x
    let gy := mkApp g y
    withLocalDeclD `out (← mkEq fx z) fun out => do
      for (l, r) in [(fx, gy), (gy, fx)] do
        withLocalDeclD `same (← mkEq l r) fun same => do
          for facts in [#[same], #[same, out], #[out, same]] do
            for obs in [#[], #[fx], #[gy], #[fx, gy]] do
              let v ← checkSelection x facts facts obs
              let some arg := v.data.atoms.find? (·.label == "y") | throwError "missing y"
              let result ← resultOf v "f" v.inspection.root
              unless (← resultOf v "g" arg.id) == result &&
                  (!facts.contains out || label v result == "z") do
                throwError "missing a call or its result for {l} = {r}, {obs}"

-- Requesting a function should not obscure a projection that returns
-- its result. An argument discarded by the projection stays inaccessible.
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x t fun x => do
  withLocalDeclD `y t fun y => do
  withLocalDeclD `g (← mkArrow t t) fun g => do
  withLocalDeclD `k (← mkArrow t t) fun k => do
  withLocalDeclD `P (← mkArrow t (mkSort .zero)) fun P => do
    let gx := mkApp g x
    let kx := mkApp k x
    withLocalDeclD `eq (← mkEq kx (wrap gx)) fun eq => do
    withLocalDeclD `unused (mkApp P y) fun unused => do
      for (arg, facts) in [(mkApp (mkConst ``peel) kx, #[eq]),
          (mkApp (mkConst ``peel) (wrap gx), #[]), (mkApp2 (mkConst ``first) gx y, #[])] do
        withLocalDeclD `p (mkApp P arg) fun p => do
          for obs in [#[], #[gx]] do
            let v ← checkSelection x (facts ++ #[unused, p]) (facts.push p) obs
            let out ← resultOf v "g" v.inspection.root
            unless rows v "P" == #[#[out]] && !(v.data.atoms.any (·.label == "y")) do
              throwError "expected P (g x) after computing {arg}, observing {obs}"

end RelevanceTest
