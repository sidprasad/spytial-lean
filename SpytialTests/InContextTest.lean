module

meta import SpytialLean.InContext
meta import SpytialTests.WalkCanon

open SpytialLean Lean Meta

/-!
# Inspection in context

These end-to-end tests pin the atoms, labels, relations, and observation behavior produced from
local proof terms. ContextPreparationTest checks Aesop integration, proof export, and bounds.
-/

private meta def viewOf (label : String) (root : Expr) (config : InspectionConfig := {})
    (observations : Array Expr := #[]) : MetaM ContextView := do
  let (status, view?) ← inspectInContext root {} config observations
  if status.inconsistent then throwError "{label}: unexpectedly inconsistent"
  let some view := view? | throwError "{label}: no context view"
  return view

/-! ## Positive and connected facts -/

#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
  withLocalDeclD `y (mkConst ``Nat) fun y => do
  withLocalDeclD `h (← mkAppM ``LT.lt #[x, y]) fun _ => do
    let view ← viewOf "consumer.lt" x
    assertCanon "consumer.lt" view.data "Nat|x\nNat|y\nlt[Nat,Nat]:0,1"

#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `α (mkSort Level.one) fun α => do
  withLocalDeclD `R (← mkArrow α (← mkArrow α (mkSort Level.zero))) fun R => do
  withLocalDeclD `S (← mkArrow α (← mkArrow α (mkSort Level.zero))) fun S => do
  withLocalDeclD `x α fun x => do
  withLocalDeclD `y α fun y => do
  withLocalDeclD `z α fun z => do
  withLocalDeclD `h₂ (mkApp2 S y z) fun _ => do
    withLocalDeclD `h₁ (mkApp2 R x y) fun _ => do
      let view ← viewOf "consumer.connected" x
      assertCanon "consumer.connected" view.data
        "α|x\nα|y\nα|z\nR[α,α]:0,1\nS[α,α]:1,2"
    -- Negation connects the participants without supplying a positive tuple.
    withLocalDeclD `h₁ (mkNot (mkApp2 R x y)) fun _ => do
      let view ← viewOf "negative" x
      assertCanon "negative" view.data "α|x\nα|y\nα|z\nS[α,α]:1,2"
    let choice := mkOr (mkApp2 R x x) (mkApp2 R y y)
    withLocalDeclD `choice choice fun _ => do
      assertCanon "separate alternatives" (← viewOf "choice" x).data "α|x"

-- Neither a common result nor a common numeral makes two inputs interchangeable.
#eval show Lean.Elab.TermElabM Unit from do
  let nat := mkConst ``Nat
  withLocalDeclD `x nat fun x => do
  withLocalDeclD `y nat fun y => do
  withLocalDeclD `k nat fun k => do
  withLocalDeclD `f (← mkArrow nat nat) fun f => do
    withLocalDeclD `hx (← mkEq (mkApp f x) k) fun _ => do
      withLocalDeclD `hy (← mkEq k (mkApp f y)) fun _ => do
        assertCanon "function direction" (← viewOf "f" x).data "Nat|x\nNat|k\nf[Nat,Nat]:0,1"
    withLocalDeclD `hx (← mkEq x (mkRawNatLit 7)) fun _ => do
    withLocalDeclD `hy (← mkEq y (mkRawNatLit 7)) fun _ => do
    withLocalDeclD `px (← mkAppM ``LT.lt #[x, k]) fun _ => do
    withLocalDeclD `py (← mkAppM ``LE.le #[y, mkRawNatLit 9]) fun _ => do
      assertCanon "scalar identity" (← viewOf "x" x).data "Nat|7\nNat|k\nlt[Nat,Nat]:0,1"

/-! ## Checked decoder boundary -/

/- The Lean-expression boundary recognizes both graph orientations and refuses to turn negative
   or unresolved disjunctive knowledge into positive tuples. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `R (← mkArrow (mkConst ``Nat) (mkSort Level.zero)) fun R => do
  withLocalDeclD `next (← mkArrow (mkConst ``Nat) (mkConst ``Nat)) fun next => do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
  withLocalDeclD `y (mkConst ``Nat) fun y => do
    let direct := mkApp R x
    let some directShape ← propTupleShape? direct
      | throwError "direct predicate was rejected"
    unless directShape.head.equal R && directShape.arguments == #[x] do
      throwError "direct predicate lost its checked head or arguments"
    let application := mkApp next x
    let some forward ← propTupleShape? (← mkEq application y)
      | throwError "forward graph equation was rejected"
    let some symmetric ← propTupleShape? (← mkEq y application)
      | throwError "symmetric graph equation was rejected"
    unless forward.head.equal next && symmetric.head.equal next &&
        forward.arguments == #[x, y] && symmetric.arguments == #[x, y] do
      throwError "equation orientations decoded to different graph points"
    let negative ← mkAppM ``Not #[direct]
    if (← propTupleShape? negative).isSome then
      throwError "negative proposition decoded as a positive tuple"
    let disjunction ← mkAppM ``Or #[direct, direct]
    if (← propTupleShape? disjunction).isSome then
      throwError "unresolved disjunction decoded as a positive tuple"

namespace InContextTestFirstHead

inductive linked : Nat → Nat → Prop where
  | intro (left right : Nat) : linked left right

end InContextTestFirstHead

namespace InContextTestSecondHead

inductive linked : Nat → Nat → Prop where
  | intro (left right : Nat) : linked left right

end InContextTestSecondHead

/- Distinct declarations with one short display name are not one relation. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
  withLocalDeclD `y (mkConst ``Nat) fun y => do
  withLocalDeclD `z (mkConst ``Nat) fun z => do
  withLocalDeclD `first (mkApp2 (mkConst ``InContextTestFirstHead.linked) x y) fun _ => do
  withLocalDeclD `second (mkApp2 (mkConst ``InContextTestSecondHead.linked) x z) fun _ => do
    let view ← viewOf "consumer.relationHeadMismatch" x { rootOnly := false }
    assertCanon "consumer.relationHeadMismatch" view.data
      "Nat|x\nNat|y\nNat|z\nlinked[Nat,Nat]:0,1\nlinked[Nat,Nat]:0,2"
    let relations := view.data.relations.filter (·.name == "linked")
    unless relations.size == 2 && relations[0]!.id != relations[1]!.id do
      throwError "same-named proposition heads lost their identities"

/- Shadowed local relations share a selector name but retain distinct declaration identities. -/
#eval show Lean.Elab.TermElabM Unit from do
  let predicateType ← mkArrow (mkConst ``Nat) (mkSort Level.zero)
  withLocalDeclD `R predicateType fun first => do
  withLocalDeclD `R predicateType fun second => do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
  withLocalDeclD `h₁ (mkApp first x) fun _ => do
  withLocalDeclD `h₂ (mkApp second x) fun _ => do
    let view ← viewOf "consumer.shadowedRelations" x { rootOnly := false }
    let relations := view.data.relations.filter (·.name == "R")
    unless relations.size == 2 && relations[0]!.id != relations[1]!.id do
      throwError "shadowed local relations lost their identities"
    unless relations.all (fun r => r.tuples.size == 1) do
      throwError "shadowed local relation lost its fact"

private inductive polymorphicRelation : {Type_ : Type} → Type_ → Prop where
  | intro {Type_ : Type} (value : Type_) : polymorphicRelation value

/- Instantiations with different retained columns have distinct IDs and keep every fact. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
  withLocalDeclD `flag (mkConst ``Bool) fun flag => do
  withLocalDeclD `first
      (mkApp2 (mkConst ``polymorphicRelation) (mkConst ``Nat) x) fun _ => do
  withLocalDeclD `second
      (mkApp2 (mkConst ``polymorphicRelation) (mkConst ``Bool) flag) fun _ => do
    let view ← viewOf "consumer.relationTypeMismatch" x { rootOnly := false }
    assertCanon "consumer.relationTypeMismatch" view.data
      "Nat|x\nBool|flag\npolymorphicRelation[Bool]:1\npolymorphicRelation[Nat]:0"

/-! ## Equalities refine structure -/

-- Only the cons cell is known. The local variable named nil remains unconstrained.
#eval show Lean.Elab.TermElabM Unit from do
  let list := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
  withLocalDeclD `xs list fun xs => do
  withLocalDeclD `nil list fun tail => do
  withLocalDeclD `shape (← mkEq xs (← mkAppM ``List.cons #[mkRawNatLit 7, tail])) fun _ => do
    let view ← viewOf "consumer.partialList" xs
    assertCanon "consumer.partialList" view.data
      "List|xs\nNat|7\nList|nil\nList_cons[List]:0\nhead[List,Nat]:0,1\ntail[List,List]:0,2"

private inductive Tree where
  | leaf (value : Nat)
  | node (left right : Tree)

private meta def tree : Expr := mkConst ``Tree

private meta def leaf (value : Nat) : Expr :=
  mkApp (mkConst ``Tree.leaf) (mkRawNatLit value)

private meta def node (left right : Expr) : Expr :=
  mkApp2 (mkConst ``Tree.node) left right

#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `t tree fun t => do
  withLocalDeclD `shape (← mkAppM ``Eq #[t, node (leaf 1) (leaf 2)]) fun _ => do
    let view ← viewOf "consumer.refinement" t
    assertCanon "consumer.refinement" view.data
      "Tree|t\nTree|leaf\nNat|1\nTree|leaf\nNat|2\nTree_leaf[Tree]:1;3\nTree_node[Tree]:0\n\
     left[Tree,Tree]:0,1\nright[Tree,Tree]:0,3\nvalue[Tree,Nat]:1,2;3,4"

/- A fact whose endpoint is a constructor subterm reuses the atom reached by
   the root walk instead of drawing the entire subtree a second time. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `P (← mkArrow tree (mkSort Level.zero)) fun P => do
    let child := node (leaf 1) (leaf 2)
    let root := node child (leaf 3)
    withLocalDeclD `h (mkApp P child) fun _ => do
      let view ← viewOf "consumer.sharedSubtermFact" root { rootOnly := false }
      assertCanon "consumer.sharedSubtermFact" view.data
        "Tree|node\nTree|node\nTree|leaf\nNat|1\nTree|leaf\nNat|2\nTree|leaf\nNat|3\nP[Tree]:1\n\
     Tree_leaf[Tree]:2;4;6\nTree_node[Tree]:0;1\nleft[Tree,Tree]:1,2;0,1\nright[Tree,Tree]:1,4;0,6\n\
     value[Tree,Nat]:2,3;4,5;6,7"

/-! ## Existential identity survives translation -/

-- The same admitted premises give the same datum regardless of where the existential occurs.
#eval show Lean.Elab.TermElabM Unit from do
  let nat := mkConst ``Nat
  withLocalDeclD `R (← mkArrow nat (← mkArrow nat (mkSort Level.zero))) fun R => do
  withLocalDeclD `x nat fun x => do
  withLocalDeclD `z nat fun z => do
    let existence ← withLocalDeclD `y nat fun y => do
      mkAppM ``Exists #[← mkLambdaFVars #[y] (mkApp2 R x y)]
    let check (hz : Expr) : Lean.Elab.TermElabM Unit := do
      for simplify in #[false, true] do
        let view ← viewOf "consumer.namedWitness" x { simplify }
        assertCanon "consumer.namedWitness" view.data "Nat|x\nNat|z\nR[Nat,Nat]:0,1"
        let omitted ← viewOf "consumer.excludedWitness" x {
          simplify, excludedHypotheses := #[hz.fvarId!] }
        assertCanon "consumer.excludedWitness" omitted.data
          "Nat|¿y?\nNat|x\nR[Nat,Nat]:1,0"
    withLocalDeclD `h existence fun _ => do
      withLocalDeclD `hz (mkApp2 R x z) check
    withLocalDeclD `hz (mkApp2 R x z) fun hz => do
      withLocalDeclD `h existence fun _ => check hz

#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `α (mkSort Level.one) fun α => do
  withLocalDeclD `measure (← mkArrow α (mkConst ``Nat)) fun measure => do
  withLocalDeclD `edge (← mkArrow α (← mkArrow α (mkSort Level.zero))) fun edge => do
  withLocalDeclD `source α fun source => do
  withLocalDeclD `target α fun target => do
    let routeType ← withLocalDeclD `middle α fun middle => do
      let body ← mkAppM ``And #[mkApp2 edge source middle, mkApp2 edge middle target]
      mkAppM ``Exists #[← mkLambdaFVars #[middle] body]
    withLocalDeclD `route routeType fun _ => do
      let view ← viewOf "consumer.witness" source
      assertCanon "consumer.witness" view.data
        "α|¿middle?\nα|source\nα|target\nedge[α,α]:1,0;0,2"
      let observed ← viewOf "consumer.observedWitness" source {} #[mkApp measure source]
      let some middle := observed.data.atoms.find? (·.label == "¿middle?")
        | throwError "an observed witness lost its binder name"
      let some measureRelation := observed.data.relations.find? (·.name == "measure")
        | throwError "an observed witness lost its observation relation"
      let some measured := measureRelation.tuples.find?
          (·.atoms[0]? == some middle.id)
        | throwError "an observed witness exposed its choice implementation\n\
            {canonInstance observed.data}"
      unless observed.data.atoms.any
          (fun atom => some atom.id == measured.atoms[1]? && atom.label == "¿y?") do
        throwError "an observed witness exposed its choice implementation\n\
          {canonInstance observed.data}"

#eval show Lean.Elab.TermElabM Unit from do
  let nat := mkConst ``Nat
  withLocalDeclD `source nat fun source => do
    let existence ← withLocalDeclD Name.anonymous nat fun witness => do
      let body ← mkEq source witness
      mkAppM ``Exists #[← mkLambdaFVars #[witness] body]
    withLocalDeclD `anonymousWitness existence fun _ => do
      let view ← viewOf "consumer.anonymousWitness" source { rootOnly := false }
      unless view.data.atoms.any (·.label == "¿x?") do
        throwError "anonymous witness did not use a neutral name\n{canonInstance view.data}"

/-! ## Explicit forward rules add derived relations -/

#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `α (mkSort Level.one) fun α => do
  withLocalDeclD `R (← mkArrow α (← mkArrow α (mkSort Level.zero))) fun R => do
  withLocalDeclD `S (← mkArrow α (← mkArrow α (mkSort Level.zero))) fun S => do
  withLocalDeclD `x α fun x => do
  withLocalDeclD `y α fun y => do
  withLocalDeclD `known (mkApp2 R x y) fun _ => do
    let ruleType ← withLocalDeclD `a α fun a => do
      withLocalDeclD `b α fun b => do
        mkForallFVars #[a, b] (← mkArrow (mkApp2 R a b) (mkApp2 S a b))
    withLocalDeclD `rule ruleType fun rule => do
      let view ← viewOf "consumer.rule" x { hypotheses := #[rule] }
      assertCanon "consumer.rule" view.data
        "α|x\nα|y\nR[α,α]:0,1\nS[α,α]:0,1"

/-! ## Missing knowledge remains absent -/

#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
  withLocalDeclD `choice (← mkAppM ``Or #[← mkAppM ``Eq #[x, mkRawNatLit 1],
      ← mkAppM ``Eq #[x, mkRawNatLit 2]]) fun _ => do
    let view ← viewOf "consumer.disjunction" x
    assertCanon "consumer.disjunction" view.data "Nat|x"

/-! ## Symbolic applications become graph points -/

#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `α (mkSort Level.one) fun α => do
  withLocalDeclD `Reach (← mkArrow α (mkSort Level.zero)) fun Reach => do
  withLocalDeclD `next (← mkArrow α α) fun next => do
  withLocalDeclD `start α fun start => do
    let nextStart := mkApp next start
    withLocalDeclD `h₀ (mkApp Reach start) fun _ => do
    withLocalDeclD `h₁ (mkApp Reach nextStart) fun _ => do
      let view ← viewOf "consumer.functionGraph" start
      assertCanon "consumer.functionGraph" view.data
        "α|start\nα|¿x?\nReach[α]:0;1\nnext[α,α]:0,1"

/-! ## Requested observations become graph points -/

#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `measure (← mkArrow (mkConst ``Nat) (mkConst ``Nat)) fun measure => do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    let view ← viewOf "consumer.observation" x {} #[mkApp measure x]
    assertCanon "consumer.observation" view.data
      "Nat|x\nNat|¿x?\nmeasure[Nat,Nat]:0,1"

#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `measure (← mkArrow (mkConst ``Nat) (mkConst ``Nat)) fun measure => do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
  withLocalDeclD `known (← mkAppM ``Eq #[mkApp measure x, mkRawNatLit 3]) fun _ => do
    let view ← viewOf "consumer.knownObservation" x {} #[mkApp measure x]
    assertCanon "consumer.knownObservation" view.data
      "Nat|x\nNat|3\nNat|¿x?\nmeasure[Nat,Nat]:0,1;1,2"

/- A successor in a fact is a number, not a `Nat.succ` node with field `n`. It
   reuses the observed result `h + 1`, even though the fact spells `1` with `OfNat`. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `measure (← mkArrow (mkConst ``Nat) (mkConst ``Nat)) fun measure => do
  withLocalDeclD `R (← mkArrow (mkConst ``Nat) (← mkArrow (mkConst ``Nat)
      (mkSort Level.zero))) fun R => do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
  withLocalDeclD `h (mkConst ``Nat) fun h => do
    let successor ← mkAppM ``HAdd.hAdd #[h, mkNatLit 1]
    withLocalDeclD `known (← mkAppM ``Eq #[mkApp measure x, successor]) fun _ => do
    withLocalDeclD `related (mkApp2 R x successor) fun _ => do
      let view ← viewOf "consumer.factSuccessor" x {} #[mkApp measure x]
      assertCanon "consumer.factSuccessor" view.data
        "Nat|x\nNat|h + 1\nR[Nat,Nat]:0,1\nmeasure[Nat,Nat]:0,1"

/- An arithmetic value is represented, so an observer over numbers sees it. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `measure (← mkArrow (mkConst ``Nat) (mkConst ``Nat)) fun measure => do
  withLocalDeclD `R (← mkArrow (mkConst ``Nat) (mkSort Level.zero)) fun R => do
  withLocalDeclD `k (mkConst ``Nat) fun k => do
    withLocalDeclD `fact (mkApp R (← mkAppM ``HAdd.hAdd #[k, mkNatLit 1])) fun _ => do
      let view ← viewOf "consumer.arithmeticDomain" k {} #[mkApp measure k]
      assertCanon "consumer.arithmeticDomain" view.data
        "Nat|k\nNat|¿x?\nNat|k + 1\nNat|¿y?\nR[Nat]:2\nmeasure[Nat,Nat]:0,1;2,3"

private def inc (n : Nat) : Nat := n + 1

/- A call kept as a graph point is also in the selector scope. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `R (← mkArrow (mkConst ``Nat) (mkSort Level.zero)) fun R => do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    withLocalDeclD `fact (mkApp R (mkApp (mkConst ``inc) x)) fun _ => do
      let view ← viewOf "consumer.keptCallScope" x
      assertCanon "consumer.keptCallScope" view.data "Nat|x\nNat|¿x?\nR[Nat]:1\ninc[Nat,Nat]:0,1"
      let scope ← scopeForContext view.context (← SelScope.ofType ``Nat)
      unless scope.rels.contains "inc" do
        throwError "consumer.keptCallScope: expected inc in scope"

/- Integer arithmetic over a cast is one number, not the `match` behind `Int`
   subtraction or an `Int.ofNat` node for the literal. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `R (← mkArrow (mkConst ``Int) (mkSort Level.zero)) fun R => do
  withLocalDeclD `k (mkConst ``Nat) fun k => do
    let cast ← mkAppOptM ``Nat.cast #[mkConst ``Int, none, k]
    let two ← mkAppOptM ``OfNat.ofNat #[mkConst ``Int, mkRawNatLit 2, none]
    withLocalDeclD `fact (mkApp R (← mkAppM ``HSub.hSub #[cast, two])) fun _ => do
      let view ← viewOf "consumer.intArithmetic" k
      assertCanon "consumer.intArithmetic" view.data "Nat|k\nInt|↑k - 2\nR[Int]:1"

/- Without observations, the label names its operands by their drawn atoms. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `measure (← mkArrow (mkConst ``Nat) (mkConst ``Nat)) fun measure => do
  withLocalDeclD `R (← mkArrow (mkConst ``Nat) (← mkArrow (mkConst ``Nat)
      (mkSort Level.zero))) fun R => do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
  withLocalDeclD `k (mkConst ``Nat) fun k => do
  withLocalDeclD `byLocal (mkApp2 R x (← mkAppM ``HAdd.hAdd #[k, mkNatLit 1])) fun _ => do
  withLocalDeclD `byMeasure
      (mkApp2 R x (← mkAppM ``HAdd.hAdd #[mkApp measure x, mkNatLit 1])) fun _ => do
    let view ← viewOf "consumer.unobservedSuccessor" x
    assertCanon "consumer.unobservedSuccessor" view.data
      "Nat|x\nNat|k\nNat|k + 1\nNat|¿x?\nNat|¿x? + 1\n\
       R[Nat,Nat]:0,2;0,4\nmeasure[Nat,Nat]:0,3"

private def Tree.height : Tree → Nat
  | .leaf _ => 0
  | .node left right => 1 + max (height left) (height right)

/- An unobserved numeric call stays one point of its graph. Unfolding
   `height (node left right)` would draw the `Decidable.rec` behind `max`. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `R (← mkArrow (mkConst ``Nat) (mkSort Level.zero)) fun R => do
  withLocalDeclD `left tree fun left => do
  withLocalDeclD `right tree fun right => do
    let root := node left right
    withLocalDeclD `fact (mkApp R (mkApp (mkConst ``Tree.height) root)) fun _ => do
      let view ← viewOf "consumer.unobservedCall" root
      assertCanon "consumer.unobservedCall" view.data
        "Tree|node\nTree|left\nTree|right\nNat|¿x?\nR[Nat]:3\nTree_node[Tree]:0\nheight[Tree,Nat]:0,3\n\
     left[Tree,Tree]:0,1\nright[Tree,Tree]:0,2"

/- A local equation gives the call its value everywhere it occurs. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `R (← mkArrow (mkConst ``Nat) (mkSort Level.zero)) fun R => do
  withLocalDeclD `left tree fun left => do
  withLocalDeclD `right tree fun right => do
  withLocalDeclD `k (mkConst ``Nat) fun k => do
    let root := node left right
    let call := mkApp (mkConst ``Tree.height) root
    withLocalDeclD `fact (mkApp R call) fun _ => do
    withLocalDeclD `known (← mkAppM ``Eq #[call, k]) fun _ => do
      let view ← viewOf "consumer.equationCall" root
      assertCanon "consumer.equationCall" view.data
        "Tree|node\nTree|left\nTree|right\nNat|k\nR[Nat]:3\nTree_node[Tree]:0\nheight[Tree,Nat]:0,3\n\
     left[Tree,Tree]:0,1\nright[Tree,Tree]:0,2"

private def Tree.swap : Tree → Tree
  | .node left right => .node right left
  | tree => tree

/- After `swap`, `node left right` is no longer part of the value. A fact about
   it must not draw it as an extra node, even without `observing`. A fact about
   `swap (node left right)` is about the drawn root and stays. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `left tree fun left => do
  withLocalDeclD `right tree fun right => do
  withLocalDeclD `j (mkConst ``Nat) fun j => do
  withLocalDeclD `k (mkConst ``Nat) fun k => do
    let before := node left right
    let after := mkApp (mkConst ``Tree.swap) before
    let height := mkApp (mkConst ``Tree.height)
    withLocalDeclD `old (← mkAppM ``Eq #[height before, j]) fun _ => do
    withLocalDeclD `new (← mkAppM ``Eq #[height after, k]) fun _ => do
      let view ← viewOf "consumer.oldSubtree" after
      assertCanon "consumer.oldSubtree" view.data
        "Tree|node\nTree|right\nTree|left\nNat|k\nTree_node[Tree]:0\nheight[Tree,Nat]:0,3\n\
     left[Tree,Tree]:0,1\nright[Tree,Tree]:0,2"

private structure Sized (tree : Tree) (n : Nat) : Prop where
  height : Tree.height tree = n

/- A `Prop` structure hypothesis is unpacked into its fields, so `hx : Sized t k`
   gives `height t = k` without `have := hx.height`. The structure stays too. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `t tree fun t => do
  withLocalDeclD `k (mkConst ``Nat) fun k => do
    withLocalDeclD `hx (mkApp2 (mkConst ``Sized) t k) fun _ => do
      let view ← viewOf "consumer.structureFields" t {} #[mkApp (mkConst ``Tree.height) t]
      assertCanon "consumer.structureFields" view.data
        "Tree|t\nNat|k\nSized[Tree,Nat]:0,1\nheight[Tree,Nat]:0,1"

/- An observer is lifted over the represented domain. Selecting a parent
   therefore observes the parent and both symbolic child trees. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `left tree fun left => do
  withLocalDeclD `right tree fun right => do
    let root := node left right
    let observation := mkApp (mkConst ``Tree.height) root
    assertCanon "consumer.activeDomainObservation"
      (← relationalize root {} #[observation])
      "Tree|node\nTree|left\nTree|right\nNat|¿x?\nNat|¿y?\nNat|(max ¿x? ¿y?) + 1\nTree_node[Tree]:0\n\
     height[Tree,Nat]:0,5;1,3;2,4\nleft[Tree,Tree]:0,1\nright[Tree,Tree]:0,2"

/- Values introduced by proof-backed context facts join the same active
   domain, so observing the selected endpoint also observes its neighbor. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `edge (← mkArrow tree (← mkArrow tree (mkSort Level.zero))) fun edge => do
  withLocalDeclD `left tree fun left => do
  withLocalDeclD `right tree fun right => do
  withLocalDeclD `connected (mkApp2 edge left right) fun _ => do
    let leftHeight := mkApp (mkConst ``Tree.height) left
    let view ← viewOf "consumer.contextActiveDomainObservation" left {} #[leftHeight]
    assertCanon "consumer.contextActiveDomainObservation" view.data
      "Tree|left\nNat|¿x?\nTree|right\nNat|¿y?\n\
       edge[Tree,Tree]:0,2\nheight[Tree,Nat]:0,1;2,3"

/- Observations parameterize fact relationalization. Arithmetic around `height`
    is one value labelled by its operands, not `hAdd`/`hMul` tuples with literal
    atoms; WHNF must not expose the `Nat.succ` constructor and its `n` field. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `left tree fun left => do
  withLocalDeclD `right tree fun right => do
    let leftHeight := mkApp (mkConst ``Tree.height) left
    let rightHeight := mkApp (mkConst ``Tree.height) right
    let doubled ← mkAppM ``HMul.hMul #[mkRawNatLit 2, rightHeight]
    let oneMore ← mkAppM ``HAdd.hAdd #[doubled, mkRawNatLit 1]
    withLocalDeclD `branch (← mkAppM ``LT.lt #[oneMore, leftHeight]) fun _ => do
      let view ← viewOf "consumer.observationContext" left {} #[leftHeight]
      assertCanon "consumer.observationContext" view.data
        "Tree|left\nNat|¿x?\nNat|¿y?\nTree|right\nNat|(2 * ¿y?) + 1\n\
         height[Tree,Nat]:0,1;3,2\nlt[Nat,Nat]:4,1"
      -- The arithmetic value's operands are linked only through its label, and the
      -- reference keeps only the root's tuple component, so compare the observed call.
      assertMatchesReference "consumer.observationContext.reference" rightHeight
        { functionGraphs := true, observations := #[leftHeight] }
      let scope ← scopeForContext view.context (← SelScope.ofType ``Tree) #[leftHeight]
      if scope.rels.contains "hAdd" || scope.rels.contains "hMul" then
        throwError "consumer.observationContext: arithmetic operators are not relations"

/-! ## Inconsistency prevents a diagram -/

#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
  withLocalDeclD `bad (mkConst ``False) fun _ => do
    let (status, view?) ← inspectInContext x
    unless status.inconsistent do throwError "consumer.false: inconsistency was not reported"
    if view?.isSome then throwError "consumer.false: inconsistent knowledge produced a view"

/-! ## Layout scope follows emitted relations -/

#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
  withLocalDeclD `y (mkConst ``Nat) fun y => do
  withLocalDeclD `h (← mkAppM ``LT.lt #[x, y]) fun _ => do
    let view ← viewOf "consumer.scope" x
    let scope ← scopeForContext view.context (← SelScope.ofType ``Nat)
    unless (scope.rels.get? "lt").map (·.2) == some (some 2) do
      throwError "consumer.scope: expected binary lt"
