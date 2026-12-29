module

public import SpytialLean.Identity
public meta import SpytialLean.MetaEncode
meta import SpytialLean.InContext
meta import SpytialTests.WalkCanon

open SpytialLean Lean Meta

namespace ContextInspectionTest

inductive Tree where
  | leaf
  | node (left : Tree) (key : Nat) (right : Tree)

def Tree.height : Tree → Nat
  | .leaf => 0
  | .node l _ r => 1 + max (height l) (height r)

private meta def tree : Expr := mkConst ``Tree

private meta def node (l : Expr) (key : Nat) (r : Expr) : Expr :=
  mkApp3 (mkConst ``Tree.node) l (mkRawNatLit key) r

private meta def height (t : Expr) : Expr := mkApp (mkConst ``Tree.height) t

private meta def view (root : Expr) (rootOnly := true) : MetaM ContextView := do
  let (status, result) ← inspectInContext root {}
    { rootOnly, simplify := true } #[height root]
  if status.inconsistent || status.truncated then throwError "unexpected extraction status"
  let some result := result | throwError "missing context view"
  return result

private meta def tuples (data : JsonDataInstance) (name : String) : Array JsonTuple :=
  (data.relations.filter (·.name == name)).flatMap (·.tuples)

private meta def assertCount (label : String) (data : JsonDataInstance)
    (relation : String) (count : Nat) : MetaM Unit := do
  unless (tuples data relation).size == count do
    throwError "{label}: expected {count} {relation} tuples\n{canonInstance data}"

private meta def graphResult? (data : JsonDataInstance) (relation input : String) :
    Option String := do
  let tuple ← (tuples data relation).find? (fun tuple => tuple.atoms[0]? == some input)
  tuple.atoms.back?

private meta def graphResult (label : String) (data : JsonDataInstance)
    (relation input : String) : MetaM String := do
  match graphResult? data relation input with
  | some result => return result
  | none => throwError "{label}: missing {relation} result\n{canonInstance data}"

private meta def assertTrees (label : String) (data : JsonDataInstance) (count : Nat) :
    MetaM Unit := do
  unless (data.atoms.filter (·.type == "Tree")).size == count do
    throwError "{label}: expected {count} tree atoms\n{canonInstance data}"

private meta def assertInspectionMetadata (view : ContextView) : MetaM Unit := do
  unless view.data.atoms.any (·.id == view.inspection.root) do
    throwError "inspected root is missing from the context-informed datum"
  unless view.inspection.facts.size == view.context.proofs.size do
    throwError "inspection omitted a certified context fact"

/- The LR branch has facts about subtrees, not just the selected whole tree.
   Refined structured locals name their atoms without changing the datum's
   identity, relations, or traversal order. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `ll tree fun ll => do
  withLocalDeclD `a tree fun a => do
  withLocalDeclD `b tree fun b => do
  withLocalDeclD `r tree fun r => do
  withLocalDeclD `unrelated tree fun unrelated => do
    let inner := node a 2 b
    let left := node ll 1 inner
    let root := node left 3 r
    let more ← mkAppM ``HAdd.hAdd #[height r, mkRawNatLit 1]
    withLocalDeclD `outer (← mkAppM ``LT.lt #[more, height left]) fun _ => do
    withLocalDeclD `inner (← mkAppM ``LT.lt #[height ll, height inner]) fun _ => do
    withLocalDeclD `noise (← mkAppM ``LT.lt #[height unrelated, mkRawNatLit 1]) fun _ => do
      let direct ← view root
      assertCount "inline LR" direct.data "lt" 2
      assertTrees "inline LR" direct.data 7
      if direct.data.atoms.any (·.label == "unrelated") then
        throwError "an incidental shared numeral pulled an unrelated tree into the view"
      withLetDecl `left tree left fun namedLeft => do
      withLetDecl `before tree (node namedLeft 3 r) fun before => do
        let named ← view before
        let some rootAtom := named.data.atoms.find? (·.id == named.inspection.root)
          | throwError "named LR has no root atom"
        unless rootAtom.label == "before" do
          throwError "selected structured local did not label the root: {rootAtom.label}"
        let some leftId := graphResult? named.data "left" rootAtom.id
          | throwError "named LR has no left child"
        let some leftAtom := named.data.atoms.find? (·.id == leftId)
          | throwError "named LR's left child has no atom"
        unless leftAtom.label == "left" do
          throwError "nested structured local did not label its atom: {leftAtom.label}"
        let structural := { named.data with atoms := named.data.atoms.map fun atom =>
          if atom.id == rootAtom.id || atom.id == leftAtom.id then
            { atom with label := "node" }
          else atom }
        assertCanon "named LR structure" structural (canonInstance direct.data)
        unless named.inspection.term == "before" do
          throwError "inspection lost the selected local name"
        unless named.context.proofs.size == direct.context.proofs.size do
          throwError "naming changed the retained facts"

/- A context occurrence of the left subtree, nested inside an observation,
   must use the atom already reached by the parent's left relation. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `ll tree fun ll => do
  withLocalDeclD `lr tree fun lr => do
  withLocalDeclD `r tree fun r => do
    let left := node ll 1 lr
    let root := node left 2 r
    withLocalDeclD `bound (← mkAppM ``LT.lt #[height r, height left]) fun _ => do
      let result ← view root false
      assertTrees "shared contextual subtree" result.data 5
      assertCount "one observation per subtree" result.data "height" 5
      let some rootAtom := result.data.atoms[0]? | throwError "missing root"
      let some edge := (tuples result.data "left").find? (·.atoms[0]? == some rootAtom.id)
        | throwError "missing root's left child"
      let some child := edge.atoms[1]? | throwError "missing child endpoint"
      let some observed := (tuples result.data "height").find? (·.atoms[0]? == some child)
        | throwError "left child has no height"
      let some bound := (tuples result.data "lt")[0]? | throwError "missing bound"
      unless bound.atoms[1]? == observed.atoms[1]? do
        throwError "bound refers to a different subtree's height"

/- The new root is not mentioned in the old inequalities. Sharing leaves with
   the selected result must not import the old constructor-built parents: that
   would turn the selected tree's field relations into a multi-rooted DAG. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `ll tree fun ll => do
  withLocalDeclD `a tree fun a => do
  withLocalDeclD `b tree fun b => do
  withLocalDeclD `r tree fun r => do
    let inner := node a 2 b
    let oldLeft := node ll 1 inner
    let after := node (node ll 1 a) 2 (node b 3 r)
    withLocalDeclD `outer (← mkAppM ``LT.lt #[height r, height oldLeft]) fun _ => do
    withLocalDeclD `inner (← mkAppM ``LT.lt #[height ll, height inner]) fun _ => do
      let result ← view after
      assertCount "after discards old bounds" result.data "lt" 0
      assertTrees "after contains one tree" result.data 7
      assertInspectionMetadata result
      let full ← view after false
      assertCount "full context retains old bounds" full.data "lt" 2
      assertTrees "full context retains old and new parents" full.data 9

/- A refinement of the selected variable exposes children whose facts also
   belong to its view. No unrelated relation is admitted through the type. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `t tree fun t => do
  withLocalDeclD `l tree fun l => do
  withLocalDeclD `r tree fun r => do
  withLocalDeclD `shape (← mkAppM ``Eq #[t, node l 1 r]) fun _ => do
  withLocalDeclD `bound (← mkAppM ``LT.lt #[height l, height r]) fun _ => do
    let result ← view t
    assertTrees "refined subject" result.data 3
    assertCount "refined subject's child facts" result.data "lt" 1

/- Mutually constructor-expanding equalities cannot be used as finite value
   refinements. Their variables stay stable opaque atoms and the equations
   remain visible instead of changing the memoized identity during expansion. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x tree fun x => do
  withLocalDeclD `y tree fun y => do
    let leaf := mkConst ``Tree.leaf
    let xValue := node y 1 leaf
    let yValue := node x 2 leaf
    withLocalDeclD `hx (← mkEq x xValue) fun _ => do
    withLocalDeclD `hy (← mkEq y yValue) fun _ => do
      let (status, some result) ← inspectInContext x {} { simplify := true }
        | throwError "cyclic refinements lost the context view"
      if status.inconsistent then throwError "test context was unexpectedly rejected"
      unless result.data.atoms.any (fun atom =>
          atom.id == result.inspection.root && atom.label == "x") do
        throwError "cyclic refinement changed the root variable's stable atom"
      assertCount "cyclic refinements stay as equations" result.data "=" 2

/- The selected expression includes explicit function graphs even though their
   arguments are not reached by following edges forward from the result. -/
#eval show Lean.Elab.TermElabM Unit from do
  let nat := mkConst ``Nat
  withLocalDeclD `f (← mkArrow nat nat) fun f => do
  withLocalDeclD `x nat fun x => do
    let leaf := mkConst ``Tree.leaf
    let root := mkApp3 (mkConst ``Tree.node) leaf (mkApp f x) leaf
    let result ← view root
    assertInspectionMetadata result
    assertCount "explicit application belongs to the inspection" result.data "f" 1
    unless result.data.atoms.any (·.label == "x") do
      throwError "inspection lost the argument of its explicit application"

/- Relevant context witnesses belong to the same inspected datum and receive
   the requested observation. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `R (← mkArrow tree (← mkArrow tree (mkSort Level.zero))) fun R => do
  withLocalDeclD `l tree fun l => do
    let proposition ← withLocalDeclD `w tree fun w => do
      mkAppM ``Exists #[← mkLambdaFVars #[w] (mkApp2 R l w)]
    withLocalDeclD `h proposition fun _ => do
      let result ← view (node l 1 (mkConst ``Tree.leaf)) false
      assertInspectionMetadata result
      assertTrees "witness retained in inspection" result.data 4
      assertCount "witness also observed" result.data "height" 4

/- An existing fact's neighbor can bring another relevant fact into scope,
   regardless of declaration order. The third tree need not be in the root. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `l tree fun l => do
  withLocalDeclD `r tree fun r => do
  withLocalDeclD `neighbor tree fun neighbor => do
  withLocalDeclD `tail (← mkAppM ``LT.lt #[height neighbor, height r]) fun _ => do
  withLocalDeclD `head (← mkAppM ``LT.lt #[height l, height neighbor]) fun _ => do
    let result ← view (node l 1 r)
    assertCount "connected facts" result.data "lt" 2
    assertTrees "connected neighbor" result.data 4

/- Distinct unknowns are not equal just because their parents have the same
   constructor and key. Command-mode occurrence identity is unchanged too. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `a tree fun a => do
  withLocalDeclD `b tree fun b => do
  withLocalDeclD `r tree fun r => do
    let root := node (node a 1 r) 2 (node b 1 r)
    assertTrees "different symbolic trees" (← view root).data 6
    let repeated := node (node a 1 r) 2 (node a 1 r)
    assertTrees "ordinary walk stays occurrence-based" (← relationalize repeated) 5
    let cfg : WalkConfig := { shareSymbolicValues := true }
    let shared ← relationalize repeated cfg
    assertTrees "contextual walk shares references" shared 4
    let (_, reference) ← withoutModifyingEnv <| referenceRelationalize repeated cfg
    assertCanon "contextual fused/reference agreement" shared (canonInstance reference)
    let raw ← mkAppM ``Raw.mk #[repeated]
    assertTrees "Raw retains occurrence semantics" (← relationalize raw cfg) 5
    withLetDecl `child tree (node a 1 r) fun child => do
      let aliased := node child 2 (node a 1 r)
      assertCanon "symbolic alias shares its atom" (← relationalize aliased cfg)
        (canonInstance shared)

/- Unknowns are compared syntactically, never unified to make a view fit. -/
#eval show Lean.Elab.TermElabM Unit from do
  let a ← mkFreshExprMVar tree
  let b ← mkFreshExprMVar tree
  let root := node (node a 1 a) 2 (node b 1 b)
  let result ← relationalize root { shareSymbolicValues := true }
  assertTrees "distinct metavariables" result 5
  if (← a.mvarId!.isAssigned) || (← b.mvarId!.isAssigned) then
    throwError "contextual sharing assigned a metavariable"

/- Overloaded literal notation must be reduced through its actual instance. -/
#eval show Lean.Elab.TermElabM Unit from do
  let nat := mkConst ``Nat
  let unusual ← mkAppOptM ``OfNat.mk #[some nat, some (mkRawNatLit 1), some (mkRawNatLit 9)]
  let literal ← mkAppOptM ``OfNat.ofNat #[some nat, some (mkRawNatLit 1), some unusual]
  unless (← normalizeReferenceTerm literal).equal (mkRawNatLit 9) do
    throwError "reference normalization ignored the literal's instance"

/- Reference normalization reduces `OfNat` through the instance for every
   numeric type, not only Nat. -/
#eval show Lean.Elab.TermElabM Unit from do
  let stx ← `(term| (1 : Int))
  let literal ← Lean.Elab.Term.elabTerm stx none
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let normalized ← normalizeReferenceTerm (← instantiateMVars literal)
  if normalized.isAppOf ``OfNat.ofNat then
    throwError "non-Nat literal remained an OfNat application"
  let reduced ← whnf normalized
  unless reduced.getAppFn.isConstOf ``Int.ofNat do
    throwError "Int literal did not reduce through its OfNat instance"

section

local instance : SpytialIdentity Tree := .asWritten

#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `a tree fun a => do
  withLocalDeclD `r tree fun r => do
    let repeated := node (node a 1 r) 2 (node a 1 r)
    assertTrees "type-level asWritten" (← view repeated).data 5

end

section

local instance : SpytialIdentity Tree := ⟨.eqv (fun _ _ => false), none⟩

#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `a tree fun a => do
  withLocalDeclD `r tree fun r => do
    let repeated := node (node a 1 r) 2 (node a 1 r)
    assertTrees "non-reflexive identity decider" (← view repeated).data 5

end

/- A symbolic recursive observation labels deterministic results in terms of
   their genuinely unknown leaves without exposing implementation relations or
   inventing an ordering between them. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `l tree fun l => do
  withLocalDeclD `r tree fun r => do
    let result ← view (node l 1 r)
    assertCount "symbolic heights" result.data "height" 3
    assertCount "symbolic maximum stays in the label" result.data "max" 0
    assertCount "symbolic addition stays in the label" result.data "hAdd" 0
    let rootHeight ← graphResult "symbolic root height" result.data "height"
      result.inspection.root
    let some rootResult := result.data.atoms.find? (·.id == rootHeight)
      | throwError "symbolic root height has no atom"
    unless rootResult.label == "(max ¿x? ¿y?) + 1" do
      throwError "unexpected symbolic root height: {rootResult.label}"
    assertCount "no invented ordering" result.data "le" 0
    withLetDecl `leftHeight (mkConst ``Nat) (height l) fun _ => do
      let named ← view (node l 1 r)
      let some left := named.data.atoms.find? (·.label == "l")
        | throwError "named symbolic observation lost its left subtree"
      let observed ← graphResult "named symbolic observation" named.data "height" left.id
      let some observed := named.data.atoms.find? (·.id == observed)
        | throwError "named symbolic observation lost its result"
      unless observed.label == "leftHeight" do
        throwError "symbolic primitive did not use its contextual name: {observed.label}"
      let rootHeight ← graphResult "named symbolic root" named.data "height"
        named.inspection.root
      let some rootHeight := named.data.atoms.find? (·.id == rootHeight)
        | throwError "named symbolic observation lost its parent result"
      unless rootHeight.label == "(max leftHeight ¿y?) + 1" do
        throwError "symbolic expression retained a stale generated name: {rootHeight.label}"

opaque combineHeights (left right : Nat) : Nat := left + right

def Tree.combinedHeight : Tree → Nat
  | .leaf => 0
  | .node l _ r => combineHeights (combineHeights l.combinedHeight 1) r.combinedHeight

/- Symbolic rendering obtains notation from Lean and groups compound children
   structurally, including for operations the renderer has never named. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `l tree fun l => do
  withLocalDeclD `r tree fun r => do
    let root := node l 1 r
    let data ← relationalize root {} #[mkApp (mkConst ``Tree.combinedHeight) root]
    let some rootId := data.atoms[0]?.map (·.id) | throwError "missing root"
    let rootHeight ← graphResult "generic symbolic renderer" data "combinedHeight" rootId
    let some result := data.atoms.find? (·.id == rootHeight)
      | throwError "generic symbolic result has no atom"
    unless result.label == "combineHeights (combineHeights ¿x? 1) ¿y?" do
      throwError "unexpected generic symbolic result: {result.label}"
    assertCount "generic expression stays in the label" data "combineHeights" 0

/- Facts about the children compute the parent's height before any context
   expression can allocate a separate unknown for it. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `l tree fun l => do
  withLocalDeclD `r tree fun r => do
    let root := node l 7 r
    withLocalDeclD `hl (← mkEq (height l) (mkRawNatLit 2)) fun _ => do
    withLocalDeclD `hr (← mkEq (height r) (mkRawNatLit 1)) fun _ => do
    withLocalDeclD `bound (← mkAppM ``LT.lt #[height root, mkRawNatLit 5]) fun _ => do
      let result ← view root
      assertCount "computed observations" result.data "height" 3
      let some observed := (tuples result.data "height").find?
          (·.atoms[0]? == result.data.atoms[0]?.map (·.id))
        | throwError "missing root observation"
      let some output := result.data.atoms.find? (some ·.id == observed.atoms[1]?)
        | throwError "missing height result"
      unless output.label == "3" do
        throwError "context-known child heights did not compute the parent: {output.label}"
      assertInspectionMetadata result
      let some bound := (tuples result.data "lt")[0]? | throwError "missing bound"
      unless bound.atoms[0]? == some output.id do
        throwError "branch condition uses a stale height result"

/- A scalar and its contextual relationships inhabit the same inspection. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
  withLocalDeclD `y (mkConst ``Nat) fun y => do
  withLocalDeclD `h (← mkAppM ``LT.lt #[x, y]) fun _ => do
    let (_, some result) ← inspectInContext x | throwError "missing scalar context"
    assertInspectionMetadata result
    assertCount "scalar retains comparison" result.data "lt" 1
  withLetDecl `three (mkConst ``Nat) (mkRawNatLit 3) fun three => do
    let (_, some result) ← inspectInContext three
      | throwError "missing refined scalar context"
    let some root := result.data.atoms.find? (·.id == result.inspection.root)
      | throwError "refined scalar has no root atom"
    unless root.label == "3" do
      throwError "refined scalar lost its value label: {root.label}"

/- If supplied facts eliminate every recursive height application, remaining
   arithmetic stays an atomic result rather than leaking an unrelated graph. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `l tree fun l => do
  withLocalDeclD `r tree fun r => do
  withLocalDeclD `n (mkConst ``Nat) fun n => do
  withLocalDeclD `hl (← mkEq (height l) n) fun _ => do
  withLocalDeclD `hr (← mkEq (height r) (mkRawNatLit 0)) fun _ => do
    let result ← view (node l 7 r)
    assertCount "symbolic result does not expose addition" result.data "hAdd" 0
    assertCount "maximum simplifies away" result.data "max" 0
    assertCount "no Nat implementation field" result.data "n" 0
    if result.data.atoms.any (·.label == "succ") then
      throwError "residual arithmetic unfolded to Nat.succ"
    let some scalar := result.data.atoms.find? (·.label == "n")
      | throwError "lost the known symbolic height"
    unless (tuples result.data "height").any (·.atoms[1]? == some scalar.id) do
      throwError "the child's observation does not use its known height"
    let output ← graphResult "known symbolic arithmetic" result.data "height" result.inspection.root
    unless result.data.atoms.any (fun atom => atom.id == output && atom.label == "n + 1") do
      throwError "known arithmetic was replaced by an unrelated unknown\n{canonInstance result.data}"

/- An observed result and a local equality about it are one value, including
   when the latter's RHS reduces from h + 1 to Nat.succ h during extraction. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `l tree fun l => do
  withLocalDeclD `r tree fun r => do
  withLocalDeclD `h (mkConst ``Nat) fun h => do
    let h1 ← mkAppM ``HAdd.hAdd #[h, mkNatLit 1]
    withLocalDeclD `hl (← mkEq (height l) h) fun _ => do
    withLocalDeclD `hr (← mkEq (height r) h1) fun _ => do
      let result ← view (node l 7 r)
      assertCount "one height per tree" result.data "height" 3
      if result.data.atoms.any (·.label == "succ") then
        throwError "context equality created a duplicate successor value"
      let output ← graphResult "known height offset" result.data "height" result.inspection.root
      unless result.data.atoms.any (fun atom => atom.id == output && atom.label == "h + 2") do
        throwError "known height offset did not remain symbolic\n{canonInstance result.data}"

/- An irrelevant unknown key does not prevent height evaluation. Command
   mode has the same reduction semantics, without importing context facts. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `key (mkConst ``Nat) fun key => do
    let leaf := mkConst ``Tree.leaf
    let root := mkApp3 (mkConst ``Tree.node) leaf key leaf
    let data ← relationalize root {} #[height root]
    assertCount "command observations" data "height" 2
    assertCount "fully computed height" data "hAdd" 0
    let some observed := (tuples data "height").find?
        (·.atoms[0]? == data.atoms[0]?.map (·.id))
      | throwError "missing root height"
    unless data.atoms.any (fun atom => some atom.id == observed.atoms[1]? && atom.label == "1") do
      throwError "unknown key blocked a known height"

def Tree.children : Tree → Option (Tree × Tree)
  | .leaf => none
  | .node l _ r => some (l, r)

/- Partial observation results are not restricted to scalars. Constructors
   and their unknown fields belong to the same ordinary relational datum. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `l tree fun l => do
  withLocalDeclD `r tree fun r => do
    let root := node l 7 r
    let data ← relationalize root {} #[mkApp (mkConst ``Tree.children) root]
    assertCount "structured results" data "children" 3
    assertCount "pair first" data "fst" 1
    assertCount "pair second" data "snd" 1
    unless data.atoms.any (·.label == "some") do
      throwError "partially symbolic Option result was discarded"
    assertTrees "structured result reuses its children" data 3

def Tree.singleton (key : Nat) : Tree := .node .leaf key .leaf

def Tree.singletonAlias (key : Nat) : Tree := .singleton key

def Tree.heightAlias (t : Tree) : Nat := t.height

private meta def assertRootObservation (data : JsonDataInstance) (relation label : String) :
    MetaM Unit := do
  let some observed := (tuples data relation).find?
      (·.atoms[0]? == data.atoms[0]?.map (·.id))
    | throwError "missing root {relation}"
  unless data.atoms.any (fun a => some a.id == observed.atoms[1]? && a.label == label) do
    throwError "expected root {relation} = {label}\n{canonInstance data}"

def Tree.balanceFactor : Tree → Int
  | .leaf => 0
  | .node l _ r => (r.height : Int) - l.height

def Tree.factorMagnitude (t : Tree) : Nat := t.balanceFactor.natAbs

/- A match on an unknown subtree denotes one unknown integer, including when
   it occurs inside a second observation. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `b tree fun b => do
    let factor := mkApp (mkConst ``Tree.balanceFactor) b
    let magnitude := mkApp (mkConst ``Tree.factorMagnitude) b
    let data ← relationalize b {} #[magnitude, factor]
    assertRootObservation data "balanceFactor" "¿x?"
    assertRootObservation data "factorMagnitude" "¿x?.natAbs"

/- Spytial discovers the comparisons that block symbolic `max` reductions,
   asks context preparation's bounded arithmetic query, and then normalizes every derived
   height over the one genuinely unknown base value. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `a tree fun a => do
  withLocalDeclD `b tree fun b => do
  withLocalDeclD `c tree fun c => do
    let bPlusOne ← mkAppM ``HAdd.hAdd #[height b, mkRawNatLit 1]
    withLocalDeclD `ha (← mkEq (height a) bPlusOne) fun _ => do
    withLocalDeclD `hbc (← mkEq (height b) (height c)) fun _ => do
      let before := node (node a 1 b) 2 c
      let after := node a 1 (node b 2 c)
      let beforeView ← view before
      let afterView ← view after
      assertRootObservation beforeView.data "height" "¿x? + 3"
      assertRootObservation afterView.data "height" "¿x? + 2"
      assertCount "focused queries do not mutate before knowledge" beforeView.data "le" 0
      assertCount "focused queries do not mutate after knowledge" afterView.data "le" 0

/- Evaluation can discard unknown keys, and must follow ordinary helper
   definitions without requiring the user to mark those helpers as simp rules. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `key (mkConst ``Nat) fun key => do
    let leaf := mkConst ``Tree.leaf
    let single := mkApp (mkConst ``Tree.singletonAlias) key
    let root := node single 7 leaf
    let inlineRoot := node (mkApp3 (mkConst ``Tree.node) leaf key leaf) 7 leaf
    let data ← relationalize root {} #[height root]
    assertRootObservation data "height" "2"
    assertCount "every helper-built subtree observed" data "height" 3
    assertCanon "helpers and inline constructors agree" data
      (canonInstance (← relationalize inlineRoot {} #[height inlineRoot]))
    let alias ← relationalize root {} #[mkApp (mkConst ``Tree.heightAlias) root]
    assertRootObservation alias "heightAlias" "2"
    assertCount "observer alias does not request its helper" alias "height" 0
    withLocalDeclD `bound (← mkAppM ``LT.lt #[height single, mkRawNatLit 5]) fun _ => do
      let result ← view root
      assertRootObservation result.data "height" "2"
      assertCount "no stale helper observation" result.data "height" 3
      let some bound := (tuples result.data "lt")[0]? | throwError "missing bound"
      unless result.data.atoms.any
          (fun a => some a.id == bound.atoms[0]? && a.label == "1") do
        throwError "a fact's helper application did not use its computed height"

/- Partial evaluation computes the known child and retains the unresolved
   parent's arithmetic as a compact expression over the remaining unknown. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `r tree fun r => do
    let root := node (mkApp (mkConst ``Tree.singleton) (mkRawNatLit 4)) 7 r
    let data ← relationalize root {} #[height root]
    assertCount "partially known tree heights" data "height" 4
    let some rootId := data.atoms[0]?.map (·.id) | throwError "missing root"
    let rootHeight ← graphResult "partial root height" data "height" rootId
    let some rootResult := data.atoms.find? (·.id == rootHeight)
      | throwError "partial root height has no atom"
    unless rootResult.label == "(max 1 ¿x?) + 1" do
      throwError "unexpected partial root height: {rootResult.label}"
    let some child := (tuples data "left").find?
        (·.atoms[0]? == data.atoms[0]?.map (·.id)) | throwError "missing child"
    let some observed := (tuples data "height").find? (·.atoms[0]? == child.atoms[1]?)
      | throwError "missing child height"
    unless data.atoms.any (fun a => some a.id == observed.atoms[1]? && a.label == "1") do
      throwError "known child height was lost in a partial result"

def Tree.heightPair (t : Tree) : Nat × Nat := (t.height, t.height + 1)

/- Computation also works inside structured results, not just Nat outputs. -/
#eval show Lean.Elab.TermElabM Unit from do
  let root := node (mkApp (mkConst ``Tree.singleton) (mkRawNatLit 4)) 7 (mkConst ``Tree.leaf)
  let data ← relationalize root {} #[mkApp (mkConst ``Tree.heightPair) root]
  assertCount "structured computed observations" data "heightPair" 3
  assertCount "structured results do not request height" data "height" 0
  assertCount "structured results do not request addition" data "hAdd" 0
  unless data.atoms.any (·.label == "3") do throwError "pair's arithmetic did not evaluate"

opaque unavailableHeight : Tree → Nat := Tree.height

/- An opaque body is not a license to fabricate a runtime default value. -/
#eval show Lean.Elab.TermElabM Unit from do
  let leaf := mkConst ``Tree.leaf
  let data ← relationalize leaf {} #[mkApp (mkConst ``unavailableHeight) leaf]
  assertCount "opaque observation" data "unavailableHeight" 1
  unless (data.atoms.filter (·.type == "Nat")).all
      (fun atom => atom.label.startsWith "¿" && atom.label.endsWith "?") do
    throwError "opaque observer was reported as a concrete number"

/- Symbolic observation results are still Lean-interpreted atoms. A predicate
   can select the exact open application even though it cannot be evaluated. -/
#eval show Lean.Elab.TermElabM Unit from do
  let nat := mkConst ``Nat
  withLocalDeclD `measure (← mkArrow nat nat) fun measure => do
  withLocalDeclD `x nat fun x => do
    let application := mkApp measure x
    let (data, prov, evidence) ← relationalizeWithEvidence x {} #[application]
    let predicate ← withLocalDeclD `n nat fun n => do
      mkLambdaFVars #[n] (← mkEq n application)
    let selected ← evalLeanRel { datum := x, di := data, prov, evidence } predicate
    let some point := (tuples data "measure")[0]?
      | throwError "missing symbolic observation tuple"
    let some resultId := point.atoms[1]? | throwError "missing symbolic result"
    unless selected == #[#[resultId]] do
      throwError "Lean selector could not see a symbolic observation result"

def negativeThree (_ : Nat) : Int := -3

/- Negative Int observations are constructor values, not residual named
   computations with generated unknown labels. -/
#eval show Lean.Elab.TermElabM Unit from do
  let zero := mkRawNatLit 0
  let application := mkApp (mkConst ``negativeThree) zero
  let data ← relationalize zero {} #[application]
  let some point := (tuples data "negativeThree")[0]?
    | throwError "missing negative Int observation"
  let some result := data.atoms.find? (fun atom => point.atoms[1]? == some atom.id)
    | throwError "missing negative Int result"
  if result.label.startsWith "¿" && result.label.endsWith "?" then
    throwError "negative Int was classified as a symbolic residual"

/- Warnings produced during saved-state observation preparation are replayed
   after restoration instead of disappearing with the temporary meta state. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `l tree fun l => do
  withLocalDeclD `r tree fun r => do
  withLocalDeclD `hl (← mkEq (height l) (mkRawNatLit 2)) fun hl => do
  withLocalDeclD `hr (← mkEq (height r) (mkRawNatLit 1)) fun hr => do
    let root := node l 7 r
    let application := height root
    let before ← Lean.Core.getMessageLog
    let _ ← prepareObservations
      { observations := #[application], maxObservationSteps := 1 } #[root] #[hl, hr]
    let after ← Lean.Core.getMessageLog
    Lean.Core.setMessageLog before
    unless after.toArray.size > before.toArray.size do
      throwError "observation warning was rolled back with the meta state"

/- Prepared simplifications carry checked equalities and leave the caller's
   metavariables untouched. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `l tree fun l => do
  withLocalDeclD `r tree fun r => do
  withLocalDeclD `hl (← mkEq (height l) (mkRawNatLit 2)) fun hl => do
  withLocalDeclD `hr (← mkEq (height r) (mkRawNatLit 1)) fun hr => do
    let root := node l 7 r
    let application := height root
    let cfg ← prepareObservations { observations := #[application] } #[root, l, r] #[hl, hr]
    let some result := cfg.observationResults[(⟨application⟩ : ExprStructEq)]?
      | throwError "missing prepared observation"
    unless (← whnf result.expr).equal (mkRawNatLit 3) do
      throwError "preparation did not compute the result"
    let some proof := result.proof? | throwError "missing equality certificate"
    discard <| checkInspectionProof (← mkEq application result.expr) proof
    assertMatchesReference "computed observation walkers agree" application cfg
    let hole ← mkFreshExprMVar tree
    let data ← relationalize (node hole 7 hole) {} #[height (node hole 7 hole)]
    assertCount "observing holes remains finite" data "height" 2
    if ← hole.mvarId!.isAssigned then throwError "observing assigned a metavariable"
    let key ← mkFreshExprMVar (mkConst ``Nat)
    let leaf := mkConst ``Tree.leaf
    let root := mkApp3 (mkConst ``Tree.node) leaf key leaf
    let data ← relationalize root {} #[height root]
    let some observed := (tuples data "height").find?
        (·.atoms[0]? == data.atoms[0]?.map (·.id))
      | throwError "missing height for a tree with a key hole"
    unless data.atoms.any (fun a => some a.id == observed.atoms[1]? && a.label == "1") do
      throwError "an irrelevant metavariable prevented evaluation"
    if ← key.mvarId!.isAssigned then throwError "observing filled the key hole"

def bump (n : Nat) : Nat := n + 1

/- The observer's own newly created outputs must not extend its domain. -/
#eval show Lean.Elab.TermElabM Unit from do
  let one := mkRawNatLit 1
  let data ← relationalize one {} #[mkApp (mkConst ``bump) one]
  assertCount "fixed observation domain" data "bump" 1
  unless data.atoms.size == 2 && data.atoms.any (·.label == "2") do
    throwError "observations recursed into newly computed values"

def Tree.rotateLeft : Tree → Tree
  | .node l key (.node a pivot b) => .node (.node l key a) pivot b
  | t => t

/- An observer's input remains an ordinary value: a rotation inside a parent
   must expose its tree structure, not become a residual Tree graph point. -/
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `l tree fun l => do
  withLocalDeclD `a tree fun a => do
  withLocalDeclD `b tree fun b => do
  withLocalDeclD `r tree fun r => do
    let rotated := mkApp (mkConst ``Tree.rotateLeft) (node l 1 (node a 2 b))
    let result ← view (node rotated 3 r)
    assertTrees "rotation remains structural" result.data 7
    assertCount "rotation is not an opaque application" result.data "rotateLeft" 0
    assertCount "all rotated nodes are observed" result.data "height" 7
    unless (result.data.atoms.filter (fun a => a.type == "Tree" && a.label == "node")).size == 3 do
      throwError "observing hid a rotated tree's structure"
    let root := node rotated 3 r
    let paired ← relationalize root {} #[mkApp (mkConst ``Tree.heightPair) root]
    assertTrees "input helpers remain structural for other observers" paired 7
    assertCount "every input gets a structured observation" paired "heightPair" 7
    assertCount "partial structured results do not request height" paired "height" 0
    assertCount "partial structured results do not request addition" paired "hAdd" 0

private inductive Path (p : Nat → Nat) : Nat → Nat → Prop where
  | refl (a) : Path p a a
  | step {a b c} : p a = b → Path p b c → Path p a c

-- Neither p's pointer chain nor an established path for p may be attributed to q.
-- Excluding the second pointer removes exactly the evidence for the two-step query.
#eval show Lean.Elab.TermElabM Unit from do
  let nat := mkConst ``Nat
  let mapType ← mkArrow nat nat
  withLocalDeclD `p mapType fun p => do
  withLocalDeclD `q mapType fun q => do
  withLocalDeclD `a nat fun a => do
  withLocalDeclD `b nat fun b => do
  withLocalDeclD `c nat fun c => do
  withLocalDeclD `ab (← mkEq (mkApp p a) b) fun _ => do
  withLocalDeclD `bc (← mkEq (mkApp p b) c) fun bc => do
  let pathP := mkApp (mkConst ``Path) p
  let pathQ := mkApp (mkConst ``Path) q
  withLocalDeclD `known (mkApp2 pathQ c a) fun _ => do
    for omitStep in [false, true] do
      let (_, some result) ← inspectInContext a {}
        { rootOnly := false, excludedHypotheses := if omitStep then #[bc.fvarId!] else #[] }
        #[mkApp p a] #[pathP, pathQ] | throwError "missing predicate inspection"
      let labels := fun (tuple : JsonTuple) => tuple.atoms.map fun id =>
        (result.data.atoms.find? (·.id == id)).map (·.label)
      let has := fun (rel : String) (x y : String) =>
        (tuples result.data rel).any fun t => labels t == #[some x, some y]
      let relP ← predicateObservationName pathP
      let relQ ← predicateObservationName pathQ
      unless has relP "a" "b" && has relP "a" "a" && has relQ "c" "a" do
        throwError "lost a parent step, reflexivity, or an explicitly proved path"
      unless has relP "a" "c" == !omitStep do throwError "incorrect two-step observation"
      if has relQ "a" "c" || has relP "c" "a" then throwError "mixed predicate captures"
      for proof in result.evidence.proofs do checkWithKernel proof

private meta def rejectDatum (v : ContextView) (x : Expr) (change : String) : MetaM Unit := do
  if (← observing? (v.check (← getEnv) v.context.scope x)).isSome then
    throwError "accepted {change}"

-- Keep the proofs and interpretation fixed. Change only the reported tuple.
private meta def rejectRow (v : ContextView) (x : Expr) (name : String) (row : JsonTuple) :
    MetaM Unit := do
  let relations := v.data.relations.map fun r =>
    if r.name == name then { r with tuples := #[row] } else r
  rejectDatum { v with data := { v.data with relations } } x s!"a false tuple in {name}"

private def U := Type

#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `A (mkConst ``U) fun a => do
  withLocalDeclD `x a fun x => do
  withLetDecl `y a x fun y => do
    let (_, some d) ← inspectInContext y | failure
    let #[atom] := d.data.atoms | failure
    unless atom.label == "y" do throwError "lost the inspected alias"
    let atoms := #[{ atom with label := "z" }]
    rejectDatum { d with data := { d.data with atoms } } y "a different local name"
    let atoms := #[{ atom with type := "Bool" }]
    rejectDatum { d with data := { d.data with atoms } } y "a fixed type for a type variable"
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    let (_, some d) ← inspectInContext x | failure
    let #[atom] := d.data.atoms | failure
    let atoms := #[{ atom with type := "Bool" }]
    rejectDatum { d with data := { d.data with atoms } } x "a false type on an isolated atom"

-- A name for a sum must never rewrite text inside a literal.
#eval show Lean.Elab.TermElabM Unit from do
  let nat := mkConst ``Nat
  let str := mkConst ``String
  withLocalDeclD `n nat fun n => do
  withLocalDeclD `s str fun s => do
  withLocalDeclD `R (← mkArrow str (← mkArrow nat (mkSort .zero))) fun r => do
    let sum ← mkAppM ``HAdd.hAdd #[n, mkRawNatLit 1]
    withLocalDeclD `hs (← mkEq s (mkStrLit "n + 1")) fun _ => do
    withLocalDeclD `h (mkApp2 r s sum) fun _ => do
    withLetDecl `count nat sum fun _ => do
      let (_, some v) ← inspectInContext s {} { simplify := true } | failure
      let .ok "n + 1" := reify (α := String) v.rooted | throwError "rewrote a string literal"
      unless v.data.atoms.any (·.label == "count") do throwError "lost the name of the sum"
      assertCount "relation on the string" v.data "R" 1
      let atoms := v.data.atoms.map fun a =>
        if a.id == v.rooted.root then { a with label := "\"count\"" } else a
      rejectDatum { v with data := { v.data with atoms } } s "a changed literal"

private inductive Holds : Nat → Bool → Prop where
  | yes (n : Nat) : Holds n true

private instance (n : Nat) (b : Bool) : Decidable (Holds n b) :=
  match b with
  | true => isTrue (.yes n)
  | false => isFalse (by intro h; cases h)

-- The decision supplies a proof even though the predicate is open in n.
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let e ← withLocalDeclD `b (mkConst ``Bool) fun b =>
      mkLambdaFVars #[b] (mkApp2 (mkConst ``Holds) n b)
    let (_, some v) ← inspectInContext e | failure
    assertCount "open predicate table" v.data "maps" 1

-- A relation parameter is fixed even when its type is abbreviated.
private abbrev Rel := Nat → Nat → Prop
private inductive Reach (r : Rel) : Nat → Nat → Prop where
  | refl (x) : Reach r x x
  | step {x y} : r x y → Reach r x y

#eval show Lean.Elab.TermElabM Unit from do
  let nat := mkConst ``Nat
  let rel := mkConst ``Rel
  withLocalDeclD `r rel fun r => do
  withLocalDeclD `s rel fun s => do
  withLocalDeclD `x nat fun x => do
  withLocalDeclD `y nat fun y => do
    let pr := mkApp (mkConst ``Reach) r
    let ps := mkApp (mkConst ``Reach) s
    withLocalDeclD `hs (mkApp2 ps x y) fun hs => do
      -- Both propositions are true. The proof about s still cannot justify changing
      -- what the relation for r means, even across separate inspections.
      withLocalDeclD `hr (mkApp2 pr x y) fun hr => do
        let (_, some vr) ← inspectInContext x {} { excludedHypotheses := #[hs.fvarId!] } | failure
        let (_, some vs) ← inspectInContext x {} { excludedHypotheses := #[hr.fvarId!] } | failure
        let #[rr] := vr.data.relations | failure
        let #[rs] := vs.data.relations | failure
        let #[row] := rr.tuples | failure
        let some args := vr.interpretation.columns? vr.rooted row | failure
        let some p := vr.interpretation.relationship? (← getEnv) vr.context.scope rr row args
          | failure
        unless p.equal (mkApp2 pr x y) do throwError "wrong reading of Reach r"
        let some sDecl := vs.evidence.meanings[rs.id]? | failure
        let evidence := { vs.evidence with meanings := vs.evidence.meanings.insert rr.id sDecl }
        rejectDatum { vr with evidence } x "a different relation parameter"
        let relations := #[{ rr with name := "Other" }]
        rejectDatum { vr with data := { vr.data with relations } } x "a different selector"
        let inspection := { vr.inspection with root := row.atoms[1]! }
        rejectDatum { vr with inspection } x "the wrong root"
        let atoms := vr.data.atoms.push { id := "extra", type := "Nat", label := "extra" }
        rejectDatum { vr with data := { vr.data with atoms } } x "an atom without a term"
      withLocalDeclD `hr (mkApp2 pr y x) fun _ => do
        let (_, some v) ← inspectInContext x | throwError "missing view"
        for p in [pr, ps] do
          assertCount "distinguish the two predicates before observation"
            v.data (← predicateObservationName p) 1
      withLocalDeclD `hn (mkNot (mkApp2 pr x y)) fun _ => do
        for predicates in [#[], #[pr], #[pr, ps], #[ps, pr]] do
          let (_, some v) ← inspectInContext x {} {} #[] predicates | throwError "missing view"
          assertCount "only reflexive pairs for r" v.data (← predicateObservationName pr)
            (if predicates.contains pr then 2 else 0)
          let name ← if predicates.isEmpty then pure "Reach" else predicateObservationName ps
          assertCount "keep the proved pair for s" v.data name
            (if predicates.contains ps then 3 else 1)
          if predicates == #[pr] then
            let some t := (tuples v.data name)[0]? | throwError "missing pair for s"
            rejectRow v x (← predicateObservationName pr) t
            rejectRow v x name { t with atoms := t.atoms.reverse }

private def Endpoint (_ : Rel) := Nat

private inductive Edge {step : Rel} (p : Endpoint step → Nat → Prop) (x y : Nat) : Prop where
  | intro : step x y → p x y → Edge (step := step) p x y

-- Both applications print alike by default. The fixed input's type mentions
-- the hidden parameter even though its value cannot be inferred from it.
#eval show Lean.Elab.TermElabM Unit from do
  let edge := fun step => mkApp2 (mkConst ``Edge) (mkConst step) (mkConst ``Nat.le)
  let le := edge ``Nat.le
  let lt := edge ``Nat.lt
  withLocalDeclD `x (mkConst ``Nat) fun x => do
  withLocalDeclD `y (mkConst ``Nat) fun y => do
    let single := fun p => withLocalDeclD `h (mkApp2 p x y) fun _ => do
      let (_, some d) ← inspectInContext x | failure
      let #[r] := d.data.relations | failure
      return r.id
    let leId ← single le
    let ltId ← single lt
    if leId == ltId then throwError "same ID for different implicit parameters"
    withLocalDeclD `h (mkApp2 le x y) fun _ => do
    withLocalDeclD `hn (mkNot (mkApp2 lt x y)) fun _ => do
      let (_, some d) ← inspectInContext x {} {} #[] #[lt] | failure
      for (p, id, count) in [(le, leId, 1), (lt, ltId, 0)] do
        let name ← predicateObservationName p d.evidence.meanings
        unless d.data.relations.any (fun r => r.id == id && r.name == name) do
          throwError "lost the identity of {p}"
        assertCount "implicit argument" d.data name count

private opaque Mid {α : Type} : α → (α → α → Prop) → α → Prop

-- A fixed argument after the first column must still distinguish applications.
#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
  withLocalDeclD `y (mkConst ``Nat) fun y => do
    let mid := mkApp (mkConst ``Mid) (mkConst ``Nat)
    let atX := mkApp2 mid x (mkConst ``Nat.le)
    withLocalDeclD `h (mkApp atX y) fun _ => do
    let (_, some d) ← inspectInContext x {} {} #[] #[atX] | failure
    assertCount "a unary observation keeps the binary selector" d.data "Mid" 1
    withLocalDeclD `k (mkApp3 mid y (mkConst ``Nat.lt) x) fun _ => do
      let (_, some d) ← inspectInContext x | failure
      let #[a, b] := d.data.relations | failure
      if a.id == b.id || a.name == b.name then throwError "lost the middle argument"
      unless [a, b].all (·.name.startsWith "@Mid Nat _ ") do throwError "incorrect slot order"

private structure Fields where
  pred : Nat → Prop
  run : Bool → Nat

private instance : SpytialIdentity Fields := .asWritten

private def pair (f : Bool → Nat) : Fields × Fields :=
  (⟨fun _ => True, fun _ => 42⟩, ⟨fun _ => True, f⟩)

#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `f (← mkArrow (mkConst ``Bool) (mkConst ``Nat)) fun f => do
    let x := mkApp (mkConst ``pair) f
    let (_, some v) ← inspectInContext x | throwError "missing fields"
    assertCount "two table rows and one ordinary field" v.data "run" 3
    let some t := (tuples v.data "pred")[0]? | throwError "missing predicate field"
    let some n := v.data.atoms.find? (·.label == "42") | throwError "missing result"
    -- The predicate holds at 42, but 42 cannot be the value of the predicate field.
    let wrong := { t with atoms := t.atoms.set! 1 n.id }
    rejectRow v x "pred" wrong
    rejectRow v x "pred" { wrong with types := t.types.set! 1 n.type }

private opaque Indexed : (n : Nat) → Fin (n + 1) → Prop

#eval show Lean.Elab.TermElabM Unit from do
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let addOne := mkApp2 (mkConst ``Nat.add) (mkRawNatLit 1) n
    let (_, some v) ← inspectInContext n {} {} #[addOne] | throwError "missing observation"
    assertCount "one varying argument" v.data "add" 1
    withLetDecl `k (mkConst ``Nat) (mkApp (mkConst ``Nat.succ) n) fun k => do
    withLocalDeclD `i (mkApp (mkConst ``Fin) k) fun i => do
    withLocalDeclD `h (mkApp2 (mkConst ``Indexed) n i) fun _ => do
    withLocalDeclD `hn (← mkEq n (mkRawNatLit 0)) fun _ => do
      let (_, some d) ← inspectInContext n | throwError "missing indexed fact"
      assertCount "preserve the dependent application" d.data "Indexed" 1
      assertCount "keep the index equality" d.data "=" 1

end ContextInspectionTest
