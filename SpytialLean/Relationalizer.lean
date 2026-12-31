module

public import Lean
meta import all Lean.Meta.WrapInstance
meta import Lean.Elab.Tactic.Omega
public meta import SpytialLean.RelationalizerCore
public meta import SpytialLean.TypeShape
public meta import SpytialLean.Identity

namespace SpytialLean

open Lean Meta

/-! # The expression adapter for relationalization

This module exposes elaborated `Lean.Expr` terms to the shared graph-building state in
`RelationalizerCore`. It is the `MetaM` adapter, not a second graph engine. It gives every subterm a
fresh atom, then merges occurrences with the same identity — declared per type
by `SpytialIdentity`, the atom table keyed on `(type, identity)` under
confirmed structural equality, never bare `Expr.hash`. No instance ⇒ the
walker derives one; `asWritten` declines. The `Raw`/`Viewed` wrappers shift the
ambient mode for their subtree, recognized on the *pre-whnf* type head because
`Meta.whnf` melts the semireducible wrappers. Observations are also recognized
pre-whnf: their source-level computation slice becomes function-graph
relations instead of constructor structure. -/

/-- How subterms of a type decide identity, resolved once per type per walk.
    The routes differ in cost: `structural` keys meta-side during the walk,
    `classifier` costs one evaluation per closed subterm, `eqvRel` one compiled
    comparison per existing group. -/
public meta inductive IdentityRoute where
  | noInstance
  | structural
  | classifier (f : Expr)
  | eqvRel (r : Expr)
  deriving Inhabited

/-- Atom id → the (post-whnf) representative that minted an ordinary value atom.
    Symbolic variables and custom roots are tracked separately in selector terms. -/
public meta abbrev Provenance := Std.HashMap String Expr

/-- The Lean operation behind a relation. A fixed argument stays in its original
    position. Each gap consumes one input column, from left to right. -/
public meta structure RelationDecl where
  head : Expr
  arguments : Array (Option Expr)
  kind : CodomainKind
  types : Array String
  /-- Explicit predicate observations use the applied name, even in isolation. -/
  observed : Bool := false
  deriving BEq

public meta abbrev RelationMeanings := Std.HashMap String RelationDecl

/-- A field can be tabulated for one owner and an ordinary value for another.
    Record the arity and kind only when the walk actually writes a table. -/
public meta abbrev FieldTables := Std.HashMap (String × String) (Nat × CodomainKind)

/-- Lean interpretation of the represented atoms. Proofs include retained
    context facts and checked observation equations, never facts reconstructed
    from display labels. Entries without a corresponding atom are ignored. -/
public meta structure SelectorEvidence where
  terms : Array (Expr × String) := #[]
  proofs : Array Expr := #[]
  meanings : RelationMeanings := {}
  tables : FieldTables := {}
  /-- User-written relationalizers can assign arbitrary meanings to their own rows. -/
  usesCustom : Bool := false
  deriving Inhabited

/-- One emitted tuple, identified independently of display labels. -/
public meta structure InspectionTuple where
  relation : String
  atoms : Array String
  deriving ToJson, BEq, Inhabited

public meta structure WalkState where
  atoms : Array JsonAtom := #[]
  relations : Std.HashMap String RelationalizerCore.RelationData := {}
  nextId : Nat := 0
  /-- One atom per metavariable, and one per free variable, under every mode:
      substitution structure, not identity policy. -/
  mvarAtoms : Std.HashMap MVarId String := {}
  fvarAtoms : Std.HashMap FVarId String := {}
  /-- Exact named applications already emitted as function-graph points. This
      makes the result of `f x` in one graph tuple the same atom as the input
      `f x` in a later tuple. It is semantic sharing of one written term, not
      value identity. -/
  applicationAtoms : ExprStructMap String := {}
  /-- Context-only references to open constructor terms. This is separate
      from closed-value identity and never merges different symbolic terms. -/
  symbolicAtoms : ExprStructMap String := {}
  /-- Position in the readable name sequence for anonymous generated atoms. -/
  nextAnonymousLabel : Nat := 0
  /-- Number of generated labels already allocated for each requested stem.
      Named witnesses retain their binder; otherwise unknown values receive
      distinct letters. -/
  generatedLabelCounts : Std.HashMap String Nat := {}
  /-- Decorated generated labels already in use. This prevents a binder such
      as `x` from colliding with the anonymous `¿x?`. -/
  generatedLabels : Std.HashSet String := {}
  /-- Atoms whose labels describe unknown witnesses or application results.
      Consumers use this provenance instead of interpreting label text. -/
  generatedAtoms : Std.HashSet String := {}
  /-- Refinements currently being expanded — the cycle guard for mutual
      equations (`h₁ : x = y`, `h₂ : y = x`): a variable re-entered during its
      own refinement renders as the opaque leaf instead. -/
  refining : Std.HashSet FVarId := {}
  /-- A repeated occurrence resolves to the id the relationalizer returned,
      never the discarded pre-allocated one. -/
  customSeen : ExprStructMap String := {}
  routeCache : ExprStructMap IdentityRoute := {}
  /-- `none` = no key computable (stuck non-literal, open child, or a
      dependency only evaluation could key); failures are memoized too. -/
  metaKeyCache : ExprStructMap (Option IdentityKey) := {}
  evalKeyCache : ExprStructMap (Option IdentityKey) := {}
  identityAtoms : Std.HashMap (ExprStructEq × IdentityKey) String := {}
  eqvGroups : ExprStructMap (Array (Expr × String)) := {}
  eqvSeen : ExprStructMap String := {}
  provenance : Provenance := {}
  meanings : RelationMeanings := {}
  tables : FieldTables := {}
  /-- Evidence for the rows produced by the walk, including equalities used
      to compute inputs and to recover a Boolean guard. -/
  tableProofs : Array Expr := #[]
  /-- One observation input per represented atom, including symbolic holes and
      custom roots. The first term for a merged atom is retained. -/
  observationTerms : Array (Expr × String) := #[]
  /-- Terms actually walked to each atom, including symbolic terms and aliases.
      Predicate resolution checks aliases against the drawn representative.
      Custom emissions with no walked term deliberately have no entry. -/
  selectorTerms : Array (Expr × String) := #[]
  /-- Per-atom index for duplicate checks in `rememberSelectorTerm`. The flat
      array above preserves encounter order for selector evidence. -/
  selectorTermIndex : Std.HashMap String (Array Expr) := {}
  /-- Source expressions for tuple and attribute highlighting in a context inspection. -/
  termTuples : ExprStructMap (Array InspectionTuple) := {}
  /-- `r w w` per closed subterm on the `.eqv` route — see `identityVerdict`. -/
  eqvRefl : ExprStructMap Bool := {}
  reprInstCache : ExprStructMap (Option Expr) := {}
  /-- Whether a source expression contains a requested observation head.
      `walkExpr` asks this at nested named applications; caching prevents a
      chain of applications from rescanning every suffix. -/
  observationDependencyCache : ExprStructMap Bool := {}

/-- Project the environment-independent graph state from the expression walker's metadata. -/
public meta def WalkState.toGraph (state : WalkState) : RelationalizerCore.Graph :=
  { atoms := state.atoms, relations := state.relations, nextId := state.nextId }

/-- Project the structural-identity engine from the expression walker's metadata. -/
public meta def WalkState.toEngine (state : WalkState) :
    RelationalizerCore.Engine ExprStructEq IdentityKey :=
  { graph := state.toGraph, identities := state.identityAtoms }

/-- Replace the pure graph and structural-identity state without touching adapter metadata. -/
public meta def WalkState.withEngine (state : WalkState)
    (engine : RelationalizerCore.Engine ExprStructEq IdentityKey) : WalkState :=
  { state with
    atoms := engine.graph.atoms
    relations := engine.graph.relations
    nextId := engine.graph.nextId
    identityAtoms := engine.identities }

/-- Generate a fresh atom ID. -/
public meta def WalkState.freshId (s : WalkState) : String × WalkState :=
  let (id, graph) := s.toGraph.freshId
  (id, { s with nextId := graph.nextId })

private meta def subscriptDigit : Char → String
  | '0' => "₀"
  | '1' => "₁"
  | '2' => "₂"
  | '3' => "₃"
  | '4' => "₄"
  | '5' => "₅"
  | '6' => "₆"
  | '7' => "₇"
  | '8' => "₈"
  | '9' => "₉"
  | c => c.toString

private meta def subscriptNat (number : Nat) : String :=
  String.join ((toString number).toList.map subscriptDigit)

private meta def generatedLabel (stem : String) (count : Nat) : String :=
  let suffix := if count == 0 then "" else subscriptNat (count + 1)
  s!"¿{stem}{suffix}?"

private meta partial def freshGeneratedLabelFrom (s : WalkState) (stem : String) (count : Nat) :
    String × WalkState :=
  let label := generatedLabel stem count
  if s.generatedLabels.contains label then
    freshGeneratedLabelFrom s stem (count + 1)
  else
    (label, { s with
      generatedLabelCounts := s.generatedLabelCounts.insert stem (count + 1)
      generatedLabels := s.generatedLabels.insert label })

/-- Allocate a generated display label from a meaningful source binder.
    Spanish-style question marks distinguish the unknown value from an
    ordinary local; a subscript is needed only when that binder repeats. -/
public meta def WalkState.freshGeneratedLabel (s : WalkState) (stem : String) :
    String × WalkState :=
  freshGeneratedLabelFrom s stem (s.generatedLabelCounts.getD stem 0)

private meta def anonymousLabelStems : Array String :=
  #["x", "y", "z", "a", "b", "c", "d", "e", "f", "g", "h", "i", "j",
    "k", "l", "m", "n", "o", "p", "q", "r", "s", "t", "u", "v", "w"]

private meta def anonymousLabelStem (index : Nat) : String :=
  let stem := anonymousLabelStems[index % anonymousLabelStems.size]!
  let cycle := index / anonymousLabelStems.size
  if cycle == 0 then stem else stem ++ subscriptNat (cycle + 1)

/-- Allocate a neutral generated label. Distinct letters carry the common-case
    difference; numeric subscripts appear only after the alphabet is exhausted. -/
public meta partial def WalkState.freshAnonymousLabel (s : WalkState) :
    String × WalkState :=
  let stem := anonymousLabelStem s.nextAnonymousLabel
  let state := { s with nextAnonymousLabel := s.nextAnonymousLabel + 1 }
  let candidate := generatedLabel stem 0
  if state.generatedLabels.contains candidate then state.freshAnonymousLabel
  else state.freshGeneratedLabel stem

public meta def WalkState.addAtom (s : WalkState) (atom : JsonAtom) : WalkState :=
  let graph := s.toGraph.addAtom atom
  { s with atoms := graph.atoms }

/-- Record an expression at its actual drawn atom, retaining aliases without
    duplicating the same term-to-atom association. -/
public meta def WalkState.rememberSelectorTerm (state : WalkState) (term : Expr)
    (atomId : String) : WalkState :=
  let terms := state.selectorTermIndex.getD atomId #[]
  if terms.any (·.equal term) then state
  else { state with
    selectorTerms := state.selectorTerms.push (term, atomId)
    selectorTermIndex := state.selectorTermIndex.insert atomId (terms.push term) }

public meta def WalkState.rememberTuple (state : WalkState) (term : Expr)
    (relation : String) (atoms : Array String) : WalkState := Id.run do
  let tuples := state.termTuples.getD ⟨term⟩ #[]
  let tuple := { relation, atoms : InspectionTuple }
  if tuples.contains tuple then return state
  return { state with termTuples := state.termTuples.insert ⟨term⟩ (tuples.push tuple) }

/-- Remember a term that an active-domain observation can apply to. Identity
    merging can send several terms to one atom; its first representative is
    enough, and matches the representative whose structure was drawn. -/
private meta def rememberObservationTerm (enabled : Bool) (term : Expr) (atomId : String) :
    StateT WalkState MetaM Unit :=
  if enabled then
    modify fun state =>
      if state.observationTerms.any fun (_, seenId) => seenId == atomId then state
      else { state with observationTerms := state.observationTerms.push (term, atomId) }
  else pure ()

public meta def WalkState.addTuple (s : WalkState) (relName : String) (types : Array String)
    (tuple : JsonTuple) (id : String := relName) : WalkState :=
  let graph := s.toGraph.addTuple relName types tuple id
  { s with relations := graph.relations }

/-- Add an ordinary constructor or structure field through the pure graph core. -/
public meta def WalkState.addField (s : WalkState)
    (name owner ownerType child childType : String) : WalkState :=
  let graph := s.toGraph.addField name owner ownerType child childType
  { s with relations := graph.relations }

/-- Registered with no tuples, so an empty extension still appears. -/
public meta def WalkState.addRelation (s : WalkState) (relName : String)
    (types : Array String) (id : String := relName) : WalkState :=
  let graph := s.toGraph.addRelation relName types id
  { s with relations := graph.relations }

public meta def WalkState.toDataInstance (s : WalkState) : JsonDataInstance :=
  s.toGraph.toDataInstance

public meta structure WalkConfig where
  /-- When true, skip Prop-typed fields (data mode). When false, show them (proof mode). -/
  filterProofs : Bool := true
  /-- Show a named application `f x` as the graph point `f[x, f x]`.
      Context knowledge enables this so repeated symbolic applications form a
      connected relational value. Ordinary value relationalization leaves it
      disabled. -/
  functionGraphs : Bool := false
  /-- Requested applications from an `observing` clause. Their function heads
      parameterize expression walking: a named application that contains one
      of these observed heads is represented by its source-level function
      graph before WHNF can replace it with implementation-level constructors. -/
  observations : Array Expr := #[]
  /-- Checked evaluation/simplification results prepared before the final walk. -/
  observationResults : ExprStructMap Simp.Result := {}
  /-- Checked function equations indexed by the call at its computed inputs.
      Only populated after selecting the facts for this inspection. -/
  equations : ExprStructMap Expr := {}
  /-- Replacing these calls would change the type of another represented value. -/
  indexCalls : ExprStructMap Expr := {}
  /-- Named applications kept as atomic boundaries inside observation results. -/
  observationResiduals : Std.HashSet ExprStructEq := {}
  /-- The represented domain before observation-derived structure is added. -/
  observationDomain : Option (Array Expr) := none
  /-- Bound on simplification of each observation or dependent computation. -/
  maxObservationSteps : Nat := 1000
  /-- Retain represented terms even without observations, for contextual
      relevance selection. Does not add any atoms or relations. -/
  recordTerms : Bool := false
  /-- Context mode shares exact open constructor terms (including local let
      aliases). Ordinary walks and `Raw` occurrence semantics are unchanged. -/
  shareSymbolicValues : Bool := false
  /-- Retain term-to-atom associations for Lean predicate selectors. -/
  recordSelectorTerms : Bool := false
  /-- Record the tuple references needed by the final context-fact view. -/
  recordFactTargets : Bool := false
  /-- Over this, the function stays a leaf instead of tabulating. -/
  maxTableTuples : Nat := 512
  /-- Equational refinements: a hypothesis variable in this map draws the term
      it is known equal to (`h : x = t` in a proof state) instead of an opaque
      leaf. Consulted at the `fvar` hole and memoized in `fvarAtoms`, so every
      occurrence shares the refined structure. -/
  refinements : Std.HashMap FVarId Expr := {}

/-- Whether following refinement dependencies from `current` reaches `target`.
    The dependency graph is finite even when the represented values are not. -/
private meta partial def refinementReaches (refinements : Std.HashMap FVarId Expr)
    (target current : FVarId) (visited : Std.HashSet FVarId := {}) : Bool :=
  if visited.contains current then false
  else
    match refinements[current]? with
    | none => false
    | some rhs =>
      let visited := visited.insert current
      refinements.toArray.any fun (candidate, _) =>
        rhs.containsFVar candidate &&
          (candidate == target || refinementReaches refinements target candidate visited)

/-- A cyclic refinement cannot denote a finite inductive value. Such a
    variable must remain opaque instead of changing its memoized atom midway
    through expansion. -/
public meta def refinementIsCyclic (refinements : Std.HashMap FVarId Expr)
    (variableId : FVarId) : Bool :=
  refinementReaches refinements variableId variableId

/-- Identity is per-type and declared; the mode is per-subtree, and decides
    only whether declarations are consulted at all. `asWritten` is hereditary
    until a `Viewed` shifts back. -/
public meta inductive WalkMode where
  | declared
  | asWritten
  deriving BEq, Repr, Inhabited

/-- Threaded as an argument, so subtree scoping of the mode and the pop-on-exit
    of the unfold guard hold by construction. -/
public meta structure WalkCtx where
  mode : WalkMode := .declared
  /-- Ancestor subterms with their atom ids, so runaway whnf unfolding of a
      recursive definition terminates as an explicit cycle edge. -/
  ancestors : Array (Expr × String) := #[]

public meta def isProofArg (e : Expr) : MetaM Bool := do
  isProofLikeType (← inferType e)

@[expose] public meta def CustomRelationalizer :=
  Expr → (Expr → StateT WalkState MetaM String) → StateT WalkState MetaM String

/-- Stores the def's *name*, not its value: that is what keeps the entries
    serializable into the `.olean`. -/
public meta initialize spytialRelationalizerExt :
    SimplePersistentEnvExtension (Name × Name) (Std.HashMap Name Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (t, d) => m.insert t d
    addImportedFn := fun arrays =>
      arrays.foldl (fun m arr => arr.foldl (fun m (t, d) => m.insert t d) m) {}
  }

/-- The name of the `CustomRelationalizer` def registered for `typeName`, if any. -/
public meta def getSpytialRelationalizerName? (env : Environment) (typeName : Name) : Option Name :=
  spytialRelationalizerExt.getState env |>.get? typeName

/-- Register `declName` (which must have type `CustomRelationalizer`) as the
    relationalizer for `typeName`. -/
public meta def setSpytialRelationalizer (typeName declName : Name) : CoreM Unit :=
  modifyEnv fun env => spytialRelationalizerExt.addEntry env (typeName, declName)

/-- Session-local memo of compiled relationalizers, keyed by def name + body
    hash so an interactive body edit recompiles instead of serving the stale
    closure. -/
public meta initialize spytialRelationalizerCache :
    IO.Ref (Std.HashMap Name (UInt64 × CustomRelationalizer)) ← IO.mkRef {}

/-- Compile (with memoization) the custom relationalizer registered for `typeName`. -/
public meta unsafe def getSpytialRelationalizerImpl (typeName : Name) :
    MetaM (Option CustomRelationalizer) := do
  let some declName := getSpytialRelationalizerName? (← getEnv) typeName | return none
  -- `value? = none` (opaque, `partial` fixpoint wrappers) falls back to hash 0:
  -- name-only caching, no edit detection
  let bodyHash := ((← getConstInfo declName).value?.map Expr.hash).getD 0
  if let some (h, fn) := (← spytialRelationalizerCache.get).get? declName then
    if h == bodyHash then return some fn
  let fn ← Meta.evalExpr CustomRelationalizer (mkConst ``CustomRelationalizer) (mkConst declName)
  spytialRelationalizerCache.modify (·.insert declName (bodyHash, fn))
  return some fn

@[implemented_by getSpytialRelationalizerImpl]
public meta opaque getSpytialRelationalizer? (typeName : Name) : MetaM (Option CustomRelationalizer)

/-! ## Identity resolution -/

/-- An open subterm has no value, hence no identity: it stays as written. -/
public meta def isClosedValue (e : Expr) : Bool :=
  !e.hasFVar && !e.hasMVar && !e.hasLevelParam && !e.hasSorry

/-- Called on the *pre-whnf* type: `whnf` melts the semireducible wrappers, and
    `whnfR` sees through reducible abbreviations but not the wrappers
    themselves. Peeling recurses, so the innermost wrapper wins. -/
private meta partial def shiftForWrappers (mode : WalkMode) (ty : Expr) : MetaM WalkMode := do
  let ty ← whnfR ty
  if ty.isAppOfArity ``Raw 1 then
    shiftForWrappers .asWritten ty.appArg!
  else if ty.isAppOfArity ``Viewed 1 then
    shiftForWrappers .declared ty.appArg!
  else
    return mode

private meta unsafe def evalIdentityKeyUnsafe (e : Expr) : MetaM IdentityKey :=
  Meta.evalExpr IdentityKey (mkConst ``IdentityKey) e

@[implemented_by evalIdentityKeyUnsafe]
private meta opaque evalIdentityKeyOpaque (e : Expr) : MetaM IdentityKey

/-- Evaluate a (closed) `IdentityKey`-valued expression; `none` on any
    compilation/evaluation failure — the caller falls back to a fresh atom
    without disturbing other groups. -/
private meta def evalIdentityKey? (e : Expr) : MetaM (Option IdentityKey) := do
  try return some (← evalIdentityKeyOpaque e) catch _ => return none

private meta unsafe def evalBoolUnsafe (e : Expr) : MetaM Bool :=
  Meta.evalExpr Bool (mkConst ``Bool) e

@[implemented_by evalBoolUnsafe]
private meta opaque evalBoolOpaque (e : Expr) : MetaM Bool

private meta def evalBool? (e : Expr) : MetaM (Option Bool) := do
  try return some (← evalBoolOpaque e) catch _ => return none

-- TODO(norm?-display): drawing `n e`'s structure per new group needs value →
-- `Expr` reification (a `ToExpr` for arbitrary user types), which doesn't
-- generally exist. Merging is unaffected, by `identity (norm x) = identity x`.

/-- Read a resolved instance's presentation: expose it with `whnf`, and take
    the structural route only when the instance that resolved *is* the derived
    one (checked against the registered twin's parent name, so an instance
    shadowing a derived one routes as an ordinary classifier — meta and eval
    then agree by construction). -/
private meta def routeOfInstance (tyKey inst : Expr) : MetaM IdentityRoute := do
  let viaW ← whnf (← mkAppOptM ``SpytialIdentity.via #[some tyKey, some inst])
  if viaW.isAppOfArity ``IdentityVia.asWritten 1 then
    return .noInstance
  if viaW.isAppOfArity ``IdentityVia.identity 2 then
    let env ← getEnv
    let structural := match tyKey.getAppFn, inst.getAppFn.constName? with
      | .const h _, some instName =>
        match structuralTwinName? env h with
        | some twin => twin.getPrefix == instName
        | none => false
      | _, _ => false
    return (if structural then .structural else .classifier viaW.appArg!)
  if viaW.isAppOfArity ``IdentityVia.eqv 2 then
    return .eqvRel viaW.appArg!
  -- presentation opaque to whnf (a non-`@[expose]` instance body). `toEqv` is
  -- total and correct for the merging arms, at group-comparison cost — but the
  -- `.eqvRel` route memoizes per expression, so an `asWritten` reached this way
  -- would merge on the memo alone. Ask the compiled code first.
  if (← evalBool? (← mkAppM ``IdentityVia.isAsWritten #[viaW])) == some true then
    return .noInstance
  return .eqvRel (← mkAppM ``IdentityVia.toEqv #[viaW])

/-- Resolve how subterms of (whnf'd, closed) type `tyKey` decide identity:
    declared instance, else `ToIdentityKey` encoding, else structural identity
    derived on demand — the same order, for the same reason, as `depPath`.
    Memoized per type, so the derivation attempt and the decline warning happen
    once per walk. -/
private meta def resolveRoute (tyKey : Expr) : StateT WalkState MetaM IdentityRoute := do
  if let some r := (← get).routeCache[(⟨tyKey⟩ : ExprStructEq)]? then
    return r
  let r ← do
    try
      if let some inst ← synthInstance? (← mkAppM ``SpytialIdentity #[tyKey]) then
        routeOfInstance tyKey inst
      else if !(spytial.identity.auto.get (← getOptions)) then
        pure .noInstance
      else if let some enc ← synthInstance? (← mkAppM ``ToIdentityKey #[tyKey]) then
        pure (.classifier (← mkAppOptM ``ToIdentityKey.toKey #[some tyKey, some enc]))
      else
        match ← deriveIdentity tyKey with
        | .derived =>
          match ← synthInstance? (← mkAppM ``SpytialIdentity #[tyKey]) with
          | some inst => routeOfInstance tyKey inst
          | none =>
            let missing ← tyKey.getAppArgs.filterM fun a => do
              if ← isIdentityCandidate a then
                return (← synthInstance? (← mkAppM ``SpytialIdentity #[a])).isNone
              return false
            let blame :=
              if missing.isEmpty then m!"it still does not synthesize"
              else m!"'{missing[0]!}' has no `SpytialIdentity`"
            logWarning m!"'{tyKey}' was derived but {blame}. \
              Equal subterms draw as separate atoms."
            pure .noInstance
        | .refused why =>
          let applied := if tyKey.getAppNumArgs == 0 then m!"{tyKey}" else m!"({tyKey})"
          logWarning m!"'{tyKey}' has no `SpytialIdentity` and none can be derived: \
            {why}\nEqual subterms draw as separate atoms. Declare \
            `instance : SpytialIdentity {applied} := .asWritten` to accept that."
          pure .noInstance
        | .notApplicable => pure .noInstance
    catch _ => pure .noInstance
  modify fun s => { s with routeCache := s.routeCache.insert ⟨tyKey⟩ r }
  return r

/-! ## Meta-side keys for derived structural instances

For a derived type the walker runs the generated meta twin — emitted by the
deriving handler from the same plan as the compiled classifier, so the two
cannot drift. Any meta miss (a field whose instance is a user classifier or
decider, an encoding without a usable `MetaEncode` twin, a stuck value) falls
back to evaluating the compiled classifier: identical keys at evaluation
cost, so meta- and eval-computed keys share one atom table. The fallback
declines subterms containing `@[irreducible]`/`opaque` constants — there the
two computers would disagree (spelling vs unfolded value), so those stay
fresh. -/

private meta unsafe def evalOptionKeyUnsafe (e : Expr) : MetaM (Option IdentityKey) :=
  Meta.evalExpr (Option IdentityKey)
    (mkApp (mkConst ``Option [Level.zero]) (mkConst ``IdentityKey)) e

@[implemented_by evalOptionKeyUnsafe]
private meta opaque evalOptionKeyOpaque (e : Expr) : MetaM (Option IdentityKey)

/-- Evaluate a closed `Option IdentityKey`-valued expression; `none` on any
    compilation/evaluation failure. -/
private meta def evalOptionKey? (e : Expr) : MetaM (Option IdentityKey) := do
  try evalOptionKeyOpaque e catch _ => return none

/-- The type of a generated meta twin (see `Identity.lean`'s deriving
    handler): the walker's dispatch for child keys, then the value. -/
@[expose] public meta def StructuralTwin :=
  (Expr → MetaM (Option IdentityKey)) → Expr → MetaM (Option IdentityKey)

/-- Session-local memo of compiled twins, keyed by def name + body hash so an
    interactive edit recompiles instead of serving the stale closure. -/
public meta initialize spytialTwinCache :
    IO.Ref (Std.HashMap Name (UInt64 × StructuralTwin)) ← IO.mkRef {}

/-- Compile (with memoization) the meta twin registered for `typeName`. -/
public meta unsafe def getStructuralTwinImpl (typeName : Name) :
    MetaM (Option StructuralTwin) := do
  let some declName := structuralTwinName? (← getEnv) typeName | return none
  -- a registered twin that doesn't resolve (private-module codegen edge)
  -- degrades to the eval fallback rather than failing the walk
  let some info := (← getEnv).find? declName | return none
  let bodyHash := (info.value?.map Expr.hash).getD 0
  if let some (h, fn) := (← spytialTwinCache.get).get? declName then
    if h == bodyHash then return some fn
  let fn ← Meta.evalExpr StructuralTwin (mkConst ``StructuralTwin) (mkConst declName)
  spytialTwinCache.modify (·.insert declName (bodyHash, fn))
  return some fn

/-- The compiled meta twin registered for a type name, if any. -/
@[implemented_by getStructuralTwinImpl]
public meta opaque getStructuralTwin? (typeName : Name) : MetaM (Option StructuralTwin)

/-- The derived structural key of `e`: run the type's generated meta twin —
    born from the same plan as the compiled classifier, so keys agree —
    dispatching child keys back through this walk, for central memoization
    and one twin load per type. `none` when no twin loads or a child no route
    can key: the caller falls back to the compiled classifier. Memoized per
    (whnf'd) subterm. -/
public meta partial def structuralKey? (e : Expr) : StateT WalkState MetaM (Option IdentityKey) := do
  let cacheRef ← IO.mkRef (← get).metaKeyCache
  let rec core (a : Expr) : MetaM (Option IdentityKey) := do
    if !isClosedValue a then return none
    let w ← whnf a
    if let some r := (← cacheRef.get)[(⟨w⟩ : ExprStructEq)]? then
      return r
    let r ← do
      let ty ← whnf (← inferType w)
      match ty.getAppFn with
      | .const h _ =>
        match ← getStructuralTwin? h with
        | some twin => twin core w
        | none => pure none
      | _ => pure none
    cacheRef.modify (·.insert ⟨w⟩ r)
    return r
  let r ← core e
  let cache ← cacheRef.get
  modify fun s => { s with metaKeyCache := cache }
  return r

/-! ## The identity decision -/

/-- Whether `e` mentions a constant the opacity discipline refuses to unfold.
    Evaluation would pierce the barrier, so the eval fallback declines and the
    subterm stays fresh — the safe direction. -/
private meta def hasOpaqueBarrier (e : Expr) : MetaM Bool := do
  let env ← getEnv
  for c in e.getUsedConstants do
    if ← isIrreducible c then return true
    if env.find? c matches some (.opaqueInfo _) then return true
  return false

private meta inductive IdVerdict where
  /-- Structural, classifier, or as-written identity handled by the reusable core. -/
  | core (identity : RelationalizerCore.Identity ExprStructEq IdentityKey)
  /-- A custom-equivalence group already has an atom: reuse it without walking children. -/
  | reuse (id : String)
  /-- First member of a new custom-equivalence group. -/
  | grouped (tyKey : Expr)

/-- Normalize local aliases and natural-literal encodings for contextual
    references, without unfolding observation functions. context preparation's simplifier
    can turn a raw literal into `OfNat.ofNat`; reduction checks the actual
    instance rather than assuming that every `OfNat Nat n` denotes `n`. -/
public meta def normalizeReferenceTerm (e : Expr) : MetaM Expr := do
  transform (← zetaReduce e) (pre := fun term => do
    if let .mdata _ body := term then return .visit body
    if term.isAppOfArity ``OfNat.ofNat 3 then
      let reduced ← whnf term
      unless reduced.equal term do return .done reduced
    return .continue)

/-- Resolve the frontend-specific part of identity for a closed, declared-mode subterm.

Structural keys, classifier keys, and fresh occurrences become requests for the reusable core.
Only arbitrary `.eqv` comparisons remain here because they require evaluating Lean expressions. -/
private meta def identityVerdict (tyKey e : Expr) : StateT WalkState MetaM IdVerdict := do
  match ← resolveRoute tyKey with
  | .noInstance => return .core .asWritten
  | .structural =>
    let k? ← do
      match ← structuralKey? e with
      | some k => pure (some k)
      | none =>
        -- meta miss: evaluate the compiled classifier instead — identical
        -- keys (the plan and the code share one source), one evaluation,
        -- memoized. Except under a deliberate barrier: evaluation would
        -- unfold the `@[irreducible]`/`opaque` heads the meta side keys by
        -- spelling, so barrier-containing subterms stay fresh instead.
        if isClosedValue e && !(← hasOpaqueBarrier e) then
          let w ← whnf e
          match (← get).evalKeyCache[(⟨w⟩ : ExprStructEq)]? with
          | some r => pure r
          | none =>
            let r ← try
                evalOptionKey? (← mkAppM ``SpytialIdentity.runtimeKey? #[w])
              catch _ => pure none
            modify fun s => { s with evalKeyCache := s.evalKeyCache.insert ⟨w⟩ r }
            pure r
        else pure none
    match k? with
    | some k =>
      return .core (.keyed ⟨tyKey⟩ k)
    | none => return .core .asWritten
  | .classifier f =>
    let w ← whnf e
    let k? ← do
      match (← get).evalKeyCache[(⟨w⟩ : ExprStructEq)]? with
      | some r => pure r
      | none =>
        let r ← evalIdentityKey? (mkApp f w)
        modify fun s => { s with evalKeyCache := s.evalKeyCache.insert ⟨w⟩ r }
        pure r
    match k? with
    | some k =>
      return .core (.keyed ⟨tyKey⟩ k)
    | none => return .core .asWritten
  | .eqvRel r =>
    let w ← whnf e
    -- `eqvSeen` and the group scan both assume the decider is reflexive. A
    -- derived instance over an `asWritten` field is not: the type as a whole
    -- still has merging arms, so it cannot present `.asWritten`, but `w`
    -- itself must not merge — with an identical spelling least of all. Only an
    -- evaluation that answers `false` establishes that; an evaluation failure
    -- keeps the exact-spelling merge, which needs no evaluation.
    let refl ← do
      match (← get).eqvRefl[(⟨w⟩ : ExprStructEq)]? with
      | some b => pure b
      | none =>
        let b := (← evalBool? (mkApp2 r w w)) != some false
        modify fun s => { s with eqvRefl := s.eqvRefl.insert ⟨w⟩ b }
        pure b
    unless refl do return .core .asWritten
    if let some id := (← get).eqvSeen[(⟨w⟩ : ExprStructEq)]? then
      return .reuse id
    for (rep, gid) in (← get).eqvGroups[(⟨tyKey⟩ : ExprStructEq)]?.getD #[] do
      match ← evalBool? (mkApp2 r rep w) with
      | some true =>
        modify fun s => { s with eqvSeen := s.eqvSeen.insert ⟨w⟩ gid }
        return .reuse gid
      | some false => pure ()
      | none =>
        -- eval failure ⇒ fresh atom, representative pool untouched
        return .core .asWritten
    return .grouped tyKey

/-- Register a pre-allocated atom while running the two-pass reference implementation.

The production walker calls `Engine.intern` instead. The custom `.eqv` case remains
adapter-local. -/
private meta def registerIdentity (v : IdVerdict) (e : Expr) (atomId : String) :
    StateT WalkState MetaM Unit := do
  match v with
  | .core identity =>
    modify fun state => state.withEngine (state.toEngine.register identity atomId)
  | .grouped tyKey => do
    let w ← whnf e
    modify fun s =>
      { s with
        eqvGroups := s.eqvGroups.insert ⟨tyKey⟩
          ((s.eqvGroups[(⟨tyKey⟩ : ExprStructEq)]?.getD #[]).push (w, atomId))
        eqvSeen := s.eqvSeen.insert ⟨w⟩ atomId }
  | _ => pure ()

/-- Allocate or reuse an atom through the reusable identity engine.

Custom equivalence has already done its lookup in `identityVerdict`; a miss asks the core for an
as-written allocation and is then recorded in the adapter's equivalence-group table. -/
private meta def internIdentity (v : IdVerdict) : StateT WalkState MetaM
    RelationalizerCore.Allocation := do
  match v with
  | .reuse id => return .reused id
  | .core identity =>
      let state ← get
      let (allocation, engine) := state.toEngine.intern identity
      set (state.withEngine engine)
      return allocation
  | .grouped _ =>
      let state ← get
      let (allocation, engine) := state.toEngine.intern .asWritten
      set (state.withEngine engine)
      return allocation

/-! ## The walk -/

/-- A hole renders as a leaf but keeps its structural atom type, so a
    `Tree`-shaped hole still occupies a `Tree` slot and `Tree` specs apply.
    Must short-circuit *before* custom-relationalizer dispatch: a value
    decomposer must never be handed a bare hole of its target type. A variable
    with an entry in `cfg.refinements` is not opaque: it draws the shape context preparation
    established. -/
private meta def holeAtom? (cfg : WalkConfig) (recurse : Expr → StateT WalkState MetaM String)
    (e ty : Expr) : StateT WalkState MetaM (Option String) := do
  match e with
  | .mvar mvarId =>
    if let some id := (← get).mvarAtoms[mvarId]? then return some id
    let typeName ← sigOfType ty
    let userName := (← mvarId.getDecl).userName
    let s ← get
    let (atomId, s) := s.freshId
    set (s.addAtom { id := atomId, type := typeName, label := holeLabel userName })
    modify fun s => { s with mvarAtoms := s.mvarAtoms.insert mvarId atomId }
    return some atomId
  | .fvar fvarId =>
    if let some id := (← get).fvarAtoms[fvarId]? then return some id
    -- An equational refinement draws the term the variable is known equal to;
    -- the memo below makes every occurrence share the refined structure. A
    -- cyclic chain re-entering the variable falls through to the opaque leaf.
    if let some rhs := cfg.refinements[fvarId]? then
      unless refinementIsCyclic cfg.refinements fvarId do
        if !(← get).refining.contains fvarId then
          modify fun s => { s with refining := s.refining.insert fvarId }
          let id ← recurse rhs
          modify fun s => { s with refining := s.refining.erase fvarId,
                                   fvarAtoms := s.fvarAtoms.insert fvarId id }
          return some id
    let typeName ← sigOfType ty
    let userName ← fvarId.getUserName
    let s ← get
    let (atomId, s) := s.freshId
    set (s.addAtom { id := atomId, type := typeName, label := hypLabel userName })
    modify fun s => { s with fvarAtoms := s.fvarAtoms.insert fvarId atomId }
    return some atomId
  | _ => return none

/-- Custom-relationalizer dispatch, shared by both walkers: a custom
    `spytial_relationalizer` wins over any identity instance, in every mode
    (it is the decomposition layer, not identity policy). `mkRecurse` receives
    a pre-allocated guard id — pushed as an ancestor by the caller — bounding
    degenerate re-walks of `e` inside the relationalizer exactly as before;
    the memo then reconciles repeated occurrences to the id the relationalizer
    actually returned. -/
private meta def customDispatch? (eOrig e tyKey : Expr)
    (mkRecurse : String → Expr → StateT WalkState MetaM String) :
    StateT WalkState MetaM (Option String) := do
  let .const typeConstName _ := tyKey.getAppFn | return none
  let some relFn ← getSpytialRelationalizer? typeConstName | return none
  if let some id := (← get).customSeen[(⟨e⟩ : ExprStructEq)]? then
    return some id
  let s ← get
  let (guardId, s) := s.freshId
  set s
  let id ← relFn eOrig (mkRecurse guardId)
  modify fun s => { s with customSeen := s.customSeen.insert ⟨e⟩ id }
  return some id

/-- The target column's type sig: the child's own; the owner's on meta failure,
    so no value that walked before fails now. -/
private meta def columnSig (owner : String) (child : Expr) : MetaM String := do
  try
    return (← sigOfType (← inferType child))
  catch _ =>
    return owner

/-- The domain product as index tuples, lexicographic with the first binder
    outermost. -/
private meta def TabulationPlan.points (plan : TabulationPlan) : Array (Array Nat) := Id.run do
  let mut points := #[(#[] : Array Nat)]
  for b in plan.binders do
    let mut next := #[]
    for pt in points do
      for i in [:b.elems.size] do
        next := next.push (pt.push i)
    points := next
  return points

private meta def pick [Inhabited α] (columns : Array (Array α)) (pt : Array Nat) : Array α :=
  Id.run do
    let mut picked := #[]
    for col in [:pt.size] do
      picked := picked.push columns[col]![pt[col]!]!
    return picked

/-- The proposition paired with its `Decidable` instance. Synthesis reduces
    beta but not delta, so a proposition behind a definition matches no
    instance head: `a ∈ ({x | p x} : Set α)` is `setOf p a`, and nothing is
    declared about `setOf`. -/
private meta def decidableFor? (p : Expr) : MetaM (Option (Expr × Expr)) := do
  if let some inst ← Meta.synthInstance? (← mkAppM ``Decidable #[p]) then
    return some (p, inst)
  let p ← Meta.whnf p
  return (← Meta.synthInstance? (← mkAppM ``Decidable #[p])).map ((p, ·))

/-- Keep the proof when reduction gives `isTrue`, including at an open term.
    Compiled evaluation supplies only a verdict. Its rows still need a proof. -/
private meta def decideProp? (claim : Expr) : MetaM (Option (Bool × Option Expr)) := do
  try
    let some (p, inst) ← decidableFor? claim | return none
    let decision ← Meta.whnf inst
    match decision.getAppFn with
    | .const ``Decidable.isTrue _ =>
      return some (true, some (mkExpectedPropHint decision.appArg! claim))
    | .const ``Decidable.isFalse _ => return some (false, none)
    | _ =>
      let result ← evalBool? (← mkAppOptM ``Decidable.decide #[some p, some inst])
      return result.map (·, none)
  catch _ => return none

/-- Whether an application argument is elaboration-only: a proof, a type or
    type family, or a typeclass instance. -/
private meta def isElaborationArgument (argument : Expr) : MetaM Bool := do
  let type ← inferType argument
  if ← isProofLikeType type then return true
  if (← Meta.isClass? type).isSome then return true
  forallTelescopeReducing type fun _ result => return result.isSort

/-- The positions of application arguments that carry data. Besides removing
    elaboration-only arguments, omit an implicit argument when the type of a
    retained argument determines it. Independent implicit data remains a graph
    column because dropping it could identify distinct applications. -/
private meta def dataArgumentIndexesOf (e : Expr) : MetaM (Array Nat) := do
  let arguments := e.getAppArgs
  let elaborationArguments ← arguments.mapM isElaborationArgument
  let parameterInfo? ← try
    pure (some (← getFunInfoNArgs e.getAppFn arguments.size).paramInfo)
  catch _ => pure none
  let mut determinedParameters := #[]
  if let some parameterInfo := parameterInfo? then
    for index in [:min arguments.size parameterInfo.size] do
      unless elaborationArguments[index]! do
        determinedParameters := determinedParameters ++ parameterInfo[index]!.backDeps
  let mut out : Array Nat := #[]
  for index in [:arguments.size] do
    if elaborationArguments[index]! then continue
    if let some parameterInfo := parameterInfo? then
      if let some info := parameterInfo[index]? then
        if !info.isExplicit && determinedParameters.contains index then continue
    out := out.push index
  return out

/-- The arguments of an application that carry data. -/
public meta def dataArgsOf (e : Expr) : MetaM (Array Expr) := do
  let arguments := e.getAppArgs
  return (← dataArgumentIndexesOf e).map (arguments[·]!)

/-- Lean elaborates a Boolean guard as the proposition `b = true`. Recover
    the data argument with Lean's own equation for `cond`. An arbitrary
    proposition and its decision procedure remain fixed parameters. -/
private meta def booleanChoice? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  unless e.isAppOfArity ``ite 5 do return none
  let #[ty, guard, _, yes, no] := e.getAppArgs | return none
  let some (_, b, truth) := guard.eq? | return none
  unless truth.isConstOf ``true && !(← isProofLikeType ty) do return none
  let h := mkApp4 (mkConst ``Bool.cond_eq_ite e.getAppFn.constLevels!) ty b yes no
  let some (_, choice, original) := (← inferType h).eq? | return none
  unless ← isDefEqGuarded original e do return none
  return some (choice, h)

/-- Read a named application as a point in the function's graph. Constructors
    are values, not functions being observed. -/
public meta def graphSide? (side : Expr) : MetaM (Option (String × Array Expr)) := do
  let side := (← booleanChoice? side).map Prod.fst |>.getD side
  let head := side.getAppFn
  if let .const n _ := head then
    if (← getEnv).find? n matches some (.ctorInfo _) then return none
  let some name ← relationHeadName? head | return none
  let args ← dataArgsOf side
  if args.isEmpty then return none
  return some (name, args)

/-- A numeral in an equation denotes a value, even before reduction. -/
public meta def equationCall? (e : Expr) : MetaM (Option (String × Array Expr)) :=
  if e.isAppOf ``OfNat.ofNat then pure none else graphSide? e

/-- Arithmetic drawn as one number rather than unfolded into its implementation. -/
public meta def isArithmeticApplication (e : Expr) : Bool :=
  e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 ||
    e.isAppOfArity ``HMul.hMul 6 || e.isAppOfArity ``HDiv.hDiv 6 ||
    e.isAppOfArity ``HMod.hMod 6 || e.isAppOfArity ``Neg.neg 3 ||
    e.isAppOfArity ``Nat.cast 3 || e.isAppOfArity ``Nat.succ 1 || e.isAppOfArity ``Nat.add 2

/-- The notation alone does not identify a number. An overloaded operator can
    compute a value of an arbitrary datatype. -/
private meta def isNumericArithmetic (e : Expr) : MetaM Bool := do
  unless isArithmeticApplication e do return false
  let type ← whnf (← inferType e)
  return type.isConstOf ``Nat || type.isConstOf ``Int

/-- Rewrite a call to its result in either orientation. Between calls, keep
    numeric expressions as results and use Lean's simplifier order to break
    ties. Otherwise two copies of the same equality can rewrite in a loop. -/
public meta def orientCallForSimp (proof : Expr) : MetaM Expr := do
  let some (_, lhs, rhs) := (← inferType proof).eq? | return proof
  -- Orient aliases toward the nearer declaration, including when both
  -- directions occur in the context.
  if let (.fvar x, .fvar y) := (lhs, rhs) then
    if (← x.getDecl).index > (← y.getDecl).index then return ← mkEqSymm proof
    return proof
  if (← equationCall? rhs).isNone then return proof
  if (← equationCall? lhs).isNone then return ← mkEqSymm proof
  let left ← isNumericArithmetic lhs
  let right ← isNumericArithmetic rhs
  let reverse ← if left != right then pure left else acLt lhs rhs .reduceSimpleOnly
  if reverse then return ← mkEqSymm proof
  return proof

/-- Identify a declaration together with its fixed inputs. Number local variables from
    the start of Γ so that shadowing and fresh variable IDs cannot conflate parameters.
    Only the declaration itself, never this string, is applied to the columns. -/
@[expose] public meta def RelationDecl.id? (decl : RelationDecl) (env : Environment)
    (Γ : LocalContext) : Option String := do
  -- Ignore binder names (including generated macro scopes) and annotations.
  let rec eraseBinderNames : Expr → Expr
    | .app f a => .app (eraseBinderNames f) (eraseBinderNames a)
    | .lam _ t e b => .lam .anonymous (eraseBinderNames t) (eraseBinderNames e) b
    | .forallE _ t e b => .forallE .anonymous (eraseBinderNames t) (eraseBinderNames e) b
    | .letE _ t v e b => .letE .anonymous (eraseBinderNames t) (eraseBinderNames v) (eraseBinderNames e) b
    | .proj n i e => .proj n i (eraseBinderNames e)
    | .mdata _ e => eraseBinderNames e
    | e => e
  let key (e : Expr) := toString <| eraseBinderNames <|
    if e.hasFVar then e.abstract Γ.getFVars.reverse else e
  let head ← match decl.head with
    | .const name _ => do
        guard (env.contains name)
        pure #["const", key decl.head]
    | .fvar id => do
        let d ← Γ.find? id
        pure #["fvar", toString d.index, d.userName.toString]
    | e => pure #["expr", key e]
  let base := "lean:head:" ++ (toJson (head ++ decl.types)).compress
  -- Closed implicit arguments can change the truth of a predicate too.
  let mut fixed := #[]
  for arg in decl.arguments, i in [:decl.arguments.size] do
    if let some x := arg then fixed := fixed.push (i, key x)
  return if fixed.isEmpty then base else base ++ "@" ++ (toJson fixed).compress

/-- The unparameterized identity of a head, before fixing any arguments. -/
public meta def headRelationId (head : Expr) (types : Array String) : MetaM String := do
  let some id := (RelationDecl.mk head #[] .prop types false).id? (← getEnv) (← getLCtx)
    | throwError "spytial: could not identify the operation {head}"
  return id

/-- Preserve different instantiations even when they have the same selector, inputs
    and column types. Compare the full Lean declarations, including implicit arguments. -/
public meta def relationIdFor (meanings : RelationMeanings)
    (decl : RelationDecl) : MetaM (String × RelationMeanings) := do
  let some id := decl.id? (← getEnv) (← getLCtx)
    | throwError "spytial: could not identify the operation {decl.head}"
  if let some old := meanings[id]? then
    -- An explicit observation can give an existing relation its applied name.
    unless { old with observed := decl.observed } == decl do
      throwError "spytial: ambiguous relation for {decl.head}"
  return (id, meanings.insert id decl)

/-- For a unary observation only the observed argument varies. All other
    arguments are fixed, including data in a partial application. -/
public meta def applicationRelationId (app : Expr) (types : Array String)
    (isFunction : Bool) (observed? : Option Nat := none) : StateT WalkState MetaM String := do
  let (app, observed?) ← do
    let some (choice, proof) ← liftM (booleanChoice? app) | pure (app, observed?)
    modify fun s => { s with tableProofs := s.tableProofs.push proof }
    -- The two branch arguments follow a Boolean instead of a proposition
    -- and a Decidable instance.
    pure (choice, observed?.map (· - 1))
  let columns ← match observed? with
    | some i => pure #[i]
    | none => dataArgumentIndexesOf app
  let mut args := app.getAppArgs.map some
  for i in columns do args := args.set! i none
  let decl : RelationDecl := ⟨app.getAppFn, args, if isFunction then .data else .prop, types, false⟩
  let (id, meanings) ← liftM <| relationIdFor (← get).meanings decl
  modify fun s => { s with meanings }
  return id

/-- Allocate a neutral label for an unknown application result. Its incoming
    relations already record where the value came from, so the label should
    identify the atom without privileging one provenance path. -/
private meta def freshUnknownLabel : StateT WalkState MetaM String :=
  modifyGet WalkState.freshAnonymousLabel

/-- Whether `application` has the same function head as one of the explicitly
    requested observations. Function identity, rather than the applied root
    argument, makes `observing [height]` govern every `height _` appearing in
    context expressions. -/
private meta def hasObservedHead (cfg : WalkConfig) (application : Expr) : Bool :=
  cfg.observations.any fun observation =>
    observation.getAppFn.equal application.getAppFn

/-- Whether a source expression depends on an explicitly observed
    application. This is the computation slice whose named applications must
    be reified before reduction: `height r + 1` depends on `height`, so both
    `height` and the enclosing addition become function-graph relations. -/
public meta partial def dependsOnObservation (cfg : WalkConfig) (expression : Expr) :
    MetaM Bool := do
  if cfg.observations.isEmpty then return false
  if hasObservedHead cfg expression && (← graphSide? expression).isSome then return true
  for argument in ← dataArgsOf expression do
    if ← dependsOnObservation cfg argument then return true
  return false

/-- Per-walk form of `dependsOnObservation`. Public metadata/scope callers use
    the stateless query above; recursive expression walking shares this cache. -/
private meta partial def dependsOnObservationCached (cfg : WalkConfig) (expression : Expr) :
    StateT WalkState MetaM Bool := do
  if let some result := (← get).observationDependencyCache[(⟨expression⟩ : ExprStructEq)]? then
    return result
  let result ← do
    if cfg.observations.isEmpty then pure false
    else if hasObservedHead cfg expression && (← liftM (graphSide? expression)).isSome then
      pure true
    else
      let mut found := false
      for argument in ← liftM (dataArgsOf expression) do
        if ← dependsOnObservationCached cfg argument then
          found := true
          break
      pure found
  modify fun state => { state with observationDependencyCache :=
    state.observationDependencyCache.insert ⟨expression⟩ result }
  return result

private meta def returnsInput (args : Array Expr) (value : Expr) : Bool :=
  args.any fun arg => (arg.find? (·.equal value)).isSome

/-- Observing `g` keeps `g x`. It need not keep `first (g x) y` or
    `peel (wrap (g x))` when these simply return that same input. -/
private meta def isUnobservedProjection (cfg : WalkConfig) (e : Expr) (args : Array Expr) :
    MetaM Bool := do
  if !cfg.shareSymbolicValues || hasObservedHead cfg e || (← isNumericArithmetic e) then
    return false
  return returnsInput args (← reduceCall e)

private meta def observedGraphSideCached? (cfg : WalkConfig) (expression : Expr) :
    StateT WalkState MetaM (Option (String × Array Expr)) := do
  let some side ← liftM (graphSide? expression) | return none
  unless ← dependsOnObservationCached cfg expression do return none
  if ← isUnobservedProjection cfg expression side.2 then return none
  return some side

/-- A named source application in the computation slice selected by
    `observing`. Such an application is a relational boundary before WHNF. -/
public meta def observedGraphSide? (cfg : WalkConfig) (expression : Expr) :
    MetaM (Option (String × Array Expr)) := do
  let some side ← graphSide? expression | return none
  unless ← dependsOnObservation cfg expression do return none
  if ← isUnobservedProjection cfg expression side.2 then return none
  return some side

/-- Substitute known local values without reducing the surrounding program,
    retaining a Lean expression for selectors and contextual relevance. -/
public meta partial def substituteKnown (refinements : Std.HashMap FVarId Expr)
    (fuel : Nat) (expression : Expr) : Expr :=
  let replaced := expression.replace fun subexpression =>
    match subexpression with
    | .fvar id => refinements[id]?
    | _ => none
  if replaced.equal expression || fuel == 0 then replaced
  else substituteKnown refinements (fuel - 1) replaced

/-- Retain the names of fields and the arguments of an unevaluated call.
Use local equalities when they enable a further computation. -/
private meta def whnfForWalk (cfg : WalkConfig) (e : Expr) : MetaM Expr := do
  let reduce := if cfg.functionGraphs then reduceCall else whnf
  let value ← reduce e
  if cfg.refinements.isEmpty || !value.hasFVar || value.isFVar || (← isConstructorApp value) then
    return value
  let refined := substituteKnown cfg.refinements 8 value
  if refined.equal value || (← observedGraphSide? cfg refined).isSome then return value
  let result ← reduce refined
  return if result.equal refined then value else result

/-- Replace an observation's explicit argument, preserving elaborated implicit arguments. -/
private meta def observationAt (observation : Expr) (index : Nat) (value : Expr) : Expr :=
  mkAppN observation.getAppFn (observation.getAppArgs.set! index value)

/-- Find the explicit argument introduced by a unary observation template.
    Taking the last explicit argument also supports partially applied observers. -/
private meta def observationArgument? (observation : Expr) : MetaM (Option (Nat × Expr)) := do
  let arguments := observation.getAppArgs
  let parameterInfo := (← getFunInfoNArgs observation.getAppFn arguments.size).paramInfo
  let mut argument? := none
  for ((argument, i), info) in arguments.zipIdx.zip parameterInfo do
    if info.isExplicit then argument? := some (i, argument)
  let some (index, argument) := argument? | return none
  if ← isProofArg argument then return none
  if (← Meta.isClass? (← inferType argument)).isSome then return none
  return some (index, argument)

/-- Freshen an observation template for one value, then use the value's type to
    instantiate the observer's implicit arguments and universe levels. -/
private meta def instantiateObservationAt? (observation value : Expr) :
    MetaM (Option (Expr × Nat)) := do
  withoutModifyingState do
    let template ← abstractMVars observation
    withNewMCtxDepth do
      let (templateMVars, _, observation) ← openAbstractMVarsResult template
      let some (index, argument) ← observationArgument? observation | return none
      unless ← isDefEqGuarded (← inferType value) (← inferType argument) do return none
      let application ← instantiateMVars (observationAt observation index value)
      if application.hasLevelMVar then return none
      let remainingMVars ← getMVars application
      if templateMVars.any fun mvar => remainingMVars.contains mvar.mvarId! then return none
      return some (application, index)

private meta def observationApplications (observations values : Array Expr) :
    MetaM (Array Expr) := do
  let mut applications := #[]
  for observation in observations do
    for value in values do
      if let some (application, _) ← instantiateObservationAt? observation value then
        applications := applications.push application
  return applications

/-- Compute a constructor/literal value without requiring its input to be
    closed. Stop at unknown data instead of exposing stuck recursors. -/
private meta partial def observationValue? (e : Expr) : MetaM (Option Expr) :=
    withIncRecDepth do
  let reduced ← withTransparency .default <| whnf e
  if reduced.isLit then return some reduced
  let .const name _ := reduced.getAppFn | return none
  unless (← getConstInfo name).isCtor do return none
  let mut args := reduced.getAppArgs
  for argument in ← dataArgsOf reduced do
    let some value ← observationValue? argument | return none
    args := args.map fun arg => if arg.equal argument then value else arg
  return some (mkAppN reduced.getAppFn args)

/-- Locate computations that must remain symbolic values. Named applications
    are graph boundaries; constructor and literal values include non-`Nat`
    numerals such as negative `Int`s. -/
private meta partial def residualApplications (e : Expr) :
    StateT (Std.HashSet ExprStructEq) MetaM Unit := do
  if (← observationValue? e).isSome then return
  if (← graphSide? e).isSome then
    modify (·.insert ⟨e⟩)
    return
  for argument in ← dataArgsOf e do
    residualApplications argument

private meta def observationMethods (cfg : WalkConfig) (simprocs : Simp.SimprocsArray) :
    Simp.Methods :=
  let methods := Simp.mkDefaultMethodsCore simprocs
  { methods with pre := fun e => do
      if e.isApp && !(← isProof e) && !(← isType e) then
        if let some value ← observationValue? e then
          -- Do not revisit a computed numeral: simp folds raw literals back
          -- into OfNat notation, which would start the same evaluation again.
          unless value.equal e do return .done { expr := value }
      -- A named helper may expose the constructor on which the observer
      -- recurses, even when the whole observation is still symbolic. Only a
      -- constant can unfold on it: for a local observer, simp would fold
      -- `Nat.succ k` back into `k + 1` and repeat this rewrite without end.
      if hasObservedHead cfg e && e.getAppFn.isConst then
        if let some (index, argument) ← observationArgument? e then
          let value ← withTransparency .default <| whnf argument
          unless value.equal argument do
            return .visit { expr := observationAt e index value }
      methods.pre e }

/-- Recognize the `Nat` additions supported by observation normalization. This
    is semantic, proof-producing operator knowledge; presentation remains
    independent of the operation being normalized. -/
private meta def natAdditionArguments? (expression : Expr) : MetaM (Option (Expr × Expr)) := do
  unless expression.getAppFn.isConstOf ``HAdd.hAdd ||
      expression.getAppFn.isConstOf ``Nat.add do return none
  unless (← whnf (← inferType expression)).isConstOf ``Nat do return none
  let arguments ← dataArgsOf expression
  unless arguments.size == 2 do return none
  return some (arguments[0]!, arguments[1]!)

/-- Flatten a `Nat` sum into its symbolic terms and total literal offset. -/
private meta partial def normalizedNatAddends (expression : Expr) : MetaM (Array Expr × Nat) := do
  if let some value ← observationValue? expression then
    if let some literal := value.rawNatLit? then return (#[], literal)
  if let some (left, right) ← natAdditionArguments? expression then
    let (leftTerms, leftConstant) ← normalizedNatAddends left
    let (rightTerms, rightConstant) ← normalizedNatAddends right
    return (leftTerms ++ rightTerms, leftConstant + rightConstant)
  return (#[expression], 0)

private meta def mkNormalizedNatAddition (terms : Array Expr) (constant : Nat) : MetaM Expr := do
  let some first := terms[0]? | return mkNatLit constant
  let mut result := first
  for index in [1:terms.size] do
    result ← mkAppM ``HAdd.hAdd #[result, terms[index]!]
  if constant != 0 then
    result ← mkAppM ``HAdd.hAdd #[result, mkNatLit constant]
  return result

/-- `observationMethods` exposes computed numerals as kernel literals. Repack
    those addends into frontend `OfNat` syntax before asking `simp` for the
    algebraic normalization proof. The two forms are definitionally equal. -/
private meta partial def canonicalizeNatAdditionLiterals (expression : Expr) : MetaM Expr := do
  if let some literal := expression.rawNatLit? then return mkNatLit literal
  let some (left, right) ← natAdditionArguments? expression | return expression
  let left ← canonicalizeNatAdditionLiterals left
  let right ← canonicalizeNatAdditionLiterals right
  mkAppM ``HAdd.hAdd #[left, right]

private meta def proveNatAdditionNormalization? (source normalized : Expr)
    (context : Simp.Context) (simprocs : Simp.SimprocsArray) : MetaM (Option Expr) := do
  let canonical ← canonicalizeNatAdditionLiterals source
  let goal ← mkEq canonical normalized
  let (simplified, _) ← simp goal context simprocs
  let proof? ← if ← isDefEq simplified.expr (mkConst ``True) then
    pure (some (← instantiateMVars (← simplified.mkEqMPR (mkConst ``True.intro))))
  else
    try
      let scope ← getLCtx
      let target ← mkFreshExprSyntheticOpaqueMVar goal
      if let some contradictionGoal ← target.mvarId!.falseOrByContra then
        contradictionGoal.withContext do
          let facts := (← getLocalHyps).filter fun hypothesis =>
            !scope.contains hypothesis.fvarId!
          Lean.Elab.Tactic.Omega.omega facts.toList contradictionGoal
      unless ← target.mvarId!.isAssigned do return none
      pure (some (← instantiateMVars target))
    catch _ => pure none
  let some proof := proof? | return none
  return some (← mkEqTrans (← mkEqRefl source) proof)

/-- The arithmetic normalizer proposes a canonical residual; Lean must
    produce the equality proof before that residual is accepted. -/
private meta def normalizeNatAddition (result : Simp.Result) (context : Simp.Context)
    (simprocs : Simp.SimprocsArray) : MetaM Simp.Result := do
  unless (← natAdditionArguments? result.expr).isSome do return result
  let (terms, constant) ← normalizedNatAddends result.expr
  let normalized ← mkNormalizedNatAddition terms constant
  let canonical ← canonicalizeNatAdditionLiterals result.expr
  if normalized.equal canonical then return result
  let proof? ← withoutModifyingState do
    try proveNatAdditionNormalization? result.expr normalized context simprocs
    catch _ => return none
  let some proof := proof? | return result
  result.mkEqTrans { expr := normalized, proof? := some proof }

/-- Read a closed `Int`, whatever numeral or constructor spelling it uses. -/
private meta def intLiteral? (expression : Expr) : MetaM (Option Int) := do
  if let some value ← getIntValue? expression then return some value
  let some value ← observationValue? expression | return none
  if value.isAppOfArity ``Int.ofNat 1 then
    return value.appArg!.rawNatLit?.map Int.ofNat
  if value.isAppOfArity ``Int.negSucc 1 then
    return value.appArg!.rawNatLit?.map Int.negSucc
  return none

private meta def addIntTerm (terms : Array (Expr × Int)) (term : Expr) (coefficient : Int) :
    Array (Expr × Int) :=
  match terms.findIdx? (·.1.equal term) with
  | some index => terms.modify index fun (existing, total) => (existing, total + coefficient)
  | none => terms.push (term, coefficient)

/-- Flatten an `Int` sum or difference into integer multiples of symbolic terms
    and a literal offset. A `Nat` cast contributes its own `Nat` addends. -/
private meta partial def normalizedIntAddends (expression : Expr) :
    MetaM (Array (Expr × Int) × Int) := do
  let combine (left right : Expr) (sign : Int) := do
    let (leftTerms, leftConstant) ← normalizedIntAddends left
    let (rightTerms, rightConstant) ← normalizedIntAddends right
    let terms := rightTerms.foldl (init := leftTerms) fun terms (term, coefficient) =>
      addIntTerm terms term (sign * coefficient)
    return (terms, leftConstant + sign * rightConstant)
  if let some value ← getIntValue? expression then return (#[], value)
  if expression.isAppOfArity ``HAdd.hAdd 6 || expression.isAppOfArity ``Int.add 2 then
    return ← combine expression.appFn!.appArg! expression.appArg! 1
  if expression.isAppOfArity ``HSub.hSub 6 || expression.isAppOfArity ``Int.sub 2 then
    return ← combine expression.appFn!.appArg! expression.appArg! (-1)
  if expression.isAppOfArity ``Neg.neg 3 || expression.isAppOfArity ``Int.neg 1 then
    let (terms, constant) ← normalizedIntAddends expression.appArg!
    return (terms.map fun (term, coefficient) => (term, -coefficient), -constant)
  if expression.isAppOfArity ``Nat.cast 3 || expression.isAppOfArity ``NatCast.natCast 3 ||
      expression.isAppOfArity ``Int.ofNat 1 then
    let (natTerms, constant) ← normalizedNatAddends expression.appArg!
    let mut terms := #[]
    for term in natTerms do
      terms := addIntTerm terms (← mkAppOptM ``Nat.cast #[mkConst ``Int, none, term]) 1
    return (terms, constant)
  if let some value ← intLiteral? expression then return (#[], value)
  return (#[(expression, 1)], 0)

private meta def mkNormalizedIntAddition (terms : Array (Expr × Int)) (constant : Int) :
    MetaM Expr := do
  let mut result? : Option Expr := none
  for (term, coefficient) in terms do
    if coefficient == 0 then continue
    let part ← if coefficient.natAbs == 1 then pure term
      else mkAppM ``HMul.hMul #[toExpr (coefficient.natAbs : Int), term]
    result? ← some <$> match result? with
      | none => if coefficient > 0 then pure part else mkAppM ``Neg.neg #[part]
      | some result =>
          mkAppM (if coefficient > 0 then ``HAdd.hAdd else ``HSub.hSub) #[result, part]
  let some result := result? | return toExpr constant
  if constant == 0 then return result
  mkAppM (if constant > 0 then ``HAdd.hAdd else ``HSub.hSub)
    #[result, toExpr (constant.natAbs : Int)]

/-- `Int` arithmetic gets the same treatment as `Nat` addition: a proposed
    linear normal form, accepted only with a checked equality proof. -/
private meta def normalizeIntAddition (result : Simp.Result) (context : Simp.Context)
    (simprocs : Simp.SimprocsArray) : MetaM Simp.Result := do
  let expression := result.expr
  unless expression.isAppOfArity ``HAdd.hAdd 6 || expression.isAppOfArity ``HSub.hSub 6 ||
      expression.isAppOfArity ``Neg.neg 3 do return result
  unless (← whnf (← inferType expression)).isConstOf ``Int do return result
  let (terms, constant) ← normalizedIntAddends expression
  let normalized ← mkNormalizedIntAddition terms constant
  if normalized.equal expression then return result
  -- Omega reads `OfNat` numerals and `Nat.cast`; observation exposes raw
  -- kernel literals and `Int.ofNat`. Both spellings are definitionally equal.
  let source := expression.replace fun subexpression =>
    if subexpression.isAppOfArity ``OfNat.ofNat 3 then some subexpression
    else if subexpression.isAppOfArity ``Int.ofNat 1 then
      let argument := subexpression.appArg!
      let argument := (argument.rawNatLit?.map mkNatLit).getD argument
      some (mkApp3 (mkConst ``Nat.cast [.zero]) (mkConst ``Int) (mkConst ``instNatCastInt) argument)
    else subexpression.rawNatLit?.map mkNatLit
  let proof? ← withoutModifyingState do
    try
      let some proof ← proveNatAdditionNormalization? source normalized context simprocs
        | return none
      -- Restate the proof about the expression actually displayed.
      return some (← mkExpectedTypeHint proof (← mkEq expression normalized))
    catch _ => return none
  let some proof := proof? | return result
  result.mkEqTrans { expr := normalized, proof? := some proof }

private meta def natAdditionNormalizationContext : MetaM Simp.Context := do
  let mut theorems ← getSimpTheorems
  for rule in [``Nat.add_assoc, ``Nat.add_comm, ``Nat.add_left_comm] do
    theorems ← theorems.addConst rule
  Simp.mkContext (simpTheorems := #[theorems])
    (congrTheorems := ← getSimpCongrTheorems)

/-- Prepare observations against a fixed, already discovered domain. Compute
    through available definitions, then simplify with ordinary simp rules and
    supplied proofs. Each result carries a checked equality; failures retain
    the source expression. No unification assignment escapes preparation. -/
public meta def prepareObservations (cfg : WalkConfig) (values : Array Expr)
    (proofs : Array Expr := #[]) : MetaM WalkConfig := do
  if cfg.observations.isEmpty then return cfg
  let (prepared, warnings) ← withoutModifyingState do
    let mut warnings : Array String := #[]
    let mut theorems ← getSimpTheorems
    for observation in cfg.observations do
      if let .const name _ := observation.getAppFn then
        -- An imported definition may not expose its body. Its available simp
        -- lemmas and context equations still apply, even when unfolding cannot.
        if (← getConstInfo name).isDefinition then
          theorems ← theorems.addDeclToUnfold name
    for index in [:proofs.size] do
      theorems ← theorems.add (.other (.num `spytial.observing index)) #[]
        (← orientCallForSimp proofs[index]!)
    let context ← Simp.mkContext (config := { maxSteps := cfg.maxObservationSteps })
      (simpTheorems := #[theorems]) (congrTheorems := ← getSimpCongrTheorems)
    let simprocs := #[(← Simp.getSimprocs)]
    let normalizationContext ← natAdditionNormalizationContext
    let methods := observationMethods cfg simprocs
    let mut applications ← observationApplications cfg.observations values
    for value in values do
      if (← observedGraphSide? cfg value).isSome then applications := applications.push value
    let mut results := cfg.observationResults
    let mut residuals := cfg.observationResiduals
    for application in applications do
      if results.contains ⟨application⟩ then continue
      if application.hasLevelMVar then continue
      let applicationText := (← ppExpr application).pretty
      try
        let result ← withoutModifyingState do
          let inputMVars ← getMVars application
          let (result, _) ← withNewMCtxDepth <| Simp.main application context (methods := methods)
          let result ← normalizeNatAddition result normalizationContext simprocs
          let result ← normalizeIntAddition result normalizationContext simprocs
          let expression ← instantiateMVars result.expr
          let proof ← instantiateMVars (← result.proof?.getDM (mkEqRefl application))
          let claim ← mkEq application expression
          let checked := mkApp2 (mkConst ``id [.zero]) claim proof
          -- Check uniformly in the existing holes, without assigning them.
          -- Fresh unresolved holes must not escape the simplifier's saved state.
          let abstracted ← abstractMVars checked
          if abstracted.mvars.any (fun m => !inputMVars.contains m.mvarId!) ||
              abstracted.expr.hasMVar || abstracted.expr.hasLevelMVar then
            throwError "observation simplification left unresolved metavariables"
          -- The kernel also needs the assignments in the local hypotheses used by this proof.
          let scope ← instantiateLCtxMVars (← getLCtx)
          match Kernel.check (← getEnv) scope abstracted.expr with
          | .error exception => throwError "{exception.toMessageData (← getOptions)}"
          | .ok _ => pure { result with expr := expression, proof? := some proof }
        results := results.insert ⟨application⟩ result
        let (_, next) ← (residualApplications result.expr).run residuals
        residuals := next
      catch error =>
        let detail ← error.toMessageData.toString
        warnings := warnings.push s!"spytial: could not simplify observation {applicationText}; \
          keeping it symbolic ({detail})"
    return ({ cfg with
      observationResults := results
      observationResiduals := residuals
      observationDomain := some values }, warnings)
  for warning in warnings do logWarning warning
  return prepared

/-- A small set of alternative propositions, any one of which would unblock
    further simplification of an observation residual. The observer consumer
    decides whether and how to try proving them. -/
public meta structure ObservationQuestion where
  alternatives : Array Expr

private meta partial def collectObservationQuestions (expression : Expr) :
    StateT (Std.HashSet ExprStructEq × Array ObservationQuestion) MetaM Unit := do
  let state ← get
  if state.1.contains ⟨expression⟩ then return
  set (state.1.insert ⟨expression⟩, state.2)
  if expression.getAppFn.isConstOf ``Max.max then
    let arguments ← dataArgsOf expression
    if arguments.size == 2 then
      let left := arguments[0]!
      let right := arguments[1]!
      let type ← whnf (← inferType left)
      if type.isConstOf ``Nat || type.isConstOf ``Int then
        let leftLeRight ← mkAppM ``LE.le #[left, right]
        let rightLeLeft ← mkAppM ``LE.le #[right, left]
        modify fun (seen, questions) =>
          (seen, questions.push { alternatives := #[leftLeRight, rightLeLeft] })
  for argument in ← dataArgsOf expression do
    collectObservationQuestions argument

/-- Inspect prepared observation residuals for focused propositions that could
    make another simplification step possible. This discovers questions; it
    performs no proof search and adds no facts. -/
public meta def observationQuestions (cfg : WalkConfig) : MetaM (Array ObservationQuestion) := do
  let mut state : Std.HashSet ExprStructEq × Array ObservationQuestion := ({}, #[])
  for (_, result) in cfg.observationResults.toArray do
    let (_, next) ← (collectObservationQuestions result.expr).run state
    state := next
  return state.2

private meta def addSymbolicObservationAtom (cfg : WalkConfig) (e : Expr) (label : String) :
    StateT WalkState MetaM String := do
  if let some id := (← get).applicationAtoms[(⟨e⟩ : ExprStructEq)]? then return id
  let type ← sigOfType (← inferType e)
  let state ← get
  let (id, state) := state.freshId
  let state := { (state.addAtom { id, type, label }) with
    applicationAtoms := state.applicationAtoms.insert ⟨e⟩ id
    generatedAtoms := state.generatedAtoms.insert id }
  set <| if cfg.recordSelectorTerms then state.rememberSelectorTerm e id else state
  return id

private meta def symbolicAtomLabel (id : String) : StateT WalkState MetaM String := do
  let some atom := (← get).atoms.find? (·.id == id)
    | throwError "spytial internal error: symbolic observation atom '{id}' has no label"
  return atom.label

private meta structure RenderedObservationExpression where
  text : String
  atomic : Bool
  deriving Inhabited

private meta def RenderedObservationExpression.asChild
    (rendered : RenderedObservationExpression) :
    String :=
  if rendered.atomic then rendered.text else s!"({rendered.text})"

private meta def isAtomicObservationExpression (expression : Expr) : Bool :=
  expression.isBVar || expression.isFVar || expression.isMVar || expression.isSort ||
    expression.isConst || expression.isLit || expression.rawNatLit?.isSome ||
    expression.isAppOf ``OfNat.ofNat

/-- Ask Lean to render an application with neutral placeholders, then replace
    each placeholder with its already-rendered child. This preserves arbitrary
    notation while the one structural grouping rule handles every operation. -/
private meta def renderObservationApplication (expression : Expr)
    (argumentIndexes : Array Nat) (renderedArguments : Array RenderedObservationExpression) :
    MetaM String := do
  let rec addPlaceholders (offset : Nat) (arguments placeholders : Array Expr) : MetaM String := do
    if offset < argumentIndexes.size then
      let argumentIndex := argumentIndexes[offset]!
      let argumentType ← inferType arguments[argumentIndex]!
      let placeholderName := Name.mkSimple
        s!"SPYTIAL_RENDER_ARGUMENT_{expression.hash}_{offset}"
      withLocalDeclD placeholderName argumentType fun placeholder =>
        addPlaceholders (offset + 1) (arguments.set! argumentIndex placeholder)
          (placeholders.push placeholder)
    else
      let skeleton := mkAppN expression.getAppFn arguments
      let mut rendered := (← ppExpr skeleton).pretty
      for index in [:placeholders.size] do
        let placeholder := (← ppExpr placeholders[index]!).pretty
        rendered := rendered.replace placeholder renderedArguments[index]!.asChild
      return rendered
  addPlaceholders 0 expression.getAppArgs #[]

/-- After simplification, a match still waiting on its discriminant denotes one
    unknown result, just like an irreducible observation application. -/
private meta def isUnknownObservation (cfg : WalkConfig) (e : Expr) : MetaM Bool := do
  if ← isMatcherApp e then return true
  if hasObservedHead cfg e then return (← graphSide? e).isSome
  -- Two applications of a polymorphic observer can have a known equality
  -- but an unknown result. Neither input should supply the shared label.
  -- Compare the instantiated calls, since the template still has level holes.
  return cfg.observationResults.contains ⟨e⟩ && cfg.equations.any fun call value =>
    value.equal e && call.val.getAppFn.equal e.getAppFn && cfg.observationResults.contains call

mutual
  /-- Render an observation residual in terms of its genuinely unknown
      observation leaves. The renderer only distinguishes atomic results from
      compound results; Lean's pretty-printer supplies every operation's
      notation. -/
  private meta partial def symbolicObservationExpression (cfg : WalkConfig) (expression : Expr) :
      StateT WalkState MetaM RenderedObservationExpression := do
    if ← isUnknownObservation cfg expression then
      let label ← symbolicObservationResult cfg expression >>= symbolicAtomLabel
      return { text := label, atomic := true }
    if isAtomicObservationExpression expression then
      return { text := (← ppExpr expression).pretty, atomic := true }
    if let some value ← observationValue? expression then
      return { text := (← ppExpr value).pretty, atomic := isAtomicObservationExpression value }
    let argumentIndexes ← dataArgumentIndexesOf expression
    if argumentIndexes.isEmpty then
      return { text := (← ppExpr expression).pretty, atomic := true }
    let arguments := expression.getAppArgs
    let mut renderedArguments : Array RenderedObservationExpression := #[]
    for index in argumentIndexes do
      let rendered ← symbolicObservationExpression cfg arguments[index]!
      renderedArguments := renderedArguments.push rendered
    return {
      text := ← renderObservationApplication expression argumentIndexes renderedArguments
      atomic := false }

  /-- Irreducible observations and stuck matches receive fresh names.
      Residual computations are labelled by expressions over those shared names. -/
  private meta partial def symbolicObservationResult (cfg : WalkConfig) (e : Expr) :
      StateT WalkState MetaM String := do
    if let some id := (← get).applicationAtoms[(⟨e⟩ : ExprStructEq)]? then return id
    -- A checked residual can be known arithmetic over local variables (e.g. `h + 2`),
    -- even when simplification has eliminated every observed function application.
    if !(← isUnknownObservation cfg e) &&
        (cfg.observationResiduals.contains ⟨e⟩ || (← dependsOnObservation cfg e)) then
      let rendered ← symbolicObservationExpression cfg e
      addSymbolicObservationAtom cfg e rendered.text
    else
      let label ← freshUnknownLabel
      addSymbolicObservationAtom cfg e label
end

private meta def walkSymbolicResult? (cfg : WalkConfig) (e : Expr) :
    StateT WalkState MetaM (Option String) := do
  if cfg.observationResiduals.contains ⟨e⟩ && !cfg.observationResults.contains ⟨e⟩ then
    return some (← symbolicObservationResult cfg e)
  return none

/-- An atom already drawn for `e`. Observation results are keyed by their
    simplified spelling, which writes numerals as raw literals, not `OfNat.ofNat`. -/
private meta def drawnNumber? (e : Expr) : StateT WalkState MetaM (Option String) := do
  for key in [e, ← normalizeReferenceTerm e] do
    if let some id := (← get).applicationAtoms[(⟨key⟩ : ExprStructEq)]? then return some id
  return none

/-- An atom already drawn for a different spelling of the same number. With
    `height A = k + 1` known, `height A + 1` is the atom drawn for `k + 2`. -/
private meta def equalNumber? (cfg : WalkConfig) (e : Expr) :
    StateT WalkState MetaM (Option String) := do
  let value := e.replace fun subterm =>
    (cfg.observationResults[(⟨subterm⟩ : ExprStructEq)]?.map (·.expr)) <|>
      cfg.equations[(⟨subterm⟩ : ExprStructEq)]?
  let type ← inferType e
  for (key, id) in (← get).applicationAtoms.toArray do
    unless isArithmeticApplication key.val do continue
    unless ← isDefEq (← inferType key.val) type do continue
    if ← withNewMCtxDepth <| isDefEq key.val value then return some id
  return none

/-- Label open arithmetic by its operands: drawn atoms by their labels, literals
    as numbers, and inner arithmetic inline. Other operands are walked. -/
private meta partial def renderArithmetic (e : Expr)
    (recurse : Expr → StateT WalkState MetaM String) :
    StateT WalkState MetaM RenderedObservationExpression := do
  let indexes ← dataArgumentIndexesOf e
  let mut operands : Array RenderedObservationExpression := #[]
  for index in indexes do
    let argument := e.getAppArgs[index]!
    let atoms := (← get).atoms
    let drawn? := (← drawnNumber? argument).bind fun id => atoms.find? (·.id == id)
    let label ← if let some atom := drawn? then
        pure atom.label
      else if !(argument.hasFVar || argument.hasMVar) then
        if let some value ← intLiteral? argument then pure (toString value)
        else pure (← ppExpr argument).pretty
      else if ← isNumericArithmetic argument then
        pure (← renderArithmetic argument recurse).text
      else
        let id ← recurse argument
        match (← get).atoms.find? (·.id == id) with
        | some atom => pure atom.label
        | none => pure (← ppExpr argument).pretty
    operands := operands.push { text := label, atomic := !label.contains ' ' }
  let text ← renderObservationApplication e indexes operands
  return { text, atomic := !text.contains ' ' }

/-- In a proof context, open arithmetic such as `k + 1` or `↑k - 2` is one number,
    not a `Nat.succ` node or the `match` behind `Int` subtraction. Reuse the atom
    of an observation result with the same value; otherwise label a new atom. -/
private meta def walkSymbolicArithmetic? (cfg : WalkConfig) (e : Expr) (observed : Bool)
    (recurse : Expr → StateT WalkState MetaM String) :
    StateT WalkState MetaM (Option String) := do
  unless (cfg.shareSymbolicValues || observed) && (e.hasFVar || e.hasMVar) &&
      (← isNumericArithmetic e) do
    return none
  let id ← match ← drawnNumber? e with
    | some id => pure id
    | none => match ← equalNumber? cfg e with
      | some id => pure id
      | none => do
        let id ← addSymbolicObservationAtom cfg e (← renderArithmetic e recurse).text
        let normalized ← normalizeReferenceTerm e
        modify fun state => { state with
          applicationAtoms := state.applicationAtoms.insert ⟨normalized⟩ id }
        pure id
  -- The value is represented, so observers whose domain is a number see it too.
  -- Record the spelling the walker used before: the source form when observed,
  -- else its WHNF. Simp folds `Nat.succ k` back into `k + 1`, so an observation
  -- of `k + 1` would rewrite to `Nat.succ k` and back again without end.
  let term ← if observed then pure e else whnf e
  rememberObservationTerm (cfg.recordTerms || !cfg.observations.isEmpty) term id
  return some id

/-- In a proof context, an unobserved call that returns a number over symbolic
    arguments stays one point of the function's graph. Unfolding it would draw
    its implementation, such as the `Decidable.rec` behind `max`. -/
public meta def keepsSymbolicCall (cfg : WalkConfig) (e : Expr) : MetaM Bool := do
  unless cfg.shareSymbolicValues && cfg.functionGraphs && (e.hasFVar || e.hasMVar) do
    return false
  let type ← whnf (← inferType e)
  unless type.isConstOf ``Nat || type.isConstOf ``Int do return false
  let some (_, args) ← graphSide? e | return false
  -- A projection can already have returned one of its inputs. The other
  -- inputs no longer contribute to the result, even if it is a number.
  let value ← whnfForWalk cfg e
  if value.isFVar || value.isMVar || returnsInput args value then return false
  return (← observationValue? value).isNone

/-- Use the expression walk's spelling of a data argument for both relevance
    and matching function equations. -/
public meta def inputForWalk (cfg : WalkConfig) (e : Expr) : MetaM Expr := do
  unless e.isApp || e.isProj do return e
  if (← isNumericArithmetic e) || (← observedGraphSide? cfg e).isSome ||
      (← keepsSymbolicCall cfg e) then return e
  whnfForWalk cfg e

/-- Reduce data arguments from the inside out, leaving the operation and
    fixed parameters in place. In `g (f x)`, a checked result for `f x`
    supplies the argument of `g`. Return the evidence for any change of
    operation (a Boolean `if`). -/
public meta partial def callAtInputs (cfg : WalkConfig) (call : Expr) (forLookup := true) :
    MetaM (Expr × Array Expr) := do
  let rec visit (e : Expr) (proofs : Array Expr) (equations : ExprStructMap Expr)
      (input : Bool) : MetaM (Expr × Array Expr) := withIncRecDepth do
    if let some index := cfg.indexCalls[(⟨e⟩ : ExprStructEq)]? then return (index, proofs)
    unless e.isApp do return (← inputForWalk cfg e, proofs)
    let (e, proofs) := match ← booleanChoice? e with
      | some (choice, proof) => (choice, proofs.push proof)
      | none => (e, proofs)
    let mut proofs := proofs
    let mut args := e.getAppArgs
    for i in ← dataArgumentIndexesOf e do
      let (arg, steps) ← visit args[i]! proofs equations true
      proofs := steps
      args := args.set! i arg
    let key := mkAppN e.getAppFn args
    unless input do return (key, proofs)
    let some result := equations[(⟨key⟩ : ExprStructEq)]?
      | return (← inputForWalk cfg key, proofs)
    -- The result may itself be a call, or contain one in a field. Follow
    -- the remaining equations, using each at most once along this path.
    let result ← normalizeReferenceTerm (substituteKnown cfg.refinements 8 result)
    visit result proofs (equations.erase ⟨key⟩) true
  let mut args := call.getAppArgs
  for i in ← dataArgumentIndexesOf call do
    -- Use aliases to look up equations. Otherwise a bare argument retains
    -- its name, even if its literal value is known.
    let arg := if forLookup then substituteKnown cfg.refinements 8 args[i]! else args[i]!
    args := args.set! i (← normalizeReferenceTerm arg)
  let (key, proofs) ← visit (mkAppN call.getAppFn args) #[] cfg.equations false
  if !key.equal call then
    -- Rewriting an index may require transporting another argument.
    let valid ← withoutModifyingState <| withNewMCtxDepth <| observing? do
      check key
      guard (← isDefEqGuarded (← inferType key) (← inferType call))
    if valid.isNone then return (call, #[])
  return (key, proofs)

private meta def inputsForWalk (cfg : WalkConfig) (e : Expr) : StateT WalkState MetaM Expr := do
  let (input, proofs) ← callAtInputs cfg e (forLookup := !cfg.equations.isEmpty)
  unless proofs.isEmpty do modify fun s => { s with tableProofs := s.tableProofs ++ proofs }
  return input

/-- Exact open terms necessarily have equal classifier keys. Decider-based
    identities may be non-reflexive (for example, over an `asWritten` field),
    so they cannot use this shortcut without evaluating the open term. -/
private meta def symbolicValueKey? (cfg : WalkConfig) (mode : WalkMode) (e tyKey : Expr) :
    StateT WalkState MetaM (Option Expr) := do
  unless cfg.shareSymbolicValues && mode == .declared && (e.hasFVar || e.hasMVar) do return none
  -- Do not synthesize identities by solving unknown type parameters.
  if tyKey.hasFVar || tyKey.hasMVar then return none
  let .const name _ := e.getAppFn | return none
  let some (.ctorInfo _) := (← getEnv).find? name | return none
  match ← resolveRoute tyKey with
  | .structural | .classifier _ => return some (← inputsForWalk cfg (← normalizeReferenceTerm e))
  | .noInstance | .eqvRel _ => return none

/-- Use the same inputs at the root, in a field and in a fact, including
    when the result of the call itself is unknown. -/
private meta def callForWalk (cfg : WalkConfig) (e : Expr) : StateT WalkState MetaM Expr := do
  if !cfg.functionGraphs || !cfg.shareSymbolicValues || !e.isApp ||
      cfg.observationResiduals.contains ⟨e⟩ || cfg.observationResults.contains ⟨e⟩ ||
      (← graphSide? e).isNone then return e
  inputsForWalk cfg e

/-- Prefer an evaluated observation. A checked equation may supply the
    result when evaluation alone could not. -/
private meta def knownCallResult? (cfg : WalkConfig) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  if cfg.indexCalls.contains ⟨e⟩ then return none
  if let some result := cfg.observationResults[(⟨e⟩ : ExprStructEq)]? then
    unless result.expr.equal e do return some (e, result.expr)
  if cfg.equations.isEmpty || !e.isApp then return none
  let key ← if cfg.equations.contains ⟨e⟩ then pure e else Prod.fst <$> callAtInputs cfg e
  let some result := cfg.equations[(⟨key⟩ : ExprStructEq)]? | return none
  if result.equal e then return none
  return some (key, result)

/-- Emit a named application `f xs` as the graph point `f[xs, f xs]`.
    Repeated applications reuse the same output atom. -/
private meta def emitFunctionGraph? (cfg : WalkConfig)
    (recurse : Expr → StateT WalkState MetaM String) (e : Expr) (typeName atomId : String) :
    StateT WalkState MetaM Bool := do
  unless cfg.functionGraphs do return false
  let some (relName, args) ← graphSide? e | return false
  let label ← freshUnknownLabel
  modify fun state =>
    let state := state.addAtom { id := atomId, type := typeName, label }
    { state with
      applicationAtoms := state.applicationAtoms.insert ⟨e⟩ atomId
      generatedAtoms := state.generatedAtoms.insert atomId }
  let mut ids : Array String := #[]
  let mut types : Array String := #[]
  for arg in args do
    ids := ids.push (← recurse arg)
    types := types.push (← sigOfType (← inferType arg))
  ids := ids.push atomId
  types := types.push typeName
  let tuple : JsonTuple := { atoms := ids, types }
  let relationId ← applicationRelationId e types true
  modify fun state =>
    let state := state.addTuple relName types tuple relationId
    if cfg.recordFactTargets then state.rememberTuple e relationId ids else state
  return true

/-- A reduced source application may already have emitted this same graph
    point through its residual (for example after simplifying numeral syntax). -/
private meta def addComputedTuple (id relation : String) (types ids : Array String) :
    StateT WalkState MetaM Unit := do
  if let some previous := (← get).relations[id]? then
    if previous.tuples.any (·.atoms == ids) then return
  modify fun state => state.addTuple relation types { atoms := ids, types } id

/-- An evaluated application is an ordinary result expression plus the graph
    tuple connecting it to its arguments. Shared by both expression walkers. -/
private meta def walkComputed? (cfg : WalkConfig) (e : Expr)
    (recurse : WalkConfig → Expr → StateT WalkState MetaM String) :
    StateT WalkState MetaM (Option String) := do
  let some (source, result) ← knownCallResult? cfg e | return none
  if let some id := (← get).applicationAtoms[(⟨e⟩ : ExprStructEq)]? then return some id
  let some (relation, arguments) ← graphSide? e | return none
  -- Resolve the result before minting an atom for the application. Removing
  -- this entry also guards self-referential residual rewrites.
  let nested := { cfg with
    observationResults := cfg.observationResults.erase ⟨source⟩
    equations := cfg.equations.erase ⟨source⟩ }
  -- Arithmetic is drawn as its value. Its operands appear in the value's label,
  -- not as `hAdd`-style tuples with an atom for each literal.
  if ← isNumericArithmetic e then
    let resultId ← recurse nested result
    modify fun state =>
      { state with applicationAtoms := state.applicationAtoms.insert ⟨e⟩ resultId }
    return some resultId
  let mut ids := #[]
  let mut types := #[]
  for argument in arguments do
    -- Arguments are smaller terms. They can themselves use this equation,
    -- as in `f (f x)` when `f x = x`. Only the result risks re-entering it.
    ids := ids.push (← recurse cfg argument)
    types := types.push (← sigOfType (← inferType argument))
  let resultId ← recurse nested result
  ids := ids.push resultId
  types := types.push (← sigOfType (← inferType e))
  let relationId ← applicationRelationId e types true
  addComputedTuple relationId relation types ids
  modify fun state =>
    let state := if cfg.recordFactTargets then
      state.rememberTuple e relationId ids else state
    { state with applicationAtoms := state.applicationAtoms.insert ⟨e⟩ resultId }
  return some resultId

/-- A data codomain gives `(owner, d₁, …, dₖ, result)`; a `Prop` codomain has no
    result column, and emits a tuple exactly where the proposition decides
    true. -/
private meta def tabulate? (cfg : WalkConfig) (recurse : Expr → StateT WalkState MetaM String)
    (relName ownerSig ownerId : String) (value : Expr) : StateT WalkState MetaM Bool := do
  let some plan ← tabulationPlan? (← inferType value) | return false
  unless plan.size ≤ cfg.maxTableTuples do return false
  let fn@(.lam ..) ← Meta.whnf value | return false
  let types := #[ownerSig] ++ (← plan.tailTypes.mapM (sigOfType ·))
  let relationId := fieldRelationId ownerSig relName
  let columns := plan.binders.map (·.elems.map (·.2))
  let points := plan.points
  match plan.kind with
  | .data =>
    modify (·.addRelation relName types relationId)
    let ids ← columns.mapM (·.mapM recurse)
    let evaluated ← points.mapM fun pt => do
      let resId ← recurse (← Meta.whnf (mkAppN fn (pick columns pt)))
      return (pick ids pt, resId)
    modify fun s => { s with relations :=
      (s.toGraph.writeFunctionTable ownerId ownerSig relName types evaluated).relations }
  | .prop =>
    -- decide every point before walking any atom: an undecided point bails
    -- without a trace
    let mut holds := #[]
    let mut proofs := #[]
    for pt in points do
      let some (yes, proof?) ← decideProp? (mkAppN fn (pick columns pt)) | return false
      if yes then holds := holds.push pt
      if let some proof := proof? then proofs := proofs.push proof
    modify fun s => { s.addRelation relName types relationId with
      tableProofs := s.tableProofs ++ proofs }
    -- walk only elements a true tuple names; the two-pass reference prunes
    -- orphans
    let mut ids := columns.map (·.map fun _ => (none : Option String))
    for pt in holds do
      for col in [:pt.size] do
        let i := pt[col]!
        if ids[col]![i]!.isNone then
          let id ← recurse columns[col]![i]!
          ids := ids.set! col (ids[col]!.set! i (some id))
    let positive := holds.map fun pt => (pick ids pt).map Option.get!
    modify fun s => { s with relations :=
      (s.toGraph.writePredicateTable ownerId ownerSig relName types positive).relations }
  modify fun s => { s with tables := s.tables.insert (ownerId, relationId) (plan.arity, plan.kind) }
  return true

/-! ### Instance-evaluated leaf labels

A closed leaf whose type declares `Repr` reads as its evaluated value rather
than its spelling. Labels only — a non-injective `Repr` feeding identity would
merge distinct atoms. -/

private meta unsafe def evalFormatUnsafe (e : Expr) : MetaM Std.Format :=
  Meta.evalExpr Std.Format (mkConst ``Std.Format) e

/-- Evaluate a closed `Std.Format`-valued expression (leaf labels via `Repr`). -/
@[implemented_by evalFormatUnsafe]
private meta opaque evalFormat (e : Expr) : MetaM Std.Format

/-- The `Repr` instance for the (whnf'd) type, synthesized at most once per
    walk per type. -/
private meta def getReprInst? (tyKey : Expr) : StateT WalkState MetaM (Option Expr) := do
  if let some cached := (← get).reprInstCache[(⟨tyKey⟩ : ExprStructEq)]? then
    return cached
  let inst? ← try
      synthInstance? (← mkAppM ``Repr #[tyKey])
    catch _ => pure none
  modify fun s => { s with reprInstCache := s.reprInstCache.insert ⟨tyKey⟩ inst? }
  return inst?

/-- Whether the term reaches a constant with no runtime value. Compiling one
    yields its type's default instead of failing, so `0` would be reported for
    an `opaque n : Nat` as confidently as for a real zero. `@[irreducible]` is
    not this: it has a body, and evaluating it is the point. -/
private meta def hasValuelessConst (e : Expr) : MetaM Bool := do
  let env ← getEnv
  return e.getUsedConstants.any fun n =>
    match env.find? n with
    | some (.opaqueInfo _) | some (.axiomInfo _) => true
    | _ => false

/-- Label for a leaf atom: `repr` evaluated when the term is closed and its
    type declares it, otherwise the pretty-printed expression. A failure is not
    memoized against the type -- the causes that survive the guard above
    (`extern` with no Lean body, `quot`) belong to the term, so poisoning the
    type would make an unrelated leaf's label depend on walk order. -/
private meta def leafLabel (e tyKey : Expr) : StateT WalkState MetaM String := do
  if isClosedValue e && !(← hasValuelessConst e) then
    if let some inst ← getReprInst? tyKey then
      try
        let fmt ← evalFormat (← mkAppOptM ``repr #[none, some inst, some e])
        return fmt.pretty
      catch _ =>
        pure ()
  ppLabel e

/-- Adapt deferred expression-field exposure to the common structural traversal. Keeping exposure
deferred preserves proof filtering, function tabulation, and child type inspection in walk order. -/
private meta def emitStructure (recurse : Expr → StateT WalkState MetaM String)
    (atomId type : String) (head : RelationalizerCore.Head)
    (fields : List (StateT WalkState MetaM (Option (String × Expr))))
    (label : String := head.label) : StateT WalkState MetaM Unit :=
  let atom : JsonAtom := { id := atomId, type, label }
  RelationalizerCore.emitStructure
    (fun atom => modify fun state =>
      let graph := state.toGraph.addStructuralAtom atom head
      { state with atoms := graph.atoms, relations := graph.relations }) atom <|
    RelationalizerCore.visitFields id
      (fun child => return ⟨← recurse child⟩)
      (fun child => return ⟨← columnSig atom.type child⟩)
      (fun name owner ownerType child childType =>
        modify fun state => state.addField name owner ownerType child childType)
      atom.id atom.type fields

/-- Emit the atom for `e` (already whnf'd; id already allocated) and walk its
    children through `recurse` — the display dispatch shared by the fused
    walker and the two-pass reference. `recurse` closes over the child walk
    context (ambient mode, unfold-guard ancestors). -/
private meta def emitNode (cfg : WalkConfig) (recurse : Expr → StateT WalkState MetaM String)
    (e ty tyKey : Expr) (origName : Option Name) (atomId : String)
    (forceFunctionGraph : Bool := false) :
    StateT WalkState MetaM Unit := do
  if forceFunctionGraph then
    let typeName ← sigOfType ty
    unless ← emitFunctionGraph? { cfg with functionGraphs := true } recurse e typeName atomId do
      let label ← leafLabel e tyKey
      modify fun s => s.addAtom { id := atomId, type := typeName, label := label }
    return
  match e with
  | .lit (.natVal n) =>
    emitStructure recurse atomId "Nat" (.literal (toString n)) []

  | .lit (.strVal str) =>
    emitStructure recurse atomId "String" (.literal s!"\"{str}\"") []

  | .lam binderName _ _ _ => do
    let typeName ← sigOfType ty
    let label := match origName with
      | some n => shortName n
      | none => s!"λ {binderName}"
    modify fun s => s.addAtom { id := atomId, type := typeName, label := label }
    -- No owning field here, so the function itself is column 0.
    let _ ← tabulate? cfg recurse "maps" typeName atomId e

  | _ => do
    let typeName ← sigOfType ty

    match e.getAppFn with
    | .const fnName _ => do
      let env ← getEnv
      if let some (.ctorInfo ci) := env.find? fnName then
        let args := e.getAppArgs
        -- A partial application is still a function. It has no constructor membership.
        if args.size != ci.numParams + ci.numFields then
          let label ← leafLabel e tyKey
          modify fun s => s.addAtom { id := atomId, type := typeName, label }
          return
        let ctorShortName := shortName fnName
        let binderNames := ctorDataBinderNames ci
        let dataArgs := args.extract ci.numParams args.size
        emitStructure recurse atomId typeName (.ctor ctorShortName fnName.toString) <|
          dataArgs.toList.zipIdx.map fun (arg, i) => do
            let isProof ← if cfg.filterProofs then isProofArg arg else pure false
            if isProof then return none
            let fieldName := fieldRelName ctorShortName binderNames i
            if ← tabulate? cfg recurse fieldName typeName atomId arg then return none
            return some (fieldName, arg)
      -- stuck match (iota can't fire on a hole/hypothesis discriminant):
      -- ternary scrutinee edges; motive and alternatives are plumbing
      else if let some minfo := getMatcherInfoCore? env fnName then
        let args := e.getAppArgs
        if args.size == minfo.arity then
          modify fun s => s.addAtom { id := atomId, type := typeName, label := "match" }
          for i in [:minfo.numDiscrs] do
            let discr := args[minfo.getFirstDiscrPos + i]!
            let isProof ← if cfg.filterProofs then isProofArg discr else pure false
            unless isProof do
              let posId ← recurse (mkRawNatLit i)
              let childId ← recurse discr
              let types := #[typeName, "Nat", ← columnSig typeName discr]
              modify fun s => s.addTuple "scrutinee" types
                { atoms := #[atomId, posId, childId], types := types }
        else
          -- partially/over-applied matcher: generic leaf
          let label ← ppLabel e
          modify fun s => s.addAtom { id := atomId, type := typeName, label := label }
      -- Is it a structure projection?
      else if let some tyConst := (← typeHead? ty).filter (isStructure env) then
        let fields := getStructureFields env tyConst
        let ctor := (← getConstInfoInduct tyConst).ctors.head!
        -- The constructor consists of the projections, even when the expression
        -- producing this structure is opaque. Structure eta identifies the two.
        if cfg.recordSelectorTerms then
          if let some value ← etaStructExpand? e then
            modify fun s => { s with provenance := s.provenance.insert atomId value }
        emitStructure recurse atomId typeName (.ctor (shortName ctor) ctor.toString)
          (label := typeName) <|
          fields.toList.map fun fieldName => do
            let proj ← Meta.mkProjection e fieldName
            let isProof ← if cfg.filterProofs then isProofArg proj else pure false
            if isProof then return none
            let projReduced ← Meta.whnf proj
            let fn := fieldName.toString (escape := false)
            if ← tabulate? cfg recurse fn typeName atomId projReduced then return none
            return some (fn, projReduced)
      else do
        unless ← emitFunctionGraph? cfg recurse e typeName atomId do
          -- Generic function application or unknown — leaf atom
          let label ← leafLabel e tyKey
          modify fun s => s.addAtom { id := atomId, type := typeName, label := label }
    | _ => do
      unless ← emitFunctionGraph? cfg recurse e typeName atomId do
        -- Not a named application — leaf atom
        let label ← leafLabel e tyKey
        modify fun s => s.addAtom { id := atomId, type := typeName, label := label }

private meta def withSelectorTerm (cfg : WalkConfig) (term : Expr)
    (walk : StateT WalkState MetaM String) : StateT WalkState MetaM String := do
  let atomId ← walk
  if cfg.recordSelectorTerms then
    modify fun state => state.rememberSelectorTerm term atomId
  return atomId

/-- Returns the atom id for `e`. A repeated identity returns the existing atom
    without re-walking the subtree, so the first-walked occurrence is the drawn
    representative. -/
public meta partial def walkExpr (cfg : WalkConfig := {}) (eOrig : Expr)
    (ctx : WalkCtx := {}) : StateT WalkState MetaM String := withSelectorTerm cfg eOrig do
  let eOrig ← callForWalk cfg eOrig
  -- Before whnf unfolds it.
  let origName := eOrig.getAppFn.constName?
  let mode ← shiftForWrappers ctx.mode (← Meta.inferType eOrig)
  if let some id ← walkComputed? cfg eOrig
      (fun nested value => walkExpr nested value { ctx with mode }) then return id
  if let some id ← walkSymbolicResult? cfg eOrig then return id
  -- An observation is an input to relationalization, not a post-pass. Preserve
  -- the source spelling of named computations that depend on an observed
  -- application; only other expressions WHNF to expose data constructors.
  let sourceFunctionGraph := (← observedGraphSideCached? cfg eOrig).isSome
  if let some id ← walkSymbolicArithmetic? cfg eOrig sourceFunctionGraph
      (fun c => walkExpr cfg c { mode, ancestors := ctx.ancestors }) then return id
  let sourceFunctionGraph := sourceFunctionGraph || (← keepsSymbolicCall cfg eOrig)
  let e ← if sourceFunctionGraph then pure eOrig else whnfForWalk cfg eOrig
  if let some (_, ancestorId) := ctx.ancestors.find? (fun (a, _) => a.equal e) then
    return ancestorId
  let ty ← Meta.inferType e
  if let some id ← holeAtom? cfg (fun c => walkExpr cfg c { mode, ancestors := ctx.ancestors })
      e ty then
    -- A projection may be the first occurrence of a local. Interpret the
    -- atom by that local before recording the source expression as an alias.
    if cfg.recordSelectorTerms && !eOrig.equal e then
      modify (·.rememberSelectorTerm e id)
    rememberObservationTerm (cfg.recordTerms || !cfg.observations.isEmpty) e id
    return id
  let tyKey ← Meta.whnf ty
  let isFunctionGraph := sourceFunctionGraph ||
    (cfg.functionGraphs && (← graphSide? e).isSome)
  unless isFunctionGraph do
    if let some id ← customDispatch? eOrig e tyKey
        (fun guardId c =>
          walkExpr cfg c { mode, ancestors := ctx.ancestors.push (e, guardId) }) then
      rememberObservationTerm (cfg.recordTerms || !cfg.observations.isEmpty) e id
      return id
  -- Context mode also seeds this table with witness terms that are not named
  -- function applications, so its lookup remains broader than the identity
  -- rule for genuine graph points.
  if cfg.functionGraphs || sourceFunctionGraph then
    if let some id := (← get).applicationAtoms[(⟨e⟩ : ExprStructEq)]? then
      rememberObservationTerm (cfg.recordTerms || !cfg.observations.isEmpty) e id
      return id
  let symbolicKey? ← symbolicValueKey? cfg mode e tyKey
  if let some key := symbolicKey? then
    if let some id := (← get).symbolicAtoms[(⟨key⟩ : ExprStructEq)]? then
      rememberObservationTerm (cfg.recordTerms || !cfg.observations.isEmpty) e id
      return id
  let verdict ←
    if !isFunctionGraph && mode == .declared && isClosedValue e then identityVerdict tyKey e
    else pure (.core .asWritten)
  let allocation ← internIdentity verdict
  if let .reused id := allocation then
    rememberObservationTerm (cfg.recordTerms || !cfg.observations.isEmpty) e id
    return id
  let .fresh atomId := allocation
    | unreachable!
  let s ← get
  set { s with
    provenance := s.provenance.insert atomId e
    observationTerms := if cfg.recordTerms || !cfg.observations.isEmpty then
      s.observationTerms.push (e, atomId) else s.observationTerms
    symbolicAtoms := match symbolicKey? with
      | some key => s.symbolicAtoms.insert ⟨key⟩ atomId
      | none => s.symbolicAtoms }
  -- Register before walking children, so a re-occurrence inside the subtree
  -- (sharing, or a quotient collapsing a child into its parent) resolves to
  -- this atom.
  if let .grouped _ := verdict then
    registerIdentity verdict e atomId
  emitNode cfg (fun c => walkExpr cfg c { mode, ancestors := ctx.ancestors.push (e, atomId) })
    e ty tyKey origName atomId sourceFunctionGraph
  return atomId

private meta def tupleStartsWith (tuple : JsonTuple) (initial : Array String) : Bool := Id.run do
  if tuple.atoms.size != initial.size + 1 then return false
  for index in [:initial.size] do
    if tuple.atoms[index]! != initial[index]! then return false
  return true

private meta def addApplication (cfg : WalkConfig) (source result : Expr)
    (arguments : Array Expr) (anchors : Array (Expr × String))
    (observed? : Option Nat) (shared? : Option String) :
    StateT WalkState MetaM Unit := do
  let some (relation, _) ← graphSide? source | return
  let mut atomIds := #[]
  let mut types := #[]
  for argument in arguments do
    let atomId ← match anchors.find? (fun (seen, _) => seen.equal argument) with
      | some (_, atomId) => pure atomId
      | none => walkExpr cfg argument
    atomIds := atomIds.push atomId
    types := types.push (← sigOfType (← inferType argument))
  let resultType := ← sigOfType (← inferType result)
  types := types.push resultType
  let relationId ← applicationRelationId source types true observed?
  let reducedResult := (← knownCallResult? cfg result).map Prod.snd |>.getD result
  let state ← get
  let mut knownResult? := shared? <|> state.applicationAtoms[(⟨result⟩ : ExprStructEq)]?
  if knownResult?.isNone then
    if let some stored := state.relations[relationId]? then
      if stored.types == types then
        for tuple in stored.tuples do
          if tupleStartsWith tuple atomIds then
            knownResult? := tuple.atoms.back?
            break
  let resultId ← match knownResult? with
    | some resultId => pure resultId
    | none =>
      if reducedResult.equal result then
        symbolicObservationResult cfg result
      -- An observed `Int` is shown as a number, not as `negSucc 0`. Data values
      -- of type `Int` still use the lossless constructor walk.
      else if let some value ← intLiteral? reducedResult then
        addSymbolicObservationAtom cfg reducedResult (toString value)
      else
        walkExpr cfg reducedResult
  modify fun state =>
    let applications := state.applicationAtoms
      |>.insert (⟨source⟩ : ExprStructEq) resultId
      |>.insert (⟨result⟩ : ExprStructEq) resultId
      |>.insert (⟨reducedResult⟩ : ExprStructEq) resultId
    { state with applicationAtoms := applications }
  atomIds := atomIds.push resultId
  if cfg.recordFactTargets then
    modify (·.rememberTuple source relationId atomIds)
  let state ← get
  if let some stored := state.relations[relationId]? then
    if stored.tuples.any (fun tuple => tuple.atoms == atomIds) then return
  modify fun state => state.addTuple relation types { atoms := atomIds, types } relationId

/-- Add one requested function application to an existing walk. `source`
    supplies the function name, while `result` and `arguments` may include
    refinements known by a caller. -/
public meta def addObservation (cfg : WalkConfig) (source result : Expr)
    (arguments : Array Expr) (anchors : Array (Expr × String)) (observed? : Option Nat := none) :
    StateT WalkState MetaM Unit :=
  addApplication cfg source result arguments anchors observed? none

/-- A second call can share a result without sharing its arguments. -/
public meta def addEqualCall (cfg : WalkConfig) (call : Expr) (id : String)
    (anchors : Array (Expr × String)) : StateT WalkState MetaM Unit := do
  if ← isNumericArithmetic call then return
  let some (_, args) ← equationCall? call | return
  addApplication cfg call call args anchors none (some id)

/-- Extend the current datum with each requested function's graph over the
    represented values of its domain type. The domain is snapshotted before
    adding any result atoms, so an observation whose codomain is also its
    domain cannot recursively expand the datum. -/
public meta def addActiveDomainObservations (cfg : WalkConfig)
    (observations : Array Expr) : StateT WalkState MetaM Unit := do
  let activeDomain := (← get).observationTerms.filter fun (value, _) =>
    cfg.observationDomain.all fun domain => domain.any fun original =>
      original.equal value ||
        (cfg.observationResults[(⟨original⟩ : ExprStructEq)]?).any (·.expr.equal value)
  for observation in observations do
    let some _ ← graphSide? observation | continue
    for (value, atomId) in activeDomain do
      let some (app, index) ← liftM <| instantiateObservationAt? observation value | continue
      addObservation cfg app app #[value] #[(value, atomId)] (some index)

/-- The production walk, retaining its root as well as selector/provenance metadata. Consumers
that certify reconstruction must check this exact datum, rather than running a second walk. -/
public meta def relationalizeRootedWithEvidence (e : Expr) (cfg : WalkConfig := {})
    (observations : Array Expr := #[]) :
    MetaM (RootedJsonDataInstance × Provenance × SelectorEvidence) :=
  withoutModifyingEnv do
    let mut observationAwareConfig := { cfg with observations, recordSelectorTerms := true }
    unless observations.isEmpty do
      let (_, discovery) ← (walkExpr observationAwareConfig e).run {}
      observationAwareConfig ← prepareObservations observationAwareConfig
        (discovery.observationTerms.map (·.1))
    let (root, state) ← StateT.run (s := {}) do
      let root ← walkExpr observationAwareConfig e
      let observationConfig := { observationAwareConfig with functionGraphs := true }
      addActiveDomainObservations observationConfig observations
      return root
    return (⟨root, state.toDataInstance⟩, state.provenance, {
      terms := state.selectorTerms
      meanings := state.meanings
      tables := state.tables
      usesCustom := !state.customSeen.isEmpty
      proofs := state.tableProofs ++
        observationAwareConfig.observationResults.toArray.filterMap (·.2.proof?) })

/-- Walk an expression and produce a complete data instance, keeping the
    subterm each atom was walked from (see `Provenance`).

    `withoutModifyingEnv` because the walk derives instances: persisting them
    would let two modules that draw the same third-party type mint the same
    instance name, and importing both would fail. -/
public meta def relationalizeWithEvidence (e : Expr) (cfg : WalkConfig := {})
    (observations : Array Expr := #[]) :
    MetaM (JsonDataInstance × Provenance × SelectorEvidence) := do
  let (rooted, provenance, evidence) ← relationalizeRootedWithEvidence e cfg observations
  return (rooted.data, provenance, evidence)

/-- Compatibility projection for callers that only need value provenance. -/
public meta def relationalizeWithProvenance (e : Expr) (cfg : WalkConfig := {})
    (observations : Array Expr := #[]) : MetaM (JsonDataInstance × Provenance) := do
  let (data, prov, _) ← relationalizeWithEvidence e cfg observations
  return (data, prov)

/-- Walk an expression and produce a complete data instance. -/
public meta def relationalize (e : Expr) (cfg : WalkConfig := {})
    (observations : Array Expr := #[]) : MetaM JsonDataInstance := do
  return (← relationalizeWithProvenance e cfg observations).1

/-- Walk an expression and preserve the distinguished atom returned for the input expression. -/
public meta def relationalizeRooted (e : Expr) (cfg : WalkConfig := {})
    (observations : Array Expr := #[]) : MetaM RootedJsonDataInstance := do
  return (← relationalizeRootedWithEvidence e cfg observations).1

/-! ## Two-pass reference implementation

The spec implemented literally, as the differential oracle `walkExpr` is tested
against. It shares `identityVerdict`, so only the fusion is under test. Not on
any hot path; it lives here so tests can import it. -/

private meta structure RefRecord where
  atomId : String
  expr : Expr
  tyKey : Expr
  mode : WalkMode
  /-- Function-graph points never participate in value-identity merging. -/
  functionGraph : Bool

public meta partial def referenceRelationalize (e : Expr) (cfg : WalkConfig := {}) :
    MetaM (String × JsonDataInstance) := do
  let records ← IO.mkRef (#[] : Array RefRecord)
  -- Pass 1: every subterm a fresh atom.
  let rec refWalk (cfg : WalkConfig) (eOrig : Expr) (ctx : WalkCtx) :
      StateT WalkState MetaM String := do
    let eOrig ← callForWalk cfg eOrig
    let origName := eOrig.getAppFn.constName?
    let mode ← shiftForWrappers ctx.mode (← Meta.inferType eOrig)
    if let some id ← walkComputed? cfg eOrig
        (fun nested value => refWalk nested value { ctx with mode }) then return id
    if let some id ← walkSymbolicResult? cfg eOrig then return id
    let sourceFunctionGraph := (← observedGraphSideCached? cfg eOrig).isSome
    if let some id ← walkSymbolicArithmetic? cfg eOrig sourceFunctionGraph
        (fun c => refWalk cfg c { mode, ancestors := ctx.ancestors }) then return id
    let sourceFunctionGraph := sourceFunctionGraph || (← keepsSymbolicCall cfg eOrig)
    let e ← if sourceFunctionGraph then pure eOrig else whnfForWalk cfg eOrig
    if let some (_, ancestorId) := ctx.ancestors.find? (fun (a, _) => a.equal e) then
      return ancestorId
    let ty ← Meta.inferType e
    if let some id ← holeAtom? cfg (fun c => refWalk cfg c { mode, ancestors := ctx.ancestors })
        e ty then
      return id
    let tyKey ← Meta.whnf ty
    let isFunctionGraph := sourceFunctionGraph ||
      (cfg.functionGraphs && (← graphSide? e).isSome)
    unless isFunctionGraph do
      if let some id ← customDispatch? eOrig e tyKey
          (fun guardId c =>
            refWalk cfg c { mode, ancestors := ctx.ancestors.push (e, guardId) }) then
        return id
    if cfg.functionGraphs || sourceFunctionGraph then
      if let some id := (← get).applicationAtoms[(⟨e⟩ : ExprStructEq)]? then
        return id
    let symbolicKey? ← symbolicValueKey? cfg mode e tyKey
    if let some key := symbolicKey? then
      if let some id := (← get).symbolicAtoms[(⟨key⟩ : ExprStructEq)]? then return id
    let s ← get
    let (atomId, s) := s.freshId
    set { s with symbolicAtoms := match symbolicKey? with
      | some key => s.symbolicAtoms.insert ⟨key⟩ atomId
      | none => s.symbolicAtoms }
    records.modify (·.push { atomId, expr := e, tyKey, mode, functionGraph := isFunctionGraph })
    emitNode cfg (fun c => refWalk cfg c { mode, ancestors := ctx.ancestors.push (e, atomId) })
      e ty tyKey origName atomId sourceFunctionGraph
    return atomId
  let (rootId, s) ← (refWalk cfg e {}).run {}
  -- Pass 2: group by (type, identity), first occurrence the representative.
  -- Runs in the pass-1 state so atom ids stay consistent; the identity tables
  -- are still empty, pass 1 never having consulted them.
  let recs ← records.get
  let (union, _) ← StateT.run (s := s) do
    let mut union : Std.HashMap String String := {}
    for rec in recs do
      if !rec.functionGraph && rec.mode == .declared && isClosedValue rec.expr then
        match ← identityVerdict rec.tyKey rec.expr with
        | .reuse id => union := union.insert rec.atomId id
        | .core identity =>
            if let some id := (← get).toEngine.find? identity then
              union := union.insert rec.atomId id
            else
              modify fun state =>
                state.withEngine (state.toEngine.register identity rec.atomId)
        | verdict@(.grouped _) => registerIdentity verdict rec.expr rec.atomId
    pure union
  let mapId := fun a => union.getD a a
  let di := s.toDataInstance
  let root' := mapId rootId
  -- Drop the outgoing edges of merged-away occurrences (their subtrees are
  -- not re-walked by the fused walker), rewrite the remaining endpoints.
  let rels1 := di.relations.filterMap fun r =>
    let ts := r.tuples.filterMap fun t =>
      match t.atoms[0]? with
      | some src => if mapId src != src then none
                    else some { t with atoms := t.atoms.map mapId }
      | none => some t
    -- drop relations the merge emptied, not ones born empty
    if ts.isEmpty && !r.tuples.isEmpty then none else some { r with tuples := ts }
  -- Collect atoms orphaned by the merge: keep the relational component of the
  -- root. Constructor tuples place their owner first, while function graphs
  -- place their result last, so reachability is over tuples as undirected
  -- hyperedges rather than assuming column zero is always the rootward end.
  -- A deliberately-disconnected atom a custom relationalizer might emit is
  -- still dropped here; the oracle does not cover that corner.
  let reach ← do
    let mut reach : Std.HashSet String := ({} : Std.HashSet String).insert root'
    let mut changed := true
    while changed do
      changed := false
      for r in rels1 do
        for t in r.tuples do
          if t.atoms.any reach.contains then
            for a in t.atoms do
              unless reach.contains a do
                reach := reach.insert a
                changed := true
    pure reach
  let atoms' := di.atoms.filter fun a => mapId a.id == a.id && reach.contains a.id
  let rels' := rels1.filterMap fun r =>
    let ts := r.tuples.filter fun t => (t.atoms[0]?.map reach.contains).getD true
    if ts.isEmpty && !r.tuples.isEmpty then none else some { r with tuples := ts }
  return (root', { atoms := atoms', relations := rels' })

end SpytialLean
