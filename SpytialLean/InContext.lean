module

public meta import SpytialLean.Context
public meta import SpytialLean.Relationalizer
public meta import SpytialLean.ReifyCore
public meta import SpytialLean.PredicateObservation
public meta import SpytialLean.SelectorElab

namespace SpytialLean

open Lean Meta

public section

/-!
# Inspecting terms in context

Context preparation retains Lean proofs and shared witness terms in their original scope.
This module selects the evidence relevant to the represented values, then interprets supported
proof types as relations, equalities as structural refinements, and requested observations as
computations or focused proof obligations. The same path serves function and theorem inspections.
-/

private meta def negated? : Expr → Option Expr
  | .app (.const ``Not _) p | .forallE _ p (.const ``False _) _ => some p
  | _ => none

/-- The relation and data arguments of a proposition that contributes a tuple.
    `application` retains the parameters that do not appear as columns. -/
public meta structure PropTupleShape where
  relation : String
  application : Expr
  arguments : Array Expr

public meta def PropTupleShape.head (s : PropTupleShape) : Expr := s.application.getAppFn

/-- The positive relation represented by a known proposition. Equations with a
    named application become function-graph tuples. Negative and disjunctive
    knowledge does not produce an unconditional tuple. -/
public meta def propTupleShape? (proposition : Expr) : MetaM (Option PropTupleShape) := do
  unless ← isProp proposition do return none
  if proposition.isAppOfArity ``Or 2 then return none
  if let some (_, domain, result) := proposition.eq? then
    -- A numeral in a retained equality is a value, including at a dependent index.
    let side := fun (e : Expr) => if e.isAppOf ``OfNat.ofNat then pure none else graphSide? e
    if let some (name, args) ← side domain then
      return some { relation := name, application := domain, arguments := args.push result }
    if let some (name, args) ← side result then
      return some { relation := name, application := result, arguments := args.push domain }
  if (negated? proposition).isSome then return none
  let some name ← propRelName? proposition.getAppFn | return none
  let args ← dataArgsOf proposition
  if args.isEmpty then return none
  return some { relation := name, application := proposition, arguments := args }

/-- An equality that supplies visible structure for a local variable. An
    equation involving a named application remains a relation instead. -/
private meta def refinementOf? (proposition : Expr) : MetaM (Option (FVarId × Expr)) := do
  let some (_, lhs, rhs) := proposition.eq? | return none
  let pick (id : FVarId) (other : Expr) : MetaM (Option (FVarId × Expr)) := do
    -- Numeral notation can survive simp as an OfNat application. Reduce the actual
    -- instance so a concrete numeral refines the root just like a raw literal.
    let other ← if other.isAppOfArity ``OfNat.ofNat 3 then whnf other else pure other
    if other.containsFVar id then return none
    if (← graphSide? other).isSome then return none
    return some (id, other)
  match lhs, rhs with
  | .fvar id, _ => pick id rhs
  | _, .fvar id => pick id lhs
  | _, _ => return none

/-- Local definitions determine a variable even when no proposition states an
    equality. -/
private meta def definitionalRefinements : MetaM (Array (FVarId × Expr)) := do
  let mut refinements := #[]
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail then continue
    if let some value := declaration.value? then
      let value ← instantiateMVars value
      unless value.containsFVar declaration.fvarId do
        refinements := refinements.push (declaration.fvarId, value)
  return refinements

/-- Primitive values keep their informative value labels (`3`, `true`, ...)
    when a refinement determines them. Names instead label structured values,
    whose constructor label describes shape rather than contextual identity. -/
private meta def primitiveLabelTypes : List Name :=
  [``Nat, ``String, ``Bool, ``Char, ``Int, ``Float, ``UInt8, ``UInt16,
    ``UInt32, ``UInt64, ``USize]

private meta def isPrimitiveLabelType (ty : Expr) : MetaM Bool := do
  return (← typeHead? ty).any primitiveLabelTypes.contains

/-- Substitute known variable refinements through a compound relation
    endpoint, allowing projections such as `t.left` to reach the atom already
    used for the corresponding constructor field. -/
private meta partial def reduceKnown (refinements : Std.HashMap FVarId Expr)
    (fuel : Nat) (expression : Expr) (observations : Array Expr := #[]) : MetaM Expr := do
  let replaced := expression.replace fun subexpression =>
    match subexpression with
    | .fvar id => refinements[id]?
    | _ => none
  if replaced.equal expression then return expression
  if fuel == 0 then return replaced
  let reduced ← if (← observedGraphSide? { observations } replaced).isSome then
    pure replaced else whnf replaced
  if reduced.isFVar || reduced.isMVar then return reduced
  reduceKnown refinements (fuel - 1) reduced observations

/-- Substitute known local values without reducing the surrounding program,
    retaining a Lean expression for selectors and contextual relevance. -/
private meta partial def substituteKnown (refinements : Std.HashMap FVarId Expr)
    (fuel : Nat) (expression : Expr) : Expr :=
  let replaced := expression.replace fun subexpression =>
    match subexpression with
    | .fvar id => refinements[id]?
    | _ => none
  if replaced.equal expression || fuel == 0 then replaced
  else substituteKnown refinements (fuel - 1) replaced

/-- Find the atom reached by a refined local even when context preparation substituted the
    local before the relational walk saw it. -/
private meta def atomForRefinedLocal? (fvarId : FVarId)
    (refinements : Std.HashMap FVarId Expr) (state : WalkState) : MetaM (Option String) := do
  if let some atomId := state.fvarAtoms[fvarId]? then return some atomId
  let some value := refinements[fvarId]? | return none
  let value ← whnf (substituteKnown refinements 8 value)
  for (term, atomId) in state.selectorTerms do
    let term ← whnf (substituteKnown refinements 8 term)
    if term.equal value then return some atomId
  for (atomId, representative) in state.provenance do
    let representative ← whnf (substituteKnown refinements 8 representative)
    if representative.equal value then return some atomId
  return none

/-- Prefer user-written local names for represented values refined by the
    context. Concrete primitive values keep informative labels such as `3`,
    while a name may replace a generated symbolic primitive label. Later
    declarations are nearer the inspection site and win when several aliases
    denote one atom; the explicitly inspected root wins over every other alias.
    Atom ids, relations, and provenance are unchanged. -/
private meta def labelRefinedLocals (selected : Expr) (rootId : String)
    (refinements : Std.HashMap FVarId Expr) (state : WalkState) : MetaM WalkState := do
  let mut labels : Std.HashMap String (String × Expr) := {}
  let mut generatedRenames : Std.HashMap String String := {}
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail || !refinements.contains declaration.fvarId then
      continue
    let userName := declaration.userName
    if userName.isAnonymous || userName.hasMacroScopes then continue
    if let some atomId ← atomForRefinedLocal? declaration.fvarId refinements state then
      if ← isPrimitiveLabelType declaration.type then
        unless state.generatedAtoms.contains atomId do continue
        let some atom := state.atoms.find? (·.id == atomId) | continue
        -- Only placeholder tokens stand for other atoms in generated expressions.
        if state.generatedLabels.contains atom.label then
          generatedRenames := generatedRenames.insert atom.label (toString userName)
      labels := labels.insert atomId (toString userName, declaration.toExpr)
  if let .fvar fvarId := selected then
    let declaration ← fvarId.getDecl
    if !declaration.isImplementationDetail && !(← isPrimitiveLabelType declaration.type) then
      let userName := declaration.userName
      if !userName.isAnonymous && !userName.hasMacroScopes then
        labels := labels.insert rootId (toString userName, selected)
  -- For a bare local, interpret the atom by the variable we actually name.
  -- All uses of the atom will have to check with this choice of representative.
  let locals := labels.toArray.filterMap fun (id, _, term) => do
    guard ((← state.selectorTermIndex[id]?)[0]?.any (·.isFVar))
    return (term, id)
  let selectorTerms := locals ++ state.selectorTerms.filter (!locals.contains ·)
  return { state with selectorTerms, atoms := state.atoms.map fun atom =>
    match labels[atom.id]? with
    | some (label, _) => { atom with label }
    | none =>
      if !state.generatedAtoms.contains atom.id then atom else
        let label := generatedRenames.toArray.foldl
          (fun text (token, name) => text.replace token name) atom.label
        { atom with label } }

private meta def contextArgument (cfg : WalkConfig) (argument : Expr) :
    MetaM Expr :=
  if argument.isFVar || argument.isMVar then pure argument
  else reduceKnown cfg.refinements 8 argument cfg.observations

/-- Recover the proposition in the vocabulary in which its proof was built.
    Preparation normalizes propositions for matching; a consumer should still call
    `x < y` by its source relation `lt`, rather than exposing its reduction to
    `Nat.le (Nat.succ x) y`. -/
private meta def displayedProposition (fact : Expr) : MetaM Expr :=
  do instantiateMVars (← inferType fact)

/-- Recover the user-written binder from the existential proof consumed by a
    witness's `Classical.choose`, when that binder survived elaboration. -/
private meta def witnessBinderName? (term : Expr) : MetaM (Option String) := do
  let some proof := term.getAppArgs.back? | return none
  let proposition ← instantiateMVars (← inferType proof)
  unless proposition.isAppOfArity ``Exists 2 do return none
  let predicate := proposition.getAppArgs[1]!
  let .lam binderName _ _ _ := predicate | return none
  if binderName.isAnonymous || binderName.hasMacroScopes then return none
  return some (toString binderName)

/-- Allocate the shared unknowns before anything else walks. Registering each
    choice term in `applicationAtoms` makes all of its occurrences reuse the
    same atom rather than displaying `Classical.choose`. Prefer the source
    existential's binder; genuinely anonymous witnesses use a neutral name. -/
private meta def addWitnesses (context : InspectionContext) (recordObservationTerms : Bool) :
    StateT WalkState MetaM (Array (Expr × String)) := do
  let mut anchors := #[]
  for witness in context.witnesses do
    -- The walk reduces before its `applicationAtoms` lookup, so an occurrence
    -- inside the root is found under the reduced spelling.
    let reduced ← whnf witness
    let state ← get
    let binderName? ← witnessBinderName? witness
    let (label, state) ← match binderName? with
      | some binderName => pure (state.freshGeneratedLabel binderName)
      | none => pure state.freshAnonymousLabel
    let (atomId, state) := state.freshId
    let atom : JsonAtom := {
      id := atomId
      type := ← sigOfType (← inferType witness)
      label
    }
    set <| ({ state.addAtom atom with
      applicationAtoms :=
        (state.applicationAtoms.insert ⟨witness⟩ atomId).insert ⟨reduced⟩ atomId
      generatedAtoms := state.generatedAtoms.insert atomId
      observationTerms := if recordObservationTerms then
        state.observationTerms.push (witness, atomId)
      else state.observationTerms }).rememberSelectorTerm witness atomId
    anchors := anchors.push (witness, atomId)
  return anchors

/-- Emit one known proposition while reusing atoms already allocated for the
    root, shared witnesses, and repeated relation endpoints. -/
private meta def walkFact (cfg : WalkConfig)
    (fact : Expr) (initialAnchors : Array (Expr × String)) :
    StateT WalkState MetaM (Array (Expr × String)) := do
  let proposition ← displayedProposition fact
  let some shape ← propTupleShape? proposition
    | return initialAnchors
  let relation := shape.relation
  let rawArguments := shape.arguments
  let rawTypes ← rawArguments.mapM fun argument => do
    sigOfType (← inferType argument)
  let relationId ← applicationRelationId shape.application rawTypes
    (!shape.application.equal proposition)
  -- A checked equation about an observed application names the same output as its
  -- observation. Reuse that result by source expression, rather than walking an
  -- equivalent RHS (e.g. `h + 1` reduced to `Nat.succ h`) into a second value.
  let observedResult? ← do
    if !cfg.observations.any (fun o => o.getAppFn.equal shape.head) then
      pure none
    else
      let some _ := proposition.eq? | pure none
      let source ← contextArgument cfg shape.application
      pure (← get).applicationAtoms[(⟨source⟩ : ExprStructEq)]?
  let mut anchors := initialAnchors
  let mut atomIds := #[]
  let mut types := #[]
  for rawArgument in rawArguments do
    let argument ← contextArgument cfg rawArgument
    let mut atomId? := if atomIds.size + 1 == rawArguments.size then observedResult? else none
    for (seen, atomId) in anchors do
      if atomId?.isNone && seen.equal argument then
        atomId? := some atomId
        break
    -- Root and earlier fact walks record every visited subterm, not just their
    -- explicit anchors. A fact about one of those subterms reuses the drawn atom.
    if atomId?.isNone then
      for (seen, atomId) in (← get).selectorTerms do
        if seen.equal argument then
          atomId? := some atomId
          break
    let atomId ← match atomId? with
      | some atomId => pure atomId
      | none => do
        let atomId ← walkExpr cfg argument
        anchors := anchors.push (argument, atomId)
        pure atomId
    atomIds := atomIds.push atomId
    types := types.push rawTypes[types.size]!
    -- Keep the source term even if a proved equality refined this endpoint.
    modify fun state => state.rememberSelectorTerm rawArgument atomId
  -- An observation may already have emitted the graph point established by
  -- this equation. Relations contain tuples, not one copy per justification.
  unless ((← get).relations[relationId]?).any (fun stored =>
      stored.tuples.any (·.atoms == atomIds)) do
    modify fun state => state.addTuple relation types { atoms := atomIds, types } relationId
  if cfg.recordFactTargets then
    modify (·.rememberTuple proposition relationId atomIds)
  return anchors

private meta def contextWalkConfig (context : InspectionContext) (baseConfig : WalkConfig)
    (observations : Array Expr) : MetaM WalkConfig := do
  let mut refinements := baseConfig.refinements
  for (variableId, value) in ← definitionalRefinements do
    unless refinements.contains variableId do
      refinements := refinements.insert variableId value
  let mut terms := collectFVars {} context.root
  for fact in context.proofs do
    let p ← displayedProposition fact
    terms := collectFVars terms p
    if let some (variableId, value) ← refinementOf? p then
      unless refinements.contains variableId do
        refinements := refinements.insert variableId value
  -- Keep an index and its equality when a represented term's type depends on it.
  -- Substituting the index alone would leave that term at the old type.
  unless refinements.isEmpty do
    let mut indices : CollectFVars.State := {}
    for id in terms.fvarIds do
      indices := collectFVars indices (← id.getDecl).type
    for index in (← indices.addDependencies).fvarIds do
      if (← index.getDecl).value?.isNone then refinements := refinements.erase index
  let candidateRefinements := refinements
  for (variableId, _) in candidateRefinements.toArray do
    if refinementIsCyclic candidateRefinements variableId then
      refinements := refinements.erase variableId
  return { baseConfig with
    refinements := refinements
    functionGraphs := true
    observations := observations
    shareSymbolicValues := true }

public meta structure FactTargets where
  atoms : Array String := #[]
  tuples : Array InspectionTuple := #[]
  deriving ToJson, Inhabited

/-- Link a retained proposition and the data it mentions to this walk. In
    particular, a disjunct or a negated predicate can mention an atom without
    justifying the corresponding positive edge. -/
private meta partial def targetsForFact (proposition : Expr) (state : WalkState)
    (terms : ExprStructMap (Array String)) (cfg : WalkConfig) : MetaM FactTargets := do
  let rec visit (e : Expr) (top : Bool) : StateT FactTargets MetaM Unit := do
    unless e.hasLooseBVars do
      let ty ← inferType e
      let prop ← isProp e
      if !prop && ((← isProofArg e) || (← isClass? ty).isSome) then return
      if top || !prop then
        let mut tuples := state.termTuples.getD ⟨e⟩ #[]
        if !prop && tuples.isEmpty && e.isApp && e.hasFVar then
          tuples := state.termTuples.getD ⟨← contextArgument cfg e⟩ #[]
        let mut atoms := terms.getD ⟨e⟩ #[]
        if atoms.isEmpty && e.isFVar then
          if let some id ← atomForRefinedLocal? e.fvarId! cfg.refinements state then
            atoms := #[id]
        modify fun found => {
          atoms := (atoms ++ tuples.flatMap (·.atoms)).foldl
            (fun acc id => if acc.contains id then acc else acc.push id) found.atoms
          tuples := tuples.foldl (fun acc t => if acc.contains t then acc else acc.push t) found.tuples }
        -- A represented data value is already a precise target. Its constructor
        -- children or witness proof are not separate premises of this fact.
        if !prop && (!atoms.isEmpty || !tuples.isEmpty) then return
    match e with
    | .forallE _ domain body _ | .lam _ domain body _ => visit domain false; visit body false
    | .letE _ _ value body _ => visit value false; visit body false
    | .mdata _ body | .proj _ _ body => visit body false
    | _ => for arg in e.getAppArgs do visit arg false
  return (← (visit proposition true).run {}).2

/-- Metadata shown alongside one context-informed inspection. -/
public meta structure InspectedValue where
  root : String
  term : String
  facts : Array String
  factTargets : Array FactTargets := #[]
  /-- Atoms whose rendered labels can contain generated placeholders. -/
  generatedAtoms : Array String := #[]
  /-- The allocated placeholder spellings, also used inside symbolic expressions. -/
  placeholders : Array String := #[]
  deriving ToJson, Inhabited

private meta def rootWalkAtomIds (root : String) (witnessIds : Array String)
    (data : JsonDataInstance) : Std.HashSet String := Id.run do
  -- Preallocated witnesses used by the root walk belong with the root's other
  -- terms. Unused witnesses are deferred so their observations follow the fact
  -- that introduced them, preserving the full datum's stable walk order.
  let mut used := (∅ : Std.HashSet String).insert root
  for relation in data.relations do
    for tuple in relation.tuples do
      for atom in tuple.atoms do used := used.insert atom
  return data.atoms.foldl (init := ∅) fun atoms atom =>
    if !witnessIds.contains atom.id || used.contains atom.id then atoms.insert atom.id
    else atoms

/-- Simplify observations, ask Lean only the focused questions exposed by
    remaining arithmetic blockers, and simplify again with every checked
    answer. The loop is local and bounded; unanswered questions remain
    symbolic. -/
private meta def prepareContextObservations (context : InspectionContext) (config : WalkConfig)
    (domain : Array Expr) : MetaM WalkConfig := do
  let contextProofs := context.proofs
  let queryEvidence ← preparePredicateEvidence { proofs := contextProofs }
  let mut prepared ← prepareObservations config domain contextProofs
  let mut answers : Array Expr := #[]
  let mut answered : Std.HashSet ExprStructEq := {}
  let mut attempted : Std.HashSet ExprStructEq := {}
  let mut warnedAboutBudget := false
  for _ in [:4] do
    let mut changed := false
    for question in ← observationQuestions prepared do
      if question.alternatives.any (fun goal => answered.contains ⟨goal⟩) then continue
      for goal in question.alternatives do
        if attempted.contains ⟨goal⟩ then continue
        attempted := attempted.insert ⟨goal⟩
        let attempt ← if let some proof ← provePredicate? queryEvidence goal then
          pure (ProofAttempt.proved proof)
        else proveArithmetic contextProofs goal
        match attempt with
        | .proved proof =>
            answers := answers.push proof
            answered := answered.insert ⟨goal⟩
            changed := true
            break
        | .notProved => pure ()
        | .truncated =>
            unless warnedAboutBudget do
              logWarning "spytial: an observation proof query exhausted its arithmetic budget; \
                leaving the affected computation symbolic"
              warnedAboutBudget := true
    unless changed do return prepared
    prepared ← prepareObservations
      { prepared with observationResults := {}, observationResiduals := {} }
      domain (contextProofs ++ answers)
  return prepared

/-- A local equation such as `height t = k + 1` gives the value of an unobserved
    numeric call. Every occurrence of the call is then drawn as that value, with
    the equation as its proof, instead of being unfolded into its definition. -/
private meta def addEquationResults (context : InspectionContext) (config : WalkConfig) :
    MetaM WalkConfig := do
  let mut results := config.observationResults
  for fact in context.proofs do
    let some (_, lhs, rhs) := (← displayedProposition fact).eq? | continue
    let (call, value, proof) ←
      if (← graphSide? lhs).isSome then pure (lhs, rhs, fact)
      else if (← graphSide? rhs).isSome then pure (rhs, lhs, ← mkEqSymm fact)
      else continue
    unless call.hasFVar || call.hasMVar do continue
    if results.contains ⟨call⟩ then continue
    if config.observations.any (·.getAppFn.equal call.getAppFn) then continue
    if (value.find? (·.equal call)).isSome then continue
    unless ← isPrimitiveLabelType (← inferType call) do continue
    results := results.insert ⟨call⟩ { expr := value, proof? := some proof }
  return { config with observationResults := results }

/-- Translate local evidence into Spytial's relational data. The proof types determine which
    relations and refinements can be displayed. Requested observations parameterize the
    expression walk and add their function graphs over every represented value
    of the observer's domain type.
    Alongside the data: the subterm
    behind each atom (see `Provenance`) and the datum a raw Lean selector's
    `Spytial.Sel` form receives — the root with its known refinements
    substituted, closed exactly when the context determines the value. -/
private meta def relationalizeContextInspection (context : InspectionContext)
    (baseConfig : WalkConfig := {}) (observations : Array Expr := #[])
    (selectedRoot? : Option Expr := none) :
    MetaM (JsonDataInstance × Provenance × Expr × InspectedValue × SelectorEvidence) :=
  withoutModifyingEnv <| withLCtx context.scope context.localInstances do
    -- Programmatic callers can construct the record. Validate their proof terms too;
    -- the record's type is not a replacement for checking evidence.
    for proof in context.proofs do
      discard <| checkInspectionProof (← inferType proof) proof
    let mut config ← contextWalkConfig context
      { baseConfig with recordSelectorTerms := true } observations
    let refinements := config.refinements
    let root ← if context.root.isFVar || context.root.isMVar then
      pure context.root
    else
      reduceKnown refinements 8 context.root observations
    unless observations.isEmpty do
      let (_, discovery) ← StateT.run (s := {}) do
        let mut anchors ← addWitnesses context true
        let rootId ← walkExpr config root
        anchors := anchors.push (root, rootId)
        for fact in context.proofs do
          if let some (variableId, value) ← refinementOf? (← displayedProposition fact) then
            if refinements[variableId]?.any (·.equal value) then continue
          anchors ← walkFact config fact anchors
      config ← prepareContextObservations context config (discovery.observationTerms.map (·.1))
    config ← addEquationResults context config
    config := { config with recordFactTargets := !context.proofs.isEmpty }
    let (rootId, state) ← StateT.run (s := {}) do
      -- Witnesses first: a witness can occur inside the refined root, and the
      -- walk reuses its atom only when it is already registered.
      let mut anchors ← addWitnesses context (!observations.isEmpty)
      let witnessIds := anchors.map (·.2)
      let rootId ← walkExpr config root
      modify fun state => state.rememberSelectorTerm context.root rootId
      unless anchors.any fun (expression, _) => expression.equal root do
        anchors := anchors.push (root, rootId)
      -- Emit root-walk observations before relations introduced by facts.
      let rootAtoms := rootWalkAtomIds rootId witnessIds (← get).toDataInstance
      let belongsToRootWalk := fun (entry : Expr × String) =>
        rootAtoms.contains entry.2
      let deferred := (← get).observationTerms.filter (!belongsToRootWalk ·)
      modify fun state => {
        state with observationTerms := state.observationTerms.filter belongsToRootWalk }
      addActiveDomainObservations config observations
      modify fun state => { state with observationTerms := state.observationTerms ++ deferred }
      for fact in context.proofs do
        if let some (variableId, value) ← refinementOf? (← displayedProposition fact) then
          if refinements[variableId]?.any (·.equal value) then continue
        anchors ← walkFact config fact anchors
      addActiveDomainObservations config observations
      return rootId
    let state ← labelRefinedLocals (selectedRoot?.getD context.root) rootId refinements state
    let propositions ← context.proofs.mapM displayedProposition
    let facts ← propositions.mapM fun p => return (← ppExpr p).pretty
    let factTargets ← if propositions.isEmpty then pure #[] else do
      let mut terms : ExprStructMap (Array String) := {}
      for (e, id) in state.selectorTerms do
        terms := terms.insert ⟨e⟩ ((terms.getD ⟨e⟩ #[]).push id)
      propositions.mapM fun p => targetsForFact p state terms config
    let generated := state.atoms.filter fun atom => state.generatedAtoms.contains atom.id
    let inspection : InspectedValue := {
      root := rootId, term := (← ppExpr context.root).pretty, facts, factTargets
      generatedAtoms := generated.map (·.id)
      placeholders := generated.filterMap fun atom =>
        if state.generatedLabels.contains atom.label then some atom.label else none }
    return (state.toDataInstance, state.provenance,
      substituteKnown refinements 8 context.root, inspection, {
        terms := state.selectorTerms
        meanings := state.meanings
        tables := state.tables
        usesCustom := !state.customSeen.isEmpty
        proofs := context.proofs ++ state.tableProofs ++
          config.observationResults.toArray.filterMap (·.2.proof?) })

/-- Translate context knowledge, preserving the original data/provenance API. -/
public meta def relationalizeContextWithProvenance (context : InspectionContext)
    (baseConfig : WalkConfig := {}) (observations : Array Expr := #[]) :
    MetaM (JsonDataInstance × Provenance × Expr) := do
  let (data, prov, datum, _, _) ← relationalizeContextInspection context baseConfig observations
  return (data, prov, datum)

/-- `relationalizeContextWithProvenance`, data only. -/
public meta def relationalizeContext (context : InspectionContext)
    (baseConfig : WalkConfig := {}) (observations : Array Expr := #[]) :
    MetaM JsonDataInstance :=
  return (← relationalizeContextWithProvenance context baseConfig observations).1

/-- The status Spytial needs in addition to a successful relational payload. -/
public meta structure ContextViewStatus where
  truncated : Bool := false
  contradiction? : Option Expr := none
  deriving Inhabited

public meta def ContextViewStatus.inconsistent (status : ContextViewStatus) : Bool :=
  status.contradiction?.isSome

/-- A prepared context together with its relational inspection. -/
public meta structure ContextView where
  context : InspectionContext
  data : JsonDataInstance
  /-- The subterm behind each atom, for raw Lean selectors. -/
  prov : Provenance
  /-- The value a raw Lean selector's `Spytial.Sel` form receives: the root
      with its known refinements substituted. -/
  datum : Expr
  inspection : InspectedValue
  /-- Terms and certified evidence interpreting the atoms in `data`. -/
  evidence : SelectorEvidence

/-- Local names and their definitions have one spelling for relevance
    matching. This does not unfold observed functions or change their proofs. -/
private meta def contextTerm (cfg : WalkConfig) (e : Expr) : MetaM Expr :=
  normalizeReferenceTerm (substituteKnown cfg.refinements 8 e)

/-- Symbolic data occurrences in a fact, excluding types, proof terms,
    instances, and function heads. Closed scalars such as `0` and `1` are not
    bridges between otherwise unrelated facts, unless explicitly selected. -/
private meta partial def contextualTerms (root : Expr) (args : Array Expr) :
    MetaM (Std.HashSet ExprStructEq) := do
  let rec visit (e : Expr) : StateT (Std.HashSet ExprStructEq) MetaM Unit := do
    unless e.hasLooseBVars do
      let ty ← inferType e
      if ty.isSort then
        unless ← isProp e do return
      else
        if ← isProofArg e then return
        if (← isClass? ty).isSome then return
        if e.hasFVar || e.hasMVar || e.equal root then
          let key : ExprStructEq := ⟨e⟩
          if (← get).contains key then return
          modify (·.insert key)
    match e with
    | .forallE _ domain body _ => visit domain; visit body
    | .mdata _ body => visit body
    | .proj _ _ body => visit body
    | _ => for argument in e.getAppArgs do visit argument
  let (_, terms) ← (args.forM visit).run {}
  return terms

/-- Whether `e` is a constructor-built value of a recursive inductive. Such a
    value contributes another instance of the selected representation's shape,
    rather than merely an opaque endpoint or scalar fact. -/
private meta def recursiveConstructorValue? (e : Expr) : MetaM (Option (Name × Expr)) := do
  let type ← inferType e
  if ← isPrimitiveLabelType type then return none
  let some typeName ← typeHead? type | return none
  let some shape ← TypeShape.ofInductive typeName | return none
  unless shape.ctors.any (fun ctor =>
      ctor.fields.any (fun field => field.typeHead == some typeName)) do
    return none
  let value ← whnf e
  let .const ctorName _ := value.getAppFn | return none
  unless shape.ctors.any (·.ctorName == ctorName) do return none
  return some (typeName, value)

/-- A root-only fact must not draw an alternate constructor-built recursive
    value when the selected representation already contains that recursive type.
    For example, after a rotation, `height (node B₁ r B₂) = k + 1` is about a
    subtree the result no longer contains; drawing it would add a node that the
    inspected value does not have. This holds for every named application, observed
    or not. Opaque endpoints remain admissible, as do facts wholly about
    represented subterms. -/
private meta partial def mentionsAlternateRecursiveValue (cfg : WalkConfig)
    (representedTerms : Std.HashSet ExprStructEq)
    (representedTypes : Std.HashSet Name)
    (expression : Expr) : MetaM Bool := do
  let expression ← contextTerm cfg expression
  -- A term that denotes a drawn value is about the inspected value, however it
  -- was computed: `rotateRight t` is the drawn root even though `t` is not.
  if representedTerms.contains ⟨expression⟩ then return false
  if let some (_, value) ← recursiveConstructorValue? expression then
    if representedTerms.contains ⟨value⟩ then return false
  -- An equation describes one value by two terms, so it adds no alternate value
  -- itself; the applications inside it are still checked below.
  let isEquation := expression.isAppOfArity ``Eq 3
  if let some (_, arguments) ← if isEquation then pure none else graphSide? expression then
    for argument in arguments do
      let argument ← contextTerm cfg argument
      unless representedTerms.contains ⟨argument⟩ do
        if let some (typeName, value) ← recursiveConstructorValue? argument then
          if !representedTerms.contains ⟨value⟩ && representedTypes.contains typeName then
            return true
  for argument in ← dataArgsOf expression do
    if ← mentionsAlternateRecursiveValue cfg representedTerms representedTypes argument then
      return true
  return false

meta section

/-- A fact in K, the terms it is about, and the terms we can follow from it. -/
structure FactTerms (K : Array Expr) where
  proof : {p // p ∈ K}
  subjects : Array ExprStructEq
  participants : Std.HashSet ExprStructEq

/-- The terms represented by v and the data occurrences of the available facts. -/
structure ContextTerms (K : Array Expr) where
  roots : Std.HashSet ExprStructEq
  facts : Array (FactTerms K)

/-- A finite chain starting at the inspected value or one of its parts. -/
inductive Relevant {K : Array Expr} (t : ContextTerms K) : FactTerms K → Prop where
  | direct {f} (mem : f ∈ t.facts) (root : ∃ x ∈ f.subjects, x ∈ t.roots) : Relevant t f
  | via {f g} (prev : Relevant t f) (mem : g ∈ t.facts)
      (shared : ∃ x ∈ g.subjects, x ∈ f.participants) : Relevant t g

/-- Follow each reachable fact once. Keep the original order for the datum. -/
private def relevantFacts {K : Array Expr} (t : ContextTerms K) :
    Array {f // Relevant t f} := Id.run do
  let mut found : Array (Option {f // Relevant t f}) := t.facts.attach.map fun ⟨f, mem⟩ =>
    if h : f.subjects.any t.roots.contains then
      some ⟨f, .direct mem (Array.any_eq_true'.mp h)⟩
    else none
  let mut queue := found.filterMap id
  let indexed := t.facts.attach.zipIdx
  for i in [:t.facts.size] do
    let some prev := queue[i]? | break
    for (⟨f, mem⟩, j) in indexed do
      if hj : j < found.size then
        if found[j].isSome then continue
        if h : f.subjects.any prev.val.participants.contains then
          let next : {f // Relevant t f} := ⟨f, .via prev.property mem (Array.any_eq_true'.mp h)⟩
          found := found.set j (some next)
          queue := queue.push next
  return found.filterMap id

/-- Compute the data terms used for relevance before replacing symbolic quantities by
their known values. A shared literal alone should not connect two facts. -/
def contextTerms (context : InspectionContext) (baseConfig : WalkConfig)
    (observations : Array Expr) : MetaM (ContextTerms context.proofs) := withoutModifyingEnv do
  let cfg ← contextWalkConfig context { baseConfig with recordTerms := true } observations
  let root ← normalizeReferenceTerm context.root
  let (_, state) ← StateT.run (s := {}) do
    -- Preallocate witness identities, but only occurrences visited from the
    -- root enter observationTerms. Unrelated witnesses are not seed anchors.
    let _ ← addWitnesses context false
    let _ ← walkExpr cfg root
    pure ()
  let mut anchors : Std.HashSet ExprStructEq := {}
  anchors := anchors.insert ⟨root⟩
  for (id, _) in state.fvarAtoms do anchors := anchors.insert ⟨mkFVar id⟩
  let mut representedTerms : Std.HashSet ExprStructEq := {}
  let mut representedTypes : Std.HashSet Name := {}
  for (term, _) in state.observationTerms do
    let term ← contextTerm cfg term
    representedTerms := representedTerms.insert ⟨term⟩
    if let some typeName ← typeHead? (← inferType term) then
      representedTypes := representedTypes.insert typeName
    if term.hasFVar || term.hasMVar then anchors := anchors.insert ⟨term⟩
  for (_, representative) in state.provenance do
    let representative ← contextTerm cfg representative
    representedTerms := representedTerms.insert ⟨representative⟩
    if let some typeName ← typeHead? (← inferType representative) then
      representedTypes := representedTypes.insert typeName
  representedTerms := representedTerms.insert ⟨← contextTerm cfg root⟩
  if let some typeName ← typeHead? (← inferType root) then
    representedTypes := representedTypes.insert typeName
  let mut facts := #[]
  for proof in context.proofs.attach do
    let p ← normalizeReferenceTerm (← displayedProposition proof.val)
    let shape ← refinementOf? p
    if shape.isNone &&
        (← mentionsAlternateRecursiveValue cfg representedTerms representedTypes p) then continue
    -- Negation preserves the participants of a relation. A disjunction or implication
    -- can be relevant evidence, but its separate claims do not connect their terms.
    let args ← dataArgsOf ((negated? p).getD p)
    let terms ← contextualTerms root (if args.isEmpty then #[p] else args)
    let mut subjects := terms.toArray
    -- Follow a field from its owner, a function from its arguments and a predicate
    -- from any participant. Sharing a result does not identify its source.
    if let some (id, value) := shape then
      subjects := #[⟨mkFVar id⟩, ⟨value⟩]
    else if let some (_, lhs, rhs) := p.eq? then
      let left := (← graphSide? lhs).isSome
      let right := (← graphSide? rhs).isSome
      if left != right then
        subjects := (← contextualTerms root #[if left then lhs else rhs]).toArray
    facts := facts.push { proof, subjects, participants := if args.isEmpty then {} else terms }
  return { roots := anchors, facts }

/-- Retain only the proofs used for the datum and their shared witnesses. -/
@[expose] def InspectionContext.withFacts (i : InspectionContext)
    (facts : Array (FactTerms i.proofs)) : InspectionContext :=
  { i with
    proofs := facts.map (·.proof.val)
    witnesses := i.witnesses.filter fun w =>
      (i.root.find? (·.equal w)).isSome || facts.any (·.participants.contains ⟨w⟩) }

/-- What the atoms and relation symbols stand for in Lean. An atom has one term
    throughout the instance. Reading a tuple is independent of the proof search. -/
structure Interpretation where
  term : String → Option Expr
  relations : RelationMeanings
  tables : FieldTables

@[expose] def ContextView.rooted (v : ContextView) : RootedJsonDataInstance :=
  ⟨v.inspection.root, v.data⟩

/-- Read literal values from the returned instance using the same decoders as
    `reify`. Other atoms can carry symbolic labels, including names of locals. -/
@[expose] def RootedJsonDataInstance.literal? (I : RootedJsonDataInstance) (a : JsonAtom) :
    Option Expr :=
  let d := { I with root := a.id }
  match a.type with
  | "Nat" => (reify (α := Nat) d).toOption.map mkRawNatLit
  | "String" => (reify (α := String) d).toOption.map mkStrLit
  | _ => none

/-- A bare variable must carry its actual local name. -/
@[expose] def JsonAtom.namesLocal (a : JsonAtom) (Γ : LocalContext) : Expr → Bool
  | .fvar id => (Γ.find? id).any fun d => a.label == hypLabel d.userName
  | _ => true

@[expose] def ContextView.interpretation (v : ContextView) : Interpretation where
  term id := v.prov[id]? <|> (v.evidence.terms.find? (·.2 == id)).map Prod.fst
  relations := v.evidence.meanings
  tables := v.evidence.tables

/-- The records that stand for named Lean applications. -/
@[expose] def Interpretation.named (ι : Interpretation) (I : RootedJsonDataInstance) :
    Array (JsonRelation × RelationDecl) :=
  I.data.relations.filterMap fun r => ι.relations[r.id]?.map (r, ·)

/-- Recover the type tags and selectors from Lean. Only the IDs are inputs. -/
def Interpretation.vocabulary (ι : Interpretation) (env : Environment) (Γ : LocalContext)
    (I : RootedJsonDataInstance) : MetaM (Array String × Array String) :=
  withEnv env <| withLCtx' Γ do
    let types ← I.data.atoms.mapM fun a => do
      let some t := ι.term a.id | throwError "spytial: unknown atom {a.id}"
      sigOfType (← inferType t)
    let names ← (ι.named I).mapM fun (_, decl) => decl.selector ι.relations
    return (types, names)

@[expose] def Interpretation.atom? (ι : Interpretation) (I : RootedJsonDataInstance) (id : String)
    (type? : Option String := none) : Option Expr := do
  let atom ← (I.data.atom id).toOption
  guard (type?.all (· == atom.type))
  ι.term id

@[expose] def Interpretation.equation? (env : Environment) (Γ : LocalContext)
    (x y : Expr) : Option Expr := do
  let α ← (Kernel.check env Γ x).toOption
  let sort ← (Kernel.check env Γ α).toOption
  let .sort u ← (Kernel.whnf env Γ sort).toOption | none
  return mkApp3 (mkConst ``Eq [u]) α x y

/-- Resolve the actual tuple in order. A missing endpoint invalidates the whole tuple. -/
@[expose] def Interpretation.columns? (ι : Interpretation) (I : RootedJsonDataInstance)
    (row : JsonTuple) : Option (Array Expr) := do
  guard (row.atoms.size == row.types.size)
  (row.atoms.zip row.types).mapM fun (id, ty) => ι.atom? I id (some ty)

/-- A predicate consumes all columns. The graph of a function reserves the last
    column for its result. Neither the proofs nor the target value choose the operation. -/
@[expose] def RelationDecl.apply? (decl : RelationDecl) (env : Environment) (Γ : LocalContext)
    (args : Array Expr) : Option Expr := do
  let mut app := decl.head
  let mut i := 0
  for arg in decl.arguments do
    match arg with
    | some fixed => app := mkApp app fixed
    | none =>
      app := mkApp app (← args[i]?)
      i := i + 1
  match decl.kind with
  | .prop => guard (args.size == i); return app
  | .data => guard (args.size == i + 1); Interpretation.equation? env Γ app (← args[i]?)

/-- Read a relation at the supplied terms. Named applications refer to their Lean
    declaration. Constructor and field names refer to the first term's constructor. -/
@[expose] def Interpretation.relationship? (ι : Interpretation) (env : Environment)
    (Γ : LocalContext) (r : JsonRelation) (row : JsonTuple) (args : Array Expr) : Option Expr := do
  if let some decl := ι.relations[r.id]? then
    guard (row.types == r.types && r.types == decl.types && r.id == (← decl.id? env Γ))
    return ← decl.apply? env Γ args
  let owner ← args[0]?
  let ownerId ← row.atoms[0]?
  let ty ← row.types[0]?
  let rest := args.extract 1 args.size
  -- Decide how to read the field before looking at its target. An ordinary
  -- field always asserts equality, even if its value is itself a predicate.
  let table := ι.tables[(ownerId, r.id)]?
  let fieldClaim := fun (field : Expr) => do
    let some (arity, kind) := table | do
      let #[child] := rest | none
      Interpretation.equation? env Γ field child
    guard (args.size == arity)
    match kind with
    | .prop => return mkAppN field rest
    | .data => Interpretation.equation? env Γ (mkAppN field rest.pop) (← rest.back?)
  if owner.isLambda && r.id == fieldRelationId ty "maps" then
    guard (r.name == "maps" && table.isSome)
    return ← fieldClaim owner
  let .const name us := owner.getAppFn | none
  if let some info := getMatcherInfoCore? env name then
    let #[.lit (.natVal i), child] := rest | none
    guard (r.id == "scrutinee" && r.name == "scrutinee" && i < info.numDiscrs)
    return ← Interpretation.equation? env Γ (← owner.getAppArgs[info.getFirstDiscrPos + i]?) child
  let some (.ctorInfo c) := env.find? name | none
  let fields := owner.getAppArgs
  guard (fields.size == c.numParams + c.numFields)
  if r.id == constructorRelationId name.toString && rest.isEmpty then
    guard (r.name == constructorRelationName ty (shortName name))
    return ← Interpretation.equation? env Γ owner (mkAppN (mkConst c.name us) fields)
  guard (r.id == fieldRelationId ty r.name)
  let names := ctorDataBinderNames c
  let i ← (Array.range c.numFields).find? (fun i => fieldRelName (shortName name) names i == r.name)
  fieldClaim (← fields[c.numParams + i]?)

def Interpretation.claims (ι : Interpretation) (env : Environment) (Γ : LocalContext)
    (subject : Expr) (I : RootedJsonDataInstance) : Array (Option Expr) :=
  #[ι.atom? I I.root >>= Interpretation.equation? env Γ subject] ++
    I.data.relations.flatMap fun r => r.tuples.map fun row =>
      ι.columns? I row >>= ι.relationship? env Γ r row

/-- A fact can mention a variable or a call where the datum shows its known value.
    Transport the proof across the equalities of the corresponding arguments. -/
private def proveClaim? (ev : PredicateEvidence) (q : Expr) : MetaM (Option Expr) := do
  if let some p ← provePredicate? ev q then return some p
  let expanded ← zetaReduce q
  unless expanded.equal q do
    if let some p ← provePredicate? ev expanded then return some p
  for (fact, proof) in ev.facts do
    unless fact.getAppFn.equal q.getAppFn && fact.getAppNumArgs == q.getAppNumArgs do continue
    let some p ← observing? (do
      let mut eq ← mkEqRefl fact.getAppFn
      for x in fact.getAppArgs, y in q.getAppArgs do
        let arg ← if ← isDefEq x y then mkEqRefl x else do
          let some h ← provePredicate? ev (← mkEq x y) | failure
          pure h
        eq ← mkCongr eq arg
      mkEqMP eq proof) | continue
    return some p
  -- Finite predicate tables may compute by a Decidable instance.
  unless q.hasFVar || q.hasMVar do return ← observing? (mkDecideProof q)
  return none

private def proveClaims (v : ContextView) (claims : Array (Option Expr)) :
    MetaM (ExprStructMap Expr) := withoutModifyingState <| withNewMCtxDepth do
  let mut proofs : ExprStructMap Expr := {}
  for p in v.evidence.proofs do
    proofs := proofs.insert ⟨← inferType p⟩ p
  let mut prepared := none
  for claim in claims do
    let some q := claim | throwError "spytial: could not interpret the root or a tuple in the datum"
    if proofs.contains ⟨q⟩ then continue
    if let some (_, x, y) := q.eq? then
      if ← isDefEq x y then
        proofs := proofs.insert ⟨q⟩ (← mkEqRefl x)
        continue
    let evidence ← match prepared with
      | some ev => pure ev
      | none => preparePredicateEvidence v.evidence
    prepared := some evidence
    let some p ← proveClaim? evidence q
      | throwError "spytial: cannot justify the reported fact {q}"
    proofs := proofs.insert ⟨q⟩ p
  return proofs

/-- Check universal closures in the original environment. A context variable becomes
    a parameter and a local definition stays a let. A `have` is a hypothesis. Its
    original proof may refer to declarations that the user has since cleared. -/
def ContextView.check (v : ContextView) (env : Environment) (Γ : LocalContext)
    (subject : Expr) : MetaM Unit := do
  let claims := v.interpretation.claims env Γ subject v.rooted
  let names ← v.interpretation.vocabulary env Γ v.rooted
  let proofs ← withLCtx Γ v.context.localInstances (proveClaims v claims)
  let xs := Γ.getFVars
  let valid := fun q => proofs[(⟨q⟩ : ExprStructEq)]?.any fun p =>
    let statement := Γ.mkForall xs q (generalizeNondepLet := true)
    let proof := Γ.mkLambda xs p (generalizeNondepLet := true)
    !proof.hasSorry && (Kernel.check env {} proof).toOption.any
      (Kernel.isDefEqGuarded env {} statement) && isProposition env {} statement
  let denotes := fun (a : JsonAtom) => (v.interpretation.atom? v.rooted a.id).any fun t =>
    let literal := v.rooted.literal? a
    !t.hasSorry && a.namesLocal Γ t && (Kernel.check env Γ t).toOption.isSome &&
      (!t.isLit || literal.isSome) && literal.all (Kernel.isDefEqGuarded env Γ t)
  let reported := (v.data.atoms.map (·.type), (v.interpretation.named v.rooted).map (·.1.name))
  if names == reported && v.data.atoms.all denotes && claims.all (·.any valid) then return ()
  else throw (.error .missing "spytial: the reported datum does not check")

/-- Build the datum from the supplied knowledge, including any requested observations. -/
def contextView (subject : Expr) (context : InspectionContext) (cfg : WalkConfig)
    (observations predicates : Array Expr) : MetaM ContextView := do
  let (data, prov, datum, inspection, evidence) ←
    relationalizeContextInspection context cfg observations (some subject)
  let (data, evidence) ←
    observePredicates ⟨datum, data, prov, evidence, inspection.root⟩ predicates
  let inspection := { inspection with term := (← ppExpr subject).pretty }
  return { context, data, prov, datum, inspection, evidence }

/-- Relationalize an inspected value using the facts reachable from that value. -/
def relationalizeValue (subject : Expr) (i : InspectionContext) (cfg : WalkConfig)
    (observations predicates : Array Expr) : MetaM ContextView := do
  let t ← contextTerms i cfg observations
  contextView subject (i.withFacts (relevantFacts t).unattach) cfg observations predicates

/-- Finish a normal inspection or a replay. Validate the final instance only after
    both function and predicate observations have contributed their tuples. -/
def inspectPreparedAt (env : Environment) (Γ : LocalContext) (subject : Expr)
    (context : InspectionContext) (walk : WalkConfig) (cfg : InspectionConfig)
    (obs preds : Array Expr) :
    MetaM (ContextViewStatus × Option ContextView) := do
  if let some proof := context.contradiction? then
    return ({ contradiction? := some proof }, none)
  let view ← withLCtx context.scope context.localInstances do
    if cfg.rootOnly && !(← isProp (← inferType subject)) then
      relationalizeValue subject context walk obs preds
    else contextView subject context walk obs preds
  unless view.evidence.usesCustom do view.check env Γ subject
  return ({ truncated := context.truncated }, some view)

/-- Run the built-in inspection from the original Lean inputs to the relational instance. -/
def inspectAt (env : Environment) (Γ : LocalContext) (subject : Expr) (walk : WalkConfig)
    (cfg : InspectionConfig) (obs preds : Array Expr) :
    MetaM (ContextViewStatus × Option ContextView) := do
  let context ← inspect env Γ subject cfg
  inspectPreparedAt env Γ subject context walk cfg obs preds

end

/-- Inspect a previously prepared context, including a counterfactual replay. -/
public meta def inspectPreparedContext (subject : Expr) (context : InspectionContext)
    (walk : WalkConfig) (cfg : InspectionConfig) (obs preds : Array Expr) :
    MetaM (ContextViewStatus × Option ContextView) := do
  inspectPreparedAt (← getEnv) context.scope subject context walk cfg obs preds

/-- Inspect the term in the current local context. The caller's proof state is unchanged. -/
public meta def inspectInContext (subject : Expr) (walkConfig : WalkConfig := {})
    (inspectionConfig : InspectionConfig := {}) (observations predicates : Array Expr := #[]) :
    MetaM (ContextViewStatus × Option ContextView) := do
  inspectAt (← getEnv) (← instantiateLCtxMVars (← getLCtx)) (← instantiateMVars subject)
    walkConfig inspectionConfig observations predicates

private meta def isWitnessTerm (context : InspectionContext) (expression : Expr) : Bool :=
  context.witnesses.any fun witness => witness.equal expression

/-- Relations produced when the expression walker observes named applications. -/
private meta partial def functionGraphScopeEntries (context : InspectionContext) (cfg : WalkConfig)
    (value : Expr) : MetaM (Array (String × Nat) × Array (Option Name)) := do
  let value ← instantiateMVars value
  -- Match the walker: observed calls and unobserved numeric calls over symbolic
  -- arguments stay graph points, so their relations belong in scope.
  let keep := (← observedGraphSide? cfg value).isSome ||
    (← keepsSymbolicCall { cfg with shareSymbolicValues := true } value)
  let value ← if keep then pure value else whnf value
  if isWitnessTerm context value then
    return (#[], #[← typeHead? (← inferType value)])
  let mut relations := #[]
  let mut heads := #[]
  if let some (name, arguments) ← graphSide? value then
    -- Arithmetic is drawn inside value labels, so its operators are not relations.
    unless isArithmeticApplication value && (← isPrimitiveLabelType (← inferType value)) do
      relations := relations.push (name, arguments.size + 1)
    for argument in arguments do
      heads := heads.push (← typeHead? (← inferType argument))
    heads := heads.push (← typeHead? (← inferType value))
  for argument in ← dataArgsOf value do
    let (childRelations, childHeads) ← functionGraphScopeEntries context cfg argument
    relations := relations ++ childRelations
    heads := heads ++ childHeads
  return (relations, heads)

/-- Extend the inspected expression's normal Spytial scope (`base`) with the
    relations that these proof types and observation terms can emit. -/
public meta def scopeForContext (context : InspectionContext) (base : SelScope)
    (observations : Array Expr := #[]) : MetaM SelScope := do
  let cfg : WalkConfig := { functionGraphs := true, observations }
  let mut heads := #[]
  let mut relations := #[]
  let (rootRelations, rootHeads) ← functionGraphScopeEntries context cfg context.root
  relations := relations ++ rootRelations
  heads := heads ++ rootHeads
  for observation in observations do
    let (observationRelations, observationHeads) ←
      functionGraphScopeEntries context cfg observation
    relations := relations ++ observationRelations
    heads := heads ++ observationHeads
  for fact in context.proofs do
    if let some shape ← propTupleShape? (← displayedProposition fact) then
      relations := relations.push (shape.relation, shape.arguments.size)
      for argument in shape.arguments do
        heads := heads.push (← typeHead? (← inferType argument))
        let (argumentRelations, argumentHeads) ← functionGraphScopeEntries context cfg argument
        relations := relations ++ argumentRelations
        heads := heads ++ argumentHeads
  base.withEvidence heads relations

end

end SpytialLean
