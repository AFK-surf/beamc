import BeamcProofs.Sim.BeamToSsa.LiftAnalysisGrowth
import BeamcProofs.Sim.BeamToSsa.LiftFunction

/-! The analysis passes of `lift_function` (block splitting through liveness)
never touch the emitted rows, the block numbering or the block boundaries.
The postconditions follow the extracted bodies the way `emission_growth` does,
with the frame `Same` in place of the emitter's monotone part. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftRowsFixed

set_option maxRecDepth 2048
set_option maxHeartbeats 3000000

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth (Post post_mono post_bind post_pure post_ok post_ite
  post_loop flow index_mut_post)

/-- The fields the analysis passes leave alone. -/
def Same (origin state : FnLift) : Prop :=
  state.blocks = origin.blocks ∧ state.ssa_of = origin.ssa_of ∧ state.bstart = origin.bstart ∧
    state.bend = origin.bend ∧ state.label_block = origin.label_block ∧ state.fi = origin.fi ∧
    state.regs = origin.regs

theorem Same.refl (state : FnLift) : Same state state := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Same.trans {first second third : FnLift} (left : Same first second) (right : Same second third) :
    Same first third :=
  ⟨right.1.trans left.1, right.2.1.trans left.2.1, right.2.2.1.trans left.2.2.1,
    right.2.2.2.1.trans left.2.2.2.1, right.2.2.2.2.1.trans left.2.2.2.2.1,
    right.2.2.2.2.2.1.trans left.2.2.2.2.2.1, right.2.2.2.2.2.2.trans left.2.2.2.2.2.2⟩

private theorem post_lift {value : α} {next : α → Result β} {property : β → Prop}
    (rest : Post (next value) property) : Post (Std.bind (lift value) next) property := by
  simpa only [lift, bind_ok] using rest

private theorem post_fail {error : Error} {property : α → Prop} : Post (fail error) property :=
  fun _ done => (fail_not_ok done).elim

private theorem post_dite {condition : Prop} [Decidable condition] {yes : condition → Result α}
    {no : ¬condition → Result α} {property : α → Prop}
    (whenTrue : ∀ h, Post (yes h) property) (whenFalse : ∀ h, Post (no h) property) :
    Post (dite condition yes no) property := by
  by_cases h : condition
  · simpa only [dite_eq_left h] using whenTrue h
  · simpa only [dite_eq_right h] using whenFalse h

private theorem post_transport {i j : ι} {cast : j = i} {action : Result α} {property : α → Prop}
    (holds : Post action property) :
    Post (Eq.ndrec_symm (motive := fun _ => Result α) action cast) property := by
  cases cast
  exact holds

private theorem post_branch {E : Type} {result : core.result.Result α E}
    {next : core.ops.control_flow.ControlFlow (core.result.Result Never E) α → Result β} {property : β → Prop}
    (continues : ∀ value, result = .Ok value → Post (next (.Continue value)) property)
    (breaks : ∀ error, result = .Err error → Post (next (.Break (.Err error))) property) :
    Post (Std.bind (core.result.Result.Insts.CoreOpsTry.branch result) next) property := by
  cases result with
  | Ok value =>
    change Post (Std.bind (ok (core.ops.control_flow.ControlFlow.Continue value)) next) property
    rw [bind_ok]
    exact continues value rfl
  | Err error =>
    change Post (Std.bind (ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err error))) next) property
    rw [bind_ok]
    exact breaks error rfl

private theorem post_residual {error : core.result.Result Never CompileError}
    {next : core.result.Result α CompileError → Result β} {property : β → Prop}
    (rest : ∀ failure, Post (next (.Err failure)) property) :
    Post (Std.bind (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α (core.convert.FromSame CompileError) error) next) property := by
  rcases error with impossible | failure
  · cases impossible
  · simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] using rest failure

open Lean Meta Elab Tactic in
private partial def splitProducts (goal : MVarId) (value : FVarId) : MetaM MVarId := goal.withContext do
  let type ← whnf (← inferType (mkFVar value))
  unless type.isAppOf ``Prod do return goal
  let #[subgoal] ← goal.cases value | throwError "expected a single product case"
  let goal ← splitProducts subgoal.mvarId subgoal.fields[0]!.fvarId!
  splitProducts goal subgoal.fields[1]!.fvarId!

section Automation

open Lean Meta Elab Tactic Command

private def tidy (e : Expr) : MetaM Expr := do
  Core.transform (← instantiateMVars e) (post := fun e => do
    let e := e.headBeta
    if e.isAppOfArity ``Prod.fst 3 && e.appArg!.isAppOfArity ``Prod.mk 4 then return .done e.appArg!.appFn!.appArg!
    if e.isAppOfArity ``Prod.snd 3 && e.appArg!.isAppOfArity ``Prod.mk 4 then return .done e.appArg!.appArg!
    return .done e)

private def lastOrigin : MetaM Expr := do
  let found ← (← getLCtx).foldlM (init := none) fun found decl => do
    let type := (← instantiateMVars decl.type).consumeMData
    return if type.isAppOfArity ``Same 2 then some (type.getArg! 0) else found
  let some result := found | throwError "no analysis state in scope"
  return result

private partial def stateIn (type value : Expr) : MetaM (Option Expr) := do
  if type.isConstOf ``FnLift then return some value
  if type.isAppOfArity ``Prod 2 then
    if let some state ← stateIn type.appFn!.appArg! (← mkAppM ``Prod.fst #[value]) then return some state
    return ← stateIn type.appArg! (← mkAppM ``Prod.snd #[value])
  return none

private partial def conjuncts (origin type value : Expr) : MetaM (List Expr) := do
  if type.isConstOf ``FnLift then return [mkApp2 (mkConst ``Same) origin value]
  if type.isAppOfArity ``Prod 2 then
    return (← conjuncts origin type.appFn!.appArg! (← mkAppM ``Prod.fst #[value])) ++
      (← conjuncts origin type.appArg! (← mkAppM ``Prod.snd #[value]))
  return []

private partial def outputFacts (origin type : Expr) : MetaM (Option Expr) := do
  if type.isAppOfArity ``ControlFlow 2 then
    let some continues ← outputFacts origin type.appFn!.appArg! | return none
    let some finishes ← outputFacts origin type.appArg! | return none
    return some (← mkAppM ``flow #[continues, finishes])
  withLocalDeclD `out type fun value => do
    let some _ ← stateIn type value | return none
    let parts ← conjuncts origin type value
    if parts.isEmpty then return none
    let body ← parts.dropLast.foldrM (fun part rest => mkAppM ``And #[part, rest]) parts.getLast!
    return some (← mkLambdaFVars #[value] body)

private partial def noteParts (goal : MVarId) (proof type : Expr) : MetaM MVarId := goal.withContext do
  let type ← tidy type
  if type.isAppOfArity ``And 2 && !(type.appFn!.appArg!.isAppOf ``Eq) then
    let goal ← noteParts goal (← mkAppM ``And.left #[proof]) type.appFn!.appArg!
    return ← goal.withContext do noteParts goal (← mkAppM ``And.right #[proof]) type.appArg!
  return (← goal.note `held proof type).2

private def openFlow (type : Expr) : MetaM Expr := do
  if type.headBeta.isAppOf ``flow then whnfCore (← unfoldDefinition type.headBeta) else return type

private def introduce (goal : MVarId) : MetaM (List MVarId) := do
  let (value, goal) ← goal.intro1
  let outputs ← goal.withContext do
    if (← whnfR (← value.getType)).isAppOf ``ControlFlow then
      return (← goal.cases value).toList.map fun sub => (sub.mvarId, sub.fields[0]!.fvarId!)
    return [(goal, value)]
  outputs.mapM fun (goal, value) => do
    let goal ← splitProducts goal value
    let (facts, goal) ← goal.intro1
    goal.withContext do
      (← noteParts goal (mkFVar facts) (← openFlow (← instantiateMVars (← facts.getType)))).tryClear facts

private partial def proveFact (goal : MVarId) : TacticM Unit := goal.withContext do
  let type ← tidy (← openFlow (← instantiateMVars (← goal.getType)))
  let goal ← goal.replaceTargetDefEq type
  if type.isAppOfArity ``And 2 then
    (← goal.apply (mkConst ``And.intro)).forM proveFact
    return
  if type.isAppOfArity ``Same 2 then
    let candidates := (← getLCtx).decls.toList.reduceOption.reverse.filter fun decl =>
      decl.type.isAppOfArity ``Same 2
    for decl in candidates do
      if ← withNewMCtxDepth (isDefEq decl.type type) then
        goal.assign decl.toExpr
        return
    throwError "no earlier frame fact for {type}"
  setGoals [goal]
  evalTactic (← `(tactic| first | assumption | trivial))
  unless (← getUnsolvedGoals).isEmpty do throwError "unproved analysis fact: {type}"

private def operationProof (action : Expr) : MetaM (Option Expr) := do
  let some operation := action.getAppFn.constName? | return none
  unless (``FnLift).isPrefixOf operation do return none
  let lemmaName :=
    `BeamcProofs.Sim.BeamToSsa.LiftRowsFixed.Worker ++ operation.replacePrefix ``FnLift .anonymous
  unless (← getEnv).contains lemmaName do return none
  return some (mkAppN (mkConst lemmaName) action.getAppArgs)

private def useOperation (proof : Expr) : TacticM Expr := do
  let (hypotheses, _, _) ← forallMetaTelescope (← inferType proof)
  let applied := mkAppN proof hypotheses
  if hypotheses.size > 0 then
    discard <| isDefEq hypotheses[0]! (← lastOrigin)
    hypotheses.forM fun hypothesis => do
      unless (← hypothesis.mvarId!.isAssigned) || !(← isProp (← inferType hypothesis)) do
        proveFact hypothesis.mvarId!
  instantiateMVars applied

private def bindWith (goal : MVarId) (proof : Expr) : MetaM MVarId := goal.withContext do
  let rule ← mkConstWithFreshMVarLevels ``post_bind
  let (args, _, conclusion) ← forallMetaTelescope (← inferType rule)
  unless ← isDefEq conclusion (← goal.getType) do throwError "the body is not a bind"
  let run := args[args.size - 2]!
  unless ← isDefEq (← inferType run) (← inferType proof) do throwError "mismatched operation {proof}"
  run.mvarId!.assign proof
  let rest ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars (← inferType args.back!))
  args.back!.mvarId!.assign rest
  goal.assign (← instantiateMVars (mkAppN rule args))
  return rest.mvarId!

private partial def frameStep (goal : MVarId) : TacticM (List MVarId) := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData.headBeta
  unless target.isAppOfArity ``Post 3 do throwError "expected an analysis postcondition"
  let property := target.appArg!
  let written := target.appFn!.appArg!.consumeMData.headBeta
  let action ← if written.isAppOf ``Eq.ndrec_symm then pure written else whnfCore written
  let change (action : Expr) : MetaM MVarId :=
    goal.replaceTargetDefEq (mkApp2 target.appFn!.appFn! action property)
  if action.isAppOf ``Aeneas.Std.uncurry && action.getAppArgs.back!.isFVar then
    return [← splitProducts (← change action) action.getAppArgs.back!.fvarId!]
  if action.isAppOf ``Aeneas.Std.uncurry then
    let args := action.getAppArgs
    let pair ← if args.back!.isAppOf ``Prod.mk then pure args.back! else unfoldDefinition args.back!
    return [← change (← whnfCore (← unfoldDefinition (mkAppN action.getAppFn (args.set! (args.size - 1) pair))))]
  if action.isAppOf ``dite then
    return ← (← goal.apply (← mkConstWithFreshMVarLevels ``post_dite)).mapM fun b => return (← b.intro1).2
  if action.isAppOf ``ite then
    return ← (← goal.apply (← mkConstWithFreshMVarLevels ``post_ite)).mapM fun b => return (← b.intro1).2
  if action.isAppOf ``Eq.ndrec_symm then
    let goals ← goal.apply (← mkConstWithFreshMVarLevels ``post_transport)
    return ← goals.filterM fun g => return !(← g.assumptionCore)
  if action.isAppOf ``Result.ok then
    (← goal.apply (← mkConstWithFreshMVarLevels ``post_ok)).forM proveFact
    return []
  if action.isAppOf ``Result.fail then
    return ← goal.apply (← mkConstWithFreshMVarLevels ``post_fail)
  if action.isAppOf ``Aeneas.Std.loop then
    let origin ← lastOrigin
    let some invariant ← outputFacts origin (← inferType action.appArg!) | throwError "stateless loop"
    let rule ← mkAppOptM ``post_loop
      #[none, none, action.appFn!.appArg!, invariant, property, action.appArg!]
    let [initial, step] ← (← change action).apply rule | throwError "unexpected loop rule"
    proveFact initial
    return ← introduce step
  if action.isAppOf ``Aeneas.Std.bind || action.isAppOf ``Bind.bind then
    let first := action.getAppArgs[action.getAppNumArgs - 2]!.consumeMData.headBeta
    let body ← change action
    if first.isAppOf ``Aeneas.Std.lift then
      return ← body.apply (← mkConstWithFreshMVarLevels ``post_lift)
    if first.isAppOf ``core.result.Result.Insts.CoreOpsTry.branch then
      let goals ← body.apply (← mkConstWithFreshMVarLevels ``post_branch)
      return ← goals.mapM fun g => do
        let (_, g) ← g.intro1
        let (_, g) ← g.intro1
        return g
    if first.isAppOf ``core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual then
      return ← (← body.apply (← mkConstWithFreshMVarLevels ``post_residual)).mapM fun g =>
        return (← g.intro1).2
    if let some proof ← operationProof first then
      return ← introduce (← bindWith body (← useOperation proof))
    let origin ← lastOrigin
    let outType := (← inferType first).appArg!
    if let some middle ← outputFacts origin outType then
      let goals ← body.apply (← mkAppOptM ``post_bind
        #[none, none, first, action.appArg!, middle, property])
      let [run, rest] := goals | throwError "unexpected nested bind"
      return run :: (← introduce rest)
    let [sub] ← body.apply (← mkConstWithFreshMVarLevels ``post_pure) | throwError "unexpected pure step"
    let (value, sub) ← sub.intro1
    return [← splitProducts sub value]
  if let some proof ← operationProof action then
    let run ← useOperation proof
    let [sub] ← (← change action).apply (← mkAppOptM ``post_mono
      #[none, action, (← inferType run).appArg!, property, run]) | throwError "unexpected tail rule"
    (← introduce sub).forM proveFact
    return []
  setGoals [← change action]
  evalTactic (← `(tactic| split))
  getGoals

private partial def frameAll (goals : List MVarId) : TacticM Unit := do
  match goals with
  | [] => setGoals []
  | goal :: rest => frameAll ((← frameStep goal) ++ rest)

private def unfoldOperation (goal : MVarId) : MetaM MVarId := goal.withContext do
  let target := (← goal.getType).headBeta
  let action := target.appFn!.appArg!
  let some value ← delta? action | throwError "cannot unfold {action}"
  goal.replaceTargetDefEq (mkApp2 target.appFn!.appFn! value.headBeta target.appArg!)

scoped elab "frame_walk" : tactic => do frameAll [← unfoldOperation (← getMainGoal)]

/-- State and prove that each named analysis step keeps the frame `Same`. -/
scoped elab "analysis_frame " operations:ident+ : command => liftTermElabM do
  operations.forM fun syntaxName => do
    let operation := ``FnLift ++ syntaxName.getId
    let statement ← forallTelescope (← getConstInfo operation).type fun args result => do
      let some self ← args.findM? fun arg => return (← inferType arg).isConstOf ``FnLift | throwError "no state"
      withLocalDecl `origin .implicit (mkConst ``FnLift) fun origin =>
        withLocalDeclD `held (mkApp2 (mkConst ``Same) origin self) fun held => do
          let some property ← outputFacts origin result.appArg! | throwError "stateless {operation}"
          mkForallFVars (args ++ #[origin, held]) (← mkAppM ``Post #[mkAppN (mkConst operation) args, property])
    let proof ← Term.withSynthesize <| withRef syntaxName do
      Term.elabTermEnsuringType (← `(by intros; frame_walk)) statement
    addDecl <| .thmDecl {
      «name» := `BeamcProofs.Sim.BeamToSsa.LiftRowsFixed.Worker ++ syntaxName.getId
      levelParams := [], type := statement, value := ← instantiateMVars proof }

end Automation

analysis_frame propagate propagate_edges_loop.body propagate_edges_loop propagate_edges handler_instruction
  handler_reaches_block_end_loop.body handler_reaches_block_end_loop handler_reaches_block_end handler_block
  handler_analysis_loop.body handler_analysis_loop handler_analysis
analysis_frame propagate_instruction_types propagate_types_loop.body propagate_types_loop propagate_types

end BeamcProofs.Sim.BeamToSsa.LiftRowsFixed
