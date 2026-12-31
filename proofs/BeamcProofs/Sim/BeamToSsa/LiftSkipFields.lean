import BeamcProofs.Sim.BeamToSsa.LiftLiteral

/-! Only a tail call skips the instructions after it, and it closes the block.

The dispatcher returns how many following instructions it consumed. The
same body-following automation as `LiftEmissionEffects` shows that the
count is zero unless the block was closed. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftSkipFields

set_option maxRecDepth 2048
set_option maxHeartbeats 3000000

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

abbrev EffectTable := Bool

def effectTable (_state : FnLift) : EffectTable := true

/-- A dispatch result consumes no following instruction, or failed. -/
def usizeFlag (r : core.result.Result Usize CompileError) : Bool :=
  match r with
  | .Ok k => k.val == 0
  | .Err _ => true

/-- A dispatch consumes following instructions only when it closes the block. -/
def skipFlag (out : core.result.Result Usize CompileError × FnLift) : Bool :=
  usizeFlag out.1 || out.2.cur.isNone

theorem finish_tail_call_cur {blocks : Slice ssa.SsaBlock} {current : Option U32}
    {target : ssa.lift.CallTarget} {args : alloc.vec.Vec ssa.ValId}
    {rows : Slice ssa.SsaBlock} {closed : Option U32}
    (run : ssa.lift.finish_tail_call blocks current target args = ok (rows, closed)) : closed = none := by
  unfold ssa.lift.finish_tail_call at run
  obtain ⟨term, _, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold ssa.lift.terminate_block at run
  cases current with
  | none => exact (Prod.mk.inj (Result.ok_injective run)).2.symm
  | some c =>
    dsimp only at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    exact (Prod.mk.inj (Result.ok_injective run)).2.symm

def Preserves (action : Result α) (table : α → EffectTable) (before : EffectTable) : Prop :=
  ∀ value, action = ok value → table value = before

theorem preserves_bind {first : Result α} {next : α → Result β}
    {table : β → EffectTable} {before : EffectTable}
    (rest : ∀ value, first = ok value → Preserves (next value) table before) :
    Preserves (Std.bind first next) table before := by
  intro out run
  obtain ⟨value, step, run⟩ := (bind_eq_ok _ _ _).mp run
  exact rest value step out run

theorem preserves_ok {value : α} {table : α → EffectTable} {before : EffectTable}
    (same : table value = before) : Preserves (ok value) table before := by
  intro out run
  obtain rfl := Result.ok_injective run
  exact same

theorem preserves_fail {error : Error} {table : α → EffectTable} {before : EffectTable} :
    Preserves (fail error) table before := by
  intro _ run
  exact (fail_not_ok run).elim

theorem preserves_ite {condition : Prop} [Decidable condition]
    {yes no : Result α} {table : α → EffectTable} {before : EffectTable}
    (whenTrue : condition → Preserves yes table before)
    (whenFalse : ¬condition → Preserves no table before) :
    Preserves (if condition then yes else no) table before := by
  by_cases h : condition
  · simpa only [ite_eq_left h] using whenTrue h
  · simpa only [ite_eq_right h] using whenFalse h

theorem preserves_dite {condition : Prop} [Decidable condition]
    {yes : condition → Result α} {no : ¬condition → Result α}
    {table : α → EffectTable} {before : EffectTable}
    (whenTrue : ∀ h, Preserves (yes h) table before)
    (whenFalse : ∀ h, Preserves (no h) table before) :
    Preserves (dite condition yes no) table before := by
  by_cases h : condition
  · simpa only [dite_eq_left h] using whenTrue h
  · simpa only [dite_eq_right h] using whenFalse h

theorem preserves_transport {i j : ι} {cast : j = i}
    {action : Result α} {table : α → EffectTable} {before : EffectTable}
    (preserved : Preserves action table before) :
    Preserves (Eq.ndrec_symm (motive := fun _ => Result α) action cast) table before := by
  cases cast
  exact preserved

theorem preserves_from {action : Result α} {table : α → EffectTable}
    {before current : EffectTable}
    (run : Preserves action table current) (fields : current = before) :
    Preserves action table before := fun value out => (run value out).trans fields

def flowTable (cursor : α → EffectTable) (done : β → EffectTable) :
    ControlFlow α β → EffectTable
  | .cont next => cursor next
  | .done out => done out

theorem preserves_loop {α β : Type} {body : α → Result (ControlFlow α β)}
    {cursor : α → EffectTable} {done : β → EffectTable} {start : α}
    (step : ∀ a, Preserves (body a) (flowTable cursor done) (cursor a)) :
    Preserves (loop body start) done (cursor start) := by
  intro out run
  exact BeamcProofs.Opt.Escape.loop_success body (fun a => cursor a = cursor start)
    (fun x => done x = cursor start)
    (fun a b invariant edge => by
      have same : cursor b = cursor a := step a (.cont b) edge
      exact same.trans invariant)
    (fun a b invariant edge => by
      have same : done b = cursor a := step a (.done b) edge
      exact same.trans invariant)
    start out rfl run

open Lean Meta Elab Tactic in
partial def splitProducts (goal : MVarId) (value : FVarId) : MetaM MVarId := goal.withContext do
  let type ← whnf (← inferType (mkFVar value))
  unless type.isAppOf ``Prod do return goal
  let #[subgoal] ← goal.cases value | throwError "expected a single product case"
  let goal ← splitProducts subgoal.mvarId subgoal.fields[0]!.fvarId!
  splitProducts goal subgoal.fields[1]!.fvarId!

open Lean Meta in
def operationProof (action : Expr) : MetaM (Option Expr) := do
  let some operation := action.getAppFn.constName? | pure none
  unless (``FnLift).isPrefixOf operation do return none
  let proofName := Name.str `BeamcProofs.Sim.BeamToSsa.LiftSkipFields.Worker operation.getString!
  unless (← getEnv).contains proofName do return none
  return some (mkAppN (mkConst proofName) action.getAppArgs)

open Lean Meta Elab Tactic in
/-- Discharge the opcode premise of a worker theorem from the caller's. -/
def withPremises (proof : Expr) : TacticM Expr := do
  let mut proof := proof
  repeat
    let type ← whnfR (← inferType proof)
    let .forallE _ premise _ _ := type | break
    unless ← isProp premise do break
    let goal ← mkFreshExprMVar premise
    let saved ← getGoals
    setGoals [goal.mvarId!]
    evalTactic (← `(tactic| first | assumption | exact $(mkIdent `other) _ (by assumption)))
    setGoals saved
    proof := mkApp proof (← instantiateMVars goal)
  return proof

open Lean Meta in
partial def proveFields (left right : Expr) (seen : Array FVarId := #[]) : MetaM Expr := do
  if ← isDefEq left right then return ← mkEqRefl right
  for decl in ← getLCtx do
    if !seen.contains decl.fvarId then
      if let some (_, a, b) := decl.type.eq? then
        if decl.userName == `retained || a.headBeta.getAppFn.isConstOf ``effectTable then
          if ← isDefEq left a then
            return ← mkEqTrans (mkFVar decl.fvarId) (← proveFields b right (seen.push decl.fvarId))
  throwError "emission fields do not follow from earlier operations: {left} = {right}"

open Lean Meta in
partial def projectedState (_type _value : Expr) : MetaM (Option Expr) := pure none

open Lean Meta in
def stateProjector (type : Expr) : MetaM (Option Expr) := do
  if !type.isAppOf ``Result then return none
  withLocalDeclD `out type.appArg! fun value => do
    let some state ← projectedState type.appArg! value | return none
    return some (← mkLambdaFVars #[value] (mkApp (mkConst ``effectTable) state))

open Lean Meta Elab Tactic in
scoped elab "emission_step" : tactic => withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData.headBeta
  unless target.isAppOf ``Preserves do throwError "expected a production emission postcondition"
  let #[_, action, _, before] := target.getAppArgs | throwError "incorrect postcondition"
  let written := action.consumeMData.headBeta
  let action ← if written.isAppOf ``Eq.ndrec_symm then pure written else whnfCore written
  if action.isAppOf ``Aeneas.Std.uncurry && action.getAppArgs.back!.isFVar then
    let changed ← splitProducts goal action.getAppArgs.back!.fvarId!
    if changed == goal then throwError "expected a product"
    replaceMainGoal [changed]
    return
  -- The large opcode matcher is a chain of dependent tests. Unfold its
  -- actual body instead of asking Lean to generate its branch equations.
  if let some matcher := action.getAppFn.constName? then
    if (``FnLift.lift_instr).isPrefixOf matcher && (← getMatcherInfo? matcher).isSome then
      let info ← getConstInfo matcher
      let some value := info.value? | throwError "missing production opcode matcher"
      let expanded := mkAppN
        (value.instantiateLevelParams info.levelParams action.getAppFn.constLevels!) action.getAppArgs
      let normalized ← goal.replaceTargetDefEq
        (mkAppN target.getAppFn (target.getAppArgs.set! 1 (← whnfCore expanded)))
      replaceMainGoal [normalized]
      return
  if action.isAppOf ``dite then
    let branches ← goal.apply (← mkConstWithFreshMVarLevels ``preserves_dite)
    replaceMainGoal (← branches.mapM fun b => return (← b.intro1).2)
    return
  if action.isAppOf ``Eq.ndrec_symm then
    replaceMainGoal (← goal.apply (← mkConstWithFreshMVarLevels ``preserves_transport))
    evalTactic (← `(tactic| all_goals try assumption))
    return
  if action.isAppOf ``ite then
    let branches ← goal.apply (← mkConstWithFreshMVarLevels ``preserves_ite)
    replaceMainGoal (← branches.mapM fun b => return (← b.intro1).2)
    return
  if action.isAppOf ``Result.ok then
    let [sub] ← goal.apply (← mkConstWithFreshMVarLevels ``preserves_ok)
      | throwError "expected a field equality"
    let closed ← sub.withContext do
      let some (_, a, b) := (← instantiateMVars (← sub.getType)).eq?
        | throwError "missing field equality"
      try
        sub.assign (← proveFields a.headBeta b)
        pure true
      catch _ => pure false
    if closed then
      replaceMainGoal []
    else
      -- Only the handler instructions the caller excluded change the stack.
      replaceMainGoal [sub]
      evalTactic (← `(tactic| first
        | (simp only [skipFlag]; simp only [*, Bool.true_or])
        | (have closedNone := finish_tail_call_cur (by assumption)
           subst closedNone
           simp [skipFlag, usizeFlag])))
    return
  if action.isAppOf ``Aeneas.Std.bind || action.isAppOf ``Bind.bind then
    let first := action.getAppArgs[action.getAppNumArgs - 2]!.consumeMData.headBeta
    let [sub] ← goal.apply (← mkConstWithFreshMVarLevels ``preserves_bind)
      | throwError "expected a continuation"
    let (value, sub) ← sub.intro1
    let (step, sub) ← sub.intro1
    let (sub, earlier) ← sub.withContext do
      if let some proof ← operationProof first then
        let proof ← withPremises proof
        let (_, sub) ← sub.note `retained (mkApp2 proof (mkFVar value) (mkFVar step))
        pure (sub, [])
      else if first.isAppOf ``core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual &&
          (← inferType first).appArg!.isAppOf ``core.result.Result &&
          (← inferType first).appArg!.appFn!.appArg!.isConstOf ``Usize then
        let property ← mkAppM ``Preserves #[first, mkConst ``usizeFlag, before]
        let proof ← mkFreshExprSyntheticOpaqueMVar property
        let (_, sub) ← sub.note `retained (mkApp2 proof (mkFVar value) (mkFVar step))
        pure (sub, [proof.mvarId!])
      else if let some project ← stateProjector (← inferType first) then
        let property ← mkAppM ``Preserves #[first, project, before]
        let proof ← mkFreshExprSyntheticOpaqueMVar property
        let (_, sub) ← sub.note `retained (mkApp2 proof (mkFVar value) (mkFVar step))
        pure (sub, [proof.mvarId!])
      else pure (sub, [])
    replaceMainGoal (earlier ++ [← splitProducts sub value])
    return
  if let some proof ← operationProof action then
    let proof ← withPremises proof
    let pr := (← instantiateMVars (← inferType proof)).getAppArgs
    let unchanged ← proveFields pr.back! before
    let term ← mkAppM ``preserves_from #[proof, unchanged]
    goal.assign term
    replaceMainGoal []
    return
  let normalized ← goal.replaceTargetDefEq (mkAppN target.getAppFn (target.getAppArgs.set! 1 action))
  replaceMainGoal [normalized]
  evalTactic (← `(tactic| first
    | exact preserves_fail
    | split
    | simp only [uncurry_apply_pair, alloc.vec.Vec.deref_mut, lift, bind_ok]
    | simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | (exfalso; obtain ⟨⟩ := (‹_› : Aeneas.Std.Never))
    | exact fun _ _ => rfl))

scoped macro "emission_effects" : tactic =>
  `(tactic| repeat' emission_step)

namespace Worker

theorem lift_fun_call (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize)
    (b : Usize) :
    Preserves (FnLift.lift_fun_call self input a op idx b) skipFlag true := by
  unfold FnLift.lift_fun_call
  emission_effects

theorem lift_instr (self : FnLift) (input : LiftInput) (idx : Usize) (b : Usize) :
    Preserves (FnLift.lift_instr self input idx b) skipFlag true := by
  delta FnLift.lift_instr
  emission_effects

end Worker

/-- A dispatch that consumes following instructions closes the block. -/
theorem skip_closes {state after : FnLift} {input : LiftInput} {idx block skip : Usize}
    (run : FnLift.lift_instr state input idx block = ok (.Ok skip, after)) :
    skip.val = 0 ∨ after.cur = none := by
  have flag := Worker.lift_instr state input idx block _ run
  simp only [skipFlag, usizeFlag, Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at flag
  exact flag

end BeamcProofs.Sim.BeamToSsa.LiftSkipFields
