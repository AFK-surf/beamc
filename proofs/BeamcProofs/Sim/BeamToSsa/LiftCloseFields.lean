import BeamcProofs.Sim.BeamToSsa.LiftLiteral

/-! A dispatch of an instruction whose effect ends the block closes it.

`terminatorOpcode` lists the opcodes whose analysed effect sets
`terminator`. Each of their dispatch arms ends by writing the block's
terminator, which clears the cursor. The automation is
the one `LiftSkipFields` uses, with the caller's opcode premise excluding
every other arm. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftCloseFields

set_option maxRecDepth 2048
set_option maxHeartbeats 3000000

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

abbrev EffectTable := Bool

/-- The opcodes whose effect ends the block: func_info (2), call_last (5),
call_only (6), call_ext_last (8), return (19), loop_rec_end (24), wait (25),
select_val (59), select_tuple_arity (60), jump (61), badmatch (72),
if_end (73), case_end (74), call_ext_only (78), try_case_end (107),
raise (108), apply_last (113) and badrecord (180). -/
def terminatorOpcode (op : U16) : Bool :=
  op.bv = 2#16 || op.bv = 5#16 || op.bv = 6#16 || op.bv = 8#16 || op.bv = 19#16 || op.bv = 24#16 ||
    op.bv = 25#16 || op.bv = 59#16 || op.bv = 60#16 || op.bv = 61#16 || op.bv = 72#16 || op.bv = 73#16 ||
    op.bv = 74#16 || op.bv = 78#16 || op.bv = 107#16 || op.bv = 108#16 || op.bv = 113#16 || op.bv = 180#16

def effectTable (_state : FnLift) : EffectTable := true

/-- A successful dispatch leaves the block closed. -/
def closeFlag (out : core.result.Result Usize CompileError × FnLift) : Bool :=
  match out.1 with
  | .Ok _ => out.2.cur.isNone
  | .Err _ => true

/-- A successful helper leaves the block closed. -/
def closeUnit (out : core.result.Result Unit CompileError × FnLift) : Bool :=
  match out.1 with
  | .Ok _ => out.2.cur.isNone
  | .Err _ => true

theorem terminate_block_cur {blocks : Slice ssa.SsaBlock} {current : Option U32} {term : ssa.SsaTerm}
    {rows : Slice ssa.SsaBlock} {closed : Option U32}
    (run : ssa.lift.terminate_block blocks current term = ok (rows, closed)) : closed = none := by
  unfold ssa.lift.terminate_block at run
  cases current with
  | none => exact (Prod.mk.inj (Result.ok_injective run)).2.symm
  | some c =>
    dsimp only at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    exact (Prod.mk.inj (Result.ok_injective run)).2.symm

theorem finish_jump_cur {blocks : Slice ssa.SsaBlock} {current : Option U32} {target : ssa.BlockId}
    {args : alloc.vec.Vec ssa.ValId} {rows : Slice ssa.SsaBlock} {closed : Option U32}
    (run : ssa.lift.finish_jump blocks current target args = ok (rows, closed)) : closed = none :=
  terminate_block_cur run

theorem finish_switch_cur {blocks : Slice ssa.SsaBlock} {current : Option U32} {val : ssa.ValId}
    {kind : ssa.SwitchKind} {cases : alloc.vec.Vec ssa.SwitchCase} {default : ssa.BlockId}
    {args : alloc.vec.Vec ssa.ValId} {rows : Slice ssa.SsaBlock} {closed : Option U32}
    (run : ssa.lift.finish_switch blocks current val kind cases default args = ok (rows, closed)) :
    closed = none :=
  terminate_block_cur run

theorem finish_raise_cur {blocks : Slice ssa.SsaBlock} {current : Option U32} {cls : U64}
    {reason : ssa.ValId} {rows : Slice ssa.SsaBlock} {closed : Option U32}
    (run : ssa.lift.finish_raise blocks current cls reason = ok (rows, closed)) : closed = none :=
  terminate_block_cur run

theorem finish_return_cur {blocks : Slice ssa.SsaBlock} {current : Option U32} {value : ssa.ValId}
    {rows : Slice ssa.SsaBlock} {closed : Option U32}
    (run : ssa.lift.finish_return blocks current value = ok (rows, closed)) : closed = none := by
  unfold ssa.lift.finish_return at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  exact terminate_block_cur run

theorem finish_tail_call_cur {blocks : Slice ssa.SsaBlock} {current : Option U32}
    {target : ssa.lift.CallTarget} {args : alloc.vec.Vec ssa.ValId}
    {rows : Slice ssa.SsaBlock} {closed : Option U32}
    (run : ssa.lift.finish_tail_call blocks current target args = ok (rows, closed)) : closed = none := by
  unfold ssa.lift.finish_tail_call at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  exact terminate_block_cur run

theorem terminate_cur {self after : FnLift} {term : ssa.SsaTerm}
    (run : FnLift.terminate self term = ok after) : after.cur = none := by
  unfold FnLift.terminate at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, closed⟩, step, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  exact terminate_block_cur step

theorem residual_err {α E F : Type} {inst : core.convert.From F E} {residual : core.result.Result Never E}
    {v : core.result.Result α F}
    (run : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α inst residual = ok v) :
    ∃ e, v = .Err e := by
  cases residual with
  | Ok x => cases x
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨w, _, run⟩ := (bind_eq_ok _ _ _).mp run
    exact ⟨w, (Result.ok_injective run).symm⟩

theorem residual_unit {inst : core.convert.From CompileError CompileError}
    {residual : core.result.Result Never CompileError} {v : core.result.Result Unit CompileError}
    (run : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit inst residual = ok v)
    (s : FnLift) : closeUnit (v, s) = true := by
  obtain ⟨_, rfl⟩ := residual_err run
  rfl

theorem residual_usize {inst : core.convert.From CompileError CompileError}
    {residual : core.result.Result Never CompileError} {v : core.result.Result Usize CompileError}
    (run : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize inst residual = ok v)
    (s : FnLift) : closeFlag (v, s) = true := by
  obtain ⟨_, rfl⟩ := residual_err run
  rfl

theorem branch_continue_iff {T E : Type} {r : core.result.Result T E} {v : T} :
    core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v) ↔ r = .Ok v := by
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch]

set_option hygiene false in
/-- The leaf of a dispatch arm: the arm closed the block, failed, or is one
the caller's opcode premise excludes. -/
scoped macro "close_leaf" : tactic =>
  `(tactic| first
    | (exfalso; revert other; decide)
    | (simp only [closeFlag, closeUnit]; done)
    | (simp only [closeFlag, closeUnit, *]; done)
    | (simp_all only [closeFlag, closeUnit]; done)
    | (simp only [branch_continue_iff] at *; subst_vars; simp_all only [closeFlag, closeUnit]; done)
    | (apply residual_unit; assumption)
    | (apply residual_usize; assumption)
    | (have closedNone := finish_jump_cur (by assumption); subst closedNone; simp [closeFlag, closeUnit])
    | (have closedNone := finish_switch_cur (by assumption); subst closedNone; simp [closeFlag, closeUnit])
    | (have closedNone := finish_raise_cur (by assumption); subst closedNone; simp [closeFlag, closeUnit])
    | (have closedNone := finish_return_cur (by assumption); subst closedNone; simp [closeFlag, closeUnit])
    | (have closedNone := finish_tail_call_cur (by assumption); subst closedNone; simp [closeFlag, closeUnit])
    | (have closedNone := terminate_cur (by assumption); simp [closeFlag, closeUnit, closedNone])
    | (exfalso; simp_all [terminatorOpcode]; done))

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
  let proofName := Name.str `BeamcProofs.Sim.BeamToSsa.LiftCloseFields.Worker operation.getString!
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

open Lean Meta in
/-- Structure projections written as projection functions, so that tests and
premises that print alike also match alike. -/
def projToApp (type : Expr) : MetaM Expr :=
  Meta.transform type (post := fun e => do
    match e with
    | Expr.proj s i v =>
      let some info := getStructureInfo? (← getEnv) s | return .continue
      let some field := info.fieldNames[i]? | return .continue
      return .done (← mkAppM (s ++ field) #[v])
    | _ => return .continue)

open Lean Meta in
/-- The matcher tests `ins.1.bv`; the premises name `ins.opcode.bv`. Restate the
test with projection functions so rewriting finds it. -/
def opcodeProjection (goal : MVarId) (cond : FVarId) : MetaM MVarId := goal.withContext do
  let type ← instantiateMVars (← cond.getType)
  let restated ← projToApp type
  if restated == type then return goal
  goal.replaceLocalDeclDefEq cond restated

open Lean Meta Elab Tactic in
/-- An opcode test that selects an arm the caller's premise excludes closes
the branch at once, before its body is followed. -/
def excludedArm (goal : MVarId) (cond : FVarId) : TacticM Bool := goal.withContext do
  let some other := (← getLCtx).findFromUserName? `other | return false
  let some (_, lhs, rhs) := (← instantiateMVars (← cond.getType)).eq? | return false
  -- The premise at the read instruction: the caller's, or the dispatcher's
  -- instantiated at each instruction read in scope.
  let mut facts := #[mkFVar other.fvarId]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if let some fact ← observing? (mkAppOptM' (mkFVar other.fvarId) #[none, some (mkFVar decl.fvarId)]) then
      facts := facts.push fact
  for fact in facts do
    let state ← saveState
    let closed ← try
        let factType ← projToApp (← Core.betaReduce (← deltaExpand (← instantiateMVars (← inferType fact))
          (fun n => n == ``LiftCloseFields.terminatorOpcode || n == ``Aeneas.Std.U16.bv)))
        let pattern ← withTransparency .default (kabstract factType lhs)
        unless pattern.hasLooseBVars do
          throwError "opcode test does not occur in the premise"
        let motive := Expr.lam `x (← inferType lhs) pattern .default
        let tested ← mkEqNDRec motive (← mkExpectedTypeHint fact factType) (mkFVar cond)
        let (_, g) ← goal.note `excludedOpcode tested (pattern.instantiate1 rhs)
        setGoals [g]
        let t := mkIdent `excludedOpcode
        evalTactic (← `(tactic| (exfalso; revert $t:ident; decide)))
        pure (← getGoals).isEmpty
      catch _ => pure false
    if closed then
      setGoals state.tactic.goals
      return true
    state.restore
  return false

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
    let mut kept := #[]
    for b in branches do
      let (cond, b) ← b.intro `branchCond
      let b ← opcodeProjection b cond
      if !(← excludedArm b cond) then
        -- The leaves only need the closing operations, not the tests.
        let b ← (do b.clear cond) <|> pure b
        kept := kept.push b
    replaceMainGoal kept.toList
    return
  if action.isAppOf ``Eq.ndrec_symm then
    replaceMainGoal (← goal.apply (← mkConstWithFreshMVarLevels ``preserves_transport))
    evalTactic (← `(tactic| all_goals try assumption))
    return
  if action.isAppOf ``ite then
    let branches ← goal.apply (← mkConstWithFreshMVarLevels ``preserves_ite)
    let mut kept := #[]
    for b in branches do
      let (cond, b) ← b.intro `branchCond
      let b ← opcodeProjection b cond
      if !(← excludedArm b cond) then
        -- The leaves only need the closing operations, not the tests.
        let b ← (do b.clear cond) <|> pure b
        kept := kept.push b
    replaceMainGoal kept.toList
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
      replaceMainGoal [sub]
      evalTactic (← `(tactic| close_leaf))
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
    | (intro _ _; exfalso; revert $(mkIdent `other):ident; decide)
    | (intro _ _; exfalso; have t := $(mkIdent `other) _ (by assumption);
        simp only [terminatorOpcode] at t; rw [$(mkIdent `branchCond):ident] at t; revert t; decide)
    | split
    | simp only [uncurry_apply_pair, alloc.vec.Vec.deref_mut, lift, bind_ok]
    | simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | (exfalso; apply (fun (n : Aeneas.Std.Never) => nomatch n); assumption)
    | exact fun _ _ => rfl))

scoped macro "emission_effects" : tactic =>
  `(tactic| repeat' emission_step)

namespace Worker

theorem lift_select (self : FnLift) (input : LiftInput) (idx : Usize) :
    Preserves (FnLift.lift_select self input idx) closeUnit true := by
  unfold FnLift.lift_select
  emission_effects

theorem lift_guard (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize)
    (other : terminatorOpcode op = true) :
    Preserves (FnLift.lift_guard self input a op idx) closeUnit true := by
  unfold FnLift.lift_guard
  emission_effects

theorem raise_error (self : FnLift) (input : LiftInput) (reason : ssa.ValId) (at' : Usize) :
    Preserves (FnLift.raise_error self input reason at') closeUnit true := by
  unfold FnLift.raise_error
  emission_effects

theorem raise_tagged (self : FnLift) (input : LiftInput) (tag : U32) (a : beam.BeamArg) (at' : Usize) :
    Preserves (FnLift.raise_tagged self input tag a at') closeUnit true := by
  unfold FnLift.raise_tagged
  emission_effects

theorem lift_named_call (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize)
    (other : terminatorOpcode op = true) :
    Preserves (FnLift.lift_named_call self input a op idx) closeUnit true := by
  unfold FnLift.lift_named_call
  emission_effects

theorem lift_receive (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize)
    (other : terminatorOpcode op = true) :
    Preserves (FnLift.lift_receive self input a op idx) closeUnit true := by
  unfold FnLift.lift_receive
  emission_effects

theorem lift_exception (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize)
    (other : terminatorOpcode op = true) :
    Preserves (FnLift.lift_exception self input a op idx) closeUnit true := by
  unfold FnLift.lift_exception
  emission_effects

theorem lift_apply_or_make_fun (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize)
    (other : terminatorOpcode op = true) :
    Preserves (FnLift.lift_apply_or_make_fun self input a op idx) closeUnit true := by
  unfold FnLift.lift_apply_or_make_fun
  emission_effects

theorem lift_runtime (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize)
    (other : terminatorOpcode op = true) :
    Preserves (FnLift.lift_runtime self input a op idx) closeUnit true := by
  unfold FnLift.lift_runtime
  emission_effects

theorem lift_instr (self : FnLift) (input : LiftInput) (idx : Usize) (b : Usize)
    (other : ∀ ins, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr) input.m.code idx = ok ins →
      terminatorOpcode ins.opcode = true) :
    Preserves (FnLift.lift_instr self input idx b) closeFlag true := by
  delta FnLift.lift_instr
  emission_effects

end Worker

/-- A dispatch of an instruction whose effect ends the block closes it. -/
theorem terminator_closes {state after : FnLift} {input : LiftInput} {idx block skip : Usize}
    {ins : beam.BeamInstr} (atIndex : input.m.code.val[idx.val]? = some ins)
    (term : terminatorOpcode ins.opcode = true)
    (run : FnLift.lift_instr state input idx block = ok (.Ok skip, after)) : after.cur = none := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code idx ins atIndex
  have flag := Worker.lift_instr state input idx block (fun ins' read => by
    obtain rfl := Result.ok_injective (read.symm.trans indexed)
    exact term) _ run
  simpa [closeFlag] using flag

end BeamcProofs.Sim.BeamToSsa.LiftCloseFields
