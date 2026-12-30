import BeamcProofs.Sim.BeamToSsa.LiftLiteral

/-! The handler-stack fields of an instruction effect.

`effect_of` builds each instruction's effect from `Eff.new` through helpers
that only record uses, definitions, kills and edges. Only the try/catch and
trim instructions set `push`, `pop` or `trim`. The automation below follows
the extracted bodies, as `LiftEmissionEffects` does for the emitter, with the
effect's three handler fields as the preserved table. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftEffectFields

set_option maxRecDepth 2048
set_option maxHeartbeats 3000000

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput Eff)
open BeamcProofs.Ssa (bind_eq_ok)

abbrev EffectTable := Option (U32 × U32 × Bool) × Option U32 × U32

/-- The three fields of an effect the handler stack transition reads. -/
def fieldsOf (e : Eff) : EffectTable := (e.push, e.pop, e.trim)

/-- The fields of an effect with no handler transition. -/
def defaultFields : EffectTable := (none, none, 0#u32)

/-- A failed effect computation carries no handler transition. -/
def resultFields (r : core.result.Result Eff CompileError) : EffectTable :=
  match r with
  | .Ok e => fieldsOf e
  | .Err _ => defaultFields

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

theorem preserves_loop_inv {α β : Type} {body : α → Result (ControlFlow α β)}
    {cursor : α → EffectTable} {done : β → EffectTable} {start : α} {cursor0 : EffectTable}
    (initial : cursor start = cursor0)
    (step : ∀ a, cursor a = cursor0 → Preserves (body a) (flowTable cursor done) (cursor a)) :
    Preserves (loop body start) done cursor0 := by
  intro out run
  exact BeamcProofs.Opt.Escape.loop_success body (fun a => cursor a = cursor0)
    (fun x => done x = cursor0)
    (fun a b invariant edge => by
      have same : cursor b = cursor a := step a invariant (.cont b) edge
      exact same.trans invariant)
    (fun a b invariant edge => by
      have same : done b = cursor a := step a invariant (.done b) edge
      exact same.trans invariant)
    start out initial run

open Lean Meta Elab Tactic in
partial def splitProducts (goal : MVarId) (value : FVarId) : MetaM MVarId := goal.withContext do
  let type ← whnf (← inferType (mkFVar value))
  unless type.isAppOf ``Prod do return goal
  let #[subgoal] ← goal.cases value | throwError "expected a single product case"
  let goal ← splitProducts subgoal.mvarId subgoal.fields[0]!.fvarId!
  splitProducts goal subgoal.fields[1]!.fvarId!

open Lean Meta in
partial def proveFields (left right : Expr) (seen : Array FVarId := #[]) : MetaM Expr := do
  if ← isDefEq left right then return ← mkEqRefl right
  for decl in ← getLCtx do
    if !seen.contains decl.fvarId then
      if let some (_, a, b) := decl.type.eq? then
        let tracked := decl.userName == `retained || a.headBeta.getAppFn.isConstOf ``fieldsOf
        if tracked then
          if ← isDefEq left a then
            return ← mkEqTrans (mkFVar decl.fvarId) (← proveFields b right (seen.push decl.fvarId))
          if ← isDefEq left b then
            return ← mkEqTrans (← mkEqSymm (mkFVar decl.fvarId)) (← proveFields a right (seen.push decl.fvarId))
  throwError "effect fields do not follow from earlier operations: {left} = {right}"

open Lean Meta in
/-- Instantiate a worker theorem. Its trailing field premises follow from the
facts recorded so far. -/
def operationProof (action : Expr) : MetaM (Option Expr) := do
  let some operation := action.getAppFn.constName? | pure none
  unless (``FnLift).isPrefixOf operation do return none
  let proofName := `BeamcProofs.Sim.BeamToSsa.LiftEffectFields.Worker ++ operation.replacePrefix ``FnLift .anonymous
  unless (← getEnv).contains proofName do return none
  let mut proof := mkAppN (mkConst proofName) action.getAppArgs
  repeat
    let type ← whnfR (← inferType proof)
    let .forallE _ premise _ _ := type | break
    let some (_, a, b) := premise.eq? | break
    proof := mkApp proof (← proveFields a b)
  return some proof

open Lean Meta in
partial def projectedState (type value : Expr) : MetaM (Option Expr) := do
  let type ← whnf type
  if type.isConstOf ``Eff then return some (mkApp (mkConst ``fieldsOf) value)
  if type.isAppOf ``core.result.Result && type.appFn!.appArg!.isConstOf ``Eff then
    return some (mkApp (mkConst ``resultFields) value)
  if !type.isAppOf ``Prod then return none
  if let some field ← projectedState type.appFn!.appArg! (.proj ``Prod 0 value) then
    return some field
  projectedState type.appArg! (.proj ``Prod 1 value)

open Lean Meta in
def stateProjector (type : Expr) : MetaM (Option Expr) := do
  if !type.isAppOf ``Result then return none
  withLocalDeclD `out type.appArg! fun value => do
    let some fields ← projectedState type.appArg! value | return none
    return some (← mkLambdaFVars #[value] fields)

/-- The opcodes whose effect sets a handler field: catch (62), catch_end (63),
try (104), try_end (105), try_case (106) and trim (136). -/
def handlerOpcode (op : U16) : Bool :=
  op.bv = 62#16 || op.bv = 63#16 || op.bv = 104#16 || op.bv = 105#16 || op.bv = 106#16 || op.bv = 136#16

/-- A branch that sets a handler field must be one the caller excluded. -/
scoped macro "excluded_branch" : tactic =>
  `(tactic| (exfalso; simp_all [handlerOpcode]))

open Lean Meta Elab Tactic in
scoped elab "effect_step" : tactic => withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData.headBeta
  unless target.isAppOf ``Preserves do throwError "expected an effect postcondition"
  let #[_, action, _, before] := target.getAppArgs | throwError "incorrect postcondition"
  let written := action.consumeMData.headBeta
  let action ← if written.isAppOf ``Eq.ndrec_symm then pure written else whnfCore written
  if action.isAppOf ``Aeneas.Std.uncurry && action.getAppArgs.back!.isFVar then
    let changed ← splitProducts goal action.getAppArgs.back!.fvarId!
    if changed == goal then throwError "expected a product"
    replaceMainGoal [changed]
    return
  if let some matcher := action.getAppFn.constName? then
    if (``FnLift.effect_of).isPrefixOf matcher && (← getMatcherInfo? matcher).isSome then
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
        sub.assign (← proveFields (← whnfR a.headBeta) b)
        pure true
      catch _ => pure false
    if closed then
      replaceMainGoal []
    else
      replaceMainGoal [sub]
      evalTactic (← `(tactic| excluded_branch))
    return
  if action.isAppOf ``Aeneas.Std.bind || action.isAppOf ``Bind.bind then
    let first := action.getAppArgs[action.getAppNumArgs - 2]!.consumeMData.headBeta
    let [sub] ← goal.apply (← mkConstWithFreshMVarLevels ``preserves_bind)
      | throwError "expected a continuation"
    let (value, sub) ← sub.intro1
    let (step, sub) ← sub.intro1
    let (sub, earlier) ← sub.withContext do
      if let some proof ← operationProof first then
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
    | simp only [BeamcCore.Lift.ssa.lift.Eff.new,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | (exfalso; obtain ⟨⟩ := (‹_› : Aeneas.Std.Never))))

scoped macro "effect_fields" : tactic =>
  `(tactic| repeat' effect_step)

namespace Worker

theorem uses_x_range_loop.body (n : Std.U32) (e : ssa.lift.Eff) (i : Std.U32) :
    Preserves (FnLift.uses_x_range_loop.body n e i) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.uses_x_range_loop.body
  effect_fields

theorem uses_x_range_loop (e : ssa.lift.Eff) (n : Std.U32) (i : Std.U32) :
    Preserves (FnLift.uses_x_range_loop e n i) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.uses_x_range_loop
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.U32) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply uses_x_range_loop.body

theorem uses_x_range (e : ssa.lift.Eff) (n : Std.U32) :
    Preserves (FnLift.uses_x_range e n) (fun c => fieldsOf c) (fieldsOf e) :=
  uses_x_range_loop e n 0#u32

theorem fail_arg (self : ssa.lift.FnLift) (e : ssa.lift.Eff) (a : beam.BeamArg) :
    Preserves (FnLift.fail_arg self e a) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.fail_arg
  effect_fields

theorem def_arg (self : ssa.lift.FnLift) (e : ssa.lift.Eff) (a : beam.BeamArg) :
    Preserves (FnLift.def_arg self e a) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.def_arg
  effect_fields

theorem use_arg (self : ssa.lift.FnLift) (e : ssa.lift.Eff) (a : beam.BeamArg) :
    Preserves (FnLift.use_arg self e a) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.use_arg
  effect_fields

theorem effect_of_loop0.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop0.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop0.body
  effect_fields

theorem effect_of_loop0 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop0 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop0
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop0.body

theorem effect_of_loop1.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop1.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop1.body
  effect_fields

theorem effect_of_loop1 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop1 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop1
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop1.body

theorem effect_of_loop2.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop2.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop2.body
  effect_fields

theorem effect_of_loop2 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop2 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop2
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop2.body

theorem effect_of_loop3.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop3.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop3.body
  effect_fields

theorem effect_of_loop3 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop3 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop3
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop3.body

theorem effect_of_loop4.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop4.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop4.body
  effect_fields

theorem effect_of_loop4 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop4 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop4
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop4.body

theorem effect_of_loop5.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop5.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop5.body
  effect_fields

theorem effect_of_loop5 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop5 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop5
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop5.body

theorem effect_of_loop14.body (self : ssa.lift.FnLift) (l : Slice beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop14.body self l e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop14.body
  effect_fields

theorem effect_of_loop14 (self : ssa.lift.FnLift) (e : ssa.lift.Eff) (l : Slice beam.BeamArg) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop14 self e l k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop14
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop14.body

theorem effect_of_loop15.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop15.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop15.body
  effect_fields

theorem effect_of_loop15 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop15 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop15
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop15.body

theorem effect_of_loop16.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop16.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop16.body
  effect_fields

theorem effect_of_loop16 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop16 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop16
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop16.body

theorem effect_of_loop17.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop17.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop17.body
  effect_fields

theorem effect_of_loop17 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop17 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop17
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop17.body

theorem effect_of_loop18.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop18.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop18.body
  effect_fields

theorem effect_of_loop18 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop18 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop18
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop18.body

theorem effect_of_loop19.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop19.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop19.body
  effect_fields

theorem effect_of_loop19 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop19 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop19
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop19.body

theorem effect_of_loop20.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop20.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop20.body
  effect_fields

theorem effect_of_loop20 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop20 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop20
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop20.body

theorem effect_of_loop21.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop21.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop21.body
  effect_fields

theorem effect_of_loop21 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop21 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop21
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop21.body

theorem effect_of_loop22.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop22.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop22.body
  effect_fields

theorem effect_of_loop22 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop22 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop22
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop22.body

theorem effect_of_loop23.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop23.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop23.body
  effect_fields

theorem effect_of_loop23 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop23 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop23
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop23.body

theorem effect_of_loop24.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop24.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop24.body
  effect_fields

theorem effect_of_loop24 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop24 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop24
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop24.body

theorem effect_of_loop25.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop25.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop25.body
  effect_fields

theorem effect_of_loop25 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop25 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop25
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop25.body

theorem effect_of_loop26.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop26.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop26.body
  effect_fields

theorem effect_of_loop26 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop26 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop26
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop26.body

theorem effect_of_loop27.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop27.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop27.body
  effect_fields

theorem effect_of_loop27 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop27 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop27
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop27.body

theorem effect_of_loop28.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop28.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop28.body
  effect_fields

theorem effect_of_loop28 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop28 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop28
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop28.body

theorem effect_of_loop29.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop29.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop29.body
  effect_fields

theorem effect_of_loop29 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop29 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop29
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop29.body

theorem effect_of_loop30.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop30.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop30.body
  effect_fields

theorem effect_of_loop30 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop30 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop30
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop30.body

theorem effect_of_loop31.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop31.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop31.body
  effect_fields

theorem effect_of_loop31 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop31 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop31
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop31.body

theorem effect_of_loop32.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop32.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop32.body
  effect_fields

theorem effect_of_loop32 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop32 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop32
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop32.body

theorem effect_of_loop33.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop33.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop33.body
  effect_fields

theorem effect_of_loop33 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop33 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop33
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop33.body

theorem effect_of_loop34.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop34.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop34.body
  effect_fields

theorem effect_of_loop34 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop34 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop34
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop34.body

theorem effect_of_loop35.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop35.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop35.body
  effect_fields

theorem effect_of_loop35 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop35 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop35
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop35.body

theorem effect_of_loop36.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop36.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop36.body
  effect_fields

theorem effect_of_loop36 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop36 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop36
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop36.body

theorem effect_of_loop37.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop37.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop37.body
  effect_fields

theorem effect_of_loop37 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop37 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop37
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop37.body

theorem effect_of_loop38.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop38.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop38.body
  effect_fields

theorem effect_of_loop38 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop38 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop38
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop38.body

theorem effect_of_loop39.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop39.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop39.body
  effect_fields

theorem effect_of_loop39 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop39 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop39
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop39.body

theorem effect_of_loop40.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop40.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop40.body
  effect_fields

theorem effect_of_loop40 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop40 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop40
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop40.body

theorem effect_of_loop41.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop41.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop41.body
  effect_fields

theorem effect_of_loop41 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop41 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop41
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop41.body

theorem effect_of_loop42.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop42.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop42.body
  effect_fields

theorem effect_of_loop42 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop42 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop42
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop42.body

theorem effect_of_loop43.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop43.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop43.body
  effect_fields

theorem effect_of_loop43 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop43 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop43
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop43.body

theorem effect_of_loop44.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop44.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop44.body
  effect_fields

theorem effect_of_loop44 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop44 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop44
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop44.body

theorem effect_of_loop45.body (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop45.body self a e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop45.body
  effect_fields

theorem effect_of_loop45 (self : ssa.lift.FnLift) (a : alloc.vec.Vec beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop45 self a e k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop45
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop45.body

theorem effect_of_loop46.body (self : ssa.lift.FnLift) (l : Slice beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop46.body self l e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop46.body
  effect_fields

theorem effect_of_loop46 (self : ssa.lift.FnLift) (e : ssa.lift.Eff) (l : Slice beam.BeamArg) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop46 self e l k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop46
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop46.body

theorem effect_of_loop49.body (self : ssa.lift.FnLift) (l : Slice beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop49.body self l e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop49.body
  effect_fields

theorem effect_of_loop49 (self : ssa.lift.FnLift) (e : ssa.lift.Eff) (l : Slice beam.BeamArg) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop49 self e l k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop49
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop49.body

theorem effect_of_loop50.body (self : ssa.lift.FnLift) (l : Slice beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop50.body self l e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop50.body
  effect_fields

theorem effect_of_loop50 (self : ssa.lift.FnLift) (e : ssa.lift.Eff) (l : Slice beam.BeamArg) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop50 self e l k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop50
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop50.body

theorem effect_of_loop51.body (self : ssa.lift.FnLift) (s : Slice String) (a : Array Std.U32 7#usize) (s1 : String) (v : alloc.vec.Vec String) (v1 : alloc.vec.Vec beam.ExportEntry) (v2 : alloc.vec.Vec beam.ImportEntry) (v3 : alloc.vec.Vec beam.FunEntry) (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v5 : alloc.vec.Vec beam.NativeRecordDef) (v6 : alloc.vec.Vec beam.LineEntry) (v7 : alloc.vec.Vec Std.U8) (v8 : alloc.vec.Vec beam.BeamInstr) (i : Std.U32) (i1 : Std.U32) (i2 : Std.U32) (v9 : alloc.vec.Vec beam.ExportEntry) (v10 : alloc.vec.Vec Std.U8) (v11 : alloc.vec.Vec String) (v12 : alloc.vec.Vec Std.U8) (v13 : alloc.vec.Vec Std.U8) (v14 : alloc.vec.Vec Std.U8) (o : Option (Std.U32 × Std.U32)) (v15 : alloc.vec.Vec (Std.U32 × Std.U32)) (i3 : Std.U32) (mc : ssa.program.ModCtx) (s2 : Slice ssa.LitNode) (idx : Std.Usize) (l : Slice beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) (base : fieldsOf e = defaultFields) :
    Preserves (FnLift.effect_of_loop51.body self s a s1 v v1 v2 v3 v4 v5 v6 v7 v8 i i1 i2 v9 v10 v11 v12 v13 v14 o v15 i3 mc s2 idx l e k) (flowTable (fun c => fieldsOf c.1) (fun c => resultFields c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop51.body
  effect_fields

theorem effect_of_loop51 (self : ssa.lift.FnLift) (s : Slice String) (a : Array Std.U32 7#usize) (s1 : String) (v : alloc.vec.Vec String) (v1 : alloc.vec.Vec beam.ExportEntry) (v2 : alloc.vec.Vec beam.ImportEntry) (v3 : alloc.vec.Vec beam.FunEntry) (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v5 : alloc.vec.Vec beam.NativeRecordDef) (v6 : alloc.vec.Vec beam.LineEntry) (v7 : alloc.vec.Vec Std.U8) (v8 : alloc.vec.Vec beam.BeamInstr) (i : Std.U32) (i1 : Std.U32) (i2 : Std.U32) (v9 : alloc.vec.Vec beam.ExportEntry) (v10 : alloc.vec.Vec Std.U8) (v11 : alloc.vec.Vec String) (v12 : alloc.vec.Vec Std.U8) (v13 : alloc.vec.Vec Std.U8) (v14 : alloc.vec.Vec Std.U8) (o : Option (Std.U32 × Std.U32)) (v15 : alloc.vec.Vec (Std.U32 × Std.U32)) (i3 : Std.U32) (mc : ssa.program.ModCtx) (s2 : Slice ssa.LitNode) (idx : Std.Usize) (e : ssa.lift.Eff) (l : Slice beam.BeamArg) (k : Std.Usize) (base : fieldsOf e = defaultFields) :
    Preserves (FnLift.effect_of_loop51 self s a s1 v v1 v2 v3 v4 v5 v6 v7 v8 i i1 i2 v9 v10 v11 v12 v13 v14 o v15 i3 mc s2 idx e l k) (fun c => resultFields c) (defaultFields) := by
  unfold FnLift.effect_of_loop51
  refine preserves_loop_inv (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1) (cursor0 := defaultFields) base ?_
  rintro ⟨x0, x1⟩ held
  exact effect_of_loop51.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ held

theorem effect_of_loop52.body (self : ssa.lift.FnLift) (l : Slice beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop52.body self l e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop52.body
  effect_fields

theorem effect_of_loop52 (self : ssa.lift.FnLift) (e : ssa.lift.Eff) (l : Slice beam.BeamArg) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop52 self e l k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop52
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop52.body

theorem effect_of_loop53.body (self : ssa.lift.FnLift) (l : Slice beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop53.body self l e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop53.body
  effect_fields

theorem effect_of_loop53 (self : ssa.lift.FnLift) (e : ssa.lift.Eff) (l : Slice beam.BeamArg) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop53 self e l k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop53
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop53.body

theorem effect_of_loop54.body (self : ssa.lift.FnLift) (l : Slice beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop54.body self l e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop54.body
  effect_fields

theorem effect_of_loop54 (self : ssa.lift.FnLift) (e : ssa.lift.Eff) (l : Slice beam.BeamArg) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop54 self e l k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop54
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop54.body

theorem effect_of_loop55.body (self : ssa.lift.FnLift) (l : Slice beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop55.body self l e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop55.body
  effect_fields

theorem effect_of_loop55 (self : ssa.lift.FnLift) (e : ssa.lift.Eff) (l : Slice beam.BeamArg) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop55 self e l k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop55
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop55.body

theorem effect_of_loop56.body (self : ssa.lift.FnLift) (l : Slice beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop56.body self l e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop56.body
  effect_fields

theorem effect_of_loop56 (self : ssa.lift.FnLift) (e : ssa.lift.Eff) (l : Slice beam.BeamArg) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop56 self e l k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop56
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop56.body

theorem effect_of_loop57.body (self : ssa.lift.FnLift) (l : Slice beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop57.body self l e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop57.body
  effect_fields

theorem effect_of_loop57 (self : ssa.lift.FnLift) (e : ssa.lift.Eff) (l : Slice beam.BeamArg) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop57 self e l k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop57
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop57.body

theorem effect_of_loop58.body (self : ssa.lift.FnLift) (l : Slice beam.BeamArg) (e : ssa.lift.Eff) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop58.body self l e k) (flowTable (fun c => fieldsOf c.1) (fun c => fieldsOf c)) (fieldsOf e) := by
  unfold FnLift.effect_of_loop58.body
  effect_fields

theorem effect_of_loop58 (self : ssa.lift.FnLift) (e : ssa.lift.Eff) (l : Slice beam.BeamArg) (k : Std.Usize) :
    Preserves (FnLift.effect_of_loop58 self e l k) (fun c => fieldsOf c) (fieldsOf e) := by
  unfold FnLift.effect_of_loop58
  apply preserves_loop (cursor := fun (c : ssa.lift.Eff × Std.Usize) => fieldsOf c.1)
  rintro ⟨x0, x1⟩
  apply effect_of_loop58.body


/-- Every other instruction's effect has no handler transition. -/
theorem effect_of (self : FnLift) (input : LiftInput) (idx : Usize) {ins : beam.BeamInstr}
    (atIndex : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr) input.m.code idx = ok ins)
    (other : handlerOpcode ins.opcode = false) :
    Preserves (FnLift.effect_of self input idx) (fun c => resultFields c) defaultFields := by
  unfold FnLift.effect_of
  rw [atIndex, bind_ok]
  effect_fields

end Worker

end BeamcProofs.Sim.BeamToSsa.LiftEffectFields
