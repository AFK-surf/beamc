import BeamcProofs.Sim.BeamToSsa.LiftLiteral

namespace BeamcProofs.Sim.BeamToSsa.LiftEmissionEffects

set_option maxRecDepth 2048
set_option maxHeartbeats 3000000

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

abbrev EffectTable := Usize × alloc.vec.Vec BeamcCore.Lift.ssa.lift.Eff × alloc.vec.Vec Usize ×
  alloc.vec.Vec (Option (alloc.vec.Vec (U32 × U32 × Bool))) × alloc.vec.Vec (alloc.vec.Vec U32) ×
  alloc.vec.Vec U32 × BeamcCore.Lift.ssa.lift.Layout × U32

/-- The fields emission only reads: the handler effect table and its base,
the block starts, the analysed handler stacks at block entry, the block
parameter registers, the block numbers, the register layout and the
function's literal base (`lit_base`, set once when the function state is built). -/
def effectTable (state : FnLift) : EffectTable :=
  (state.fi.start, state.effs, state.bstart, state.entry_state, state.param_regs, state.ssa_of, state.lay,
    state.lit_base)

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

def stackLoopFields (out : (alloc.vec.Vec ssa.LitNode) × U32 × ssa.program.FuncInfo ×
    U32 × U32 × U32 × (alloc.vec.Vec Usize) × (alloc.vec.Vec Usize) × (alloc.vec.Vec U32) ×
    (alloc.vec.Vec ssa.lift.Eff) × (alloc.vec.Vec (Option (alloc.vec.Vec (U32 × U32 × Bool)))) ×
    (alloc.vec.Vec U64) × (alloc.vec.Vec ssa.SsaBlock) × (alloc.vec.Vec ssa.ValType) ×
    (alloc.vec.Vec U32) × (alloc.vec.Vec (alloc.vec.Vec U32)) ×
    (alloc.vec.Vec (Option ssa.ValId)) × (Option U32) × (alloc.vec.Vec (U32 × U32 × Bool))) :
    EffectTable :=
  match out with
  | (_, litBase, fi, nx, ny, nf, starts, _, _, effects, entries, _, _, _, numbers, params, _, _, _) =>
    (fi.start, effects, starts, entries, params, numbers, ⟨nx, ny, nf⟩, litBase)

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
  let proofName := Name.str `BeamcProofs.Sim.BeamToSsa.LiftEmissionEffects.Worker operation.getString!
  unless (← getEnv).contains proofName do return none
  return some (mkAppN (mkConst proofName) action.getAppArgs)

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
partial def projectedState (type value : Expr) : MetaM (Option Expr) := do
  let type ← whnf type
  if type.isConstOf ``FnLift then return some value
  if !type.isAppOf ``Prod then return none
  if let some field ← projectedState type.appFn!.appArg! (.proj ``Prod 0 value) then
    return some field
  projectedState type.appArg! (.proj ``Prod 1 value)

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
    sub.withContext do
      let some (_, a, b) := (← instantiateMVars (← sub.getType)).eq?
        | throwError "missing field equality"
      sub.assign (← proveFields a.headBeta b)
    replaceMainGoal []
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
    | simp only [uncurry_apply_pair, alloc.vec.Vec.deref_mut, lift, bind_ok]))

scoped macro "emission_effects" : tactic =>
  `(tactic| repeat' emission_step)

namespace Worker

theorem emit (self : FnLift) (ins : ssa.SsaInstr) :
    Preserves (FnLift.emit self ins) effectTable (effectTable self) := by
  unfold FnLift.emit
  emission_effects

theorem new_val (self : FnLift) (t : ssa.ValType) :
    Preserves (FnLift.new_val self t) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.new_val
  emission_effects

theorem emit_constant (self : FnLift) (constant : ssa.lift.TermConstant) :
    Preserves (FnLift.emit_constant self constant) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.emit_constant
  emission_effects

theorem const_atom_g (self : FnLift) (g : U32) :
    Preserves (FnLift.const_atom_g self g) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.const_atom_g
  emission_effects

theorem clobber_x_loop.body (self : FnLift) (r : U32) :
    Preserves (FnLift.clobber_x_loop.body self r) (flowTable (fun cursor => effectTable cursor.1)
      stackLoopFields) (effectTable self) := by
  unfold FnLift.clobber_x_loop.body
  emission_effects

theorem clobber_x_loop (self : FnLift) (r : U32) :
    Preserves (FnLift.clobber_x_loop self r) stackLoopFields (effectTable self) := by
  unfold FnLift.clobber_x_loop
  apply preserves_loop (cursor := fun (cursor : FnLift × U32) => effectTable cursor.1)
  rintro ⟨x0, x1⟩
  apply clobber_x_loop.body

theorem clobber_x (self : FnLift) :
    Preserves (FnLift.clobber_x self) effectTable (effectTable self) := by
  unfold FnLift.clobber_x
  emission_effects

theorem emit_in (self : FnLift) (b : U32) (ins : ssa.SsaInstr) :
    Preserves (FnLift.emit_in self b ins) effectTable (effectTable self) := by
  unfold FnLift.emit_in
  emission_effects

theorem new_block (self : FnLift) :
    Preserves (FnLift.new_block self) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.new_block
  emission_effects

theorem trampoline (self : FnLift) (input : LiftInput) (lab : U32) («at» : Usize) :
    Preserves (FnLift.trampoline self input lab «at») (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.trampoline
  emission_effects

theorem exc_edge (self : FnLift) (input : LiftInput) («at» : Usize) :
    Preserves (FnLift.exc_edge self input «at») (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.exc_edge
  emission_effects

theorem push_lit (self : FnLift) (n : ssa.LitNode) :
    Preserves (FnLift.push_lit self n) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.push_lit
  emission_effects

theorem const_small (self : FnLift) (v : I64) :
    Preserves (FnLift.const_small self v) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.const_small
  emission_effects

theorem read (self : FnLift) (input : LiftInput) (a : beam.BeamArg) («at» : Usize) :
    Preserves (FnLift.read self input a «at») (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.read
  emission_effects

theorem read_list_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule) (mc :
    ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (l : Slice beam.BeamArg) («at» : Usize) (self : FnLift)
    (v : alloc.vec.Vec ssa.ValId) (k : Usize) :
    Preserves (FnLift.read_list_loop.body s a bm mc s1 l «at» self v k) (flowTable (fun cursor =>
      effectTable cursor.1) (fun out => effectTable out.2)) (effectTable self) := by
  unfold FnLift.read_list_loop.body
  emission_effects

theorem read_list_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (l : Slice beam.BeamArg) («at» : Usize) (v :
    alloc.vec.Vec ssa.ValId) (k : Usize) :
    Preserves (FnLift.read_list_loop self s a bm mc s1 l «at» v k) (fun out => effectTable out.2)
      (effectTable self) := by
  unfold FnLift.read_list_loop
  apply preserves_loop (cursor := fun (cursor : FnLift × (alloc.vec.Vec ssa.ValId) × Usize) =>
    effectTable cursor.1)
  rintro ⟨x0, x1, x2⟩
  apply read_list_loop.body

theorem read_list (self : FnLift) (input : LiftInput) (l : Slice beam.BeamArg) («at» : Usize) :
    Preserves (FnLift.read_list self input l «at») (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.read_list
  emission_effects

theorem terminate (self : FnLift) (t : ssa.SsaTerm) :
    Preserves (FnLift.terminate self t) effectTable (effectTable self) := by
  unfold FnLift.terminate
  emission_effects

theorem write (self : FnLift) (input : LiftInput) (a : beam.BeamArg) (v : ssa.ValId) («at» : Usize) :
    Preserves (FnLift.write self input a v «at») (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.write
  emission_effects

theorem lift_apply_or_make_fun (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16)
    (idx : Usize) :
    Preserves (FnLift.lift_apply_or_make_fun self input a op idx) (fun out => effectTable out.2)
      (effectTable self) := by
  unfold FnLift.lift_apply_or_make_fun
  emission_effects

theorem fail_edge (self : FnLift) (input : LiftInput) (a : beam.BeamArg) («at» : Usize) :
    Preserves (FnLift.fail_edge self input a «at») (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.fail_edge
  emission_effects

theorem lift_bs_segment (self : FnLift) (input : LiftInput) (l : Slice beam.BeamArg) (k : Usize) (args :
    alloc.vec.Vec ssa.ValId) (idx : Usize) :
    Preserves (FnLift.lift_bs_segment self input l k args idx) (fun out => effectTable out.2.1)
      (effectTable self) := by
  unfold FnLift.lift_bs_segment
  emission_effects

theorem lift_bs_segments_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule) (mc
    : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg) (idx : Usize) (self :
    FnLift) (segments : alloc.vec.Vec ssa.BsSegment) (args : alloc.vec.Vec ssa.ValId) (k : Usize) :
    Preserves (FnLift.lift_bs_segments_loop.body s a bm mc s1 entries idx self segments args k)
      (flowTable (fun cursor => effectTable cursor.1) (fun out => effectTable out.2)) (effectTable self)
      := by
  unfold FnLift.lift_bs_segments_loop.body
  emission_effects

theorem lift_bs_segments_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize) (bm :
    beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg)
    (idx : Usize) (segments : alloc.vec.Vec ssa.BsSegment) (args : alloc.vec.Vec ssa.ValId) (k : Usize) :
    Preserves (FnLift.lift_bs_segments_loop self s a bm mc s1 entries idx segments args k) (fun out =>
      effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_bs_segments_loop
  apply preserves_loop (cursor := fun (cursor : FnLift × (alloc.vec.Vec ssa.BsSegment) × (alloc.vec.Vec
    ssa.ValId) × Usize) => effectTable cursor.1)
  rintro ⟨x0, x1, x2, x3⟩
  apply lift_bs_segments_loop.body

theorem lift_bs_segments (self : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg) (idx : Usize) :
    Preserves (FnLift.lift_bs_segments self input entries idx) (fun out => effectTable out.2)
      (effectTable self) := by
  unfold FnLift.lift_bs_segments
  emission_effects

theorem lift_bs_create (self : FnLift) (input : LiftInput) (idx : Usize) :
    Preserves (FnLift.lift_bs_create self input idx) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_bs_create
  emission_effects

theorem prim0 (self : FnLift) (op : ssa.PrimOp) (args : alloc.vec.Vec ssa.ValId) (fail1 : Option ssa.BlockId) :
    Preserves (FnLift.prim0 self op args fail1) effectTable (effectTable self) := by
  unfold FnLift.prim0
  emission_effects

theorem prim1 (self : FnLift) (op : ssa.PrimOp) (args : alloc.vec.Vec ssa.ValId) (t : ssa.ValType) (fail1
    : Option ssa.BlockId) :
    Preserves (FnLift.prim1 self op args t fail1) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.prim1
  emission_effects

theorem branch_on (self : FnLift) (input : LiftInput) (cond : ssa.ValId) (fail_lab : U32) («at» : Usize) :
    Preserves (FnLift.branch_on self input cond fail_lab «at») (fun out => effectTable out.2)
      (effectTable self) := by
  unfold FnLift.branch_on
  emission_effects

theorem test (self : FnLift) (input : LiftInput) (op : ssa.PrimOp) (args : alloc.vec.Vec ssa.ValId)
    (fail_lab : U32) («at» : Usize) :
    Preserves (FnLift.test self input op args fail_lab «at») (fun out => effectTable out.2) (effectTable
      self) := by
  unfold FnLift.test
  emission_effects

theorem lift_bs_match_command (self : FnLift) (input : LiftInput) (l : Slice beam.BeamArg) (k : Usize)
    (ctx_v : ssa.ValId) (fail_lab : U32) (idx : Usize) :
    Preserves (FnLift.lift_bs_match_command self input l k ctx_v fail_lab idx) (fun out => effectTable
      out.2) (effectTable self) := by
  unfold FnLift.lift_bs_match_command
  emission_effects

end Worker

end BeamcProofs.Sim.BeamToSsa.LiftEmissionEffects
