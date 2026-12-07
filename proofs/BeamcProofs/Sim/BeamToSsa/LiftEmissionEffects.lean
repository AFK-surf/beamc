import BeamcProofs.Sim.BeamToSsa.LiftLiteral

namespace BeamcProofs.Sim.BeamToSsa.LiftEmissionEffects

set_option maxRecDepth 2048
set_option maxHeartbeats 3000000

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

private abbrev EffectTable := Usize × alloc.vec.Vec BeamcCore.Lift.ssa.lift.Eff × alloc.vec.Vec Usize ×
  alloc.vec.Vec (Option (alloc.vec.Vec (U32 × U32 × Bool)))

/-- The fields emission only reads: the handler effect table and its base,
the block starts and the analysed handler stacks at block entry. -/
private def effectTable (state : FnLift) : EffectTable :=
  (state.fi.start, state.effs, state.bstart, state.entry_state)

private def Preserves (action : Result α) (table : α → EffectTable) (before : EffectTable) : Prop :=
  ∀ value, action = ok value → table value = before

private theorem preserves_bind {first : Result α} {next : α → Result β}
    {table : β → EffectTable} {before : EffectTable}
    (rest : ∀ value, first = ok value → Preserves (next value) table before) :
    Preserves (Std.bind first next) table before := by
  intro out run
  obtain ⟨value, step, run⟩ := (bind_eq_ok _ _ _).mp run
  exact rest value step out run

private theorem preserves_ok {value : α} {table : α → EffectTable} {before : EffectTable}
    (same : table value = before) : Preserves (ok value) table before := by
  intro out run
  obtain rfl := Result.ok_injective run
  exact same

private theorem preserves_fail {error : Error} {table : α → EffectTable} {before : EffectTable} :
    Preserves (fail error) table before := by
  intro _ run
  exact (fail_not_ok run).elim

private theorem preserves_ite {condition : Prop} [Decidable condition]
    {yes no : Result α} {table : α → EffectTable} {before : EffectTable}
    (whenTrue : condition → Preserves yes table before)
    (whenFalse : ¬condition → Preserves no table before) :
    Preserves (if condition then yes else no) table before := by
  by_cases h : condition
  · simpa only [ite_eq_left h] using whenTrue h
  · simpa only [ite_eq_right h] using whenFalse h

private theorem preserves_dite {condition : Prop} [Decidable condition]
    {yes : condition → Result α} {no : ¬condition → Result α}
    {table : α → EffectTable} {before : EffectTable}
    (whenTrue : ∀ h, Preserves (yes h) table before)
    (whenFalse : ∀ h, Preserves (no h) table before) :
    Preserves (dite condition yes no) table before := by
  by_cases h : condition
  · simpa only [dite_eq_left h] using whenTrue h
  · simpa only [dite_eq_right h] using whenFalse h

private theorem preserves_transport {i j : ι} {cast : j = i}
    {action : Result α} {table : α → EffectTable} {before : EffectTable}
    (preserved : Preserves action table before) :
    Preserves (Eq.ndrec_symm (motive := fun _ => Result α) action cast) table before := by
  cases cast
  exact preserved

private theorem preserves_from {action : Result α} {table : α → EffectTable}
    {before current : EffectTable}
    (run : Preserves action table current) (fields : current = before) :
    Preserves action table before := fun value out => (run value out).trans fields

private def stackLoopFields (out : (alloc.vec.Vec ssa.LitNode) × U32 × ssa.program.FuncInfo ×
    U32 × U32 × U32 × (alloc.vec.Vec Usize) × (alloc.vec.Vec Usize) × (alloc.vec.Vec U32) ×
    (alloc.vec.Vec ssa.lift.Eff) × (alloc.vec.Vec (Option (alloc.vec.Vec (U32 × U32 × Bool)))) ×
    (alloc.vec.Vec U64) × (alloc.vec.Vec ssa.SsaBlock) × (alloc.vec.Vec ssa.ValType) ×
    (alloc.vec.Vec U32) × (alloc.vec.Vec (alloc.vec.Vec U32)) ×
    (alloc.vec.Vec (Option ssa.ValId)) × (Option U32) × (alloc.vec.Vec (U32 × U32 × Bool))) :
    EffectTable :=
  match out with
  | (_, _, fi, _, _, _, starts, _, _, effects, entries, _, _, _, _, _, _, _, _) => (fi.start, effects, starts, entries)

private def flowTable (cursor : α → EffectTable) (done : β → EffectTable) :
    ControlFlow α β → EffectTable
  | .cont next => cursor next
  | .done out => done out

private theorem preserves_loop {α β : Type} {body : α → Result (ControlFlow α β)}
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
private partial def splitProducts (goal : MVarId) (value : FVarId) : MetaM MVarId := goal.withContext do
  let type ← whnf (← inferType (mkFVar value))
  unless type.isAppOf ``Prod do return goal
  let #[subgoal] ← goal.cases value | throwError "expected a single product case"
  let goal ← splitProducts subgoal.mvarId subgoal.fields[0]!.fvarId!
  splitProducts goal subgoal.fields[1]!.fvarId!

open Lean Meta in
private def operationProof (action : Expr) : MetaM (Option Expr) := do
  let some operation := action.getAppFn.constName? | pure none
  unless (``FnLift).isPrefixOf operation do return none
  let proofName := Name.str `BeamcProofs.Sim.BeamToSsa.LiftEmissionEffects.Worker operation.getString!
  unless (← getEnv).contains proofName do return none
  return some (mkAppN (mkConst proofName) action.getAppArgs)

open Lean Meta in
private partial def proveFields (left right : Expr) (seen : Array FVarId := #[]) : MetaM Expr := do
  if ← isDefEq left right then return ← mkEqRefl right
  for decl in ← getLCtx do
    if !seen.contains decl.fvarId then
      if let some (_, a, b) := decl.type.eq? then
        if decl.userName == `retained || a.headBeta.getAppFn.isConstOf ``effectTable then
          if ← isDefEq left a then
            return ← mkEqTrans (mkFVar decl.fvarId) (← proveFields b right (seen.push decl.fvarId))
  throwError "emission fields do not follow from earlier operations: {left} = {right}"

open Lean Meta in
private partial def projectedState (type value : Expr) : MetaM (Option Expr) := do
  let type ← whnf type
  if type.isConstOf ``FnLift then return some value
  if !type.isAppOf ``Prod then return none
  if let some field ← projectedState type.appFn!.appArg! (.proj ``Prod 0 value) then
    return some field
  projectedState type.appArg! (.proj ``Prod 1 value)

open Lean Meta in
private def stateProjector (type : Expr) : MetaM (Option Expr) := do
  if !type.isAppOf ``Result then return none
  withLocalDeclD `out type.appArg! fun value => do
    let some state ← projectedState type.appArg! value | return none
    return some (← mkLambdaFVars #[value] (mkApp (mkConst ``effectTable) state))

open Lean Meta Elab Tactic in
local elab "emission_step" : tactic => withMainContext do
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

local macro "emission_effects" : tactic =>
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

theorem lift_bs_match_loop.body (s : Slice String) (a : Array U32 7#usize) (s1 : String) (v :
    alloc.vec.Vec String) (v1 : alloc.vec.Vec beam.ExportEntry) (v2 : alloc.vec.Vec beam.ImportEntry) (v3
    : alloc.vec.Vec beam.FunEntry) (v4 : alloc.vec.Vec (alloc.vec.Vec U8)) (v5 : alloc.vec.Vec
    beam.NativeRecordDef) (v6 : alloc.vec.Vec beam.LineEntry) (v7 : alloc.vec.Vec U8) (v8 : alloc.vec.Vec
    beam.BeamInstr) (i : U32) (i1 : U32) (i2 : U32) (v9 : alloc.vec.Vec beam.ExportEntry) (v10 :
    alloc.vec.Vec U8) (v11 : alloc.vec.Vec String) (v12 : alloc.vec.Vec U8) (v13 : alloc.vec.Vec U8) (v14
    : alloc.vec.Vec U8) (o : Option (U32 × U32)) (v15 : alloc.vec.Vec (U32 × U32)) (i3 : U32) (mc :
    ssa.program.ModCtx) (s2 : Slice ssa.LitNode) (idx : Usize) (fail_lab : U32) (ctx_v : ssa.ValId) (l :
    Slice beam.BeamArg) (self : FnLift) (k : Usize) :
    Preserves (FnLift.lift_bs_match_loop.body s a s1 v v1 v2 v3 v4 v5 v6 v7 v8 i i1 i2 v9 v10 v11 v12 v13
      v14 o v15 i3 mc s2 idx fail_lab ctx_v l self k) (flowTable (fun cursor => effectTable cursor.1)
      (fun out => effectTable out.2)) (effectTable self) := by
  unfold FnLift.lift_bs_match_loop.body
  emission_effects

theorem lift_bs_match_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize) (s1 : String) (v :
    alloc.vec.Vec String) (v1 : alloc.vec.Vec beam.ExportEntry) (v2 : alloc.vec.Vec beam.ImportEntry) (v3
    : alloc.vec.Vec beam.FunEntry) (v4 : alloc.vec.Vec (alloc.vec.Vec U8)) (v5 : alloc.vec.Vec
    beam.NativeRecordDef) (v6 : alloc.vec.Vec beam.LineEntry) (v7 : alloc.vec.Vec U8) (v8 : alloc.vec.Vec
    beam.BeamInstr) (i : U32) (i1 : U32) (i2 : U32) (v9 : alloc.vec.Vec beam.ExportEntry) (v10 :
    alloc.vec.Vec U8) (v11 : alloc.vec.Vec String) (v12 : alloc.vec.Vec U8) (v13 : alloc.vec.Vec U8) (v14
    : alloc.vec.Vec U8) (o : Option (U32 × U32)) (v15 : alloc.vec.Vec (U32 × U32)) (i3 : U32) (mc :
    ssa.program.ModCtx) (s2 : Slice ssa.LitNode) (idx : Usize) (fail_lab : U32) (ctx_v : ssa.ValId) (l :
    Slice beam.BeamArg) (k : Usize) :
    Preserves (FnLift.lift_bs_match_loop self s a s1 v v1 v2 v3 v4 v5 v6 v7 v8 i i1 i2 v9 v10 v11 v12 v13
      v14 o v15 i3 mc s2 idx fail_lab ctx_v l k) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_bs_match_loop
  apply preserves_loop (cursor := fun (cursor : FnLift × Usize) => effectTable cursor.1)
  rintro ⟨x0, x1⟩
  apply lift_bs_match_loop.body

theorem lift_bs_match (self : FnLift) (input : LiftInput) (idx : Usize) :
    Preserves (FnLift.lift_bs_match self input idx) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_bs_match
  emission_effects

theorem lift_bitstring (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    Preserves (FnLift.lift_bitstring self input a op idx) (fun out => effectTable out.2) (effectTable
      self) := by
  unfold FnLift.lift_bitstring
  emission_effects

theorem lift_data (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    Preserves (FnLift.lift_data self input a op idx) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_data
  emission_effects

theorem apply_hstack (self : FnLift) (input : LiftInput) (idx : Usize) :
    Preserves (FnLift.apply_hstack self input idx) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.apply_hstack
  emission_effects

theorem raise_error (self : FnLift) (input : LiftInput) (reason : ssa.ValId) («at» : Usize) :
    Preserves (FnLift.raise_error self input reason «at») (fun out => effectTable out.2) (effectTable
      self) := by
  unfold FnLift.raise_error
  emission_effects

theorem raise_tagged (self : FnLift) (input : LiftInput) (tag_atom : U32) (a : beam.BeamArg) («at» : Usize) :
    Preserves (FnLift.raise_tagged self input tag_atom a «at») (fun out => effectTable out.2)
      (effectTable self) := by
  unfold FnLift.raise_tagged
  emission_effects

theorem lift_exception (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    Preserves (FnLift.lift_exception self input a op idx) (fun out => effectTable out.2) (effectTable
      self) := by
  unfold FnLift.lift_exception
  emission_effects

theorem read_f (self : FnLift) (input : LiftInput) (a : beam.BeamArg) («at» : Usize) :
    Preserves (FnLift.read_f self input a «at») (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.read_f
  emission_effects

theorem lift_float (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    Preserves (FnLift.lift_float self input a op idx) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_float
  emission_effects

theorem lift_fun_call (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx :
    Usize) (b : Usize) :
    Preserves (FnLift.lift_fun_call self input a op idx b) (fun out => effectTable out.2) (effectTable
      self) := by
  unfold FnLift.lift_fun_call
  emission_effects

theorem lift_select_comparison (self : FnLift) (input : LiftInput) (value : ssa.ValId) (key :
    beam.BeamArg) (target : beam.BeamArg) (idx : Usize) :
    Preserves (FnLift.lift_select_comparison self input value key target idx) (fun out => effectTable
      out.2) (effectTable self) := by
  unfold FnLift.lift_select_comparison
  emission_effects

theorem lift_select_fallback_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (value : ssa.ValId) (entries : Slice beam.BeamArg)
    (idx : Usize) (self : FnLift) (k : Usize) :
    Preserves (FnLift.lift_select_fallback_loop.body s a bm mc s1 value entries idx self k) (flowTable
      (fun cursor => effectTable cursor.1) (fun out => effectTable out.2)) (effectTable self) := by
  unfold FnLift.lift_select_fallback_loop.body
  emission_effects

theorem lift_select_fallback_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize) (bm :
    beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (value : ssa.ValId) (entries :
    Slice beam.BeamArg) (idx : Usize) (k : Usize) :
    Preserves (FnLift.lift_select_fallback_loop self s a bm mc s1 value entries idx k) (fun out =>
      effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_select_fallback_loop
  apply preserves_loop (cursor := fun (cursor : FnLift × Usize) => effectTable cursor.1)
  rintro ⟨x0, x1⟩
  apply lift_select_fallback_loop.body

theorem lift_select_fallback (self : FnLift) (input : LiftInput) (value : ssa.ValId) (entries : Slice
    beam.BeamArg) (idx : Usize) :
    Preserves (FnLift.lift_select_fallback self input value entries idx) (fun out => effectTable out.2)
      (effectTable self) := by
  unfold FnLift.lift_select_fallback
  emission_effects

theorem lift_select (self : FnLift) (input : LiftInput) (idx : Usize) :
    Preserves (FnLift.lift_select self input idx) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_select
  emission_effects

theorem lift_guard (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    Preserves (FnLift.lift_guard self input a op idx) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_guard
  emission_effects

theorem read_map_keys_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule) (mc :
    ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg) (idx : Usize) (self :
    FnLift) (keys : alloc.vec.Vec ssa.ValId) (dsts : alloc.vec.Vec ssa.ValId) (k : Usize) :
    Preserves (FnLift.read_map_keys_loop.body s a bm mc s1 entries idx self keys dsts k) (flowTable (fun
      cursor => effectTable cursor.1) (fun out => effectTable out.2.1)) (effectTable self) := by
  unfold FnLift.read_map_keys_loop.body
  emission_effects

theorem read_map_keys_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize) (bm :
    beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg)
    (keys : alloc.vec.Vec ssa.ValId) (dsts : alloc.vec.Vec ssa.ValId) (idx : Usize) (k : Usize) :
    Preserves (FnLift.read_map_keys_loop self s a bm mc s1 entries keys dsts idx k) (fun out =>
      effectTable out.2.1) (effectTable self) := by
  unfold FnLift.read_map_keys_loop
  apply preserves_loop (cursor := fun (cursor : FnLift × (alloc.vec.Vec ssa.ValId) × (alloc.vec.Vec
    ssa.ValId) × Usize) => effectTable cursor.1)
  rintro ⟨x0, x1, x2, x3⟩
  apply read_map_keys_loop.body

theorem read_map_keys (self : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg) (keys :
    alloc.vec.Vec ssa.ValId) (dsts : alloc.vec.Vec ssa.ValId) (idx : Usize) :
    Preserves (FnLift.read_map_keys self input entries keys dsts idx) (fun out => effectTable out.2.1)
      (effectTable self) := by
  unfold FnLift.read_map_keys
  emission_effects

theorem write_element_dsts_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg) (dsts : Slice
    ssa.ValId) (idx : Usize) (self : FnLift) (k : Usize) :
    Preserves (FnLift.write_element_dsts_loop.body s a bm mc s1 entries dsts idx self k) (flowTable (fun
      cursor => effectTable cursor.1) (fun out => effectTable out.2)) (effectTable self) := by
  unfold FnLift.write_element_dsts_loop.body
  emission_effects

theorem write_element_dsts_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize) (bm :
    beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg)
    (dsts : Slice ssa.ValId) (idx : Usize) (k : Usize) :
    Preserves (FnLift.write_element_dsts_loop self s a bm mc s1 entries dsts idx k) (fun out =>
      effectTable out.2) (effectTable self) := by
  unfold FnLift.write_element_dsts_loop
  apply preserves_loop (cursor := fun (cursor : FnLift × Usize) => effectTable cursor.1)
  rintro ⟨x0, x1⟩
  apply write_element_dsts_loop.body

theorem write_element_dsts (self : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg) (dsts :
    Slice ssa.ValId) (idx : Usize) :
    Preserves (FnLift.write_element_dsts self input entries dsts idx) (fun out => effectTable out.2)
      (effectTable self) := by
  unfold FnLift.write_element_dsts
  emission_effects

theorem lift_get_map_elements (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (idx : Usize) :
    Preserves (FnLift.lift_get_map_elements self input a idx) (fun out => effectTable out.2) (effectTable
      self) := by
  unfold FnLift.lift_get_map_elements
  emission_effects

theorem read_record_keys_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule) (mc
    : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg) (idx : Usize) (self :
    FnLift) (keys : alloc.vec.Vec U32) (dsts : alloc.vec.Vec ssa.ValId) (k : Usize) :
    Preserves (FnLift.read_record_keys_loop.body s a bm mc s1 entries idx self keys dsts k) (flowTable
      (fun cursor => effectTable cursor.1) (fun out => effectTable out.2.1)) (effectTable self) := by
  unfold FnLift.read_record_keys_loop.body
  emission_effects

theorem read_record_keys_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize) (bm :
    beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg)
    (keys : alloc.vec.Vec U32) (dsts : alloc.vec.Vec ssa.ValId) (idx : Usize) (k : Usize) :
    Preserves (FnLift.read_record_keys_loop self s a bm mc s1 entries keys dsts idx k) (fun out =>
      effectTable out.2.1) (effectTable self) := by
  unfold FnLift.read_record_keys_loop
  apply preserves_loop (cursor := fun (cursor : FnLift × (alloc.vec.Vec U32) × (alloc.vec.Vec ssa.ValId)
    × Usize) => effectTable cursor.1)
  rintro ⟨x0, x1, x2, x3⟩
  apply read_record_keys_loop.body

theorem read_record_keys (self : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg) (keys :
    alloc.vec.Vec U32) (dsts : alloc.vec.Vec ssa.ValId) (idx : Usize) :
    Preserves (FnLift.read_record_keys self input entries keys dsts idx) (fun out => effectTable out.2.1)
      (effectTable self) := by
  unfold FnLift.read_record_keys
  emission_effects

theorem lift_get_record_elements (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (idx : Usize) :
    Preserves (FnLift.lift_get_record_elements self input a idx) (fun out => effectTable out.2)
      (effectTable self) := by
  unfold FnLift.lift_get_record_elements
  emission_effects

theorem read_record_fields_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg) (size : Option U32)
    (idx : Usize) (self : FnLift) (args : alloc.vec.Vec ssa.ValId) (keys : alloc.vec.Vec U32) (k : Usize)
    :
    Preserves (FnLift.read_record_fields_loop.body s a bm mc s1 entries size idx self args keys k)
      (flowTable (fun cursor => effectTable cursor.1) (fun out => effectTable out.2.1)) (effectTable
      self) := by
  unfold FnLift.read_record_fields_loop.body
  emission_effects

theorem read_record_fields_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize) (bm :
    beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg)
    (size : Option U32) (args : alloc.vec.Vec ssa.ValId) (idx : Usize) (keys : alloc.vec.Vec U32) (k :
    Usize) :
    Preserves (FnLift.read_record_fields_loop self s a bm mc s1 entries size args idx keys k) (fun out =>
      effectTable out.2.1) (effectTable self) := by
  unfold FnLift.read_record_fields_loop
  apply preserves_loop (cursor := fun (cursor : FnLift × (alloc.vec.Vec ssa.ValId) × (alloc.vec.Vec U32)
    × Usize) => effectTable cursor.1)
  rintro ⟨x0, x1, x2, x3⟩
  apply read_record_fields_loop.body

theorem read_record_fields (self : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg) (size :
    Option U32) (args : alloc.vec.Vec ssa.ValId) (idx : Usize) :
    Preserves (FnLift.read_record_fields self input entries size args idx) (fun out => effectTable
      out.2.1) (effectTable self) := by
  unfold FnLift.read_record_fields
  emission_effects

theorem lift_put_record (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (idx : Usize) :
    Preserves (FnLift.lift_put_record self input a idx) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_put_record
  emission_effects

theorem lift_update_record (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (idx : Usize) :
    Preserves (FnLift.lift_update_record self input a idx) (fun out => effectTable out.2) (effectTable
      self) := by
  unfold FnLift.lift_update_record
  emission_effects

theorem lift_map_or_record (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx :
    Usize) :
    Preserves (FnLift.lift_map_or_record self input a op idx) (fun out => effectTable out.2) (effectTable
      self) := by
  unfold FnLift.lift_map_or_record
  emission_effects

theorem lift_nif_start (self : FnLift) (input : LiftInput) (idx : Usize) :
    Preserves (FnLift.lift_nif_start self input idx) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_nif_start
  emission_effects

theorem lift_metadata (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    Preserves (FnLift.lift_metadata self input a op idx) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_metadata
  emission_effects

theorem call_target (self : FnLift) (callee : ssa.program.Callee) :
    Preserves (FnLift.call_target self callee) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.call_target
  emission_effects

theorem lift_bif (self : FnLift) (input : LiftInput) (fail1 : beam.BeamArg) («bif» : beam.BeamArg)
    (args_a : Slice beam.BeamArg) (dst : beam.BeamArg) («at» : Usize) :
    Preserves (FnLift.lift_bif self input fail1 «bif» args_a dst «at») (fun out => effectTable out.2)
      (effectTable self) := by
  unfold FnLift.lift_bif
  emission_effects

theorem lift_named_call (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    Preserves (FnLift.lift_named_call self input a op idx) (fun out => effectTable out.2) (effectTable
      self) := by
  unfold FnLift.lift_named_call
  emission_effects

theorem lift_receive (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    Preserves (FnLift.lift_receive self input a op idx) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_receive
  emission_effects

theorem lift_runtime (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    Preserves (FnLift.lift_runtime self input a op idx) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_runtime
  emission_effects

theorem init_y_nil_loop.body (n : U32) (self : FnLift) (y : U32) :
    Preserves (FnLift.init_y_nil_loop.body n self y) (flowTable (fun cursor => effectTable cursor.1)
      effectTable) (effectTable self) := by
  unfold FnLift.init_y_nil_loop.body
  emission_effects

theorem init_y_nil_loop (self : FnLift) (n : U32) (y : U32) :
    Preserves (FnLift.init_y_nil_loop self n y) effectTable (effectTable self) := by
  unfold FnLift.init_y_nil_loop
  apply preserves_loop (cursor := fun (cursor : FnLift × U32) => effectTable cursor.1)
  rintro ⟨x0, x1⟩
  apply init_y_nil_loop.body

theorem init_y_nil (self : FnLift) (n : U32) :
    Preserves (FnLift.init_y_nil self n) effectTable (effectTable self) := by
  unfold FnLift.init_y_nil
  emission_effects

theorem kill_y_loop.body (self : FnLift) (y : U32) :
    Preserves (FnLift.kill_y_loop.body self y) (flowTable (fun cursor => effectTable cursor.1)
      stackLoopFields) (effectTable self) := by
  unfold FnLift.kill_y_loop.body
  emission_effects

theorem kill_y_loop (self : FnLift) (y : U32) :
    Preserves (FnLift.kill_y_loop self y) stackLoopFields (effectTable self) := by
  unfold FnLift.kill_y_loop
  apply preserves_loop (cursor := fun (cursor : FnLift × U32) => effectTable cursor.1)
  rintro ⟨x0, x1⟩
  apply kill_y_loop.body

theorem kill_y (self : FnLift) :
    Preserves (FnLift.kill_y self) effectTable (effectTable self) := by
  unfold FnLift.kill_y
  emission_effects

theorem lift_init_yregs_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule) (mc :
    ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (idx : Usize) (l : Slice beam.BeamArg) (self : FnLift)
    (k : Usize) :
    Preserves (FnLift.lift_init_yregs_loop.body s a bm mc s1 idx l self k) (flowTable (fun cursor =>
      effectTable cursor.1) (fun out => effectTable out.2)) (effectTable self) := by
  unfold FnLift.lift_init_yregs_loop.body
  emission_effects

theorem lift_init_yregs_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize) (bm :
    beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (idx : Usize) (l : Slice
    beam.BeamArg) (k : Usize) :
    Preserves (FnLift.lift_init_yregs_loop self s a bm mc s1 idx l k) (fun out => effectTable out.2)
      (effectTable self) := by
  unfold FnLift.lift_init_yregs_loop
  apply preserves_loop (cursor := fun (cursor : FnLift × Usize) => effectTable cursor.1)
  rintro ⟨x0, x1⟩
  apply lift_init_yregs_loop.body

theorem lift_init_yregs (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (idx : Usize) :
    Preserves (FnLift.lift_init_yregs self input a idx) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_init_yregs
  emission_effects

theorem lift_stack (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    Preserves (FnLift.lift_stack self input a op idx) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_stack
  emission_effects

theorem lift_instr (self : FnLift) (input : LiftInput) (idx : Usize) (b : Usize) :
    Preserves (FnLift.lift_instr self input idx b) (fun out => effectTable out.2) (effectTable self) := by
  delta FnLift.lift_instr
  emission_effects

theorem lift_block_loop2.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule) (mc :
    ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (b : Usize) (self : FnLift) (i : Usize) :
    Preserves (FnLift.lift_block_loop2.body s a bm mc s1 b self i) (flowTable (fun cursor => effectTable
      cursor.1) (fun out => effectTable out.2)) (effectTable self) := by
  unfold FnLift.lift_block_loop2.body
  emission_effects

end Worker

private theorem handler_fields {before after : FnLift}
    (same : effectTable after = effectTable before) :
    LiftLiteral.HandlerEffects after = LiftLiteral.HandlerEffects before := by
  have index := congrArg Prod.fst same
  have effects := congrArg (fun table => table.2.1) same
  change after.fi.start = before.fi.start at index
  change after.effs = before.effs at effects
  unfold LiftLiteral.HandlerEffects
  rw [index, effects]

/-- The real instruction dispatcher preserves the complete cached effect
table and the function-relative address used to read it. -/
theorem lift_instr_effect_table {input : LiftInput} {before after : FnLift} {index block : Usize}
    {out : core.result.Result Usize CompileError}
    (run : FnLift.lift_instr before input index block = ok (out, after)) :
    after.fi.start = before.fi.start ∧ after.effs = before.effs := by
  have same := Worker.lift_instr before input index block (out, after) run
  exact ⟨congrArg Prod.fst same, congrArg (fun table => table.2.1) same⟩

theorem lift_instr_handler_effects {input : LiftInput} {before after : FnLift} {index block : Usize}
    {out : core.result.Result Usize CompileError}
    (run : FnLift.lift_instr before input index block = ok (out, after)) :
    LiftLiteral.HandlerEffects after = LiftLiteral.HandlerEffects before :=
  handler_fields (Worker.lift_instr before input index block (out, after) run)

private theorem instruction_path_table {input : LiftInput} {block : Usize} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.EmissionSteps input block start finish) :
    effectTable finish.1 = effectTable start.1 := by
  induction steps with
  | refl => rfl
  | next _ _ dispatch _ ih => exact (Worker.lift_instr _ _ _ _ _ dispatch).trans ih

theorem emission_steps_effect_table {input : LiftInput} {block : Usize} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.EmissionSteps input block start finish) :
    finish.1.fi.start = start.1.fi.start ∧ finish.1.effs = start.1.effs :=
  ⟨congrArg Prod.fst (instruction_path_table steps), congrArg (fun table => table.2.1) (instruction_path_table steps)⟩

theorem emission_steps_handler_effects {input : LiftInput} {block : Usize} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.EmissionSteps input block start finish) :
    LiftLiteral.HandlerEffects finish.1 = LiftLiteral.HandlerEffects start.1 :=
  handler_fields (instruction_path_table steps)

private theorem block_finish_effect_table {input : LiftInput} {block index : Usize}
    {before after : FnLift} {out : core.result.Result Unit CompileError}
    (run : FnLift.lift_block_loop2.body input.atoms input.extra input.m input.mc input.lits
      block before index = ok (.done (out, after))) :
    effectTable after = effectTable before :=
  Worker.lift_block_loop2.body input.atoms input.extra input.m input.mc input.lits
    block before index (.done (out, after)) run

private theorem block_start_table {state : FnLift} {block : Usize} {start : FnLift × Usize}
    (started : LiftLiteral.BlockStarts state block start) : effectTable start.1 = effectTable state := by
  obtain ⟨_, _, setup⟩ := started
  change Std.bind (alloc.vec.Vec.index _ state.ssa_of block) _ = _ at setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  simp only [lift, bind_ok] at setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain rfl := Result.ok_injective setup
  rfl

private theorem full_block_effect_table {input : LiftInput} {block : Usize} {before after : FnLift}
    (run : FnLift.lift_block before input block = ok (.Ok (), after)) :
    effectTable after = effectTable before := by
  obtain ⟨start, finish, setup, walked, stop⟩ := LiftLiteral.block_start_emission run
  exact (block_finish_effect_table stop).trans
    ((instruction_path_table walked).trans (block_start_table setup))

theorem lift_block_handler_effects {input : LiftInput} {block : Usize} {before after : FnLift}
    (run : FnLift.lift_block before input block = ok (.Ok (), after)) :
    LiftLiteral.HandlerEffects after = LiftLiteral.HandlerEffects before :=
  handler_fields (full_block_effect_table run)

private theorem block_path_table {input : LiftInput} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.FunctionEmissionSteps input start finish) :
    effectTable finish.1 = effectTable start.1 := by
  induction steps with
  | refl => rfl
  | skip _ _ _ ih => exact ih
  | emit _ _ run _ ih => exact (full_block_effect_table run).trans ih

/-- The function schedule keeps the block starts and the analysed handler
stacks at block entry. -/
theorem function_emission_block_entries {input : LiftInput} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.FunctionEmissionSteps input start finish) :
    finish.1.bstart = start.1.bstart ∧ finish.1.entry_state = start.1.entry_state :=
  ⟨congrArg (fun table => table.2.2.1) (block_path_table steps),
    congrArg (fun table => table.2.2.2) (block_path_table steps)⟩

/-- A block's dispatcher walk keeps the block starts and the analysed handler
stacks at block entry. -/
theorem emission_block_entries {input : LiftInput} {block : Usize} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.EmissionSteps input block start finish) :
    finish.1.bstart = start.1.bstart ∧ finish.1.entry_state = start.1.entry_state :=
  ⟨congrArg (fun table => table.2.2.1) (instruction_path_table steps),
    congrArg (fun table => table.2.2.2) (instruction_path_table steps)⟩

/-- A production block start keeps the block starts and the analysed handler
stacks at block entry. -/
theorem block_start_entries {state : FnLift} {block : Usize} {start : FnLift × Usize}
    (started : LiftLiteral.BlockStarts state block start) :
    start.1.bstart = state.bstart ∧ start.1.entry_state = state.entry_state :=
  ⟨congrArg (fun table => table.2.2.1) (block_start_table started),
    congrArg (fun table => table.2.2.2) (block_start_table started)⟩

theorem function_emission_effect_table {input : LiftInput} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.FunctionEmissionSteps input start finish) :
    finish.1.fi.start = start.1.fi.start ∧ finish.1.effs = start.1.effs :=
  ⟨congrArg Prod.fst (block_path_table steps), congrArg (fun table => table.2.1) (block_path_table steps)⟩

theorem function_emission_handler_effects {input : LiftInput} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.FunctionEmissionSteps input start finish) :
    LiftLiteral.HandlerEffects finish.1 = LiftLiteral.HandlerEffects start.1 :=
  handler_fields (block_path_table steps)

end BeamcProofs.Sim.BeamToSsa.LiftEmissionEffects
