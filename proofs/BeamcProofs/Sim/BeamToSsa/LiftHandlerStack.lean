import BeamcProofs.Sim.BeamToSsa.LiftStackFields
import BeamcProofs.Sim.BeamToSsa.LiftSkipFields
import BeamcProofs.Sim.BeamToSsa.LiftEdgeLabel

/-! The emission-time handler stack follows the analysed effects.

Every instruction outside try/catch and trim has an effect with no handler
transition, and its dispatch leaves the stack unchanged. The handler
instructions apply their analysed effect through `apply_hstack`. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftHandlerStack

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Ssa (cast_usize)
open BeamcProofs.Opt.Extracted

/-- The table the compiler builds from an empty vector stores, for every
instruction outside try/catch and trim, an effect with no handler transition. -/
theorem computed_effect_default {state after : FnLift} {input : LiftInput} {index : Usize}
    {ins : beam.BeamInstr} {effect : BeamcCore.Lift.ssa.lift.Eff}
    (empty : state.effs.val = [])
    (atIndex : input.m.code.val[index.val]? = some ins)
    (other : LiftEffectFields.handlerOpcode ins.opcode = false)
    (computed : FnLift.compute_effects state input = ok (.Ok (), after))
    (read : FnLift.eff after index = ok effect) :
    LiftEffectFields.fieldsOf effect = LiftEffectFields.defaultFields := by
  have indexedIns := LiftRegisters.indexed_of_getElem? input.m.code index ins atIndex
  unfold FnLift.compute_effects at computed
  obtain ⟨⟨status, rows⟩, calculate, computed⟩ := (bind_eq_ok _ _ _).mp computed
  obtain ⟨statusEq, afterEq⟩ := Prod.mk.inj (Result.ok_injective computed)
  subst status after
  unfold FnLift.eff at read
  obtain ⟨relative, subtract, read⟩ := (bind_eq_ok _ _ _).mp read
  have diff := UScalar.sub_equiv index state.fi.start
  rw [subtract] at diff
  have indexAt : index.val = relative.val + state.fi.start.val := diff.2.1
  obtain ⟨inside, found⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ read
  have rowAt : rows.val[relative.val]? = some effect := by
    rw [List.getElem?_eq_getElem inside, found]
  let Shape (table : alloc.vec.Vec BeamcCore.Lift.ssa.lift.Eff) :=
    ∀ e, table.val[relative.val]? = some e → LiftEffectFields.fieldsOf e = LiftEffectFields.defaultFields
  let Cursor := alloc.vec.Vec BeamcCore.Lift.ssa.lift.Eff × Usize
  let Inv (cursor : Cursor) := cursor.2.val = cursor.1.val.length + state.fi.start.val ∧ Shape cursor.1
  let Post (out : core.result.Result Unit CompileError × alloc.vec.Vec BeamcCore.Lift.ssa.lift.Eff) :=
    out.1 = .Ok () → Shape out.2
  unfold FnLift.compute_effects_loop at calculate
  refine (BeamcProofs.Opt.Escape.loop_success _ Inv Post ?_ ?_ _ _ ?_ calculate) rfl effect rowAt
  · rintro ⟨past, i⟩ next ⟨location, previous⟩ step
    change i.val = past.val.length + state.fi.start.val at location
    simp only [FnLift.compute_effects_loop.body] at step
    split at step
    · obtain ⟨status, analyzed, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
      | Ok row =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨appended, push, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨advanced, advance, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        have appendedRows := BeamcProofs.Ssa.push_ok _ _ _ push
        have nextIndex := BeamcProofs.Ssa.add1_ok _ _ advance
        refine ⟨?_, ?_⟩
        · change advanced.val = appended.val.length + state.fi.start.val
          rw [appendedRows, List.length_append, nextIndex]
          simp only [List.length_singleton]
          omega
        · intro e found
          change appended.val[relative.val]? = some e at found
          rw [appendedRows] at found
          by_cases old : relative.val < past.val.length
          · rw [List.getElem?_append_left old] at found
            exact previous e found
          · rw [List.getElem?_append_right (Nat.le_of_not_gt old)] at found
            have equal : relative.val = past.val.length := by
              have bound := List.getElem?_eq_some_iff.mp found
              have : relative.val - past.val.length < 1 := bound.1
              omega
            rw [equal, Nat.sub_self] at found
            obtain rfl := (Option.some.inj found).symm
            have currentEq : i = index := UScalar.eq_of_val_eq (by omega)
            subst i
            exact LiftEffectFields.Worker.effect_of state input index indexedIns other _ analyzed
    · cases Result.ok_injective step
  · rintro ⟨past, i⟩ out ⟨_, previous⟩ step success
    simp only [FnLift.compute_effects_loop.body] at step
    split at step
    · obtain ⟨status, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
        subst out
        cases success
      | Ok row =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact previous
  · refine ⟨by simp [empty], ?_⟩
    intro e found
    change state.effs.val[relative.val]? = some e at found
    simp [empty] at found


/-- An effect with no handler transition leaves the stack as it is. -/
theorem apply_stack_default {st : alloc.vec.Vec (U32 × U32 × Bool)} {e : BeamcCore.Lift.ssa.lift.Eff}
    (fields : LiftEffectFields.fieldsOf e = LiftEffectFields.defaultFields) :
    FnLift.apply_stack st e = ok (true, st) := by
  obtain ⟨push, pop, trim⟩ : e.push = none ∧ e.pop = none ∧ e.trim = 0#u32 := by
    simpa [LiftEffectFields.fieldsOf, LiftEffectFields.defaultFields] using fields
  unfold FnLift.apply_stack
  rw [push]
  simp only [bind_ok, pop, trim]
  rfl

/-- Dispatching an instruction outside try/catch and trim leaves the handler
stack unchanged. -/
theorem dispatch_keeps_stack {state after : FnLift} {input : LiftInput} {index block : Usize}
    {out : core.result.Result Usize CompileError} {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[index.val]? = some ins)
    (other : LiftEffectFields.handlerOpcode ins.opcode = false)
    (run : FnLift.lift_instr state input index block = ok (out, after)) :
    after.hstack = state.hstack := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins atIndex
  exact LiftStackFields.Worker.lift_instr state input index block
    (fun found read => by
      obtain rfl := Result.ok_injective (read.symm.trans indexed)
      exact other) _ run

theorem appliedStack_regs (state : FnLift) (regs : alloc.vec.Vec (Option ssa.ValId)) (idx : Usize) :
    LiftStackFields.appliedStack { state with regs } idx = LiftStackFields.appliedStack state idx := rfl

/-- Catch, try and their normal exits apply their analysed effect. -/
theorem dispatch_handler_stack {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} (atIndex : input.m.code.val[index.val]? = some ins)
    (opcode : LiftFrame.HandlerStackOpcode ins.opcode)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    after.hstack = LiftStackFields.appliedStack state index := by
  obtain ⟨_, operand, slot, _, _, _, applied⟩ := LiftFrame.handler_stack_dispatch_fields atIndex opcode run
  have stack := LiftStackFields.apply_hstack_stack _ input index applied
  cases slot <;> exact stack

private theorem keeps {action : Result α} {table : α → alloc.vec.Vec (U32 × U32 × Bool)}
    {before : alloc.vec.Vec (U32 × U32 × Bool)} {value : α}
    (preserved : LiftStackFields.Preserves action table before) (run : action = ok value) :
    table value = before := preserved value run

/-- TRY_CASE pops the handler through its analysed effect, then only reads
the exception into fresh names. -/
theorem dispatch_try_case_stack {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} (atIndex : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 106#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    after.hstack = LiftStackFields.appliedStack state index := by
  have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr)
      input.m.code index = ok ins := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, atIndex]
  unfold FnLift.lift_instr at run
  rw [read, bind_ok, opcode] at run
  change (do
    let (result, next) ← FnLift.lift_exception state input (alloc.vec.Vec.deref ins.args) 106#u16 index
    let flow ← core.result.Result.Insts.CoreOpsTry.branch result
    match flow with
    | .Continue _ => ok (core.result.Result.Ok 0#usize, next)
    | .Break residual =>
      let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Usize (core.convert.FromSame CompileError) residual
      ok (err, next)) = _ at run
  obtain ⟨⟨outcome, next⟩, dispatch, run⟩ := (bind_eq_ok _ _ _).mp run
  cases outcome with
  | Err reason =>
    change Std.bind
      (ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err reason))) _ = _ at run
    simp [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok value =>
    cases value
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at run
    rw [bind_ok] at run
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2
    change FnLift.lift_exception state input (alloc.vec.Vec.deref ins.args) 106#u16 index = _ at dispatch
    simp only [FnLift.lift_exception] at dispatch
    obtain ⟨arg, _, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
    obtain ⟨slot, _, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
    obtain ⟨cleared, clearRun, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
    have clearedStack : LiftStackFields.appliedStack cleared index = LiftStackFields.appliedStack state index := by
      cases slot with
      | none => obtain rfl := (Result.ok_injective clearRun).symm; rfl
      | some r =>
        simp only [bind_ok, lift] at clearRun
        obtain ⟨⟨_, put⟩, _, clearRun⟩ := (bind_eq_ok _ _ _).mp clearRun
        obtain rfl := (Result.ok_injective clearRun).symm
        rfl
    obtain ⟨⟨outcome, popped⟩, stack, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
    have poppedStack := LiftStackFields.apply_hstack_stack _ input index stack
    cases outcome with
    | Err reason =>
      change Std.bind
        (ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err reason))) _ = _ at dispatch
      simp [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at dispatch
    | Ok value =>
      cases value
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at dispatch
      rw [bind_ok] at dispatch
      obtain ⟨⟨cls, first⟩, classRun, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
      obtain ⟨⟨reason, second⟩, reasonRun, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
      obtain ⟨⟨stacktrace, allocated⟩, traceRun, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
      obtain ⟨readException, _, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
      obtain ⟨emitted, emit, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
      obtain ⟨clobbered, clear, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
      obtain ⟨⟨_, putX0⟩, _, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
      obtain ⟨⟨_, putX1⟩, _, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
      obtain ⟨⟨_, putX2⟩, _, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
      have shape := (Prod.mk.inj (Result.ok_injective dispatch)).2.symm
      subst shape
      have s1 := keeps (LiftStackFields.Worker.new_val _ _) classRun
      have s2 := keeps (LiftStackFields.Worker.new_val _ _) reasonRun
      have s3 := keeps (LiftStackFields.Worker.new_val _ _) traceRun
      have s4 := keeps (LiftStackFields.Worker.emit _ _) emit
      have s5 := keeps (LiftStackFields.Worker.clobber_x _) clear
      change clobbered.hstack = _
      change clobbered.hstack = emitted.hstack at s5
      change emitted.hstack = allocated.hstack at s4
      change allocated.hstack = second.hstack at s3
      change second.hstack = first.hstack at s2
      change first.hstack = popped.hstack at s1
      rw [s5, s4, s3, s2, s1, poppedStack, clearedStack]

/-- TRIM shifts the Y registers and applies its analysed handler renumbering. -/
theorem dispatch_trim_stack {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} (atIndex : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 136#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    after.hstack = LiftStackFields.appliedStack state index := by
  have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr)
      input.m.code index = ok ins := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, atIndex]
  unfold FnLift.lift_instr at run
  rw [read, bind_ok, opcode] at run
  change (do
    let (result, next) ← FnLift.lift_stack state input (alloc.vec.Vec.deref ins.args) 136#u16 index
    let flow ← core.result.Result.Insts.CoreOpsTry.branch result
    match flow with
    | .Continue _ => ok (core.result.Result.Ok 0#usize, next)
    | .Break residual =>
      let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Usize (core.convert.FromSame CompileError) residual
      ok (err, next)) = _ at run
  obtain ⟨⟨outcome, next⟩, dispatch, run⟩ := (bind_eq_ok _ _ _).mp run
  cases outcome with
  | Err reason =>
    change Std.bind
      (ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err reason))) _ = _ at run
    simp [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok value =>
    cases value
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at run
    rw [bind_ok] at run
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2
    change FnLift.lift_stack state input (alloc.vec.Vec.deref ins.args) 136#u16 index = _ at dispatch
    simp only [FnLift.lift_stack] at dispatch
    obtain ⟨arg, _, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
    obtain ⟨count, _, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
    obtain ⟨n, _, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
    obtain ⟨regs, _, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
    obtain ⟨⟨outcome, shifted⟩, stack, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
    have shiftedStack := LiftStackFields.apply_hstack_stack _ input index stack
    cases outcome with
    | Err reason =>
      change Std.bind
        (ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err reason))) _ = _ at dispatch
      simp [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at dispatch
    | Ok value =>
      cases value
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at dispatch
      rw [bind_ok] at dispatch
      obtain rfl := (Prod.mk.inj (Result.ok_injective dispatch)).2.symm
      exact shiftedStack

private theorem opcode_of_bv {op : U16} {target : U16} (same : op.bv = target.bv) : op = target := by
  cases op; cases target; cases same; rfl

/-- Every dispatch leaves the stack its analysed effect gives. For the
instructions outside try/catch and trim the caller shows that effect is the
identity on the stack. -/
theorem dispatch_stack {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} (atIndex : input.m.code.val[index.val]? = some ins)
    (identity : LiftEffectFields.handlerOpcode ins.opcode = false →
      LiftStackFields.appliedStack state index = state.hstack)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    after.hstack = LiftStackFields.appliedStack state index := by
  cases handler : LiftEffectFields.handlerOpcode ins.opcode
  · rw [dispatch_keeps_stack atIndex handler run, identity handler]
  · simp only [LiftEffectFields.handlerOpcode, Bool.or_eq_true, decide_eq_true_eq] at handler
    rcases handler with ((((h | h) | h) | h) | h) | h
    · exact dispatch_handler_stack atIndex (.inl (.inl (opcode_of_bv h))) run
    · exact dispatch_handler_stack atIndex (.inr (.inl (opcode_of_bv h))) run
    · exact dispatch_handler_stack atIndex (.inl (.inr (opcode_of_bv h))) run
    · exact dispatch_handler_stack atIndex (.inr (.inr (opcode_of_bv h))) run
    · exact dispatch_try_case_stack atIndex (opcode_of_bv h) run
    · exact dispatch_trim_stack atIndex (opcode_of_bv h) run

theorem effect_default {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction}
    (lifted : LiftMixed.LinkedLift core f) {index : Usize} {state : FnLift}
    {ins : beam.BeamInstr} {effect : BeamcCore.Lift.ssa.lift.Eff}
    (current : LiftLiteral.HandlerEffects state = LiftLiteral.HandlerEffects lifted.start)
    (atIndex : lifted.input.m.code.val[index.val]? = some ins)
    (other : LiftEffectFields.handlerOpcode ins.opcode = false)
    (read : FnLift.eff state index = ok effect) :
    LiftEffectFields.fieldsOf effect = LiftEffectFields.defaultFields := by
  obtain ⟨_, _, split, layout, effects, pruned, _, _, splitRun, layoutRun, computed, prune, handlers, liveness⟩ :=
    lifted.prepared
  have splitEmpty : split.effs.val = [] := by
    unfold FnLift.split_blocks at splitRun
    obtain ⟨⟨_, _, _, _⟩, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp splitRun
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
    rfl
  have layoutEmpty : layout.effs.val = [] := by
    unfold FnLift.compute_layout at layoutRun
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp layoutRun
    obtain ⟨⟨_, _, _⟩, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    split at run <;> obtain rfl := (Result.ok_injective run).symm <;> exact splitEmpty
  have preserved := current.trans
    (lifted.startEffects.trans ((LiftLiteral.liveness_handler_effects liveness).trans
      ((LiftLiteral.handler_analysis_effects handlers).trans (LiftLiteral.guard_pruning_handler_effects prune))))
  obtain ⟨prior, readPrior, push, pop, trim⟩ := LiftLiteral.handler_effect_read_before preserved read
  have fields := computed_effect_default layoutEmpty atIndex other computed readPrior
  unfold LiftEffectFields.fieldsOf at fields ⊢
  rw [← push, ← pop, ← trim]
  exact fields

/-- At a live emission cursor, an instruction outside try/catch and trim
leaves the handler stack as it is. -/
theorem stack_identity {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction}
    (lifted : LiftMixed.LinkedLift core f) {index : Usize} {state : FnLift} {ins : beam.BeamInstr}
    (current : LiftLiteral.HandlerEffects state = LiftLiteral.HandlerEffects lifted.start)
    (atIndex : lifted.input.m.code.val[index.val]? = some ins)
    (other : LiftEffectFields.handlerOpcode ins.opcode = false) :
    LiftStackFields.appliedStack state index = state.hstack := by
  by_cases read : ∃ effect, FnLift.eff state index = ok effect
  · obtain ⟨effect, read⟩ := read
    exact LiftStackFields.appliedStack_of read
      (apply_stack_default (effect_default lifted current atIndex other read))
  · unfold LiftStackFields.appliedStack
    rw [dite_eq_right]
    rintro ⟨_, effect, found, _⟩
    exact read ⟨effect, found⟩

/-- Each dispatch on the production emission schedule leaves the stack its
analysed effect gives. -/
theorem emission_dispatch_stack {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction}
    (lifted : LiftMixed.LinkedLift core f) {block index skip : Usize} {state after : FnLift}
    {ins : beam.BeamInstr} (current : LiftLiteral.HandlerEffects state = LiftLiteral.HandlerEffects lifted.start)
    (atIndex : lifted.input.m.code.val[index.val]? = some ins)
    (run : FnLift.lift_instr state lifted.input index block = ok (.Ok skip, after)) :
    after.hstack = LiftStackFields.appliedStack state index :=
  dispatch_stack atIndex (stack_identity lifted current atIndex) run

/-- The analysed effect of `idx` applied to `stack`, read from the effect
table of `base`. -/
noncomputable def stepStack (base : FnLift) (stack : alloc.vec.Vec (U32 × U32 × Bool)) (idx : Usize) :
    alloc.vec.Vec (U32 × U32 × Bool) :=
  LiftStackFields.appliedStack { base with hstack := stack } idx

theorem appliedStack_congr {s t : FnLift} {idx : Usize} (read : FnLift.eff s idx = FnLift.eff t idx)
    (stack : s.hstack = t.hstack) : LiftStackFields.appliedStack s idx = LiftStackFields.appliedStack t idx := by
  by_cases h : ∃ st e, FnLift.eff s idx = ok e ∧ FnLift.apply_stack s.hstack e = ok (true, st)
  · obtain ⟨st, e, found, apply⟩ := h
    rw [LiftStackFields.appliedStack_of found apply,
      LiftStackFields.appliedStack_of (read ▸ found) (stack ▸ apply)]
  · have h' : ¬∃ st e, FnLift.eff t idx = ok e ∧ FnLift.apply_stack t.hstack e = ok (true, st) := by
      rw [← read, ← stack]
      exact h
    unfold LiftStackFields.appliedStack
    rw [dite_eq_right h, dite_eq_right h', stack]

theorem appliedStack_table {state base : FnLift} (idx : Usize) (start : state.fi.start = base.fi.start)
    (effects : state.effs = base.effs) :
    LiftStackFields.appliedStack state idx = stepStack base state.hstack idx := by
  unfold stepStack
  refine appliedStack_congr ?_ rfl
  unfold FnLift.eff
  rw [start, effects]

/-- The stacks along consecutive instructions: each applies its analysed
effect, read from the effect table of `base`. -/
inductive StackWalk (base : FnLift) :
    alloc.vec.Vec (U32 × U32 × Bool) × Usize → alloc.vec.Vec (U32 × U32 × Bool) × Usize → Prop
  | refl (cursor) : StackWalk base cursor cursor
  | step {start : alloc.vec.Vec (U32 × U32 × Bool) × Usize} {stack : alloc.vec.Vec (U32 × U32 × Bool)}
      {idx next : Usize} :
      StackWalk base start (stack, idx) → next.val = idx.val + 1 →
      StackWalk base start (stepStack base stack idx, next)

private theorem instruction_of_dispatch {state : FnLift} {input : LiftInput} {idx block : Usize} {out}
    (run : FnLift.lift_instr state input idx block = ok out) :
    ∃ ins, input.m.code.val[idx.val]? = some ins := by
  unfold FnLift.lift_instr at run
  obtain ⟨ins, read, _⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ read
  exact ⟨_, List.getElem?_eq_getElem inside⟩

/-- The block loop dispatches only while the block is open. -/
private theorem body_active {input : LiftInput} {block : Usize} {before after : FnLift × Usize}
    (run : LiftCfgSim.blockBody input block before = ok (cont after)) : before.1.cur ≠ none := by
  rcases before with ⟨state, index⟩
  intro closed
  change state.cur = none at closed
  unfold LiftCfgSim.blockBody FnLift.lift_block_loop2.body at run
  obtain ⟨stop, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run <;> simp [closed, core.option.Option.is_some] at run

/-- On the production schedule, while the block is still open its emission
walk has dispatched consecutive instructions, and the handler stack is the
block start's followed by their analysed effects, read from the schedule
start's effect table. A dispatch that consumes the following instructions,
a tail call, closes the block. -/
theorem block_walk_stack {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction}
    (lifted : LiftMixed.LinkedLift core f) {blockIn : FnLift} {block : Usize} {start finish : FnLift × Usize}
    (path : LiftCfgSim.FunctionEmissionSteps lifted.input (lifted.start, 0#usize) (blockIn, block))
    (started : LiftLiteral.BlockStarts blockIn block start)
    (steps : LiftCfgSim.EmissionSteps lifted.input block start finish) (open' : finish.1.cur ≠ none) :
    StackWalk lifted.start (start.1.hstack, start.2) (finish.1.hstack, finish.2) := by
  have startTable := LiftEmissionEffects.function_emission_effect_table path
  have blockTable := LiftLiteral.block_start_effect_table started
  change blockIn.fi.start = lifted.start.fi.start ∧ blockIn.effs = lifted.start.effs at startTable
  induction steps with
  | refl => exact .refl _
  | @next before after skip prior body dispatch width ih =>
    have current : LiftLiteral.HandlerEffects before.1 = LiftLiteral.HandlerEffects lifted.start :=
      (LiftEmissionEffects.emission_steps_handler_effects prior).trans
        ((LiftLiteral.block_start_effects started).trans
          (LiftEmissionEffects.function_emission_handler_effects path))
    have single : skip.val = 0 := by
      rcases LiftSkipFields.skip_closes dispatch with zero | closed
      · exact zero
      · exact (open' closed).elim
    obtain ⟨ins, atIndex⟩ := instruction_of_dispatch dispatch
    have stack := emission_dispatch_stack lifted current atIndex dispatch
    obtain ⟨sameStart, sameEffects⟩ := LiftEmissionEffects.emission_steps_effect_table prior
    rw [stack, appliedStack_table _ (sameStart.trans (blockTable.1.trans startTable.1))
      (sameEffects.trans (blockTable.2.trans startTable.2))]
    exact .step (ih (body_active body)) (by omega)

/-- At every live emission cursor of an open block, the handler stack is the
block's analysed entry stack followed by the analysed effects of the
instructions from the one after the block label up to the cursor. -/
theorem emission_stack {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction}
    (lifted : LiftMixed.LinkedLift core f) {block index : Usize} {state : FnLift}
    (emission : lifted.emitsIn block index state) (open' : state.cur ≠ none) :
    ∃ (blockIn : FnLift) (start : FnLift × Usize),
      LiftCfgSim.FunctionEmissionSteps lifted.input (lifted.start, 0#usize) (blockIn, block) ∧
      LiftLiteral.BlockStarts blockIn block start ∧
      (∀ label, lifted.start.bstart.val[block.val]? = some label → start.2.val = label.val + 1) ∧
      (∀ stack, lifted.start.entry_state.val[block.val]? = some (some stack) → start.1.hstack = stack) ∧
      StackWalk lifted.start (start.1.hstack, start.2) (state.hstack, index) := by
  obtain ⟨_, blockIn, _, start, _, path, _, _, _, started, steps, _, _⟩ := emission
  obtain ⟨_, label, _, hstack, _, labelAt, startIndex, shape, entry⟩ := LiftMixed.block_start_shape started
  have frame := LiftEmissionEffects.function_emission_frame path
  have entries : blockIn.entry_state = lifted.start.entry_state := frame.entries
  have starts : blockIn.bstart = lifted.start.bstart := frame.starts
  refine ⟨blockIn, start, path, started, fun other found => ?_, fun stack found => ?_,
    block_walk_stack lifted path started steps open'⟩
  · rw [← starts, labelAt] at found
    obtain rfl := Option.some.inj found
    exact startIndex
  · rw [shape]
    exact entry stack (by rw [entries]; exact found)

end BeamcProofs.Sim.BeamToSsa.LiftHandlerStack
