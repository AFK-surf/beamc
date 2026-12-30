import BeamcProofs.Sim.BeamToSsa.LiftRelocData

namespace BeamcProofs.Sim.BeamToSsa.LiftLiteral

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.RebaseLiterals (RebasedInstr)
open BeamcProofs.Opt.Escape (loop_success)

theorem register_value_eq {base delta : U32} {source shifted : FnLift}
    {input shiftedInput : LiftInput} (paired : RelatedStates base delta source shifted)
    (sameCode : input.m = shiftedInput.m) (reg : U32) (index : Usize) :
    FnLift.reg_val source input reg index = FnLift.reg_val shifted shiftedInput reg index := by
  have sameRegs := congrArg FnLift.regs paired.fields
  change shifted.regs = source.regs at sameRegs
  simp only [FnLift.reg_val, sameRegs]
  apply bind_cont_congr
  intro result
  cases result <;> simp [core.result.Result.map_err,
    FnLift.reg_val.closure.Insts.CoreOpsFunctionFnOnceTupleRegisterReadErrorCompileError.call_once,
    FnLift.register_error, FnLift.err, sameCode]

private theorem tail_after_eq {base delta : U32} {source shifted : FnLift}
    {input shiftedInput : LiftInput} (paired : RelatedStates base delta source shifted)
    (sameCode : input.m = shiftedInput.m) (index block : Usize) :
    FnLift.tail_after shifted shiftedInput index block = FnLift.tail_after source input index block := by
  have sameEnd := congrArg FnLift.bend paired.fields
  change shifted.bend = source.bend at sameEnd
  have sameHandlers := congrArg FnLift.hstack paired.fields
  change shifted.hstack = source.hstack at sameHandlers
  simp only [FnLift.tail_after, sameEnd, sameHandlers, sameCode]

private def closeCall (state : FnLift) (target : ssa.lift.CallTarget)
    (args : alloc.vec.Vec ssa.ValId) (skip : Usize) : LiftResult Usize := do
  let (blocks, restore) := alloc.vec.Vec.deref_mut state.blocks
  let (blocks, cur) ← ssa.lift.finish_tail_call blocks state.cur target args
  ok (.Ok skip, { state with blocks := restore blocks, cur })

private theorem close_call_parts {state after : FnLift} {target : ssa.lift.CallTarget}
    {args : alloc.vec.Vec ssa.ValId} {skip width : Usize}
    (run : closeCall state target args skip = ok (.Ok width, after)) :
    width = skip ∧ FnLift.terminate state (tailTerm target args) = ok after := by
  have termEq : ssa.lift.finish_tail_call state.blocks.slice state.cur target args =
      ssa.lift.terminate_block state.blocks.slice state.cur (tailTerm target args) := by
    cases target <;> simp only [ssa.lift.finish_tail_call, tailTerm, bind_ok]
  unfold closeCall at run
  change Std.bind (ssa.lift.finish_tail_call state.blocks.slice state.cur target args) _ = _ at run
  rw [termEq] at run
  obtain ⟨⟨blocks, cur⟩, closed, run⟩ := (bind_eq_ok _ _ _).mp run
  have result := Prod.mk.inj (Result.ok_injective run)
  refine ⟨(core.result.Result.Ok.inj result.1).symm, ?_⟩
  simp only [FnLift.terminate, lift, alloc.vec.Vec.deref_mut, bind_ok]
  change Std.bind (ssa.lift.terminate_block state.blocks.slice state.cur (tailTerm target args)) _ = _
  rw [closed, bind_ok]
  exact congrArg ok result.2

private def keepIndirect (state : FnLift) (input : LiftInput) (target : ssa.lift.CallTarget)
    (args : alloc.vec.Vec ssa.ValId) (index : Usize) (result : α) : LiftResult α :=
  continueLift (FnLift.exc_edge state input index) fun edge ready => do
    let (dst, allocated) ← FnLift.new_val ready .Term
    keepResult allocated target args edge dst result

private theorem keep_indirect_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (target : ssa.lift.CallTarget)
    (args : alloc.vec.Vec ssa.ValId) (index : Usize) (result : α) :
    RelocatingStep base delta (fun s => keepIndirect s input target args index result)
      (fun s => keepIndirect s shiftedInput target args index result) := by
  unfold keepIndirect
  apply relocating_continue (left := fun s => FnLift.exc_edge s input index)
    (right := fun s => FnLift.exc_edge s shiftedInput index)
  · intro _ _ _ _ _ _ paired run movedRun
    exact exception_edge_relocated paired sameCode run movedRun
  intro edge _ _ _ _ value movedValue paired run movedRun
  obtain ⟨⟨_, _⟩, created, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, movedCreated, movedRun⟩ := (bind_eq_ok _ _ _).mp movedRun
  obtain ⟨rfl, paired⟩ := new_value_relocated paired created movedCreated
  exact keep_result_relocated paired run movedRun

private def callClosure (state : FnLift) (input : LiftInput) (closure : ssa.ValId)
    (arity : U32) (index block : Usize) : LiftResult Usize :=
  continueLift (checkedStep (FnLift.x_args state input arity index) state) fun args ready => do
    let skip ← FnLift.tail_after ready input index block
    if skip > 0#usize then closeCall ready (.Closure closure) args skip
    else keepIndirect ready input (.Closure closure) args index 0#usize

private theorem call_closure_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (closure : ssa.ValId) (arity : U32) (index block : Usize) :
    RelocatingStep base delta (fun s => callClosure s input closure arity index block)
      (fun s => callClosure s shiftedInput closure arity index block) := by
  unfold callClosure
  apply relocating_continue (checked_eq_relocates
    (left := fun s => FnLift.x_args s input arity index)
    (right := fun s => FnLift.x_args s shiftedInput arity index)
    (fun paired => x_args_eq paired sameCode arity index))
  intro args state shifted after movedAfter skip movedSkip paired run movedRun
  simp only at run movedRun
  rw [tail_after_eq paired sameCode] at movedRun
  obtain ⟨width, found, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [found, bind_ok] at movedRun
  by_cases tail : width > 0#usize
  · simp only [ite_eq_left tail] at run movedRun
    obtain ⟨rfl, closed⟩ := close_call_parts run
    obtain ⟨rfl, movedClosed⟩ := close_call_parts movedRun
    exact ⟨rfl, terminate_same_relocated paired closed movedClosed⟩
  · simp only [ite_eq_right tail] at run movedRun
    exact keep_indirect_relocates sameCode (.Closure closure) args index 0#usize paired run movedRun

private def readClosure (input : LiftInput) (operands : Slice beam.BeamArg)
    (typed : Bool) (index block : Usize) (state : FnLift) : LiftResult Usize := do
  let arityArg ← Slice.index_usize operands (if typed then 1#usize else 0#usize)
  let arity ← BeamcCore.Lift.ssa.lift.uval arityArg
  let arity := UScalar.cast .U32 arity
  if typed then
    let operand ← Slice.index_usize operands 2#usize
    continueLift (FnLift.read state input operand index) fun closure next =>
      callClosure next input closure arity index block
  else
    continueLift (checkedStep (FnLift.reg_val state input arity index) state) fun closure next =>
      callClosure next input closure arity index block

private theorem read_closure_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (operands : Slice beam.BeamArg) (typed : Bool) (index block : Usize) :
    RelocatingStep base delta (readClosure input operands typed index block)
      (readClosure shiftedInput operands typed index block) := by
  unfold readClosure
  apply relocating_bind; intro arityArg
  apply relocating_bind; intro arity
  cases typed
  · apply relocating_continue (checked_eq_relocates
      (left := fun s => FnLift.reg_val s input (UScalar.cast .U32 arity) index)
      (right := fun s => FnLift.reg_val s shiftedInput (UScalar.cast .U32 arity) index)
      (fun paired => register_value_eq paired sameCode _ index))
    intro closure
    exact call_closure_relocates sameCode closure _ index block
  · apply relocating_bind; intro operand
    apply relocating_continue (relocating_read sameContext prepared operand index); intro closure
    exact call_closure_relocates sameCode closure _ index block

private def closureOpcode (typed : Bool) : U16 := if typed then 178#u16 else 75#u16

private theorem lift_fun_call_eq (input : LiftInput) (operands : Slice beam.BeamArg)
    (typed : Bool) (index block : Usize) (state : FnLift) :
    FnLift.lift_fun_call state input operands (closureOpcode typed) index block =
      readClosure input operands typed index block state := by
  cases typed <;> simp only [closureOpcode, Bool.false_eq_true, ite_false, ite_true] <;>
    unfold FnLift.lift_fun_call
  all_goals
    change Std.bind (ok ()) _ = _
    rw [bind_ok]
    simp only [beam.opcodes.OP_CALL_FUN, readClosure, callClosure, closeCall,
      keepIndirect, keepResult, keepX0, checkedStep, continueLift, alloc.vec.Vec.deref_mut, bind_ok, lift,
      Std.bind_assoc, Bool.false_eq_true, ite_false, ite_true,
      ite_eq_right (by decide : (178#u16) ≠ 75#u16)]
    repeat' first
      | rfl
      | (apply bind_cont_congr; intro value)
      | split

private def readIndirect (input : LiftInput) (operands : Slice beam.BeamArg)
    (tail : Bool) (index : Usize) (state : FnLift) : LiftResult Unit := do
  let arityArg ← Slice.index_usize operands 0#usize
  let arity ← BeamcCore.Lift.ssa.lift.uval arityArg
  let n := UScalar.cast .U32 arity
  continueLift (checkedStep (FnLift.x_args state input n index) state) fun args ready =>
    continueLift (checkedStep (FnLift.reg_val ready input n index) ready) fun modVal ready => do
      let f ← n + 1#u32
      continueLift (checkedStep (FnLift.reg_val ready input f index) ready) fun funVal ready =>
        if tail then do
          let closed ← FnLift.terminate ready (.TailCallApply modVal funVal args)
          ok (.Ok (), closed)
        else keepIndirect ready input (.Apply modVal funVal) args index ()

/-- The explicit apply forms; the tail form is refused while a handler is open. -/
private def applyIndirect (input : LiftInput) (operands : Slice beam.BeamArg)
    (tail : Bool) (index : Usize) (state : FnLift) : LiftResult Unit :=
  match tail with
  | false => readIndirect input operands false index state
  | true => do
    let empty ← alloc.vec.Vec.is_empty state.hstack
    if empty then readIndirect input operands true index state
    else do
      let error ← FnLift.err state input (toStr "tail call inside an exception handler region") index
      ok (.Err error, state)

private theorem read_indirect_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (operands : Slice beam.BeamArg) (tail : Bool) (index : Usize) :
    RelocatingStep base delta (readIndirect input operands tail index) (readIndirect shiftedInput operands tail index) := by
  unfold readIndirect
  apply relocating_bind; intro arityArg
  apply relocating_bind; intro arity
  let n := UScalar.cast .U32 arity
  apply relocating_continue (checked_eq_relocates
    (left := fun s => FnLift.x_args s input n index)
    (right := fun s => FnLift.x_args s shiftedInput n index)
    (fun paired => x_args_eq paired sameCode n index)); intro args
  apply relocating_continue (checked_eq_relocates
    (left := fun s => FnLift.reg_val s input n index)
    (right := fun s => FnLift.reg_val s shiftedInput n index)
    (fun paired => register_value_eq paired sameCode n index)); intro modVal
  apply relocating_bind; intro f
  apply relocating_continue (checked_eq_relocates
    (left := fun s => FnLift.reg_val s input f index)
    (right := fun s => FnLift.reg_val s shiftedInput f index)
    (fun paired => register_value_eq paired sameCode f index)); intro funVal
  cases tail
  · exact keep_indirect_relocates sameCode (.Apply modVal funVal) args index ()
  · intro _ _ _ _ value movedValue paired run movedRun
    cases value
    cases movedValue
    obtain ⟨_, closed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, movedClosed, movedRun⟩ := (bind_eq_ok _ _ _).mp movedRun
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective movedRun)
    exact ⟨rfl, terminate_same_relocated paired closed movedClosed⟩

private theorem apply_indirect_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (operands : Slice beam.BeamArg) (tail : Bool) (index : Usize) :
    RelocatingStep base delta (applyIndirect input operands tail index) (applyIndirect shiftedInput operands tail index) := by
  cases tail
  · exact read_indirect_relocates sameCode operands false index
  · intro state moved _ _ _ _ paired run movedRun
    have stack := congrArg FnLift.hstack paired.fields
    change moved.hstack = state.hstack at stack
    simp only [applyIndirect, stack] at run movedRun
    obtain ⟨empty, inspected, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [inspected, bind_ok] at movedRun
    cases empty
    · simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
    · simp only [↓reduceIte] at run movedRun
      exact read_indirect_relocates sameCode operands true index paired run movedRun

private def applyOpcode (tail : Bool) : U16 := if tail then 113#u16 else 112#u16

private theorem lift_apply_eq (input : LiftInput) (operands : Slice beam.BeamArg)
    (tail : Bool) (index : Usize) (state : FnLift) :
    FnLift.lift_apply_or_make_fun state input operands (applyOpcode tail) index =
      applyIndirect input operands tail index state := by
  cases tail <;> simp only [applyOpcode, Bool.false_eq_true, ite_false, ite_true] <;>
    unfold FnLift.lift_apply_or_make_fun <;> beamc_lift_reduce_head <;>
    simp only [applyIndirect, readIndirect, checkedStep, continueLift, keepIndirect, keepResult, keepX0,
      ssa.lift.call_instr, Std.bind_assoc, bind_ok, lift, Bool.false_eq_true, ite_false, ite_true]
  all_goals repeat' first
    | rfl
    | (apply bind_cont_congr; intro value)
    | split

private def makeClosure (input : LiftInput) (operands : Slice beam.BeamArg)
    (index : Usize) (state : FnLift) : LiftResult Unit := do
  let funArg ← Slice.index_usize operands 0#usize
  let funIndex ← BeamcCore.Lift.ssa.lift.uval funArg
  let entry ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.FunEntry)
    input.m.funs (UScalar.cast .Usize funIndex)
  continueLift (checkedStep (FnLift.local_callee state input entry.label index) state) fun callee next => do
    let freeArg ← Slice.index_usize operands 2#usize
    let freeList ← BeamcCore.Lift.ssa.lift.list_of freeArg
    continueLift (FnLift.read_list next input freeList index) fun values next =>
      if (UScalar.cast .U32 values.len != entry.num_free) then do
        let error ← FnLift.err next input (toStr "make_fun3 environment size differs from FunT") index
        ok (.Err error, next)
      else constructWrite next input operands 1#usize (fun dst => ssa.lift.make_fun_instr dst callee values) index

private theorem make_closure_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (operands : Slice beam.BeamArg) (index : Usize) :
    RelocatingStep base delta (makeClosure input operands index) (makeClosure shiftedInput operands index) := by
  unfold makeClosure
  apply relocating_bind; intro funArg
  apply relocating_bind; intro funIndex
  have sameFuns := congrArg (fun m : beam.BeamModule => m.funs) sameCode
  simp only [← sameFuns]
  apply relocating_bind; intro entry
  apply relocating_continue (checked_eq_relocates
    (left := fun s => FnLift.local_callee s input entry.label index)
    (right := fun s => FnLift.local_callee s shiftedInput entry.label index)
    (fun {source shifted} _ => local_callee_eq source shifted input shiftedInput sameCode sameContext entry.label index))
  intro callee
  apply relocating_bind; intro freeArg
  apply relocating_bind; intro freeList
  apply relocating_continue (relocating_read_list sameContext prepared freeList index)
  intro values _ _ _ _ value movedValue paired run movedRun
  by_cases fits : (UScalar.cast .U32 values.len != entry.num_free) = true
  · simp only [ite_eq_left fits] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
  · simp only [ite_eq_right fits] at run movedRun
    apply construct_write_relocates operands 1#usize (fun dst => ssa.lift.make_fun_instr dst callee values)
      _ index paired run movedRun
    intro dst instruction built
    unfold ssa.lift.make_fun_instr at built
    obtain rfl := (Result.ok_injective built).symm
    rfl

private theorem lift_make_fun_eq (input : LiftInput) (operands : Slice beam.BeamArg)
    (index : Usize) (state : FnLift) :
    FnLift.lift_apply_or_make_fun state input operands 171#u16 index = makeClosure input operands index state := by
  unfold FnLift.lift_apply_or_make_fun
  beamc_lift_reduce_head
  simp only [makeClosure, checkedStep, continueLift, constructWrite, writeResult, Std.bind_assoc, bind_ok, lift]
  repeat' first
    | rfl
    | contradiction
    | (apply bind_cont_congr; intro value)
    | split
  all_goals simp_all only [core.ops.control_flow.ControlFlow.Continue.injEq, reduceCtorEq, not_true_eq_false]
  cases value
  repeat' first
    | rfl
    | (apply bind_cont_congr; intro value)
    | split

/-- Closure construction, explicit apply and both closure-call encodings. -/
inductive IndirectOpcode where
  | closure (typed : Bool)
  | apply (tail : Bool)
  | makeFun

def indirectOpcode : IndirectOpcode → U16
  | .closure typed => closureOpcode typed
  | .apply tail => applyOpcode tail
  | .makeFun => 171#u16

private def indirectBody (state : FnLift) (input : LiftInput) (operands : Slice beam.BeamArg)
    (kind : IndirectOpcode) (index block : Usize) : LiftResult Usize :=
  match kind with
  | .closure typed => readClosure input operands typed index block state
  | .apply tail => continueLift (applyIndirect input operands tail index state) (fun _ next => ok (.Ok 0#usize, next))
  | .makeFun => continueLift (makeClosure input operands index state) (fun _ next => ok (.Ok 0#usize, next))

private theorem indirect_dispatch_eq (state : FnLift) (input : LiftInput) {ins : beam.BeamInstr}
    {index block : Usize} {kind : IndirectOpcode}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = indirectOpcode kind) :
    FnLift.lift_instr state input index block = indirectBody state input ins.args.deref kind index block := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  rcases kind with ⟨typed⟩ | ⟨tail⟩ | ⟨⟩
  · have selected : FnLift.lift_instr state input index block =
        FnLift.lift_fun_call state input ins.args.deref (closureOpcode typed) index block := by
      rw [FnLift.lift_instr, indexed, bind_ok, opcode]
      cases typed <;> dsimp only [indirectOpcode, closureOpcode, Bool.false_eq_true, ite_true, ite_false] <;>
        beamc_lift_reduce_head <;> rfl
    exact selected.trans (lift_fun_call_eq input ins.args.deref typed index block state)
  · have selected : FnLift.lift_instr state input index block =
        continueLift (FnLift.lift_apply_or_make_fun state input ins.args.deref (applyOpcode tail) index)
          (fun _ next => ok (.Ok 0#usize, next)) := by
      rw [FnLift.lift_instr, indexed, bind_ok, opcode]
      cases tail <;> dsimp only [indirectOpcode, applyOpcode, Bool.false_eq_true, ite_true, ite_false] <;>
        beamc_lift_reduce_head <;> unfold continueLift
      all_goals repeat' first
        | rfl
        | (apply bind_cont_congr; intro value)
        | split
    rw [lift_apply_eq] at selected
    exact selected
  · have selected : FnLift.lift_instr state input index block =
        continueLift (FnLift.lift_apply_or_make_fun state input ins.args.deref 171#u16 index)
          (fun _ next => ok (.Ok 0#usize, next)) := by
      rw [FnLift.lift_instr, indexed, bind_ok, opcode]
      dsimp only [indirectOpcode]
      beamc_lift_reduce_head
      unfold continueLift
      repeat' first
        | rfl
        | (apply bind_cont_congr; intro value)
        | split
    rw [lift_make_fun_eq] at selected
    exact selected

private theorem keeping_indirect_returns_zero {state after : FnLift} {input : LiftInput}
    {target : ssa.lift.CallTarget} {args : alloc.vec.Vec ssa.ValId} {index skip : Usize}
    (run : keepIndirect state input target args index 0#usize = ok (.Ok skip, after)) :
    skip = 0#usize := by
  unfold keepIndirect at run
  obtain ⟨_, _, _, run⟩ := lift_continue_success run
  obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold keepResult at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold keepX0 at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  exact (core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective run)).1).symm

/-- For either closure-call encoding, a nonzero successful skip comes from
the actual tail-after check and emits a TailCallFun terminator. -/
theorem closure_tail_emission {state after : FnLift} {input : LiftInput}
    {ins : beam.BeamInstr} {index block skip : Usize} {typed : Bool}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = indirectOpcode (.closure typed))
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after))
    (tail : skip ≠ 0#usize) :
    ∃ ready arity fn args,
      FnLift.x_args ready input arity index = ok (.Ok args) ∧
      FnLift.tail_after ready input index block = ok skip ∧
      FnLift.terminate ready (.TailCallFun fn args) = ok after := by
  rw [indirect_dispatch_eq state input found opcode] at run
  change readClosure input ins.args.deref typed index block state = _ at run
  unfold readClosure at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨arity, _, run⟩ := (bind_eq_ok _ _ _).mp run
  suffices ∃ ready fn, callClosure ready input fn (UScalar.cast .U32 arity) index block = ok (.Ok skip, after) by
    obtain ⟨ready, fn, called⟩ := this
    unfold callClosure at called
    obtain ⟨args, resolved, read, called⟩ := lift_continue_success called
    unfold checkedStep at read
    obtain ⟨status, readArgs, result⟩ := (bind_eq_ok _ _ _).mp read
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
    obtain ⟨width, checked, called⟩ := (bind_eq_ok _ _ _).mp called
    split at called
    · obtain ⟨same, emitted⟩ := close_call_parts called
      exact ⟨ready, _, fn, args, readArgs, same.symm ▸ checked, emitted⟩
    · exact (tail (keeping_indirect_returns_zero called)).elim
  cases typed
  · simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨fn, ready, _, called⟩ := lift_continue_success run
    exact ⟨ready, fn, called⟩
  · simp only [ite_true] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨fn, ready, _, called⟩ := lift_continue_success run
    exact ⟨ready, fn, called⟩

/-- MAKE_FUN3 emits the resolved entry and the captured values in their
decoded order, then writes the allocated closure to its destination. -/
theorem make_fun_dispatch_emission {state after : FnLift} {input : LiftInput}
    {ins : beam.BeamInstr} {index block skip : Usize}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 171#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    ∃ (funRow : beam.FunEntry) (callee : ssa.FuncId) (operands : Slice beam.BeamArg)
      (free : alloc.vec.Vec ssa.ValId) (readState allocated emitted : FnLift) (dst : ssa.ValId)
      (destination freeArg : beam.BeamArg),
      funRow ∈ input.m.funs.val ∧
      FnLift.local_callee state input funRow.label index = ok (.Ok callee) ∧
      Slice.index_usize ins.args.deref 2#usize = ok freeArg ∧
      BeamcCore.Lift.ssa.lift.list_of freeArg = ok operands ∧
      UScalar.cast .U32 free.len = funRow.num_free ∧
      FnLift.read_list state input operands index = ok (.Ok free, readState) ∧
      FnLift.new_val readState .Term = ok (dst, allocated) ∧
      FnLift.emit allocated (.MakeFun dst callee free) = ok emitted ∧
      Slice.index_usize ins.args.deref 1#usize = ok destination ∧
      FnLift.write emitted input destination dst index = ok (.Ok (), after) ∧ skip = 0#usize := by
  have shaped := indirect_dispatch_eq state input (kind := .makeFun) (block := block) found opcode
  rw [shaped] at run
  obtain ⟨⟨⟩, _, built, done⟩ := lift_continue_success run
  obtain ⟨width, rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  unfold makeClosure at built
  obtain ⟨_, _, built⟩ := (bind_eq_ok _ _ _).mp built
  obtain ⟨_, _, built⟩ := (bind_eq_ok _ _ _).mp built
  obtain ⟨funRow, indexed, built⟩ := (bind_eq_ok _ _ _).mp built
  obtain ⟨callee, ready, resolved, built⟩ := lift_continue_success built
  unfold checkedStep at resolved
  obtain ⟨status, lookup, result⟩ := (bind_eq_ok _ _ _).mp resolved
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
  obtain ⟨freeArg, freeArgAt, built⟩ := (bind_eq_ok _ _ _).mp built
  obtain ⟨operands, captures, built⟩ := (bind_eq_ok _ _ _).mp built
  obtain ⟨free, readState, read, built⟩ := lift_continue_success built
  split at built
  · obtain ⟨_, _, failed⟩ := (bind_eq_ok _ _ _).mp built
    cases Result.ok_injective failed
  · rename_i captureCount
    have captureWidth : UScalar.cast .U32 free.len = funRow.num_free := by
      apply UScalar.eq_of_val_eq
      simpa using captureCount
    unfold constructWrite at built
    obtain ⟨⟨dst, allocated⟩, fresh, built⟩ := (bind_eq_ok _ _ _).mp built
    obtain ⟨ins, made, built⟩ := (bind_eq_ok _ _ _).mp built
    change ok (.MakeFun dst callee free) = ok ins at made
    obtain rfl := Result.ok_injective made
    obtain ⟨emitted, written, built⟩ := (bind_eq_ok _ _ _).mp built
    unfold writeResult at built
    obtain ⟨destination, destAt, built⟩ := (bind_eq_ok _ _ _).mp built
    obtain ⟨⟨⟩, _, put, done⟩ := lift_continue_success built
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective done)
    obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ indexed
    exact ⟨_, callee, operands, free, readState, allocated, emitted, dst, destination, freeArg,
      List.getElem_mem inside, lookup, freeArgAt, captures, captureWidth, read, fresh, written, destAt, put,
      (core.result.Result.Ok.inj width).symm⟩

/-- The indirect call family preserves the actual consumed instructions,
including the return and optional deallocation folded by closure tail calls. -/
theorem indirect_dispatch_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {ins : beam.BeamInstr} {kind : IndirectOpcode}
    {index block skip movedSkip : Usize}
    (paired : RelatedStates base delta source shifted)
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = indirectOpcode kind)
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (movedRun : FnLift.lift_instr shifted shiftedInput index block = ok (.Ok movedSkip, movedAfter)) :
    movedSkip = skip ∧ RelatedStates base delta after movedAfter := by
  rw [indirect_dispatch_eq source input found opcode] at run
  rw [indirect_dispatch_eq shifted shiftedInput (sameCode ▸ found) opcode] at movedRun
  cases kind with
  | closure typed => exact read_closure_relocates sameCode sameContext prepared _ typed index block paired run movedRun
  | apply tail =>
    exact relocating_continue (apply_indirect_relocates sameCode ins.args.deref tail index) (fun _ => done_step_relocates 0#usize) paired run movedRun
  | makeFun =>
    exact relocating_continue (make_closure_relocates sameCode sameContext prepared ins.args.deref index) (fun _ => done_step_relocates 0#usize) paired run movedRun

private abbrev NilCursor := FnLift × U32

private def nilLoopBody (n : U32) (cursor : NilCursor) :=
  FnLift.init_y_nil_loop.body n cursor.1 cursor.2

private theorem init_nil_continues {state : FnLift} {n y : U32} {flow : ControlFlow NilCursor FnLift}
    (within : y < n) (localY : y < state.lay.ny)
    (run : nilLoopBody n (state, y) = ok flow) :
    ∃ dst allocated emitted slot cell next,
      FnLift.new_val state .Term = ok (dst, allocated) ∧
      FnLift.emit allocated (.ConstNil dst) = ok emitted ∧ emitted.lay.nx + y = ok slot ∧
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option ssa.ValId))
        emitted.regs (UScalar.cast .Usize slot) = ok cell ∧
      y + 1#u32 = ok next ∧ flow = .cont ({ emitted with regs := cell.2 (some dst) }, next) := by
  simp only [nilLoopBody, FnLift.init_y_nil_loop.body, ite_eq_left within, ite_eq_left localY] at run
  obtain ⟨⟨dst, allocated⟩, created, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨emitted, emittedRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨slot, resolved, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨old, write⟩, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨next, advanced, run⟩ := (bind_eq_ok _ _ _).mp run
  exact ⟨dst, allocated, emitted, slot, (old, write), next, created, emittedRun,
    resolved, indexed, advanced, (Result.ok_injective run).symm⟩

private theorem init_nil_stops (state : FnLift) (n y : U32)
    (outside : ¬(y < n ∧ y < state.lay.ny)) :
    nilLoopBody n (state, y) = ok (.done state) := by
  by_cases within : y < n
  · have localY : ¬ y < state.lay.ny := fun h => outside ⟨within, h⟩
    simp only [nilLoopBody, FnLift.init_y_nil_loop.body, ite_eq_left within, ite_eq_right localY]
  · simp only [nilLoopBody, FnLift.init_y_nil_loop.body, ite_eq_right within]

/-- Zeroing allocation initializes the same Y names and emits the same
nil definitions, up to the actual layout bound used by the loop. -/
theorem init_y_nil_relocated {base delta : U32} {source shifted after movedAfter : FnLift} {n : U32}
    (paired : RelatedStates base delta source shifted)
    (run : FnLift.init_y_nil source n = ok after)
    (movedRun : FnLift.init_y_nil shifted n = ok movedAfter) :
    RelatedStates base delta after movedAfter := by
  let body := nilLoopBody n
  let inv (cursor : NilCursor) := ∃ moved, RelatedStates base delta cursor.1 moved ∧
    loop body (moved, cursor.2) = ok movedAfter
  change loop body (source, 0#u32) = _ at run
  change loop body (shifted, 0#u32) = _ at movedRun
  refine loop_success body inv (fun out => RelatedStates base delta out movedAfter)
    ?_ ?_ _ _ ⟨shifted, paired, movedRun⟩ run
  · rintro ⟨state, y⟩ next ⟨moved, paired, other⟩ step
    change nilLoopBody n (state, y) = _ at step
    by_cases within : y < n ∧ y < state.lay.ny
    · have sameLayout := congrArg FnLift.lay paired.fields
      change moved.lay = state.lay at sameLayout
      change loop body (moved, y) = _ at other
      rw [loop.eq_1] at other
      obtain ⟨flow, movedStep, other⟩ := (bind_eq_ok _ _ _).mp other
      change nilLoopBody n (moved, y) = _ at movedStep
      obtain ⟨_, _, emitted, slot, cell, _, created, nil, resolved, updated, advance, shape⟩ :=
        init_nil_continues within.1 within.2 step
      obtain ⟨_, _, movedEmitted, movedSlot, movedCell, _, movedCreated, movedNil,
        movedResolved, movedUpdated, movedAdvance, movedShape⟩ :=
        init_nil_continues within.1 (sameLayout.symm ▸ within.2) movedStep
      obtain ⟨rfl, paired⟩ := new_value_relocated paired created movedCreated
      have paired := emit_relocated paired (by rfl) nil movedNil
      have sameLayout := congrArg FnLift.lay paired.fields
      change movedEmitted.lay = emitted.lay at sameLayout
      rw [sameLayout, resolved] at movedResolved
      obtain rfl := Result.ok_injective movedResolved
      have sameRegs := congrArg FnLift.regs paired.fields
      change movedEmitted.regs = emitted.regs at sameRegs
      rw [sameRegs, updated] at movedUpdated
      obtain rfl := Result.ok_injective movedUpdated
      obtain rfl := Result.ok_injective (advance.symm.trans movedAdvance)
      cases shape
      rw [movedShape] at other
      exact ⟨_, with_registers_relocated paired _, other⟩
    · rw [init_nil_stops state n y within] at step
      cases Result.ok_injective step
  · rintro ⟨state, y⟩ last ⟨moved, paired, other⟩ step
    change nilLoopBody n (state, y) = _ at step
    by_cases within : y < n ∧ y < state.lay.ny
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, impossible⟩ := init_nil_continues within.1 within.2 step
      cases impossible
    · rw [init_nil_stops state n y within] at step
      obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      have sameLayout := congrArg FnLift.lay paired.fields
      change moved.lay = state.lay at sameLayout
      change loop body (moved, y) = _ at other
      have finished : body (moved, y) = ok (.done moved) :=
        init_nil_stops moved n y (by rwa [sameLayout])
      rw [loop.eq_1, finished, bind_ok] at other
      obtain rfl := Result.ok_injective other
      exact paired

private def initRegistersBody (input : LiftInput) (regs : Slice beam.BeamArg)
    (index : Usize) (cursor : FnLift × Usize) :=
  FnLift.lift_init_yregs_loop.body input.atoms input.extra input.m input.mc input.lits
    index regs cursor.1 cursor.2

private theorem init_registers_step {state : FnLift} {input : LiftInput} {k index : Usize}
    {regs : Slice beam.BeamArg} {flow : ControlFlow (FnLift × Usize) (core.result.Result Unit CompileError × FnLift)}
    (inside : k < regs.len)
    (run : initRegistersBody input regs index (state, k) = ok flow) :
    (∃ dst allocated emitted arg written next,
      FnLift.new_val state .Term = ok (dst, allocated) ∧
      FnLift.emit allocated (.ConstNil dst) = ok emitted ∧
      Slice.index_usize regs k = ok arg ∧ FnLift.write emitted input arg dst index = ok (.Ok (), written) ∧
      k + 1#usize = ok next ∧ flow = .cont (written, next)) ∨
    (∃ error after, flow = .done (.Err error, after)) := by
  simp only [initRegistersBody, FnLift.lift_init_yregs_loop.body, ite_eq_left inside] at run
  obtain ⟨⟨dst, allocated⟩, created, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨emitted, nil, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨arg, decoded, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨status, written⟩, wrote, run⟩ := (bind_eq_ok _ _ _).mp run
  cases status with
  | Ok value =>
    cases value
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨next, advanced, run⟩ := (bind_eq_ok _ _ _).mp run
    exact .inl ⟨dst, allocated, emitted, arg, written, next,
      created, nil, decoded, wrote, advanced, (Result.ok_injective run).symm⟩
  | Err error =>
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    change Std.bind (Std.bind (ok (core.convert.FromSame.from error))
      (fun e => ok (core.result.Result.Err e))) (fun e => ok (.done (e, written))) = ok flow at run
    rw [bind_ok, bind_ok] at run
    exact .inr ⟨_, written, (Result.ok_injective run).symm⟩

private theorem init_registers_loop_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {regs : Slice beam.BeamArg} {index : Usize}
    (paired : RelatedStates base delta source shifted)
    (run : loop (initRegistersBody input regs index) (source, 0#usize) = ok (.Ok (), after))
    (movedRun : loop (initRegistersBody shiftedInput regs index) (shifted, 0#usize) = ok (.Ok (), movedAfter)) :
    RelatedStates base delta after movedAfter := by
  let left := initRegistersBody input regs index
  let right := initRegistersBody shiftedInput regs index
  let inv (cursor : FnLift × Usize) := ∃ moved, RelatedStates base delta cursor.1 moved ∧
    loop right (moved, cursor.2) = ok (.Ok (), movedAfter)
  let post (out : core.result.Result Unit CompileError × FnLift) := out.1 = .Ok () →
    RelatedStates base delta out.2 movedAfter
  refine loop_success left inv post ?_ ?_ _ _ ⟨shifted, paired, movedRun⟩ run rfl
  · rintro ⟨state, k⟩ next ⟨moved, paired, other⟩ step
    change initRegistersBody input regs index (state, k) = _ at step
    by_cases inside : k < regs.len
    · rcases init_registers_step inside step with
        ⟨_, _, _, _, _, _, created, nil, argAt, wrote, advanced, shape⟩ | ⟨_, _, impossible⟩
      · change loop right (moved, k) = _ at other
        rw [loop.eq_1] at other
        obtain ⟨flow, movedStep, other⟩ := (bind_eq_ok _ _ _).mp other
        change initRegistersBody shiftedInput regs index (moved, k) = _ at movedStep
        rcases init_registers_step inside movedStep with
          ⟨_, _, _, _, _, _, movedCreated, movedNil, movedArgAt, movedWrote, movedAdvanced, movedShape⟩ |
          ⟨_, _, failed⟩
        · obtain ⟨rfl, paired⟩ := new_value_relocated paired created movedCreated
          have paired := emit_relocated paired (by rfl) nil movedNil
          obtain rfl := Result.ok_injective (argAt.symm.trans movedArgAt)
          obtain rfl := Result.ok_injective (advanced.symm.trans movedAdvanced)
          cases shape
          rw [movedShape] at other
          exact ⟨_, write_register_relocated paired wrote movedWrote, other⟩
        · rw [failed] at other
          cases Result.ok_injective other
      · cases impossible
    · simp only [initRegistersBody, FnLift.lift_init_yregs_loop.body, ite_eq_right inside] at step
      cases Result.ok_injective step
  · rintro ⟨state, k⟩ output ⟨moved, paired, other⟩ step success
    change initRegistersBody input regs index (state, k) = _ at step
    by_cases inside : k < regs.len
    · rcases init_registers_step inside step with ⟨_, _, _, _, _, _, _, _, _, _, _, impossible⟩ | ⟨_, _, failed⟩
      · cases impossible
      · cases failed
        cases success
    · simp only [initRegistersBody, FnLift.lift_init_yregs_loop.body, ite_eq_right inside] at step
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      change loop right (moved, k) = _ at other
      have stopped : right (moved, k) = ok (.done (.Ok (), moved)) := by
        simp only [right, initRegistersBody, FnLift.lift_init_yregs_loop.body, ite_eq_right inside]
      rw [loop.eq_1, stopped, bind_ok] at other
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective other)
      exact paired

private theorem init_yregs_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (operands : Slice beam.BeamArg) (index : Usize) :
    RelocatingStep base delta (fun s => FnLift.lift_init_yregs s input operands index)
      (fun s => FnLift.lift_init_yregs s shiftedInput operands index) := by
  unfold FnLift.lift_init_yregs
  apply relocating_bind; intro arg
  apply relocating_bind
  intro regs _ _ _ _ value movedValue paired run movedRun
  cases value
  cases movedValue
  exact ⟨rfl, init_registers_loop_relocated paired run movedRun⟩

private def heapCheck (state : FnLift) (operands : Slice beam.BeamArg) (slot : Usize) : Result FnLift := do
  let allocation ← Slice.index_usize operands slot
  let words ← FnLift.heap_words allocation
  FnLift.emit state (.HeapCheck words)

private theorem heap_check_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {operands : Slice beam.BeamArg} {slot : Usize}
    (paired : RelatedStates base delta source shifted)
    (run : heapCheck source operands slot = ok after)
    (movedRun : heapCheck shifted operands slot = ok movedAfter) :
    RelatedStates base delta after movedAfter := by
  unfold heapCheck at run movedRun
  obtain ⟨_, decoded, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [decoded, bind_ok] at movedRun
  obtain ⟨_, words, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [words, bind_ok] at movedRun
  exact emit_relocated paired (by rfl) run movedRun

private def zeroFrame (state : FnLift) (operands : Slice beam.BeamArg) : Result FnLift := do
  let count ← Slice.index_usize operands 0#usize
  let n ← BeamcCore.Lift.ssa.lift.uval count
  FnLift.init_y_nil state (UScalar.cast .U32 n)

private theorem zero_frame_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {operands : Slice beam.BeamArg}
    (paired : RelatedStates base delta source shifted)
    (run : zeroFrame source operands = ok after)
    (movedRun : zeroFrame shifted operands = ok movedAfter) :
    RelatedStates base delta after movedAfter := by
  unfold zeroFrame at run movedRun
  obtain ⟨_, picked, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [picked, bind_ok] at movedRun
  obtain ⟨_, decoded, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [decoded, bind_ok] at movedRun
  exact init_y_nil_relocated paired run movedRun

private def allocateFrame (state : FnLift) (operands : Slice beam.BeamArg) (heap zero : Bool) :
    LiftResult Unit := do
  let ready ← FnLift.kill_y state
  let ready ← if heap then heapCheck ready operands 1#usize else ok ready
  let ready ← if zero then zeroFrame ready operands else ok ready
  ok (.Ok (), ready)

private theorem allocate_frame_relocates {base delta : U32}
    (operands : Slice beam.BeamArg) (heap zero : Bool) :
    RelocatingStep base delta (fun s => allocateFrame s operands heap zero) (fun s => allocateFrame s operands heap zero) := by
  intro _ _ _ _ value movedValue paired run movedRun
  cases value
  cases movedValue
  unfold allocateFrame at run movedRun
  obtain ⟨reset, killed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨movedReset, movedKilled, movedRun⟩ := (bind_eq_ok _ _ _).mp movedRun
  have paired := kill_y_relocated paired killed movedKilled
  obtain ⟨checked, heapRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨movedChecked, movedHeap, movedRun⟩ := (bind_eq_ok _ _ _).mp movedRun
  have paired : RelatedStates base delta checked movedChecked := by
    cases heap
    · obtain rfl := Result.ok_injective heapRun
      obtain rfl := Result.ok_injective movedHeap
      exact paired
    · exact heap_check_relocated paired heapRun movedHeap
  obtain ⟨_, init, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, movedInit, movedRun⟩ := (bind_eq_ok _ _ _).mp movedRun
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective movedRun)
  refine ⟨rfl, ?_⟩
  cases zero
  · obtain rfl := Result.ok_injective init
    obtain rfl := Result.ok_injective movedInit
    exact paired
  · exact zero_frame_relocated paired init movedInit

private def trimFrame (state : FnLift) (input : LiftInput) (operands : Slice beam.BeamArg)
    (index : Usize) : LiftResult Unit := do
  let count ← Slice.index_usize operands 0#usize
  let n ← BeamcCore.Lift.ssa.lift.uval count
  let regs ← FnLift.lift_stack_loop state.lay.nx state.regs (UScalar.cast .U32 n) state.lay.ny 0#u32
  continueLift (FnLift.apply_hstack { state with regs } input index) fun _ next => ok (.Ok (), next)

private theorem trim_frame_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (operands : Slice beam.BeamArg) (index : Usize) :
    RelocatingStep base delta (fun s => trimFrame s input operands index)
      (fun s => trimFrame s shiftedInput operands index) := by
  unfold trimFrame
  apply relocating_bind; intro count
  apply relocating_bind
  intro n state shifted after movedAfter value movedValue paired run movedRun
  cases value
  cases movedValue
  have sameLayout := congrArg FnLift.lay paired.fields
  change shifted.lay = state.lay at sameLayout
  have sameRegs := congrArg FnLift.regs paired.fields
  change shifted.regs = state.regs at sameRegs
  have sameLoop :
      FnLift.lift_stack_loop shifted.lay.nx shifted.regs (UScalar.cast .U32 n) shifted.lay.ny 0#u32 =
        FnLift.lift_stack_loop state.lay.nx state.regs (UScalar.cast .U32 n) state.lay.ny 0#u32 := by
    rw [sameLayout, sameRegs]
  simp only [sameLoop] at movedRun
  obtain ⟨regs, moved, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [moved, bind_ok] at movedRun
  obtain ⟨⟨⟩, _, applied, done⟩ := lift_continue_success run
  obtain ⟨⟨⟩, _, movedApplied, movedDone⟩ := lift_continue_success movedRun
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective movedDone)
  exact ⟨rfl, apply_hstack_relocated (with_registers_relocated paired regs) applied movedApplied⟩

private def swapOperands (input : LiftInput) (operands : Slice beam.BeamArg)
    (index : Usize) (state : FnLift) : LiftResult Unit := do
  let left ← Slice.index_usize operands 0#usize
  continueLift (FnLift.read state input left index) fun leftVal ready => do
    let right ← Slice.index_usize operands 1#usize
    continueLift (FnLift.read ready input right index) fun rightVal ready =>
      continueLift (FnLift.write ready input left rightVal index) fun _ ready =>
        continueLift (FnLift.write ready input right leftVal index) fun _ ready =>
          ok (.Ok (), ready)

private theorem swap_operands_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (operands : Slice beam.BeamArg) (index : Usize) :
    RelocatingStep base delta (swapOperands input operands index) (swapOperands shiftedInput operands index) := by
  unfold swapOperands
  apply relocating_bind; intro left
  apply relocating_continue (relocating_read sameContext prepared left index); intro leftVal
  apply relocating_bind; intro right
  apply relocating_continue (relocating_read sameContext prepared right index); intro rightVal
  apply relocating_continue (relocating_write left rightVal index); intro _
  apply relocating_continue (relocating_write right leftVal index); intro _
  exact done_step_relocates ()

private theorem lift_swap_eq (input : LiftInput) (operands : Slice beam.BeamArg)
    (index : Usize) (state : FnLift) :
    FnLift.lift_data state input operands 169#u16 index = swapOperands input operands index state := by
  unfold FnLift.lift_data
  beamc_lift_reduce_head
  unfold swapOperands continueLift
  repeat' first
    | rfl
    | (apply bind_cont_congr; intro value)
    | split

/-- A successful SWAP reads both names before either register is rebound. -/
theorem swap_lift_parts {state after : FnLift} {input : LiftInput}
    {ins : beam.BeamInstr} {index block skip : Usize}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 169#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    ∃ left right ready middle leftArg rightArg,
      FnLift.write ready input leftArg right index = ok (.Ok (), middle) ∧
      FnLift.write middle input rightArg left index = ok (.Ok (), after) ∧ skip = 0#usize := by
  have dispatch : FnLift.lift_instr state input index block =
      continueLift (FnLift.lift_data state input ins.args.deref 169#u16 index)
        (fun _ ready => ok (.Ok 0#usize, ready)) := by
    rw [FnLift.lift_instr, LiftRegisters.indexed_of_getElem? _ _ _ found, bind_ok, opcode]
    beamc_lift_reduce_head
    unfold continueLift
    repeat' first
      | rfl
      | (apply bind_cont_congr; intro value)
      | split
  rw [dispatch, lift_swap_eq] at run
  obtain ⟨⟨⟩, _, result, returned⟩ := lift_continue_success run
  obtain ⟨width, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
  unfold swapOperands at result
  obtain ⟨leftArg, _, result⟩ := (bind_eq_ok _ _ _).mp result
  obtain ⟨left, _, _, result⟩ := lift_continue_success result
  obtain ⟨rightArg, _, result⟩ := (bind_eq_ok _ _ _).mp result
  obtain ⟨right, ready, _, result⟩ := lift_continue_success result
  obtain ⟨⟨⟩, middle, writeLeft, result⟩ := lift_continue_success result
  obtain ⟨⟨⟩, _, writeRight, result⟩ := lift_continue_success result
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
  exact ⟨left, right, ready, middle, leftArg, rightArg, writeLeft, writeRight,
    (core.result.Result.Ok.inj width).symm⟩

/-- Remaining frame and register emission cases. Plain allocation and
deallocation already use the earlier frame relation. -/
inductive FrameOpcode where
  | allocateZero
  | allocateHeap (zero : Bool)
  | testHeap
  | init
  | initYregs
  | trim
  | swap

def frameOpcode : FrameOpcode → U16
  | .allocateZero => 14#u16
  | .allocateHeap zero => if zero then 15#u16 else 13#u16
  | .testHeap => 16#u16
  | .init => 17#u16
  | .initYregs => 172#u16
  | .trim => 136#u16
  | .swap => 169#u16

private def frameBody (state : FnLift) (input : LiftInput) (operands : Slice beam.BeamArg)
    (kind : FrameOpcode) (index : Usize) : LiftResult Unit :=
  match kind with
  | .allocateZero => allocateFrame state operands false true
  | .allocateHeap zero => allocateFrame state operands true zero
  | .testHeap => do
    let checked ← heapCheck state operands 0#usize
    ok (.Ok (), checked)
  | .init => constructWrite state input operands 0#usize (fun dst => ok (.ConstNil dst)) index
  | .initYregs =>
    continueLift (FnLift.lift_init_yregs state input operands index) (fun _ next => ok (.Ok (), next))
  | .trim => trimFrame state input operands index
  | .swap => swapOperands input operands index state

private theorem frame_body_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (operands : Slice beam.BeamArg) (kind : FrameOpcode) (index : Usize) :
    RelocatingStep base delta (fun s => frameBody s input operands kind index)
      (fun s => frameBody s shiftedInput operands kind index) := by
  cases kind with
  | allocateZero => exact allocate_frame_relocates operands false true
  | allocateHeap zero => exact allocate_frame_relocates operands true zero
  | testHeap =>
    intro _ _ _ _ value movedValue paired run movedRun
    cases value
    cases movedValue
    obtain ⟨_, check, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, movedCheck, movedRun⟩ := (bind_eq_ok _ _ _).mp movedRun
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective movedRun)
    exact ⟨rfl, heap_check_relocated paired check movedCheck⟩
  | init =>
    apply construct_write_relocates
    intro dst ins made
    obtain rfl := (Result.ok_injective made).symm
    rfl
  | initYregs =>
    apply relocating_continue (init_yregs_relocates operands index)
    intro _
    exact done_step_relocates ()
  | trim => exact trim_frame_relocates operands index
  | swap => exact swap_operands_relocates sameContext prepared operands index

private def frameFamily (kind : FrameOpcode) (state : FnLift) (input : LiftInput)
    (operands : Slice beam.BeamArg) (index : Usize) : LiftResult Unit :=
  match kind with
  | .swap => FnLift.lift_data state input operands 169#u16 index
  | _ => FnLift.lift_stack state input operands (frameOpcode kind) index

private theorem frame_family_eq (state : FnLift) (input : LiftInput) (operands : Slice beam.BeamArg)
    (kind : FrameOpcode) (index : Usize) :
    frameFamily kind state input operands index = frameBody state input operands kind index := by
  cases kind
  case swap => exact lift_swap_eq input operands index state
  all_goals
    try cases ‹Bool›
  all_goals
    simp only [frameFamily, frameOpcode, Bool.false_eq_true, ite_false, ite_true]
    unfold FnLift.lift_stack
    beamc_lift_reduce_head
    simp only [frameBody, allocateFrame, heapCheck, zeroFrame, constructWrite, writeResult, trimFrame,
      continueLift, Std.bind_assoc, bind_ok, lift,
      beam.opcodes.OP_ALLOCATE_ZERO, beam.opcodes.OP_ALLOCATE_HEAP_ZERO, Bool.false_eq_true, ite_true, ite_false,
      ite_eq_right (by decide : (13#u16) ≠ 15#u16)]
    repeat' first
      | rfl
      | (apply bind_cont_congr; intro value)
      | split

private theorem frame_dispatch_parts {state after : FnLift} {input : LiftInput} {ins : beam.BeamInstr}
    {kind : FrameOpcode} {index block skip : Usize}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = frameOpcode kind)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    frameBody state input ins.args.deref kind index = ok (.Ok (), after) ∧ skip = 0#usize := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  have dispatch : FnLift.lift_instr state input index block =
      continueLift (frameFamily kind state input ins.args.deref index) (fun _ next => ok (.Ok 0#usize, next)) := by
    cases kind <;> (try cases ‹Bool›)
    all_goals
      rw [FnLift.lift_instr, indexed, bind_ok, opcode]
      dsimp only [frameOpcode, frameFamily, Bool.false_eq_true, ite_true, ite_false]
      beamc_lift_reduce_head
      unfold continueLift
      repeat' first
        | rfl
        | (apply bind_cont_congr; intro value)
        | split
  rw [dispatch, frame_family_eq] at run
  obtain ⟨⟨⟩, _, lowered, finished⟩ := lift_continue_success run
  obtain ⟨width, rfl⟩ := Prod.mk.inj (Result.ok_injective finished)
  exact ⟨lowered, (core.result.Result.Ok.inj width).symm⟩

/-- The frame dispatcher preserves register layout changes, heap checks
and both styles of Y initialization on the successful emission path. -/
theorem frame_dispatch_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {ins : beam.BeamInstr} {kind : FrameOpcode}
    {index block skip movedSkip : Usize}
    (paired : RelatedStates base delta source shifted)
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = frameOpcode kind)
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (movedRun : FnLift.lift_instr shifted shiftedInput index block = ok (.Ok movedSkip, movedAfter)) :
    movedSkip = skip ∧ RelatedStates base delta after movedAfter := by
  obtain ⟨lowered, rfl⟩ := frame_dispatch_parts found opcode run
  obtain ⟨movedLowered, rfl⟩ := frame_dispatch_parts (sameCode ▸ found) opcode movedRun
  exact ⟨rfl, (frame_body_relocates sameContext prepared ins.args.deref kind index paired lowered movedLowered).2⟩

/-- **The `test_heap` (16) dispatch**: it skips nothing and appends one `HeapCheck` row. -/
theorem testHeap_dispatch {state after : FnLift} {input : LiftInput} {ins : beam.BeamInstr}
    {index block skip : Usize}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 16#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ ∃ words, FnLift.emit state (.HeapCheck words) = ok after := by
  obtain ⟨body, rfl⟩ := frame_dispatch_parts (kind := .testHeap) found (by rw [opcode]; rfl) run
  simp only [frameBody] at body
  obtain ⟨checked, check, body⟩ := (bind_eq_ok _ _ _).mp body
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective body)
  unfold heapCheck at check
  obtain ⟨_, _, check⟩ := (bind_eq_ok _ _ _).mp check
  obtain ⟨words, _, check⟩ := (bind_eq_ok _ _ _).mp check
  exact ⟨rfl, words, check⟩

end BeamcProofs.Sim.BeamToSsa.LiftLiteral
