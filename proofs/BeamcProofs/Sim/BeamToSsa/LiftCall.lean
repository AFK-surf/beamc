import BeamcProofs.Sim.BeamToSsa.LiftCfgSim

namespace BeamcProofs.Sim.BeamToSsa.LiftCall

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open ControlFlow

private def tailTerm (args : alloc.vec.Vec ssa.ValId) : ssa.lift.CallTarget → ssa.SsaTerm
  | .Direct id => .TailCallDirect id args
  | .Import m f => .TailCallBif m f args
  | .Apply m f => .TailCallApply m f args
  | .Closure id => .TailCallFun id args

/-- The real external tail dispatcher closes the active block after
resolving the import. The production target selects the precise direct,
builtin or dynamic application terminator. -/
theorem external_tail_dispatch (state resolvedState : FnLift) (input : LiftInput)
    (index block : Usize) {ins : beam.BeamInstr} {arity : U64} {imported : beam.BeamArg}
    {callee : ssa.program.Callee} {target : ssa.lift.CallTarget}
    {args : alloc.vec.Vec ssa.ValId} {current : U32} {row : ssa.SsaBlock}
    (atIndex : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = 8#u16 ∨ ins.opcode = 78#u16) (handlers : state.hstack.val = [])
    (arityOperand : ins.args.val[0]? = some (.Unsigned arity))
    (importOperand : ins.args.val[1]? = some imported)
    (readArgs : FnLift.x_args state input (UScalar.cast .U32 arity) index = ok (.Ok args))
    (resolved : FnLift.import state input imported = ok callee)
    (selected : FnLift.call_target state callee = ok (target, resolvedState))
    (active : resolvedState.cur = some current)
    (rowAt : resolvedState.blocks.val[current.val]? = some row) :
    ∃ after : FnLift,
      FnLift.lift_instr state input index block = ok (.Ok 0#usize, after) ∧
      after.cur = none ∧ after.blocks.val[current.val]? = some { row with term := tailTerm args target } ∧
      after.val_types = resolvedState.val_types := by
  have inside : current.val < resolvedState.blocks.val.length := (List.getElem?_eq_some_iff.mp rowAt).1
  have insideSlice : current.val < (alloc.vec.Vec.deref resolvedState.blocks).val.length := by
    simpa only [BeamcProofs.Ssa.deref_val] using inside
  obtain ⟨out, closed, contents⟩ := LiftEmission.terminate_block_spec
    (alloc.vec.Vec.deref resolvedState.blocks) current (tailTerm args target) insideSlice
  let after : FnLift := { resolvedState with blocks := ⟨out⟩, cur := none }
  refine ⟨after, ?_, rfl, ?_, rfl⟩
  · have finish : ssa.lift.finish_tail_call (alloc.vec.Vec.deref resolvedState.blocks)
        resolvedState.cur target args = ok (out, none) := by
      cases target <;> simpa only [ssa.lift.finish_tail_call, active, tailTerm, bind_ok] using closed
    have readInstruction : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr)
        input.m.code index = ok ins := by
      simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, atIndex]
    let operands := alloc.vec.Vec.deref ins.args
    have readArity : Slice.index_usize operands 0#usize = ok (.Unsigned arity) := by
      simp [operands, Slice.index_usize, arityOperand]
    have readImport : Slice.index_usize operands 1#usize = ok imported := by
      simp [operands, Slice.index_usize, importOperand]
    have derefBlocks : alloc.vec.Vec.deref resolvedState.blocks = resolvedState.blocks.slice := by
      apply Slice.ext
      exact BeamcProofs.Ssa.deref_val resolvedState.blocks
    rw [derefBlocks] at finish
    have named : FnLift.lift_named_call state input operands ins.opcode index = ok (.Ok (), after) := by
      rcases opcode with op | op <;> rw [op]
      all_goals
        change (do
          let empty ← alloc.vec.Vec.is_empty state.hstack
          if empty then do
              let raw ← Slice.index_usize operands 0#usize
              let arity ← BeamcCore.Lift.ssa.lift.uval raw
              let arity32 ← lift (UScalar.cast .U32 arity)
              let result ← FnLift.x_args state input arity32 index
              let flow ← core.result.Result.Insts.CoreOpsTry.branch result
              match flow with
              | .Continue args =>
                let imp ← Slice.index_usize operands 1#usize
                let callee ← FnLift.import state input imp
                let (selected, withAtoms) ← FnLift.call_target state callee
                let (blocks, restore) ← lift (alloc.vec.Vec.deref_mut withAtoms.blocks)
                let (output, current) ← ssa.lift.finish_tail_call blocks withAtoms.cur selected args
                ok (core.result.Result.Ok (), { withAtoms with blocks := restore output, cur := current })
              | .Break residual =>
                let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame CompileError) residual
                ok (err, state)
          else do
              let error ← FnLift.err state input (toStr "tail call inside an exception handler region") index
              ok (core.result.Result.Err error, state)) = _
        simp [LiftTailDispatch.no_handler handlers, readArity, readImport, readArgs, resolved, selected, finish, lift,
          BeamcCore.Lift.ssa.lift.uval, core.result.Result.Insts.CoreOpsTry.branch,
          alloc.vec.Vec.deref_mut, after]
    unfold FnLift.lift_instr
    rw [readInstruction, bind_ok]
    rcases opcode with op | op
    all_goals
      have once := op ▸ named
      rw [op]
      change (do
        let (r, next) ← FnLift.lift_named_call state input operands _ index
        let flow ← core.result.Result.Insts.CoreOpsTry.branch r
        match flow with
        | .Continue _ => ok (core.result.Result.Ok 0#usize, next)
        | .Break residual =>
          let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Usize (core.convert.FromSame CompileError) residual
          ok (err, next)) = _
      rw [once]
      change Std.bind (ok (core.result.Result.Ok (), after)) _ = _
      rw [bind_ok]
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _
      rw [bind_ok]
  · have atRow : (alloc.vec.Vec.deref resolvedState.blocks).val[current.val] = row := by
      have := (List.getElem?_eq_some_iff.mp rowAt).2
      simpa only [BeamcProofs.Ssa.deref_val] using this
    change out.val[current.val]? = _
    rw [contents, List.getElem?_set_self insideSlice, atRow]

/-- Successful ordinary local and external calls emit the production call
instruction and put its destination in X0 after clobbering the X bank. -/
theorem ordinary_call_dispatch (state exceptional allocated selected emitted clobbered : FnLift)
    (input : LiftInput) (index block : Usize)
    {ins : beam.BeamInstr} {arity : U64} {calleeOperand : beam.BeamArg}
    {dst : ssa.ValId} {args : alloc.vec.Vec ssa.ValId} {exc : Option ssa.BlockId}
    {target : ssa.lift.CallTarget} {instruction : ssa.SsaInstr}
    (atIndex : input.m.code.val[index.val]? = some ins)
    (arityOperand : ins.args.val[0]? = some (.Unsigned arity))
    (atCallee : ins.args.val[1]? = some calleeOperand)
    (calleeRun :
      (∃ label id, ins.opcode = 4#u16 ∧ calleeOperand = .Label label ∧
        FnLift.local_callee state input label index = ok (.Ok id) ∧
        target = .Direct id ∧ selected = allocated) ∨
      (∃ callee, ins.opcode = 7#u16 ∧ FnLift.import allocated input calleeOperand = ok callee ∧
        FnLift.call_target allocated callee = ok (target, selected)))
    (readArgs : FnLift.x_args state input (UScalar.cast .U32 arity) index = ok (.Ok args))
    (onException : FnLift.exc_edge state input index = ok (.Ok exc, exceptional))
    (allocate : FnLift.new_val exceptional .Term = ok (dst, allocated))
    (makeCall : ssa.lift.call_instr dst target args exc = ok instruction)
    (emit : FnLift.emit selected instruction = ok emitted)
    (clobber : FnLift.clobber_x emitted = ok clobbered)
    (hasX0 : 0 < clobbered.regs.val.length) :
    FnLift.lift_instr state input index block = ok (.Ok 0#usize,
      { clobbered with regs := clobbered.regs.set 0#usize (some dst) }) := by
  let after : FnLift := { clobbered with regs := clobbered.regs.set 0#usize (some dst) }
  have setReturn : ∃ old,
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option ssa.ValId))
        clobbered.regs 0#usize = ok (old, clobbered.regs.set 0#usize) := by
    have read := List.getElem?_eq_getElem hasX0
    refine ⟨clobbered.regs.val[0], ?_⟩
    simp [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize,
      alloc.vec.Vec.index_usize, read]
  obtain ⟨_, setReturn⟩ := setReturn
  have readInstruction : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr)
      input.m.code index = ok ins := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, atIndex]
  let operands := alloc.vec.Vec.deref ins.args
  have readArity : Slice.index_usize operands 0#usize = ok (.Unsigned arity) := by
    simp [operands, Slice.index_usize, arityOperand]
  have readCallee : Slice.index_usize operands 1#usize = ok calleeOperand := by
    simp [operands, Slice.index_usize, atCallee]
  have finish (op : U16) (opcode : ins.opcode = op)
      (supported : op = 4#u16 ∨ op = 7#u16)
      (named : FnLift.lift_named_call state input operands op index = ok (.Ok (), after)) :
      FnLift.lift_instr state input index block = ok (.Ok 0#usize, after) := by
    unfold FnLift.lift_instr
    rw [readInstruction, bind_ok, opcode]
    rcases supported with rfl | rfl
    all_goals
      change (do
        let (result, next) ← FnLift.lift_named_call state input operands _ index
        let flow ← core.result.Result.Insts.CoreOpsTry.branch result
        match flow with
        | .Continue _ => ok (core.result.Result.Ok 0#usize, next)
        | .Break residual =>
          let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Usize (core.convert.FromSame CompileError) residual
          ok (err, next)) = _
      rw [named]
      change Std.bind (ok (core.result.Result.Ok (), after)) _ = _
      rw [bind_ok]
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _
      rw [bind_ok]
  let commitCall (state : FnLift) (dst : ssa.ValId) (target : ssa.lift.CallTarget)
      (args : alloc.vec.Vec ssa.ValId) (exc : Option ssa.BlockId) :
      Result (core.result.Result Unit CompileError × FnLift) := do
    let instruction ← ssa.lift.call_instr dst target args exc
    let emitted ← FnLift.emit state instruction
    let clobbered ← FnLift.clobber_x emitted
    let (_, restore) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      (Option ssa.ValId)) clobbered.regs 0#usize
    ok (core.result.Result.Ok (), { clobbered with regs := restore (some dst) })
  have committed : commitCall selected dst target args exc = ok (.Ok (), after) := by
    simp only [commitCall, makeCall, bind_ok, emit, clobber, setReturn, after]
    rfl
  let residual (current : FnLift) (error : core.result.Result Never CompileError) :
      Result (core.result.Result Unit CompileError × FnLift) := do
    let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame CompileError) error
    ok (err, current)
  rcases calleeRun with ⟨label, id, opcode, rfl, localRun, rfl, rfl⟩ |
    ⟨callee, opcode, importRun, resolved⟩
  · apply finish 4#u16 opcode (Or.inl rfl)
    change (do
      let raw ← Slice.index_usize operands 0#usize
      let arity ← BeamcCore.Lift.ssa.lift.uval raw
      let count ← lift (UScalar.cast .U32 arity)
      let rawLabel ← Slice.index_usize operands 1#usize
      let label ← BeamcCore.Lift.ssa.lift.label_of rawLabel
      let r ← FnLift.local_callee state input label index
      let flow ← core.result.Result.Insts.CoreOpsTry.branch r
      match flow with
      | .Continue id =>
        let r ← FnLift.x_args state input count index
        let flow ← core.result.Result.Insts.CoreOpsTry.branch r
        match flow with
        | .Continue args =>
          let (r, exceptionState) ← FnLift.exc_edge state input index
          let flow ← core.result.Result.Insts.CoreOpsTry.branch r
          match flow with
          | .Continue exc =>
            let (dst, allocated) ← FnLift.new_val exceptionState .Term
            commitCall allocated dst (.Direct id) args exc
          | .Break err => residual exceptionState err
        | .Break err => residual state err
      | .Break err => residual state err) = _
    simp [readArity, BeamcCore.Lift.ssa.lift.uval, lift, readCallee, BeamcCore.Lift.ssa.lift.label_of,
      localRun, readArgs, onException, allocate, committed, core.result.Result.Insts.CoreOpsTry.branch]
  · apply finish 7#u16 opcode (Or.inr rfl)
    change (do
      let raw ← Slice.index_usize operands 0#usize
      let arity ← BeamcCore.Lift.ssa.lift.uval raw
      let count ← lift (UScalar.cast .U32 arity)
      let r ← FnLift.x_args state input count index
      let flow ← core.result.Result.Insts.CoreOpsTry.branch r
      match flow with
      | .Continue args =>
        let (r, exceptionState) ← FnLift.exc_edge state input index
        let flow ← core.result.Result.Insts.CoreOpsTry.branch r
        match flow with
        | .Continue exc =>
          let (dst, allocated) ← FnLift.new_val exceptionState .Term
          let rawCallee ← Slice.index_usize operands 1#usize
          let callee ← FnLift.import allocated input rawCallee
          let (target, selected) ← FnLift.call_target allocated callee
          commitCall selected dst target args exc
        | .Break err => residual exceptionState err
      | .Break err => residual state err) = _
    simp [readArity, BeamcCore.Lift.ssa.lift.uval, lift, readArgs, onException, allocate,
      readCallee, importRun, resolved, committed, core.result.Result.Insts.CoreOpsTry.branch]

/-- A non-tail local call saves its respective continuation, enters with
the same passed arguments, and charges the same reductions on both sides. -/
theorem local_call_steps (runtime : Runtime World) (beamProgram : FullBeam.Program)
    (ssaProgram : FullSsa.Program) (source target : State World)
    {sourcePc targetPc destination : Nat} {src : List FullBeam.Src} {dst : List FullSsa.Operand}
    {values : List FullVal}
    (sourceCode : (beamProgram.code source.currentModule)[source.frame.point.pc]? =
      some (.callLocal sourcePc src (.keep 0)))
    (targetCode : (ssaProgram.blocks target.currentModule)[target.frame.point.pc]? =
      some (.control (.callDirect targetPc dst (.keepMany [destination]))))
    (sourceRead : src.mapM (FullBeam.Src.read source.frame.regs) = some values)
    (targetRead : dst.mapM (FullSsa.Operand.read target.frame.regs) = some values)
    (sameProcess : source.process = target.process) (sameModule : source.currentModule = target.currentModule) :
    let (events, charged) := source.charge runtime 1
    ∃ sourceNext targetNext : State World,
      FullBeam.step runtime beamProgram source = .next events sourceNext ∧
      FullSsa.step runtime ssaProgram target = .next events targetNext ∧
      sourceNext.frame.point = ⟨source.currentModule, sourcePc⟩ ∧
      targetNext.frame.point = ⟨target.currentModule, targetPc⟩ ∧
      sourceNext.currentModule = targetNext.currentModule ∧
      sourceNext.frame.regs = (fun i => values[i]?) ∧ targetNext.frame.regs = sourceNext.frame.regs ∧
      sourceNext.stack = ⟨source.advance.frame, 0, none, none⟩ :: source.stack ∧
      targetNext.stack = ⟨target.advance.frame, 0, some [destination], none⟩ :: target.stack ∧
      sourceNext.process = charged.process ∧ targetNext.process = charged.process := by
  simp only [FullBeam.step, sourceCode, FullBeam.exec, sourceRead,
    FullSsa.step, targetCode, FullSsa.exec, FullSsa.execTerm, targetRead]
  simp only [callLocal, enterCall, State.charge, sameProcess]
  have modules : source.frame.point.modAtom = target.frame.point.modAtom := sameModule
  cases Spec.charge runtime.sliceReds target.process.reds 1
  simp [TracedStep.prepend, State.advance, State.atPc, State.currentModule, modules]

/-- Returning from an ordinary call restores its real saved continuation
on each machine and writes the same value to the respective result slot. -/
theorem return_to_caller_steps (runtime : Runtime World) (beamProgram : FullBeam.Program)
    (ssaProgram : FullSsa.Program) (source target : State World)
    {beamCaller ssaCaller : Frame} {beamStack ssaStack : List Continuation}
    {destination : Nat} {operand : FullSsa.Operand} {value : FullVal}
    (sourceCode : (beamProgram.code source.currentModule)[source.frame.point.pc]? = some (.ret (.reg 0)))
    (targetCode : (ssaProgram.blocks target.currentModule)[target.frame.point.pc]? =
      some (.control (.retMany [operand])))
    (sourceRead : source.frame.regs 0 = some value)
    (targetRead : operand.read target.frame.regs = some value)
    (sourceStack : source.stack = ⟨beamCaller, 0, none, none⟩ :: beamStack)
    (targetStack : target.stack = ⟨ssaCaller, 0, some [destination], none⟩ :: ssaStack) :
    FullBeam.step runtime beamProgram source =
      .next [] ⟨{ beamCaller with regs := beamCaller.regs.write 0 value }, beamStack, source.process⟩ ∧
    FullSsa.step runtime ssaProgram target =
      .next [] ⟨{ ssaCaller with regs := ssaCaller.regs.write destination value }, ssaStack, target.process⟩ := by
  simp [FullBeam.step, sourceCode, FullBeam.exec, FullBeam.Src.read, sourceRead,
    FullSsa.step, targetCode, FullSsa.exec, FullSsa.execTerm, targetRead,
    returnValue, returnValues, sourceStack, targetStack, RegFile.writeMany]

/-- A normal call to a boxed function in the same module uses the target
entry and return slot selected by the actual projected function. -/
theorem linked_local_call_position {p : ssa.SsaProgram} {code : FullSsa.Program}
    {external : Exports} {f callee : ssa.SsaFunction} {blocks : alloc.vec.Vec ssa.SsaBlock}
    (installed : f ∈ p.functions.val) (projected : CoreToFullSsa.program (funIndex := none) p external = some code)
    (fits : blocks.val.length < ssa.verify.NONE.val)
    (compacted : ssa.verify.compact_and_mark_loops_core blocks = ok (.Ok f.blocks))
    {blockIndex instrIndex pc : Nat} {original : ssa.SsaBlock} {id : ssa.FuncId}
    {args dsts : alloc.vec.Vec ssa.ValId}
    (row : blocks.val[blockIndex]? = some original)
    (reached : LiftReachability.Reachable blocks blockIndex)
    (read : original.instrs.val[instrIndex]? = some (.CallDirect dsts id args none))
    (resolved : (CoreToFullSsa.programLink (funIndex := none) p).callee id = some (callee, pc))
    (sameModule : callee.mod_atom.val = f.mod_atom.val) (boxed : callee.conv = .Boxed)
    (arity : callee.param_types.val.length = args.val.length)
    (results : callee.ret_types.val.length = dsts.val.length) :
    ∃ (callPc : Nat) (entry : List ssa.ValId),
      (code.blocks f.mod_atom.val)[callPc]? = some (.control (.callDirect pc
        (args.val.map (CoreToFullSsa.operand entry)) (.keepMany (dsts.val.map (CoreToFullSsa.slot entry))))) := by
  obtain ⟨base, dense, _, shift, entry, target, _, _, _, translated, fetched⟩ :=
    LiftCfgSim.compacted_instruction_position installed projected fits compacted row reached read rfl
  rw [CoreToFullSsa.instr_boxed_local_call resolved sameModule boxed arity results] at translated
  exact ⟨CoreToFullSsa.blockPc f base dense.val + (instrIndex + shift), entry,
    Option.some.inj translated ▸ fetched⟩

/-- A named import or a fallback application in tail position retains
the exact call mode and operands through compaction and linking. -/
theorem linked_external_tail_position {p : ssa.SsaProgram} {code : FullSsa.Program}
    {external : Exports} {f : ssa.SsaFunction} {blocks : alloc.vec.Vec ssa.SsaBlock}
    (installed : f ∈ p.functions.val) (projected : CoreToFullSsa.program (funIndex := none) p external = some code)
    (fits : blocks.val.length < ssa.verify.NONE.val)
    (compacted : ssa.verify.compact_and_mark_loops_core blocks = ok (.Ok f.blocks))
    {i : Nat} {original : ssa.SsaBlock} {args : alloc.vec.Vec ssa.ValId}
    (row : blocks.val[i]? = some original) (reached : LiftReachability.Reachable blocks i) :
    (∀ m n, original.term = .TailCallBif m n args →
      ∃ (pc : Nat) (entry : List ssa.ValId), (code.blocks f.mod_atom.val)[pc]? =
        some (.control (.callImport m.val n.val (args.val.map (CoreToFullSsa.operand entry)) .tail))) ∧
    (∀ m n, original.term = .TailCallApply m n args →
      ∃ (pc : Nat) (entry : List ssa.ValId), (code.blocks f.mod_atom.val)[pc]? =
        some (.control (.callApply (CoreToFullSsa.operand entry m) (CoreToFullSsa.operand entry n)
          (args.val.map (CoreToFullSsa.operand entry)) .tail))) := by
  obtain ⟨_, _, _, _, _, _, _, _, retained⟩ := LiftLayout.compacted_retained_block fits compacted
  obtain ⟨dense, moved, final, _, _, _, remapped, finalRow, _, _, finalTerm, _⟩ :=
    retained i original row reached
  obtain ⟨base, linked, _, _⟩ := BeamcProofs.Opt.FullPassSound.Gvn.linked_reference_function projected installed
  obtain ⟨actual, fetched, translated⟩ := linked.terminator_at finalRow
  let pc := CoreToFullSsa.blockPc f base dense.val + final.instrs.val.length
  constructor <;> intro m n sourceTerm
  all_goals
    have remap := remapped.2.2.2
    rw [sourceTerm] at remap
    have same : ok original.term = ok moved.term := by rw [sourceTerm]; exact remap
    have term := finalTerm.trans (Result.ok_injective same).symm
    rw [term, sourceTerm] at translated
    refine ⟨pc, linked.entry.params.val, ?_⟩
    exact Option.some.inj translated ▸ fetched

/-- A resolved named import invokes the same runtime call on either side
after reading its arguments. This holds for both regular and tail imports. -/
theorem resolved_import_step (runtime : Runtime World) (beamProgram : FullBeam.Program)
    (ssaProgram : FullSsa.Program) (state : State World)
    {m f : Nat} {src : List FullBeam.Src} {dst : List FullSsa.Operand}
    {values : List FullVal} {mode : CallMode}
    (sourceCode : (beamProgram.code state.currentModule)[state.frame.point.pc]? =
      some (.callExt m f src mode))
    (targetCode : (ssaProgram.blocks state.currentModule)[state.frame.point.pc]? =
      some (.control (.callImport m f dst mode)))
    (sourceRead : src.mapM (FullBeam.Src.read state.frame.regs) = some values)
    (targetRead : dst.mapM (FullSsa.Operand.read state.frame.regs) = some values)
    (notApply : runtime.isApply m f values.length = false)
    (resolved : beamProgram.exports m f values.length = ssaProgram.exports m f values.length) :
    FullBeam.step runtime beamProgram state = FullSsa.step runtime ssaProgram state := by
  simp only [FullBeam.step, sourceCode, FullBeam.exec, sourceRead,
    FullSsa.step, targetCode, FullSsa.exec, FullSsa.execTerm, targetRead, callExt,
    invokeExport_of_not_apply _ _ _ _ _ notApply]
  unfold invokeResolved
  rw [resolved]

/-- For a linked static import, the caller code locations and destination
slots may differ. Both machines record the same entry trace and arguments. -/
theorem resolved_function_import_steps (runtime : Runtime World) (beamProgram : FullBeam.Program)
    (ssaProgram : FullSsa.Program) (source target : State World)
    {m f sourcePc targetPc : Nat} {src : List FullBeam.Src} {dst : List FullSsa.Operand}
    {values : List FullVal} {sourceMode targetMode : CallMode}
    (sourceCode : (beamProgram.code source.currentModule)[source.frame.point.pc]? =
      some (.callExt m f src sourceMode))
    (targetCode : (ssaProgram.blocks target.currentModule)[target.frame.point.pc]? =
      some (.control (.callImport m f dst targetMode)))
    (sourceRead : src.mapM (FullBeam.Src.read source.frame.regs) = some values)
    (targetRead : dst.mapM (FullSsa.Operand.read target.frame.regs) = some values)
    (notApply : runtime.isApply m f values.length = false)
    (sourceExport : beamProgram.exports m f values.length = .function sourcePc)
    (targetExport : ssaProgram.exports m f values.length = .function targetPc)
    (sameProcess : source.process = target.process) :
    let (events, charged) := source.charge runtime 1
    ∃ sourceNext targetNext : State World,
      FullBeam.step runtime beamProgram source = .next events sourceNext ∧
      FullSsa.step runtime ssaProgram target = .next events targetNext ∧
      sourceNext.frame.point = ⟨m, sourcePc⟩ ∧ targetNext.frame.point = ⟨m, targetPc⟩ ∧
      sourceNext.frame.regs = (fun i => values[i]?) ∧ targetNext.frame.regs = sourceNext.frame.regs ∧
      sourceNext.process = charged.process ∧ targetNext.process = charged.process := by
  simp only [FullBeam.step, sourceCode, FullBeam.exec, sourceRead,
    FullSsa.step, targetCode, FullSsa.exec, FullSsa.execTerm, targetRead]
  simp only [callExt, invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, sourceExport,
    targetExport, enterCall, State.charge, sameProcess]
  cases Spec.charge runtime.sliceReds target.process.reds 1
  simp [TracedStep.prepend]

/-- Remove the single event at a compiler-introduced application point.
The caller supplies the position after the charge events of this site. -/
private def omitAt (position : Nat) (trace : Trace) : Trace :=
  trace.take position ++ trace.drop (position + 1)

private theorem omit_inserted (leading tail : Trace) (event : Event) :
    omitAt leading.length (leading ++ event :: tail) = leading ++ tail := by
  induction leading with
  | nil => rfl
  | cons first rest => simp [omitAt, Nat.add_assoc]

def projectFallback (position : Nat) : TracedStep (State World) → TracedStep (State World)
  | .next trace next => .next (omitAt position trace) next
  | .done trace final => .done (omitAt position trace) final
  | .blocked trace suspended => .blocked (omitAt position trace) suspended
  | .stuck => .stuck

/-- The dynamic fallback inserts exactly one event between the charge and
the invocation. Values, exceptions, and control destinations are shared. -/
theorem imported_apply_events (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (state : State World) (m f : Nat) (values : List FullVal) (mode : CallMode) :
    let (charge, next) := state.charge runtime 1
    apply runtime exports funs state (.atom m) (.atom f) values mode =
      (invokeExport runtime exports funs next m f values mode).prepend
        (charge ++ [.evApply m f values]) := by
  unfold apply
  cases charged : state.charge runtime 1 with
  | mk events next =>
    cases invoked : invokeExport runtime exports funs next m f values mode <;>
      simp only [invoked, TracedStep.prepend, List.append_assoc]

/-- The selected projection restores exactly the static named-call result.
The projection is tied to the known fallback site, leaving other applications observable. -/
theorem imported_apply_projection (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (state : State World) (m f : Nat) (values : List FullVal) (mode : CallMode) :
    projectFallback (state.charge runtime 1).1.length
        (apply runtime exports funs state (.atom m) (.atom f) values mode) =
      callExt runtime exports funs state m f values mode := by
  have raw := imported_apply_events runtime exports funs state m f values mode
  unfold callExt
  generalize state.charge runtime 1 = charged at raw ⊢
  rcases charged with ⟨events, next⟩
  rw [raw]
  cases invoked : invokeExport runtime exports funs next m f values mode <;>
    simp [invoked, TracedStep.prepend, projectFallback, List.append_assoc, omit_inserted]

/-- The comparison applies after the two loaded argument lists agree.
Only the recorded fallback dispatch uses the application projection. -/
theorem fallback_import_step (runtime : Runtime World) (beamProgram : FullBeam.Program)
    (ssaProgram : FullSsa.Program) (state : State World)
    {m f : Nat} {src : List FullBeam.Src} {dst : List FullSsa.Operand}
    {modOperand funOperand : FullSsa.Operand} {values : List FullVal} {mode : CallMode}
    (sourceCode : (beamProgram.code state.currentModule)[state.frame.point.pc]? =
      some (.callExt m f src mode))
    (targetCode : (ssaProgram.blocks state.currentModule)[state.frame.point.pc]? =
      some (.control (.callApply modOperand funOperand dst mode)))
    (sourceRead : src.mapM (FullBeam.Src.read state.frame.regs) = some values)
    (targetRead : dst.mapM (FullSsa.Operand.read state.frame.regs) = some values)
    (modRead : modOperand.read state.frame.regs = some (.atom m))
    (funRead : funOperand.read state.frame.regs = some (.atom f))
    (notApply : runtime.isApply m f values.length = false)
    (resolved : beamProgram.exports m f values.length = ssaProgram.exports m f values.length) :
    FullBeam.step runtime beamProgram state =
      projectFallback (state.charge runtime 1).1.length (FullSsa.step runtime ssaProgram state) := by
  simp only [FullBeam.step, sourceCode, FullBeam.exec, sourceRead,
    FullSsa.step, targetCode, FullSsa.exec, FullSsa.execTerm, modRead, funRead, targetRead,
    imported_apply_projection]
  unfold callExt
  simp only [invokeExport_of_not_apply _ _ _ _ _ notApply]
  unfold invokeResolved
  rw [resolved]

/-- A fallback that resolves to a function enters the matched linked PCs
even when compaction has charged the two states differently. Its only
additional language-level event is the application marker. -/
theorem fallback_function_import_steps (runtime : Runtime World) (beamProgram : FullBeam.Program)
    (ssaProgram : FullSsa.Program) (source target : State World)
    {m f sourcePc targetPc : Nat} {src : List FullBeam.Src} {dst : List FullSsa.Operand}
    {modOperand funOperand : FullSsa.Operand} {values : List FullVal} {sourceMode targetMode : CallMode}
    (sourceCode : (beamProgram.code source.currentModule)[source.frame.point.pc]? =
      some (.callExt m f src sourceMode))
    (targetCode : (ssaProgram.blocks target.currentModule)[target.frame.point.pc]? =
      some (.control (.callApply modOperand funOperand dst targetMode)))
    (sourceRead : src.mapM (FullBeam.Src.read source.frame.regs) = some values)
    (targetRead : dst.mapM (FullSsa.Operand.read target.frame.regs) = some values)
    (modRead : modOperand.read target.frame.regs = some (.atom m))
    (funRead : funOperand.read target.frame.regs = some (.atom f))
    (notApply : runtime.isApply m f values.length = false)
    (sourceExport : beamProgram.exports m f values.length = .function sourcePc)
    (targetExport : ssaProgram.exports m f values.length = .function targetPc) :
    ∃ sourceNext targetNext : State World,
      FullBeam.step runtime beamProgram source = .next (source.charge runtime 1).1 sourceNext ∧
      FullSsa.step runtime ssaProgram target =
        .next ((target.charge runtime 1).1 ++ [.evApply m f values]) targetNext ∧
      projectFallback (target.charge runtime 1).1.length (FullSsa.step runtime ssaProgram target) =
        .next (target.charge runtime 1).1 targetNext ∧
      sourceNext.frame.point = ⟨m, sourcePc⟩ ∧ targetNext.frame.point = ⟨m, targetPc⟩ ∧
      sourceNext.frame.regs = (fun i => values[i]?) ∧ targetNext.frame.regs = sourceNext.frame.regs ∧
      sourceNext.process.world = source.process.world ∧ targetNext.process.world = target.process.world := by
  simp only [FullBeam.step, sourceCode, FullBeam.exec, sourceRead,
    FullSsa.step, targetCode, FullSsa.exec, FullSsa.execTerm, modRead, funRead, targetRead,
    apply, callExt, invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, sourceExport,
    targetExport, enterCall]
  simp [TracedStep.prepend, projectFallback, omit_inserted, State.charge]

end BeamcProofs.Sim.BeamToSsa.LiftCall
