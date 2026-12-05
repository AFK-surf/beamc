import BeamcCore.Lift.Funs
import BeamcProofs.Opt.Extracted.LiftBridge

namespace BeamcProofs.Sim.BeamToSsa.LiftRegisters

open Aeneas Aeneas.Std Result beamc_core
open BeamcCore.Opt
open BeamcProofs.Opt.Extracted
open Spec FullMachine

private abbrev LiftState := BeamcCore.Lift.ssa.lift.FnLift
private abbrev LiftInput := BeamcCore.Lift.ssa.lift.LiftInput
open BeamcCore.Lift.ssa.lift (FnLift)

/-- A defined register is read as the SSA value in the actual lowering state. -/
theorem read_register (state : LiftState) (input : LiftInput) (index : Usize)
    {reg : U32} {value : ssa.ValId}
    (binding : state.regs.val[reg.val]? = some (some value)) :
    FnLift.reg_val state input reg index = ok (.Ok value) := by
  have read := LiftEmission.read_register_value
    (regs := alloc.vec.Vec.deref state.regs) (reg := reg) (by
      simpa only [BeamcProofs.Ssa.deref_val] using binding)
  simp only [FnLift.reg_val, read, bind_ok, core.result.Result.map_err]

/-- The production operand reader preserves the lowering state when its operand
is an already-bound X register. -/
theorem read_x_register (state : LiftState) (input : LiftInput) (index : Usize)
    {reg : U32} {value : ssa.ValId}
    (binding : state.regs.val[reg.val]? = some (some value)) :
    FnLift.read state input (.XReg reg) index = ok (.Ok value, state) := by
  simp only [FnLift.read, FnLift.rid, read_register state input index binding, bind_ok]

/-- The actual X-register destination writer changes only that register's
mapping. No SSA instruction or value is allocated. -/
theorem write_x_register (state : LiftState) (input : LiftInput) (index : Usize)
    (reg : U32) (value : ssa.ValId) (inside : reg.val < state.regs.val.length) :
    ∃ regs : alloc.vec.Vec (Option ssa.ValId),
      FnLift.write state input (.XReg reg) value index =
        ok (.Ok (), { state with regs }) ∧
      regs.val = state.regs.val.set reg.val (some value) := by
  obtain ⟨updated, write, shape⟩ :=
    LiftEmission.write_register_binding (alloc.vec.Vec.deref state.regs) reg value (by
      simpa only [BeamcProofs.Ssa.deref_val] using inside)
  refine ⟨⟨updated⟩, ?_, ?_⟩
  · simp only [FnLift.write, FnLift.rid, lift, bind_ok, alloc.vec.Vec.deref_mut]
    have dereferenced : alloc.vec.Vec.deref state.regs = state.regs.slice := by
      apply Slice.ext
      exact BeamcProofs.Ssa.deref_val state.regs
    rw [dereferenced] at write
    simp [write, bind_ok]
  · simpa only [BeamcProofs.Ssa.deref_val, alloc.vec.Vec.val] using shape

private theorem indexed_of_getElem? {α : Type} (xs : alloc.vec.Vec α) (i : Usize)
    (x : α) (h : xs.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) xs i = ok x := by
  simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, h]

/-- The production dispatcher advances over a register move without consuming
a second instruction or allocating a CoreSSA instruction. -/
theorem move_x_dispatch (state : LiftState) (input : LiftInput) (index block : Usize)
    {ins : beam.BeamInstr} {src dst : U32} {id : ssa.ValId}
    (atIndex : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = 64#u16)
    (arguments : ins.args.val = [.XReg src, .XReg dst])
    (binding : state.regs.val[src.val]? = some (some id))
    (inside : dst.val < state.regs.val.length) :
    ∃ regs : alloc.vec.Vec (Option ssa.ValId),
      FnLift.lift_instr state input index block = ok (.Ok 0#usize, { state with regs }) ∧
      regs.val = state.regs.val.set dst.val (some id) := by
  obtain ⟨regs, written, shape⟩ := write_x_register state input index dst id inside
  refine ⟨regs, ?_, shape⟩
  have instruction := indexed_of_getElem? input.m.code index ins atIndex
  have readSource := indexed_of_getElem? ins.args 0#usize (.XReg src) (by simp [arguments])
  have readDestination := indexed_of_getElem? ins.args 1#usize (.XReg dst) (by simp [arguments])
  unfold FnLift.lift_instr
  rw [instruction, bind_ok, opcode]
  change (do
    let source ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg)
      ins.args 0#usize
    let (readResult, readState) ← FnLift.read state input source index
    let readFlow ← core.result.Result.Insts.CoreOpsTry.branch readResult
    match readFlow with
    | .Continue value =>
      let destination ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg)
        ins.args 1#usize
      let (writeResult, writeState) ← FnLift.write readState input destination value index
      let writeFlow ← core.result.Result.Insts.CoreOpsTry.branch writeResult
      match writeFlow with
      | .Continue _ => ok (core.result.Result.Ok 0#usize, writeState)
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Usize (core.convert.FromSame CompileError) residual
        ok (err, writeState)
    | .Break residual =>
      let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Usize (core.convert.FromSame CompileError) residual
      ok (err, readState)) = _
  simp [readSource, readDestination, read_x_register state input index binding,
    written, core.result.Result.Insts.CoreOpsTry.branch]

/-- A BEAM register move is a silent source step. Its two real Rust operand
operations preserve the register relation without changing the target machine
state or emitting a CoreSSA instruction. -/
theorem move_x (runtime : Runtime World) (program : FullBeam.Program) (source : State World)
    (state : LiftState) (input : LiftInput) (index block : Usize) (entry : List ssa.ValId)
    (targetRegs : RegFile) {src dst : U32} {id : ssa.ValId} {value : FullVal}
    {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = 64#u16)
    (arguments : ins.args.val = [.XReg src, .XReg dst])
    (code : (program.code source.currentModule)[source.frame.point.pc]? =
      some (.exec .move [.reg src.val] [dst.val]))
    (read : source.frame.regs src.val = some value)
    (bound : dst.val < state.regs.val.length)
    (binding : state.regs.val[src.val]? = some (some id))
    (related : LiftBridge.RegistersAgree (alloc.vec.Vec.deref state.regs)
      entry source.frame.regs targetRegs) :
    ∃ after : LiftState,
      FnLift.lift_instr state input index block = ok (.Ok 0#usize, after) ∧
      after.blocks = state.blocks ∧ after.val_types = state.val_types ∧
      FullBeam.step runtime program source =
        .next [] (source.advance.withRegs (source.frame.regs.write dst.val value)) ∧
      LiftBridge.RegistersAgree (alloc.vec.Vec.deref after.regs)
        entry (source.frame.regs.write dst.val value) targetRegs := by
  obtain ⟨regs, lifted, shape⟩ := move_x_dispatch state input index block atIndex opcode arguments binding bound
  refine ⟨{ state with regs }, lifted, rfl, rfl, LiftBridge.move_step runtime program source src.val dst.val value code read, ?_⟩
  exact LiftBridge.move_bindings (id := id) related
    (by simpa only [BeamcProofs.Ssa.deref_val] using bound)
    (by simpa only [BeamcProofs.Ssa.deref_val] using binding) read
    (by simpa only [BeamcProofs.Ssa.deref_val] using shape)

/-- Returning x0 uses the compiler's real register lookup and updates the
current block to a single-operand terminator understood by FullSSA. -/
theorem return_register (state : LiftState) (input : LiftInput) (index : Usize)
    (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (localEntry : ssa.FuncId → Option Nat) (link : CoreToFullSsa.Link)
    {current : U32} {value : ssa.ValId}
    (binding : state.regs.val[0]? = some (some value))
    (inside : current.val < state.blocks.val.length) :
    FnLift.reg_val state input 0#u32 index = ok (.Ok value) ∧
      ∃ (out : Slice ssa.SsaBlock) (block : ssa.SsaBlock),
        ssa.lift.finish_return (alloc.vec.Vec.deref state.blocks) (some current) value =
          ok (out, none) ∧
        out.val[current.val]? = some block ∧
        CoreToFullSsa.term f base entry localEntry block.term link =
          some (.retMany [CoreToFullSsa.operand entry value]) := by
  have insideSlice : current.val < (alloc.vec.Vec.deref state.blocks).val.length := by
    simpa only [BeamcProofs.Ssa.deref_val] using inside
  obtain ⟨out, values, emitted, valueShape, blockShape⟩ :=
    LiftEmission.finish_return_block (alloc.vec.Vec.deref state.blocks) current value insideSlice
  refine ⟨read_register state input index (by simpa using binding), out,
    { (alloc.vec.Vec.deref state.blocks).val[current.val] with term := .Return values },
    emitted, ?_, ?_⟩
  · rw [blockShape, List.getElem?_set_self insideSlice]
  · simp [CoreToFullSsa.term, valueShape]

/-- The real return dispatch closes the active block, which projects to a
single-value FullSSA return from the slot bound to x0. -/
theorem return_dispatch (state : LiftState) (input : LiftInput) (index block : Usize)
    (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (localEntry : ssa.FuncId → Option Nat) (link : CoreToFullSsa.Link)
    {ins : beam.BeamInstr} {current : U32} {value : ssa.ValId}
    (atIndex : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 19#u16)
    (active : state.cur = some current)
    (binding : state.regs.val[0]? = some (some value))
    (inside : current.val < state.blocks.val.length) :
    ∃ (after : LiftState) (output : ssa.SsaBlock),
      FnLift.lift_instr state input index block = ok (.Ok 0#usize, after) ∧
      after.cur = none ∧ after.blocks.val[current.val]? = some output ∧
      CoreToFullSsa.term f base entry localEntry output.term link =
        some (.retMany [CoreToFullSsa.operand entry value]) := by
  obtain ⟨read, out, output, finished, row, translated⟩ :=
    return_register state input index f base entry localEntry link binding inside
  refine ⟨{ state with blocks := ⟨out⟩, cur := none }, output, ?_, rfl, ?_, translated⟩
  · have instruction := indexed_of_getElem? input.m.code index ins atIndex
    have dereferenced : alloc.vec.Vec.deref state.blocks = state.blocks.slice := by
      apply Slice.ext
      exact BeamcProofs.Ssa.deref_val state.blocks
    rw [dereferenced] at finished
    unfold FnLift.lift_instr
    rw [instruction, bind_ok, opcode]
    change (do
      let valueResult ← FnLift.reg_val state input 0#u32 index
      let flow ← core.result.Result.Insts.CoreOpsTry.branch valueResult
      match flow with
      | .Continue lifted =>
        let (blocks, restore) ← lift (alloc.vec.Vec.deref_mut state.blocks)
        let (blocks', next) ← ssa.lift.finish_return blocks state.cur lifted
        ok (core.result.Result.Ok 0#usize, { state with blocks := restore blocks', cur := next })
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Usize (core.convert.FromSame CompileError) residual
        ok (err, state)) = _
    simp [read, core.result.Result.Insts.CoreOpsTry.branch, lift,
      alloc.vec.Vec.deref_mut, active, finished]
  · simpa only [alloc.vec.Vec.val] using row

/-- An ordinary jump uses the real local-label resolver and forwards its
ordered edge arguments to the CoreSSA terminator. -/
theorem jump_dispatch (state : LiftState) (input : LiftInput) (index block : Usize)
    {ins : beam.BeamInstr} {label current : U32} {target : ssa.BlockId}
    {args : alloc.vec.Vec ssa.ValId}
    (atIndex : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 61#u16)
    (operand : ins.args.val[0]? = some (.Label label))
    (active : state.cur = some current)
    (inside : current.val < state.blocks.val.length)
    (resolved : FnLift.target state input label index = ok (.Ok (target, args))) :
    ∃ (after : LiftState) (output : ssa.SsaBlock),
      FnLift.lift_instr state input index block = ok (.Ok 0#usize, after) ∧
      after.cur = none ∧ after.blocks.val[current.val]? = some output ∧
      output.term = .Jump target args := by
  have insideSlice : current.val < (alloc.vec.Vec.deref state.blocks).val.length := by
    simpa only [BeamcProofs.Ssa.deref_val] using inside
  obtain ⟨out, finished, shape⟩ :=
    LiftEmission.finish_jump_block (alloc.vec.Vec.deref state.blocks) current target args insideSlice
  refine ⟨{ state with blocks := ⟨out⟩, cur := none },
    { (alloc.vec.Vec.deref state.blocks).val[current.val] with term := .Jump target args },
    ?_, rfl, ?_, rfl⟩
  · have instruction := indexed_of_getElem? input.m.code index ins atIndex
    have readOperand := indexed_of_getElem? ins.args 0#usize (.Label label) (by simpa using operand)
    have dereferenced : alloc.vec.Vec.deref state.blocks = state.blocks.slice := by
      apply Slice.ext
      exact BeamcProofs.Ssa.deref_val state.blocks
    rw [dereferenced] at finished
    unfold FnLift.lift_instr
    rw [instruction, bind_ok, opcode]
    change (do
      let jumpArg ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg)
        ins.args 0#usize
      let targetLabel ← BeamcCore.Lift.ssa.lift.label_of jumpArg
      let targetResult ← FnLift.target state input targetLabel index
      let flow ← core.result.Result.Insts.CoreOpsTry.branch targetResult
      match flow with
      | .Continue payload =>
        let (destination, operands) := payload
        let (blocks, restore) ← lift (alloc.vec.Vec.deref_mut state.blocks)
        let (blocks', next) ← ssa.lift.finish_jump blocks state.cur destination operands
        ok (core.result.Result.Ok 0#usize, { state with blocks := restore blocks', cur := next })
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Usize (core.convert.FromSame CompileError) residual
        ok (err, state)) = _
    simp [readOperand, BeamcCore.Lift.ssa.lift.label_of, resolved,
      core.result.Result.Insts.CoreOpsTry.branch, lift, alloc.vec.Vec.deref_mut, active, finished]
  · change out.val[current.val]? = _
    rw [shape, List.getElem?_set_self insideSlice]

/-- If the emitted return occupies the corresponding FullSSA point, the actual
dispatch yields the same top-level return event on both machines. -/
theorem return_top_step (runtime : Runtime World)
    (beamProgram : FullBeam.Program) (ssaProgram : FullSsa.Program)
    (source target : State World) (state : LiftState) (input : LiftInput)
    (index block : Usize) (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (localEntry : ssa.FuncId → Option Nat) (link : CoreToFullSsa.Link)
    {ins : beam.BeamInstr} {current : U32} {id : ssa.ValId} {value : FullVal}
    (atIndex : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 19#u16)
    (active : state.cur = some current) (inside : current.val < state.blocks.val.length)
    (binding : state.regs.val[0]? = some (some id))
    (code : (beamProgram.code source.currentModule)[source.frame.point.pc]? = some (.ret (.reg 0)))
    (read : source.frame.regs 0 = some value)
    (related : LiftBridge.RegistersAgree (alloc.vec.Vec.deref state.regs)
      entry source.frame.regs target.frame.regs)
    (layout : ∀ after output term,
      FnLift.lift_instr state input index block = ok (.Ok 0#usize, after) →
      after.blocks.val[current.val]? = some output →
      CoreToFullSsa.term f base entry localEntry output.term link = some term →
      (ssaProgram.blocks target.currentModule)[target.frame.point.pc]? = some (.control term))
    (sourceTop : source.stack = []) (targetTop : target.stack = []) :
    ∃ after : LiftState,
      FnLift.lift_instr state input index block = ok (.Ok 0#usize, after) ∧
      FullBeam.step runtime beamProgram source = .done [.evReturn value] (.returned value) ∧
      FullSsa.step runtime ssaProgram target = .done [.evReturn value] (.returned value) := by
  obtain ⟨after, output, dispatched, _, row, translated⟩ :=
    return_dispatch state input index block f base entry localEntry link
      atIndex opcode active binding inside
  have targetRead := (related 0 id (by simpa only [BeamcProofs.Ssa.deref_val] using binding)).symm.trans read
  exact ⟨after, dispatched, LiftBridge.return_steps runtime beamProgram ssaProgram
    source target entry id value code (layout after output _ dispatched row translated)
    read targetRead sourceTop targetTop⟩

/-- When a resolved forward jump is placed at the corresponding FullSSA
point, the actual dispatch and both silent machine steps agree on that edge. -/
theorem jump_forward_step (runtime : Runtime World)
    (beamProgram : FullBeam.Program) (ssaProgram : FullSsa.Program)
    (source target : State World) (state : LiftState) (input : LiftInput)
    (index block : Usize) (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (localEntry : ssa.FuncId → Option Nat) (link : CoreToFullSsa.Link)
    {ins : beam.BeamInstr} {label current : U32} {dest : ssa.BlockId}
    {args : alloc.vec.Vec ssa.ValId} {pc : Nat} {edge : FullSsa.Edge} {values : List (Nat × FullVal)}
    (atIndex : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 61#u16)
    (operand : ins.args.val[0]? = some (.Label label))
    (active : state.cur = some current) (inside : current.val < state.blocks.val.length)
    (resolved : FnLift.target state input label index = ok (.Ok (dest, args)))
    (code : (beamProgram.code source.currentModule)[source.frame.point.pc]? = some (.jump pc))
    (mapped : CoreToFullSsa.edge f base entry dest args.val = some edge)
    (layout : ∀ after output term,
      FnLift.lift_instr state input index block = ok (.Ok 0#usize, after) →
      after.blocks.val[current.val]? = some output →
      CoreToFullSsa.term f base entry localEntry output.term link = some term →
      (ssaProgram.blocks target.currentModule)[target.frame.point.pc]? = some (.control term))
    (read : edge.arguments.mapM (fun (slot, operand) =>
      (operand.read target.frame.regs).map (slot, ·)) = some values)
    (sourceForward : source.frame.point.pc < pc)
    (targetForward : target.frame.point.pc < edge.target) :
    ∃ after : LiftState,
      FnLift.lift_instr state input index block = ok (.Ok 0#usize, after) ∧
      FullBeam.step runtime beamProgram source = .next [] (source.atPc pc) ∧
      FullSsa.step runtime ssaProgram target = .next []
        ((target.withRegs (values.foldl (fun regs (slot, value) => regs.write slot value)
          target.frame.regs)).atPc edge.target) := by
  obtain ⟨after, output, dispatched, _, row, emitted⟩ :=
    jump_dispatch state input index block atIndex opcode operand active inside resolved
  have translated : CoreToFullSsa.term f base entry localEntry output.term link =
      some (.condBr (.constant (.bool true)) edge edge) := by
    simp [emitted, CoreToFullSsa.term, mapped]
  exact ⟨after, dispatched, LiftBridge.forward_jump_steps runtime beamProgram ssaProgram
    source target pc edge values code (layout after output _ dispatched row translated)
    read sourceForward targetForward⟩

end BeamcProofs.Sim.BeamToSsa.LiftRegisters
