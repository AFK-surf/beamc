import BeamcCore.Lift.Funs
import BeamcProofs.Opt.Extracted.LiftBridge
import BeamcProofs.Opt.Extracted.LiftLayout
import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceLink
import BeamcProofs.Sim.BeamToSsa.LiftTailDispatch

namespace BeamcProofs.Sim.BeamToSsa.LiftRegisters

open Aeneas Aeneas.Std Result beamc_core
open BeamcCore.Opt
open BeamcProofs.Opt.Extracted
open Spec FullMachine

private abbrev LiftState := BeamcCore.Lift.ssa.lift.FnLift
private abbrev LiftInput := BeamcCore.Lift.ssa.lift.LiftInput
open BeamcCore.Lift.ssa.lift (FnLift)

/-- Labels and the metadata-only marker opcodes emit no SSA operation. -/
theorem inert_metadata_dispatch {state : LiftState} {input : LiftInput} {index block : Usize}
    {instruction : beam.BeamInstr} (bytecode : input.m.code.val[index.val]? = some instruction)
    (opcode : instruction.opcode = 1#u16 ∨ instruction.opcode = 94#u16 ∨
      instruction.opcode = 95#u16 ∨ instruction.opcode = 149#u16) :
    FnLift.lift_instr state input index block = ok (.Ok 0#usize, state) := by
  have indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr)
      input.m.code index = ok instruction := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, bytecode]
  rcases opcode with opcode | opcode | opcode | opcode <;>
    unfold FnLift.lift_instr <;> rw [indexed, bind_ok, opcode]
  all_goals
    change Std.bind (ok (core.result.Result.Ok (E := CompileError) (), state)) _ = _
    rw [bind_ok]
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _
    rw [bind_ok]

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

theorem indexed_of_getElem? {α : Type} (xs : alloc.vec.Vec α) (i : Usize)
    (x : α) (h : xs.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) xs i = ok x := by
  simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, h]

/-- Emission appends to the current block and keeps its parameters and
terminator. The update is performed by the production mutable block lookup. -/
theorem emit_active_block (state : LiftState) (instr : ssa.SsaInstr)
    {current : U32} {block : ssa.SsaBlock} (active : state.cur = some current)
    (row : state.blocks.val[current.val]? = some block)
    (capacity : block.instrs.val.length < Usize.max) :
    ∃ (after : LiftState) (instrs : alloc.vec.Vec ssa.SsaInstr),
      FnLift.emit state instr = ok after ∧
      after.blocks.val = state.blocks.val.set current.val { block with instrs } ∧
      instrs.val = block.instrs.val ++ [instr] ∧
      after.regs = state.regs ∧ after.val_types = state.val_types ∧ after.cur = state.cur := by
  let index := UScalar.cast .Usize current
  have number : index.val = current.val := BeamcProofs.Ssa.cast_usize current
  have accessed : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      ssa.SsaBlock) state.blocks index = ok (block, state.blocks.set index) := by
    rw [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize,
      ← alloc.vec.Vec.index_slice_index]
    change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      ssa.SsaBlock) state.blocks index) (fun x => ok (x, state.blocks.set index)) = _
    rw [indexed_of_getElem? state.blocks index block (by simpa only [number] using row), bind_ok]
  obtain ⟨instrs, pushed, contents⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (alloc.vec.Vec.push_spec block.instrs instr capacity)
  refine ⟨{ state with blocks := state.blocks.set index { block with instrs } }, instrs,
    ?_, ?_, contents, rfl, rfl, rfl⟩
  · have accessed' : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        ssa.SsaBlock) state.blocks (UScalar.cast .Usize current) =
        ok (block, state.blocks.set index) := accessed
    simp only [FnLift.emit, active, lift, bind_ok, accessed']
    change Std.bind (alloc.vec.Vec.push block.instrs instr) _ = _
    rw [pushed, bind_ok]
  · simp only [alloc.vec.Vec.set_val_eq, number]

theorem value_allocation_shape {before after : LiftState} {ty : ssa.ValType}
    {id : ssa.ValId} (fresh : FnLift.new_val before ty = ok (id, after)) :
    after = { before with val_types := after.val_types } := by
  unfold FnLift.new_val at fresh
  obtain ⟨types, _, fresh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp fresh
  obtain ⟨last, _, fresh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp fresh
  simp [lift, bind_ok] at fresh
  obtain ⟨_, rfl⟩ := fresh
  rfl

theorem value_allocation_preserves {before after : LiftState} {ty : ssa.ValType}
    {id : ssa.ValId} (fresh : FnLift.new_val before ty = ok (id, after)) :
    after.blocks = before.blocks ∧ after.regs = before.regs ∧ after.cur = before.cur := by
  let shape := value_allocation_shape fresh
  exact ⟨by rw [shape], by rw [shape], by rw [shape]⟩

/-- The production tuple read emits the corresponding CoreSSA instruction
and binds the destination to the value it allocated. -/
theorem tuple_get_dispatch (state allocated : LiftState) (input : LiftInput) (index label : Usize)
    {ins : beam.BeamInstr} {src dst current : U32} {field : U64} {sid did : ssa.ValId}
    {block : ssa.SsaBlock} (atIndex : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = 66#u16)
    (args : ins.args.val = [.XReg src, .Unsigned field, .XReg dst])
    (source : state.regs.val[src.val]? = some (some sid))
    (bound : dst.val < state.regs.val.length)
    (allocation : FnLift.new_val state .Term = ok (did, allocated))
    (active : state.cur = some current) (row : state.blocks.val[current.val]? = some block)
    (capacity : block.instrs.val.length < Usize.max) :
    ∃ (after : LiftState) (instrs : alloc.vec.Vec ssa.SsaInstr),
      FnLift.lift_instr state input index label = ok (.Ok 0#usize, after) ∧
      after.blocks.val = state.blocks.val.set current.val { block with instrs } ∧
      instrs.val = block.instrs.val ++ [.TupleGet did sid (UScalar.cast .U32 field)] ∧
      after.regs.val = state.regs.val.set dst.val (some did) := by
  obtain ⟨blocks, regs, cur⟩ := value_allocation_preserves allocation
  obtain ⟨emitted, instrs, emittedRun, newBlocks, contents, newRegs, _, _⟩ :=
    emit_active_block allocated (.TupleGet did sid (UScalar.cast .U32 field))
      (cur.trans active) (by rw [blocks]; exact row) capacity
  obtain ⟨writtenRegs, written, bindings⟩ := write_x_register emitted input index dst did
    (by rw [newRegs, regs]; exact bound)
  refine ⟨{ emitted with regs := writtenRegs }, instrs, ?_, ?_, contents, ?_⟩
  · let operands := alloc.vec.Vec.deref ins.args
    have operandValues : operands.val = [.XReg src, .Unsigned field, .XReg dst] := by
      simpa only [operands, BeamcProofs.Ssa.deref_val] using args
    have arg0 : Slice.index_usize operands 0#usize = ok (.XReg src) := by
      simp [Slice.index_usize, operandValues]
    have arg1 : Slice.index_usize operands 1#usize = ok (.Unsigned field) := by
      simp [Slice.index_usize, operandValues]
    have arg2 : Slice.index_usize operands 2#usize = ok (.XReg dst) := by
      simp [Slice.index_usize, operandValues]
    have body : FnLift.lift_data state input operands 66#u16 index =
        ok (.Ok (), { emitted with regs := writtenRegs }) := by
      simp [FnLift.lift_data, arg0, arg1, arg2, read_x_register state input index source,
        core.result.Result.Insts.CoreOpsTry.branch, allocation, BeamcCore.Lift.ssa.lift.uval,
        ssa.lift.tuple_element_instr, emittedRun, written, lift, bind_ok]
      rfl
    unfold FnLift.lift_instr
    rw [indexed_of_getElem? input.m.code index ins atIndex, bind_ok, opcode]
    change (do
      let (result, after) ← FnLift.lift_data state input operands 66#u16 index
      let flow ← core.result.Result.Insts.CoreOpsTry.branch result
      match flow with
      | .Continue _ => ok (core.result.Result.Ok 0#usize, after)
      | .Break residual =>
        let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Usize (core.convert.FromSame CompileError) residual
        ok (error, after)) = _
    simp [body, core.result.Result.Insts.CoreOpsTry.branch]
  · simpa only [blocks] using newBlocks
  · rwa [newRegs, regs] at bindings

/-- Both cons projection opcodes emit exactly one instruction and update
the destination register to the fresh SSA value. -/
theorem cons_get_dispatch (state allocated : LiftState) (input : LiftInput) (index label : Usize)
    (head : Bool) {ins : beam.BeamInstr} {src dst current : U32} {sid did : ssa.ValId}
    {block : ssa.SsaBlock} (atIndex : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = if head then 162#u16 else 163#u16)
    (args : ins.args.val = [.XReg src, .XReg dst])
    (source : state.regs.val[src.val]? = some (some sid))
    (bound : dst.val < state.regs.val.length)
    (allocation : FnLift.new_val state .Term = ok (did, allocated))
    (active : state.cur = some current) (row : state.blocks.val[current.val]? = some block)
    (capacity : block.instrs.val.length < Usize.max) :
    ∃ (after : LiftState) (instrs : alloc.vec.Vec ssa.SsaInstr),
      FnLift.lift_instr state input index label = ok (.Ok 0#usize, after) ∧
      after.blocks.val = state.blocks.val.set current.val { block with instrs } ∧
      instrs.val = block.instrs.val ++ [if head then .ConsHead did sid else .ConsTail did sid] ∧
      after.regs.val = state.regs.val.set dst.val (some did) := by
  obtain ⟨blocks, regs, cur⟩ := value_allocation_preserves allocation
  obtain ⟨emitted, instrs, emittedRun, newBlocks, contents, newRegs, _, _⟩ :=
    emit_active_block allocated (if head then .ConsHead did sid else .ConsTail did sid)
      (cur.trans active) (by rw [blocks]; exact row) capacity
  obtain ⟨writtenRegs, written, bindings⟩ := write_x_register emitted input index dst did
    (by rw [newRegs, regs]; exact bound)
  refine ⟨{ emitted with regs := writtenRegs }, instrs, ?_, ?_, contents, ?_⟩
  · let operands := alloc.vec.Vec.deref ins.args
    have operandValues : operands.val = [.XReg src, .XReg dst] := by
      simpa only [operands, BeamcProofs.Ssa.deref_val] using args
    have arg0 : Slice.index_usize operands 0#usize = ok (.XReg src) := by
      simp [Slice.index_usize, operandValues]
    have arg1 : Slice.index_usize operands 1#usize = ok (.XReg dst) := by
      simp [Slice.index_usize, operandValues]
    have body : FnLift.lift_data state input operands ins.opcode index =
        ok (.Ok (), { emitted with regs := writtenRegs }) := by
      rw [opcode]
      cases head
      all_goals
        simp at emittedRun
        simp [FnLift.lift_data, arg0, arg1, read_x_register state input index source,
          core.result.Result.Insts.CoreOpsTry.branch, allocation,
          BeamcCore.Lift.beam.opcodes.OP_GET_HD, ssa.lift.cons_element_instr, emittedRun,
          written, lift, bind_ok]
        rfl
    unfold FnLift.lift_instr
    rw [indexed_of_getElem? input.m.code index ins atIndex, bind_ok, opcode]
    cases head
    all_goals
      rw [opcode] at body
      simp only [Bool.false_eq_true, ite_false, ite_true] at body
      change (do
        let (result, after) ← FnLift.lift_data state input operands _ index
        let flow ← core.result.Result.Insts.CoreOpsTry.branch result
        match flow with
        | .Continue _ => ok (core.result.Result.Ok 0#usize, after)
        | .Break residual =>
          let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Usize (core.convert.FromSame CompileError) residual
          ok (error, after)) = _
      simp [body, core.result.Result.Insts.CoreOpsTry.branch]
  · simpa only [blocks] using newBlocks
  · rwa [newRegs, regs] at bindings

/-- A reachable return survives the production compactor and is fetched
at its computed terminator PC in the actual projected program. -/
theorem compacted_return_position {source : alloc.vec.Vec ssa.SsaBlock}
    {f : ssa.SsaFunction} {p : ssa.SsaProgram} {external : Exports} {program : FullSsa.Program}
    (installed : f ∈ p.functions.val) (projected : CoreToFullSsa.program (funIndex := none) p external = some program)
    (fits : source.val.length < ssa.verify.NONE.val)
    (compacted : ssa.verify.compact_and_mark_loops_core source = ok (.Ok f.blocks))
    {i : Nat} {original : ssa.SsaBlock} {values : alloc.vec.Vec ssa.ValId}
    (row : source.val[i]? = some original) (reached : LiftReachability.Reachable source i)
    (returned : original.term = .Return values) :
    ∃ (base : Nat) (dense : U32) (final : ssa.SsaBlock) (entry : List ssa.ValId),
      f.blocks.val[dense.val]? = some final ∧
      final.term = .Return values ∧
      (program.blocks f.mod_atom.val)[CoreToFullSsa.blockPc f base dense.val + final.instrs.val.length]? =
        some (.control (.retMany (values.val.map (CoreToFullSsa.operand entry)))) := by
  obtain ⟨_, _, _, _, _, _, _, _, retained⟩ := LiftLayout.compacted_retained_block fits compacted
  obtain ⟨dense, moved, final, _, _, _, movedBlock, finalRow, _, _, finalTerm, _⟩ :=
    retained i original row reached
  have remapped := movedBlock.2.2.2
  rw [returned] at remapped
  change ok (.Return values) = ok moved.term at remapped
  have term := finalTerm.trans (Result.ok_injective remapped).symm
  obtain ⟨base, code, _, _⟩ :=
    BeamcProofs.Opt.FullPassSound.Gvn.linked_reference_function projected installed
  obtain ⟨_, fetch, translated⟩ := code.terminator_at finalRow
  simp only [term, CoreToFullSsa.term, Option.some.injEq] at translated
  rw [← translated] at fetch
  exact ⟨base, dense, final, code.entry.params.val, finalRow, term, fetch⟩

/-- The FullBEAM and FullSSA tuple reads take one silent step and put the
same tuple element in their respective destinations. -/
theorem tuple_get_steps (runtime : Runtime World) (beamProgram : FullBeam.Program)
    (ssaProgram : FullSsa.Program) (source target : State World)
    (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) (link : CoreToFullSsa.Link)
    {src dst : Nat} {sid did : ssa.ValId} {index : U32} {fields : List FullVal} {value : FullVal}
    (sourceCode : (beamProgram.code source.currentModule)[source.frame.point.pc]? =
      some (.exec (.tupleGet index.val) [.reg src] [dst]))
    (targetCode : (ssaProgram.blocks target.currentModule)[target.frame.point.pc]? =
      CoreToFullSsa.instr f base entry (.TupleGet did sid index) link)
    (sourceRead : source.frame.regs src = some (.tuple fields))
    (targetRead : target.frame.regs (CoreToFullSsa.slot entry sid) = some (.tuple fields))
    (selected : fields[index.val]? = some value) :
    FullBeam.step runtime beamProgram source =
      .next [] (source.advance.withRegs (source.frame.regs.write dst value)) ∧
    FullSsa.step runtime ssaProgram target =
      .next [] (target.advance.withRegs (target.frame.regs.write (CoreToFullSsa.slot entry did) value)) := by
  have targetAt : (ssaProgram.blocks target.currentModule)[target.frame.point.pc]? =
      some (.prim ⟨.tupleGet index.val, [CoreToFullSsa.operand entry sid],
        [CoreToFullSsa.slot entry did], none⟩) := targetCode
  constructor
  · simp [FullBeam.step, sourceCode, FullBeam.exec, FullBeam.Src.read, sourceRead,
      Prim.eval, selected, RegFile.writeMany]
    rfl
  · simp [FullSsa.step, targetAt, FullSsa.exec, FullSsa.execPrim, CoreToFullSsa.operand,
      FullSsa.Operand.read, targetRead, Prim.eval, selected, FullSsa.bindResults]

/-- Reading the head or tail of a cons forwards the selected term and
produces no runtime event on either machine. -/
theorem cons_get_steps (runtime : Runtime World) (beamProgram : FullBeam.Program)
    (ssaProgram : FullSsa.Program) (source target : State World)
    (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) (link : CoreToFullSsa.Link)
    (head : Bool) {src dst : Nat} {sid did : ssa.ValId} {first rest : FullVal}
    (sourceCode : (beamProgram.code source.currentModule)[source.frame.point.pc]? =
      some (.exec (if head then .consHead else .consTail) [.reg src] [dst]))
    (targetCode : (ssaProgram.blocks target.currentModule)[target.frame.point.pc]? =
      CoreToFullSsa.instr f base entry (if head then .ConsHead did sid else .ConsTail did sid) link)
    (sourceRead : source.frame.regs src = some (.cons first rest))
    (targetRead : target.frame.regs (CoreToFullSsa.slot entry sid) = some (.cons first rest)) :
    let value := if head then first else rest
    FullBeam.step runtime beamProgram source =
      .next [] (source.advance.withRegs (source.frame.regs.write dst value)) ∧
    FullSsa.step runtime ssaProgram target =
      .next [] (target.advance.withRegs (target.frame.regs.write (CoreToFullSsa.slot entry did) value)) := by
  have targetAt : (ssaProgram.blocks target.currentModule)[target.frame.point.pc]? =
      some (.prim ⟨if head then .consHead else .consTail, [CoreToFullSsa.operand entry sid],
        [CoreToFullSsa.slot entry did], none⟩) := by
    cases head <;> exact targetCode
  cases head
  all_goals
    constructor
    · simp [FullBeam.step, sourceCode, FullBeam.exec, FullBeam.Src.read, sourceRead,
        Prim.eval, RegFile.writeMany]
      rfl
    · simp [FullSsa.step, targetAt, FullSsa.exec, FullSsa.execPrim, CoreToFullSsa.operand,
        FullSsa.Operand.read, targetRead, Prim.eval, FullSsa.bindResults]

/-- The production MOVE dispatcher reads the first operand and writes the
second, using the resulting register map without consuming extra operands. -/
theorem move_dispatch (state readState after : LiftState) (input : LiftInput) (index block : Usize)
    {ins : beam.BeamInstr} {src dst : beam.BeamArg} {id : ssa.ValId}
    (atIndex : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = 64#u16)
    (arguments : ins.args.val = [src, dst])
    (read : FnLift.read state input src index = ok (.Ok id, readState))
    (written : FnLift.write readState input dst id index = ok (.Ok (), after)) :
    FnLift.lift_instr state input index block = ok (.Ok 0#usize, after) := by
  have instruction := indexed_of_getElem? input.m.code index ins atIndex
  have readSource := indexed_of_getElem? ins.args 0#usize src (by simp [arguments])
  have readDestination := indexed_of_getElem? ins.args 1#usize dst (by simp [arguments])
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
  simp [readSource, readDestination, read,
    written, core.result.Result.Insts.CoreOpsTry.branch]

/-- An X-to-X move updates its destination name without emitting a CoreSSA instruction. -/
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
  exact ⟨regs, move_dispatch state state { state with regs } input index block atIndex opcode arguments
    (read_x_register state input index binding) written, shape⟩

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
          some (.retMany [CoreToFullSsa.operand entry value]) ∧
        ∃ operands : alloc.vec.Vec ssa.ValId, block.term = .Return operands ∧
          operands.val = [value] := by
  have insideSlice : current.val < (alloc.vec.Vec.deref state.blocks).val.length := by
    simpa only [BeamcProofs.Ssa.deref_val] using inside
  obtain ⟨out, values, emitted, valueShape, blockShape⟩ :=
    LiftEmission.finish_return_block (alloc.vec.Vec.deref state.blocks) current value insideSlice
  refine ⟨read_register state input index (by simpa using binding), out,
    { (alloc.vec.Vec.deref state.blocks).val[current.val] with term := .Return values },
    emitted, ?_, ?_, ⟨values, rfl, valueShape⟩⟩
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
        some (.retMany [CoreToFullSsa.operand entry value]) ∧
      ∃ operands : alloc.vec.Vec ssa.ValId, output.term = .Return operands ∧
        operands.val = [value] := by
  obtain ⟨read, out, output, finished, row, translated, returned⟩ :=
    return_register state input index f base entry localEntry link binding inside
  refine ⟨{ state with blocks := ⟨out⟩, cur := none }, output, ?_, rfl, ?_, translated, returned⟩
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

/-- The return emitted by the real dispatcher is fetched at the linked
FullSSA terminator PC whenever its block remains reachable. -/
theorem return_dispatch_linked {p : ssa.SsaProgram} {external : Exports} {program : FullSsa.Program}
    (state emitted : LiftState) (input : LiftInput) (index block : Usize)
    {f : ssa.SsaFunction} (installed : f ∈ p.functions.val)
    (projected : CoreToFullSsa.program (funIndex := none) p external = some program)
    {ins : beam.BeamInstr} {current : U32} {value : ssa.ValId}
    (atIndex : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 19#u16)
    (active : state.cur = some current) (binding : state.regs.val[0]? = some (some value))
    (inside : current.val < state.blocks.val.length)
    (run : FnLift.lift_instr state input index block = ok (.Ok 0#usize, emitted))
    (fits : emitted.blocks.val.length < ssa.verify.NONE.val)
    (reached : LiftReachability.Reachable emitted.blocks current.val)
    (compacted : ssa.verify.compact_and_mark_loops_core emitted.blocks = ok (.Ok f.blocks)) :
    ∃ (base : Nat) (dense : U32) (final : ssa.SsaBlock) (entry : List ssa.ValId),
      f.blocks.val[dense.val]? = some final ∧
      (program.blocks f.mod_atom.val)[CoreToFullSsa.blockPc f base dense.val + final.instrs.val.length]? =
        some (.control (.retMany [CoreToFullSsa.operand entry value])) := by
  obtain ⟨after, output, dispatch, _, row, _, operands, returned, contents⟩ :=
    return_dispatch state input index block f 0 [] (fun _ => none) { funIndex := none }
      atIndex opcode active binding inside
  have same := congrArg Prod.snd (Result.ok_injective (dispatch.symm.trans run))
  change after = emitted at same
  subst after
  obtain ⟨base, dense, final, entry, finalRow, _, fetched⟩ :=
    compacted_return_position installed projected fits compacted row reached returned
  exact ⟨base, dense, final, entry, finalRow, by simpa only [contents, List.map_cons, List.map_nil] using fetched⟩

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

/-- Compaction rewrites a retained jump to the dense target id and preserves
its arguments. The linked program fetches that edge at the retained
predecessor's actual terminator PC. -/
theorem compacted_jump_position {source : alloc.vec.Vec ssa.SsaBlock}
    {f : ssa.SsaFunction} {p : ssa.SsaProgram} {external : Exports} {program : FullSsa.Program}
    (installed : f ∈ p.functions.val) (projected : CoreToFullSsa.program (funIndex := none) p external = some program)
    (fits : source.val.length < ssa.verify.NONE.val)
    (compacted : ssa.verify.compact_and_mark_loops_core source = ok (.Ok f.blocks))
    {i : Nat} {origin dest : ssa.SsaBlock} {target : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    (sourceRow : source.val[i]? = some origin) (destRow : source.val[target.val]? = some dest)
    (sourceReachable : LiftReachability.Reachable source i)
    (destReachable : LiftReachability.Reachable source target.val)
    (jumped : origin.term = .Jump target args) :
    ∃ (base : Nat) (denseFrom denseDest : U32) (final newDest : ssa.SsaBlock)
      (entry : List ssa.ValId) (edge : FullSsa.Edge),
      f.blocks.val[denseFrom.val]? = some final ∧ f.blocks.val[denseDest.val]? = some newDest ∧
      final.term = .Jump denseDest args ∧ CoreToFullSsa.edge f base entry denseDest args.val = some edge ∧
      (program.blocks f.mod_atom.val)[CoreToFullSsa.blockPc f base denseFrom.val + final.instrs.val.length]? =
        some (.control (.condBr (.constant (.bool true)) edge edge)) := by
  obtain ⟨_, ids, _, _, _, _, _, _, retained⟩ := LiftLayout.compacted_retained_block fits compacted
  obtain ⟨denseFrom, moved, final, _, _, _, movedBlock, finalRow, _, _, finalTerm, _⟩ :=
    retained i origin sourceRow sourceReachable
  obtain ⟨denseDest, _, newDest, _, destId, _, _, newDestRow, _, _, _, _⟩ :=
    retained target.val dest destRow destReachable
  have remapped := movedBlock.2.2.2
  rw [jumped] at remapped
  obtain ⟨newId, resolved, movedTerm⟩ := LiftEdges.remap_jump remapped
  have lookup : ids.val[target.val]? = some newId := by
    simpa only [BeamcProofs.Ssa.deref_val] using resolved
  have same := Option.some.inj (lookup.symm.trans destId)
  subst newId
  have term := finalTerm.trans movedTerm
  obtain ⟨base, code, _, _⟩ :=
    BeamcProofs.Opt.FullPassSound.Gvn.linked_reference_function projected installed
  obtain ⟨actual, fetch, translated⟩ := code.terminator_at finalRow
  rw [term] at translated
  change (do
    let edge ← CoreToFullSsa.edge f base code.entry.params.val denseDest args.val
    some (.condBr (.constant (.bool true)) edge edge)) = some actual at translated
  obtain ⟨edge, mapped, conditional⟩ := Option.bind_eq_some_iff.mp translated
  rw [← Option.some.inj conditional] at fetch
  exact ⟨base, denseFrom, denseDest, final, newDest, code.entry.params.val, edge,
    finalRow, newDestRow, term, mapped, fetch⟩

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
  obtain ⟨after, output, dispatched, _, row, translated, _⟩ :=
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

/-- Local tail calls close the active block with the callee and ordered
arguments selected by the production label resolver and X-register reader. -/
theorem local_tail_dispatch (state : LiftState) (input : LiftInput) (index block : Usize)
    {ins : beam.BeamInstr} {label current : U32} {n : U64} {arity : beam.BeamArg}
    {callee : ssa.FuncId} {args : alloc.vec.Vec ssa.ValId}
    (atIndex : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = 5#u16 ∨ ins.opcode = 6#u16) (handlers : state.hstack.val = [])
    (arityOperand : ins.args.val[0]? = some arity)
    (decodedArity : BeamcCore.Lift.ssa.lift.uval arity = ok n)
    (labelOperand : ins.args.val[1]? = some (.Label label))
    (active : state.cur = some current) (inside : current.val < state.blocks.val.length)
    (resolved : FnLift.local_callee state input label index = ok (.Ok callee))
    (arguments : FnLift.x_args state input (UScalar.cast .U32 n) index = ok (.Ok args)) :
    ∃ (after : LiftState) (output : ssa.SsaBlock),
      FnLift.lift_instr state input index block = ok (.Ok 0#usize, after) ∧
      after.cur = none ∧ after.blocks.val[current.val]? = some output ∧
      output.term = .TailCallDirect callee args ∧
      ∀ row, state.blocks.val[current.val]? = some row → output = { row with term := .TailCallDirect callee args } := by
  have insideSlice : current.val < (alloc.vec.Vec.deref state.blocks).val.length := by
    simpa only [BeamcProofs.Ssa.deref_val] using inside
  obtain ⟨out, terminated, shape⟩ := LiftEmission.terminate_block_spec
    (alloc.vec.Vec.deref state.blocks) current (.TailCallDirect callee args) insideSlice
  refine ⟨{ state with blocks := ⟨out⟩, cur := none },
    { (alloc.vec.Vec.deref state.blocks).val[current.val] with term := .TailCallDirect callee args },
    ?_, rfl, ?_, rfl, ?_⟩
  · have instruction := indexed_of_getElem? input.m.code index ins atIndex
    have readArity : Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok arity := by
      simp [Slice.index_usize, arityOperand]
    have readLabel : Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize =
        ok (.Label label) := by
      simp [Slice.index_usize, labelOperand]
    have dereferenced : alloc.vec.Vec.deref state.blocks = state.blocks.slice := by
      apply Slice.ext
      exact BeamcProofs.Ssa.deref_val state.blocks
    rw [dereferenced] at terminated
    let after : LiftState := { state with blocks := ⟨out⟩, cur := none }
    have call : FnLift.lift_named_call state input (alloc.vec.Vec.deref ins.args)
        ins.opcode index = ok (.Ok (), after) := by
      rcases opcode with op | op <;> rw [op]
      all_goals
        change (do
          let empty ← alloc.vec.Vec.is_empty state.hstack
          if empty then do
              let count ← Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize
              let raw ← BeamcCore.Lift.ssa.lift.uval count
              let arity ← lift (UScalar.cast .U32 raw)
              let operand ← Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize
              let label ← BeamcCore.Lift.ssa.lift.label_of operand
              let calleeResult ← FnLift.local_callee state input label index
              let flow ← core.result.Result.Insts.CoreOpsTry.branch calleeResult
              match flow with
              | .Continue callee =>
                let argsResult ← FnLift.x_args state input arity index
                let flow ← core.result.Result.Insts.CoreOpsTry.branch argsResult
                match flow with
                | .Continue args =>
                  let (blocks, restore) ← lift (alloc.vec.Vec.deref_mut state.blocks)
                  let (newBlocks, current) ← ssa.lift.finish_tail_call blocks state.cur (.Direct callee) args
                  ok (core.result.Result.Ok (), { state with blocks := restore newBlocks, cur := current })
                | .Break residual =>
                  let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    Unit (core.convert.FromSame CompileError) residual
                  ok (err, state)
              | .Break residual =>
                let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame CompileError) residual
                ok (err, state)
          else do
              let error ← FnLift.err state input (toStr "tail call inside an exception handler region") index
              ok (core.result.Result.Err error, state)) = _
        simp [LiftTailDispatch.no_handler handlers, readArity, readLabel, decodedArity, lift,
          BeamcCore.Lift.ssa.lift.label_of, resolved, arguments,
          core.result.Result.Insts.CoreOpsTry.branch, ssa.lift.finish_tail_call,
          alloc.vec.Vec.deref_mut, active, terminated, after]
    have dispatch (op : ins.opcode = 5#u16 ∨ ins.opcode = 6#u16) :
        FnLift.lift_instr state input index block = ok (.Ok 0#usize, after) := by
      unfold FnLift.lift_instr
      rw [instruction, bind_ok]
      rcases op with op | op
      all_goals
        have called := op ▸ call
        rw [op]
        change (do
          let (r, next) ← FnLift.lift_named_call state input (alloc.vec.Vec.deref ins.args) _ index
          let flow ← core.result.Result.Insts.CoreOpsTry.branch r
          match flow with
          | .Continue _ => ok (core.result.Result.Ok 0#usize, next)
          | .Break residual =>
            let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Usize (core.convert.FromSame CompileError) residual
            ok (err, next)) = _
        rw [called]
        change Std.bind (ok (core.result.Result.Ok (), after)) _ = _
        rw [bind_ok]
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _
        rw [bind_ok]
    exact dispatch opcode
  · change out.val[current.val]? = _
    rw [shape, List.getElem?_set_self insideSlice]
  · intro row rowAt
    have h : (alloc.vec.Vec.deref state.blocks).val[current.val]? = some row := by
      simpa only [BeamcProofs.Ssa.deref_val] using rowAt
    rw [List.getElem?_eq_getElem insideSlice] at h
    rw [Option.some.inj h]

/-- A retained local tail call uses the same callee after CFG compaction.
Its actual projected terminator is located using the function layout. -/
theorem compacted_local_tail_position {source : alloc.vec.Vec ssa.SsaBlock}
    {f callee : ssa.SsaFunction} {p : ssa.SsaProgram} {external : Exports} {program : FullSsa.Program}
    (installed : f ∈ p.functions.val) (projected : CoreToFullSsa.program (funIndex := none) p external = some program)
    (fits : source.val.length < ssa.verify.NONE.val)
    (compacted : ssa.verify.compact_and_mark_loops_core source = ok (.Ok f.blocks))
    {i pc : Nat} {origin : ssa.SsaBlock} {id : ssa.FuncId} {args : alloc.vec.Vec ssa.ValId}
    (row : source.val[i]? = some origin) (reached : LiftReachability.Reachable source i)
    (tail : origin.term = .TailCallDirect id args)
    (resolved : (CoreToFullSsa.programLink (funIndex := none) p).callee id = some (callee, pc))
    (sameModule : callee.mod_atom.val = f.mod_atom.val) (boxed : callee.conv = .Boxed)
    (arity : callee.param_types.val.length = args.val.length) :
    ∃ (base : Nat) (dense : U32) (final : ssa.SsaBlock) (entry : List ssa.ValId),
      f.blocks.val[dense.val]? = some final ∧ final.term = .TailCallDirect id args ∧
      (program.blocks f.mod_atom.val)[CoreToFullSsa.blockPc f base dense.val + final.instrs.val.length]? =
        some (.control (.callDirect pc (args.val.map (CoreToFullSsa.operand entry)) .tail)) := by
  obtain ⟨_, _, _, _, _, _, _, _, retained⟩ := LiftLayout.compacted_retained_block fits compacted
  obtain ⟨dense, moved, final, _, _, _, movedBlock, finalRow, _, _, finalTerm, _⟩ :=
    retained i origin row reached
  have remapped := movedBlock.2.2.2
  rw [tail] at remapped
  change ok (.TailCallDirect id args) = ok moved.term at remapped
  have term := finalTerm.trans (Result.ok_injective remapped).symm
  obtain ⟨base, code, _, linkEq⟩ :=
    BeamcProofs.Opt.FullPassSound.Gvn.linked_reference_function projected installed
  obtain ⟨_, fetch, translated⟩ := code.terminator_at finalRow
  rw [term, linkEq, CoreToFullSsa.term_boxed_local_tail resolved sameModule boxed arity, Option.some.injEq]
    at translated
  rw [← translated] at fetch
  exact ⟨base, dense, final, code.entry.params.val, finalRow, term, fetch⟩

/-- The two production local tail-call opcodes lead to a concrete fetch in
the projected program when the emitted block survives compaction. -/
theorem local_tail_dispatch_linked {p : ssa.SsaProgram} {external : Exports}
    {program : FullSsa.Program} {f callee : ssa.SsaFunction}
    (installed : f ∈ p.functions.val)
    (projected : CoreToFullSsa.program (funIndex := none) p external = some program)
    (state emitted : LiftState) (input : LiftInput) (index block : Usize)
    {ins : beam.BeamInstr} {label current : U32} {n : U64} {arity : beam.BeamArg}
    {id : ssa.FuncId} {args : alloc.vec.Vec ssa.ValId} {calleePc : Nat}
    (atIndex : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = 5#u16 ∨ ins.opcode = 6#u16)
    (arityOperand : ins.args.val[0]? = some arity)
    (decodedArity : BeamcCore.Lift.ssa.lift.uval arity = ok n)
    (labelOperand : ins.args.val[1]? = some (.Label label))
    (active : state.cur = some current) (inside : current.val < state.blocks.val.length)
    (resolved : FnLift.local_callee state input label index = ok (.Ok id))
    (arguments : FnLift.x_args state input (UScalar.cast .U32 n) index = ok (.Ok args))
    (dispatched : FnLift.lift_instr state input index block = ok (.Ok 0#usize, emitted))
    (fits : emitted.blocks.val.length < ssa.verify.NONE.val)
    (reached : LiftReachability.Reachable emitted.blocks current.val)
    (compacted : ssa.verify.compact_and_mark_loops_core emitted.blocks = ok (.Ok f.blocks))
    (linked : (CoreToFullSsa.programLink (funIndex := none) p).callee id = some (callee, calleePc))
    (sameModule : callee.mod_atom.val = f.mod_atom.val) (boxed : callee.conv = .Boxed)
    (sameArity : callee.param_types.val.length = args.val.length) :
    ∃ (base : Nat) (dense : U32) (final : ssa.SsaBlock) (entry : List ssa.ValId),
      f.blocks.val[dense.val]? = some final ∧ final.term = .TailCallDirect id args ∧
      (program.blocks f.mod_atom.val)[CoreToFullSsa.blockPc f base dense.val + final.instrs.val.length]? =
        some (.control (.callDirect calleePc (args.val.map (CoreToFullSsa.operand entry)) .tail)) := by
  obtain ⟨after, output, dispatch, _, row, tail, _⟩ := local_tail_dispatch
    state input index block atIndex opcode
    (LiftTailDispatch.tail_dispatch_empty atIndex (opcode.elim .inl (.inr ∘ .inl)) dispatched)
    arityOperand decodedArity labelOperand active inside
    resolved arguments
  have same : after = emitted := congrArg Prod.snd (Result.ok_injective (dispatch.symm.trans dispatched))
  subst after
  exact compacted_local_tail_position installed projected fits compacted row reached tail
    linked sameModule boxed sameArity

/-- The reference machines agree on arguments and their single reduction
charge when taking corresponding local tail calls. -/
theorem local_tail_steps (runtime : Runtime World) (beamProgram : FullBeam.Program)
    (ssaProgram : FullSsa.Program) (source target : State World)
    {sourcePc targetPc : Nat} {src : List FullBeam.Src} {dst : List FullSsa.Operand}
    {values : List FullVal}
    (sourceCode : (beamProgram.code source.currentModule)[source.frame.point.pc]? =
      some (.callLocal sourcePc src .tail))
    (targetCode : (ssaProgram.blocks target.currentModule)[target.frame.point.pc]? =
      some (.control (.callDirect targetPc dst .tail)))
    (sourceRead : src.mapM (FullBeam.Src.read source.frame.regs) = some values)
    (targetRead : dst.mapM (FullSsa.Operand.read target.frame.regs) = some values)
    (process : source.process = target.process) (stack : source.stack = target.stack)
    (moduleEq : source.currentModule = target.currentModule) :
    let (events, stepped) := source.charge runtime 1
    ∃ sourceNext targetNext : State World,
      FullBeam.step runtime beamProgram source = .next events sourceNext ∧
      FullSsa.step runtime ssaProgram target = .next events targetNext ∧
      sourceNext.frame.point.pc = sourcePc ∧ targetNext.frame.point.pc = targetPc ∧
      sourceNext.frame.point.modAtom = targetNext.frame.point.modAtom ∧
      sourceNext.frame.regs = targetNext.frame.regs ∧
      sourceNext.stack = source.stack ∧ targetNext.stack = target.stack ∧
      sourceNext.process = stepped.process ∧ targetNext.process = stepped.process := by
  simp only [FullBeam.step, sourceCode, FullBeam.exec, sourceRead,
    FullSsa.step, targetCode, FullSsa.exec, FullSsa.execTerm, targetRead]
  have points : source.frame.point.modAtom = target.frame.point.modAtom := moduleEq
  simp only [FullMachine.callLocal, FullMachine.enterCall, State.charge, process, stack]
  cases Spec.charge runtime.sliceReds target.process.reds 1
  simp [State.currentModule, points, TracedStep.prepend]

end BeamcProofs.Sim.BeamToSsa.LiftRegisters
