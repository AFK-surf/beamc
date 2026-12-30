import BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites
import BeamcProofs.Sim.BeamToSsa.LiftEdgeLabel

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- The production dispatcher only appends to the active row. -/
theorem FramePlacement.row_grows {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Frame} (site : FramePlacement core s t)
    {skip : Usize} {after : FnLift} {nextRow : ssa.SsaBlock}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (nextAt : after.blocks.val[site.current.val]? = some nextRow) :
    site.prefixRow.instrs.val <+: nextRow.instrs.val := by
  obtain ⟨grown, found, _, body⟩ := (LiftEmissionGrowth.lift_instr_grows dispatch).rows.1 _ _ site.prefixAt
  obtain rfl := Option.some.inj (found.symm.trans nextAt)
  exact body

/-- The production dispatcher at a live placement keeps emitting into the same
row. The successor bytecode is then placed in the same retained block, after
the instructions this dispatch appended. The caller supplies the successor's
source position and the register and handler relations for the new compiler
state. -/
noncomputable def FramePlacement.advance {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t s' t' : Frame}
    (site : FramePlacement core s t) {skip stop next : Usize} {after : FnLift}
    {nextRow : ssa.SsaBlock}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (step : next.val = site.bytecode.val + 1 + skip.val)
    (active : after.cur = some site.current)
    (nextAt : after.blocks.val[site.current.val]? = some nextRow)
    (sourcePc : site.context.offsets[next.val]? = some s'.point.pc)
    (sourceMod : s'.point.modAtom = s.point.modAtom)
    (targetPc : t'.point =
      { t.point with pc := t.point.pc + (nextRow.instrs.val.length - site.prefixRow.instrs.val.length) })
    (registers : LiftFrame.RegistersAgree after site.entry.params.val s'.regs t'.regs)
    (registerWidth : LiftFrame.RegistersSized after)
    (handlers : FrameHandlersAgree site.context after s' t') :
    FramePlacement core s' t' :=
  have emission : site.lifted.emitsIn site.block next after := by
    obtain ⟨index, width, emission⟩ :=
      site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
    obtain rfl : next = index := UScalar.eq_of_val_eq (step.trans width.symm)
    exact emission
  { site with
    bytecode := next
    state := after
    offset := site.offset + (nextRow.instrs.val.length - site.prefixRow.instrs.val.length)
    prefixRow := nextRow
    sourcePc := sourcePc
    emission := emission
    active := active
    prefixAt := nextAt
    sourceMod := sourceMod.trans site.sourceMod
    instructionPrefix := by
      obtain ⟨final, atFinal, _, body⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
      obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
      exact body
    offsetEq := by
      have longer := (site.row_grows dispatch nextAt).length_le
      rw [site.offsetEq]
      omega
    targetPc := by
      rw [targetPc, site.targetPc]
      simp only [Nat.add_assoc]
    registers := registers
    registerWidth := registerWidth
    handlers := handlers }

private theorem arithmetic_bif {dst lhs rhs : ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    (arguments : args.val = [lhs, rhs]) (kind : ssa.lift.ArithmeticOp) :
    ssa.lift.bif_instr dst 0#u32 0#u32 args none (some kind) = ok (LiftControl.arithmeticInstr dst lhs rhs kind) := by
  have first : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) args 0#usize = ok lhs := by
    rw [alloc.vec.Vec.index_slice_index]
    simp [alloc.vec.Vec.index_usize, arguments]
  have second : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) args 1#usize = ok rhs := by
    rw [alloc.vec.Vec.index_slice_index]
    simp [alloc.vec.Vec.index_usize, arguments]
  cases kind <;> simp [ssa.lift.bif_instr, LiftControl.arithmeticInstr, first, second]

/-- An edge-free instruction that the production dispatcher appends to the
active row is fetched at the live target position, as the production linker
lowers it. -/
theorem FramePlacement.appended_fetch {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Frame} (site : FramePlacement core s t)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {skip stop : Usize} {after : FnLift} {nextRow : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {body : FullSsa.Block}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (nextAt : after.blocks.val[site.current.val]? = some nextRow)
    (appended : nextRow.instrs.val = site.prefixRow.instrs.val ++ [instruction])
    (noEdge : ssa.verify.instr_edge instruction = ok none)
    (lowered : CoreToFullSsa.instr site.fn site.base site.entry.params.val instruction
      (CoreToFullSsa.programLink core funIndex) = some body) :
    program.fetch t.point = some (.reference body) := by
  obtain ⟨_, _, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨final, atFinal, _, ⟨rest, complete⟩⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
  have inOriginal : site.original.instrs.val[site.prefixRow.instrs.val.length + 0]? = some instruction := by
    rw [← complete, appended, List.append_assoc]
    simp
  obtain ⟨actual, translated, fetched⟩ := site.fetch_data_instruction projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) fits inOriginal noEdge
  rw [LiftSsaExt.Program.lower_reference lowered noEdge] at translated
  rw [← (Option.some.inj translated)] at fetched
  simpa using fetched

/-- A production arithmetic dispatch at a live placement is a covered local
step. The target instruction and the successor placement come from the actual
emission; the caller supplies the operand reads and the new register relation. R10: the `small` premise (`intFits` of the result) is not instantiated: this theorem has no callers. -/
theorem FramePlacement.arithmetic_step {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World} (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {skip stop next : Usize} {after : FnLift} {nextRow : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {kind : ssa.lift.ArithmeticOp} {dst lhs rhs : ssa.ValId}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (step : next.val = site.bytecode.val + 1 + skip.val) (active : after.cur = some site.current)
    (nextAt : after.blocks.val[site.current.val]? = some nextRow)
    (appended : nextRow.instrs.val = site.prefixRow.instrs.val ++ [instruction])
    (shape : instruction = LiftControl.arithmeticInstr dst lhs rhs kind) (typed : site.fn.val_types.val[dst.val]? = some .Term)
    {src : List FullBeam.Src} {sourceDst : Nat} {left right : Int}
    (sourceAt : source.fetch s.frame.point =
      some (.reference (.exec (LiftControl.arithmeticPrim kind) src [sourceDst])))
    (sourceRead : src.mapM (FullBeam.Src.read s.frame.regs) = some [.int left, .int right])
    (targetRead : [CoreToFullSsa.operand site.entry.params.val lhs, CoreToFullSsa.operand site.entry.params.val rhs].mapM
      (FullSsa.Operand.read t.frame.regs) = some [.int left, .int right])
    (small : intFits ((LiftControl.arithmeticOp kind).eval left right) = true)
    (sourcePc : site.context.offsets[next.val]? = some (s.frame.point.pc + 1))
    (registers : LiftFrame.RegistersAgree after site.entry.params.val
      (s.frame.regs.write sourceDst (LiftControl.arithmeticValue left right kind))
      (t.frame.regs.write (CoreToFullSsa.slot site.entry.params.val dst) (LiftControl.arithmeticValue left right kind)))
    (registerWidth : LiftFrame.RegistersSized after)
    (handlers : FrameHandlersAgree site.context after
      (s.advance.withRegs (s.frame.regs.write sourceDst (LiftControl.arithmeticValue left right kind))).frame
      (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot site.entry.params.val dst)
        (LiftControl.arithmeticValue left right kind))).frame) :
    LocalStepSite runtime source program s t site (some 1) :=
  .arithmetic kind sourceAt
    (site.appended_fetch projected unique fits stopAt within dispatch nextAt appended
      (by rw [shape]; cases kind <;> rfl)
      (LiftControl.arithmetic_projection site.fn site.base site.entry.params.val (CoreToFullSsa.programLink core funIndex)
        dst lhs rhs 0#u32 0#u32 (alloc.vec.Vec.from [lhs, rhs] (by scalar_tac)) kind instruction
        (shape ▸ arithmetic_bif rfl kind) rfl typed))
    sourceRead targetRead small
    ⟨site.advance stopAt within dispatch step active nextAt sourcePc rfl
      (by simp [State.advance, State.atPc, State.withRegs, appended]) registers registerWidth handlers⟩

/-- A production small-integer constant at a live placement is a covered
literal move. The target instruction and the successor placement come from
the actual emission; the caller supplies the new register relation. -/
theorem FramePlacement.small_literal_step {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World} (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {skip stop next : Usize} {after : FnLift} {nextRow : ssa.SsaBlock} {dst : ssa.ValId} {integer : I64}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (step : next.val = site.bytecode.val + 1 + skip.val) (active : after.cur = some site.current)
    (nextAt : after.blocks.val[site.current.val]? = some nextRow)
    (appended : nextRow.instrs.val = site.prefixRow.instrs.val ++ [.ConstSmall dst integer])
    (typed : site.fn.val_types.val[dst.val]? = some .Term) {sourceDst : Nat}
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec .move [.lit (.int integer.val)] [sourceDst])))
    (sourcePc : site.context.offsets[next.val]? = some (s.frame.point.pc + 1))
    (registers : LiftFrame.RegistersAgree after site.entry.params.val (s.frame.regs.write sourceDst (.int integer.val))
      (t.frame.regs.write (CoreToFullSsa.slot site.entry.params.val dst) (.int integer.val)))
    (registerWidth : LiftFrame.RegistersSized after)
    (handlers : FrameHandlersAgree site.context after (s.advance.withRegs (s.frame.regs.write sourceDst (.int integer.val))).frame
      (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot site.entry.params.val dst) (.int integer.val))).frame) :
    LocalStepSite runtime source program s t site (some 1) :=
  .literalMove sourceAt
    (site.appended_fetch projected unique fits stopAt within dispatch nextAt appended rfl
      (CoreToFullSsa.instr_term_small typed))
    ⟨site.advance stopAt within dispatch step active nextAt sourcePc rfl
      (by simp [State.advance, State.atPc, State.withRegs, appended]) registers registerWidth handlers⟩

end BeamcProofs.Sim.BeamToSsa.LiftMixed
