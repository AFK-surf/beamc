import BeamcProofs.Top.LiftHopF0EntrySetup

/-! **`ENTRY-LIFT-F0`, field `sized`.** Every block start on the schedule of a linked lift has
`nx + ny + nf` BEAM register slots, at most `U32.max`. The entry allocation sizes the register
vector (`allocated_entry_registers_sized`); the entry parameters, their installation, the block
schedule and the entry jump keep its layout and length; every scheduled block keeps them
(`function_steps_grow`, `function_steps_width`), and so does the block setup
(`block_start_fields`, `block_start_width`). -/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcCore.Lift.ssa.lift (FnLift)

theorem entryLift_sized {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {f : BeamcCore.Opt.ssa.SsaFunction} (lifted : LiftMixed.LinkedLift core f)
    {entry : U32} {initialized params : FnLift} {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {before scheduled : FnLift} {total : U32}
    (allocated : LiftLiteral.allocateEntryBlock lifted.ready = ok (entry, initialized))
    (arguments : FnLift.lift_all_loop0 initialized (alloc.vec.Vec.with_capacity BeamcCore.Opt.ssa.ValId
      (UScalar.cast .Usize initialized.fi.arity)) 0#u32 = ok (LiftLiteral.entryParameters params args))
    (installed : LiftLiteral.installEntryParams params entry args (alloc.vec.Vec.len lifted.ready.bstart) = ok before)
    (planned : LiftLiteral.entrySchedule before (alloc.vec.Vec.len lifted.ready.bstart) total 0#usize =
      ok (LiftLiteral.entryScheduleFields scheduled))
    (jump : LiftLiteral.EntryJump lifted.input entry args scheduled lifted.start) :
    ∀ blockIn b start, LiftCfgSim.FunctionEmissionSteps lifted.input (lifted.start, 0#usize) (blockIn, b) →
      LiftLiteral.BlockStarts blockIn b start → LiftFrame.RegistersSized start.1 := by
  have sized := LiftLiteral.allocated_entry_registers_sized allocated
  obtain ⟨_, paramsRegs, paramsLay⟩ := LiftLiteral.entry_loop_shape arguments
  obtain ⟨beforeRegs, beforeLay⟩ := LiftLiteral.install_frame installed
  have scheduledRegs := LiftLiteral.entry_schedule_regs planned
  have scheduledLay : scheduled.lay = before.lay :=
    congrArg (fun x => x.2.2.2.2.2.2) (LiftStartTables.entry_schedule_effects planned)
  obtain ⟨startLay, startWidth⟩ := LiftStartParams.entry_jump_width jump
  intro blockIn b start steps started
  obtain ⟨stepsLay, _, _⟩ := LiftEmissionGrowth.function_steps_grow steps
  have stepsWidth := LiftEmissionGrowth.function_steps_width steps
  obtain ⟨blockLay, _⟩ := LiftEmissionGrowth.block_start_fields started
  have blockWidth := LiftEmissionGrowth.block_start_width started
  have lay : start.1.lay = initialized.lay := by
    rw [blockLay]
    change blockIn.lay = _ at stepsLay
    rw [stepsLay, startLay, scheduledLay, beforeLay, paramsLay]
  have width : start.1.regs.val.length = initialized.regs.val.length := by
    rw [blockWidth]
    change blockIn.regs.val.length = _ at stepsWidth
    rw [stepsWidth, startWidth, scheduledRegs, beforeRegs, paramsRegs]
  unfold LiftFrame.RegistersSized at sized ⊢
  rw [width, lay]
  exact sized

end BeamcProofs.Top.LiftHopGeneric
