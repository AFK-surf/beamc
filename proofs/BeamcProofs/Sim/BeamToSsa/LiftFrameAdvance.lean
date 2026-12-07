import BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcCore.Lift.ssa.lift (FnLift)

/-- The production dispatcher only appends to the active row. -/
theorem FramePlacement.row_grows {core : ssa.SsaProgram} {s t : Frame} (site : FramePlacement core s t)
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
noncomputable def FramePlacement.advance {core : ssa.SsaProgram} {s t s' t' : Frame}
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

end BeamcProofs.Sim.BeamToSsa.LiftMixed
