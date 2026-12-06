import BeamcProofs.Sim.BeamToSsa.LiftMixed

namespace BeamcProofs.Sim.BeamToSsa.LiftReachableFrames

open BeamcCore.Opt beamc_core Spec FullMachine LiftMixed
open BeamcProofs.Opt.Extracted

/-- A live X register receives the return value exactly when it is X0.
No live Y register may share the SSA return destination. -/
structure ReturnSlots (state : BeamcCore.Lift.ssa.lift.FnLift)
    (entry : List ssa.ValId) (dst : Nat) : Prop where
  x : ∀ i < state.lay.nx.val, ∀ id, state.regs.val[i]? = some (some id) →
    (CoreToFullSsa.slot entry id = dst ↔ i = 0)
  y : ∀ i < state.lay.ny.val, ∀ id, state.regs.val[state.lay.nx.val + i]? = some (some id) →
    CoreToFullSsa.slot entry id ≠ dst

theorem ReturnSlots.write {state : BeamcCore.Lift.ssa.lift.FnLift}
    {entry : List ssa.ValId} {dst : Nat} (slots : ReturnSlots state entry dst)
    {source target : RegFile} (agree : LiftFrame.RegistersAgree state entry source target)
    (value : FullVal) :
    LiftFrame.RegistersAgree state entry (source.write 0 value) (target.write dst value) := by
  constructor
  · intro i within id bound
    have named := slots.x i within id bound
    by_cases result : i = 0
    · rw [result, named.mpr result]
      simp [RegFile.write]
    · simp only [RegFile.write, ite_eq_right (Ne.symm result),
        ite_eq_right (Ne.symm (fun atDst => result (named.mp atDst)))]
      exact agree.1 i within id bound
  · intro i within id bound
    simp only [RegFile.write, ite_eq_right (show 0 ≠ 1024 + i by omega),
      ite_eq_right (Ne.symm (slots.y i within id bound))]
    exact agree.2 i within id bound

private theorem write_twice (regs : RegFile) (slot : Nat) (first last : FullVal) :
    (regs.write slot first).write slot last = regs.write slot last := by
  funext i
  by_cases same : slot = i <;> simp [RegFile.write, same]

/-- Reuse one linked resume placement for every returned value. The
placement fixes the bytecode, dense SSA row, register names and handlers.
Updating the return destinations leaves all other live bindings intact. -/
theorem saved_frame_of_resume {core : ssa.SsaProgram} {program : LiftSsaExt.Program}
    {source target : Continuation} {dst : Nat}
    (sourceDst : source.dst = 0) (sourceWorker : source.workerDsts = none)
    (targetDst : target.workerDsts.getD [target.dst] = [dst])
    (protection : SavedCallProtection source target) {sample : FullVal}
    (resume : FramePlacement core
      { source.frame with regs := source.frame.regs.write 0 sample }
      { (program.returnCaller target).frame with
        regs := (program.returnCaller target).frame.regs.write dst sample })
    (slots : ReturnSlots resume.state resume.entry.params.val dst) :
    SavedFramesAgree core program source target := by
  refine ⟨dst, sourceDst, sourceWorker, targetDst, ?_, protection⟩
  intro returned
  have agree := slots.write resume.registers returned
  change LiftFrame.RegistersAgree resume.state resume.entry.params.val
    ((source.frame.regs.write 0 sample).write 0 returned)
    (((program.returnCaller target).frame.regs.write dst sample).write dst returned) at agree
  rw [write_twice, write_twice] at agree
  exact ⟨{ resume with registers := agree }⟩

end BeamcProofs.Sim.BeamToSsa.LiftReachableFrames
