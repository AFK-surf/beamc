import BeamcProofs.Top.Rt.F0
import BeamcProofs.Top.Rt.F1
import BeamcProofs.Top.Rt.F2
import BeamcProofs.Top.Rt.F3
import BeamcProofs.Top.Rt.Bifs
import BeamcProofs.Sim.BeamToSsa.LiftParallel

/-!
# The lift hop's witness: the lifter's result

`lift_program` on `rt.beam` is `Data.core`, given what `lift_prepare` returns (`Top/Rt/Prepare.lean`).
-/

namespace BeamcProofs.Top.Rt.Lift

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture (vec)
open BeamcProofs.Top.Rt BeamcProofs.Top.Rt.Data BeamcProofs.Top.Rt.States BeamcProofs.Top.Rt.Run
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation
open scoped BeamcProofs.Top.Rt.Bifs

set_option Elab.async false
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option pp.maxSteps 500

/-- The lifted functions and their literal pools. -/
def functions : alloc.vec.Vec ssa.SsaFunction := vec [fn0, fn1, fn2, fn3]
def pools : alloc.vec.Vec (alloc.vec.Vec ssa.LitNode) := vec [vec [], vec [], vec [], vec []]

private theorem finished32 (bits : System.Platform.numBits = 32) :
    ssa.program.lift_finish plan functions pools = ok (.Ok core) := by
  check_fixture_stage

private theorem finished64 (bits : System.Platform.numBits = 64) :
    ssa.program.lift_finish plan functions pools = ok (.Ok core) := by
  check_fixture_stage

theorem finished :
    ssa.program.lift_finish plan functions pools = ok (.Ok core) :=
  System.Platform.numBits_eq.elim finished32 finished64

/-- **The lifter's result on `rt.beam`**, from the plan it prepares. -/
theorem sequential (prepared : ssa.program.lift_prepare beamProgram = ok (.Ok plan)) :
    ssa.program.lift_program beamProgram = ok (.Ok core) := by
  apply LiftParallel.sequential_at_prepared_base prepared finished
  · intro i within
    change i < 4 at within
    have index : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases index with rfl | rfl | rfl | rfl
    all_goals with_unfolding_all rfl
  · intro i f locals fAt localsAt
    have within := (List.getElem?_eq_some_iff.mp fAt).1
    change i.val < 4 at within
    have index : i = 0#usize ∨ i = 1#usize ∨ i = 2#usize ∨ i = 3#usize := by
      have cases_ : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
      rcases cases_ with h | h | h | h
      · exact .inl (UScalar.eq_of_val_eq h)
      · exact .inr (.inl (UScalar.eq_of_val_eq h))
      · exact .inr (.inr (.inl (UScalar.eq_of_val_eq h)))
      · exact .inr (.inr (.inr (UScalar.eq_of_val_eq h)))
    rcases index with rfl | rfl | rfl | rfl
    all_goals cases fAt
    all_goals cases localsAt
    · exact F0.f0_planned
    · exact F1.f1_planned
    · exact F2.f2_planned
    · exact F3.f3_planned

private theorem tables32 (bits : System.Platform.numBits = 32) :
    ssa.program.program_tables beamProgram plan.ctx core.functions core.literals plan.exports_in_order.deref
      plan.fun_keys.deref plan.records build_mode.CERTIFIED_BUILD = ok (.Ok core) := by
  check_fixture_stage

private theorem tables64 (bits : System.Platform.numBits = 64) :
    ssa.program.program_tables beamProgram plan.ctx core.functions core.literals plan.exports_in_order.deref
      plan.fun_keys.deref plan.records build_mode.CERTIFIED_BUILD = ok (.Ok core) := by
  check_fixture_stage

theorem tables :
    ssa.program.program_tables beamProgram plan.ctx core.functions core.literals plan.exports_in_order.deref
      plan.fun_keys.deref plan.records build_mode.CERTIFIED_BUILD = ok (.Ok core) :=
  System.Platform.numBits_eq.elim tables32 tables64

/-- The same in the certified build, whose mode only the export filter reads. -/
theorem certified (prepared : ssa.program.lift_prepare beamProgram = ok (.Ok plan)) :
    ssa.program.lift_program_mode beamProgram build_mode.CERTIFIED_BUILD = ok (.Ok core) := by
  obtain ⟨other, prep, -, funs, -⟩ := LiftProgram.lift_program_tables (sequential prepared)
  rw [prepared] at prep
  have same : plan = other := by simpa using prep
  subst same
  unfold ssa.program.lift_program_mode
  rw [prepared]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  change Std.bind (ssa.program.lift_program_functions beamProgram plan.ctx plan.literals) _ = _
  rw [funs, bind_ok]
  change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue core.functions)) _ = _
  rw [bind_ok]
  exact tables

end BeamcProofs.Top.Rt.Lift
