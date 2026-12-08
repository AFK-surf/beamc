import BeamcProofs.Sim.BeamToSsa.LiftExceptionClassesEffectsPrefix

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ExceptionClasses

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift Eff)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private theorem effects_12_18 :
    advance 6 (atIndex 12#usize) = ok (some (atIndex 18#usize)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

private theorem effects_18_22 :
    advance 4 (atIndex 18#usize) = ok (some (atIndex 22#usize)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

private theorem loop_done :
    loop effectStep (atIndex 22#usize) = ok (.Ok (), effects.effs) := by
  rw [loop.eq_1]
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem effects_ok : FnLift.compute_effects layout input = ok (.Ok (), effects) := by
  have rowsDone := (loop_after effects_0_6).trans ((loop_after effects_6_12).trans
    ((loop_after effects_12_18).trans ((loop_after effects_18_22).trans loop_done)))
  unfold FnLift.compute_effects FnLift.compute_effects_loop
  change Aeneas.Std.bind (loop effectStep (atIndex 0#usize)) _ = _
  rw [rowsDone, bind_ok]
  rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ExceptionClasses
