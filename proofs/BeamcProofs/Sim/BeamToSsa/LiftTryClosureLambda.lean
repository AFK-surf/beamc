import BeamcProofs.Sim.BeamToSsa.LiftTryClosureEmission

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000
set_option pp.maxSteps 700

theorem emit_lambda (raises : Bool) :
    FnLift.lift_block (afterInfo raises false) (input raises) 1#usize =
      ok (.Ok (), emitted raises false) := by
  cases raises <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem verifyRaisingCallee : ssa.verify.verify_function (callee true) = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv


end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure
