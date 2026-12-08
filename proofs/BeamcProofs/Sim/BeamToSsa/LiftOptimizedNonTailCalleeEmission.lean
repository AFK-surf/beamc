import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailRows

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift beamc_core BeamcCore.Lift.ssa.program
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450

namespace NonTailSum

theorem calleeEmission (prep : Prepared) :
    FnLift.lift_all (analyzed false (input prep)) (input prep) = ok (.Ok (), emitted false (input prep)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

end NonTailSum

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
