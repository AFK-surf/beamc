import BeamcProofs.Sim.BeamToSsa.LiftTryCallFixture

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open Aeneas Aeneas.Std Result BeamcCore.Lift.ssa.program
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem prepare64 (bits : System.Platform.numBits = 64) :
    lift_prepare beamProgram = ok (.Ok plan) := by
  conv_lhs => cbv
  with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
