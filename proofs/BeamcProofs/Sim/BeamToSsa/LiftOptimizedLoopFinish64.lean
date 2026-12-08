import BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopPrepared64

/-! The loop example's `lift_finish`, 64-bit. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Loop

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.program
open scoped Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem finished64 (bits : System.Platform.numBits = 64) :
    lift_finish (prepared64 bits).1 (vec [function]) (vec [vec []]) =
      ok (.Ok (core (prepared64 bits).1.ctx.atoms.names)) := by
  conv_lhs => cbv
  with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Loop
