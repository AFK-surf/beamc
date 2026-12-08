import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailPrepare

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.NonTailSum

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.program
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem caller_verified : ssa.verify.verify_function caller = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv

theorem callee_verified : ssa.verify.verify_function callee = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv

theorem finish_verified :
    lift_finish planned functions pools = ok (.Ok (core planned.ctx.atoms.names)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.NonTailSum
