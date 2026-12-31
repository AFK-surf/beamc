import BeamcProofs.Sim.BeamToSsa.LiftClosureFixture
import BeamcProofs.Sim.BeamToSsa.LiftTailCallVerify

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ClosureCall

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open scoped Evaluation

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

theorem verifyCaller : ssa.verify.verify_function caller = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv

theorem verified (isCaller : Bool) : ssa.verify.verify_function (function isCaller) = ok (.Ok ()) := by
  cases isCaller
  · exact TailCall.verifyCallee
  · exact verifyCaller

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ClosureCall
