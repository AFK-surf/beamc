import BeamcProofs.Sim.BeamToSsa.LiftListReverseFixture
import BeamcProofs.Sim.BeamToSsa.LiftClosureVerify

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ListReverse

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private theorem verified32 (bits : System.Platform.numBits = 32) :
    ssa.verify.verify_function function = ok (.Ok ()) := by
  conv_lhs => cbv

private theorem verified64 (bits : System.Platform.numBits = 64) :
    ssa.verify.verify_function function = ok (.Ok ()) := by
  conv_lhs => cbv

theorem verified : ssa.verify.verify_function function = ok (.Ok ()) :=
  System.Platform.numBits_eq.elim verified32 verified64

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ListReverse
