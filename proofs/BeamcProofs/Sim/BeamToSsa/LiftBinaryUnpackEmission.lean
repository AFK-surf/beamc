import BeamcProofs.Sim.BeamToSsa.LiftBinaryUnpackLiveness

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryUnpack

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private theorem body32 (bits : System.Platform.numBits = 32) :
    FnLift.lift_block afterInfo input 1#usize = ok (.Ok (), afterBody) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem body64 (bits : System.Platform.numBits = 64) :
    FnLift.lift_block afterInfo input 1#usize = ok (.Ok (), afterBody) := by
  conv_lhs => cbv
  finish_lift_reduction

theorem emit_body : FnLift.lift_block afterInfo input 1#usize = ok (.Ok (), afterBody) :=
  System.Platform.numBits_eq.elim body32 body64

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryUnpack
