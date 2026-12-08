import BeamcProofs.Sim.BeamToSsa.LiftExceptionClassesEmission

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ExceptionClasses

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private theorem handler32 (bits : System.Platform.numBits = 32) :
    FnLift.lift_block afterBody input 2#usize = ok (.Ok (), afterHandler) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem handler64 (bits : System.Platform.numBits = 64) :
    FnLift.lift_block afterBody input 2#usize = ok (.Ok (), afterHandler) := by
  conv_lhs => cbv
  finish_lift_reduction

theorem emit_handler : FnLift.lift_block afterBody input 2#usize = ok (.Ok (), afterHandler) :=
  System.Platform.numBits_eq.elim handler32 handler64

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ExceptionClasses
