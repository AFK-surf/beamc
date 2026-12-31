import BeamcProofs.Sim.BeamToSsa.LiftMarkerReceiveEmission

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MarkerReceive

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000
set_option pp.maxSteps 450

theorem emit_match : FnLift.lift_block afterMark input 2#usize = ok (.Ok (), afterMatch) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem emit_skip : FnLift.lift_block afterMatch input 3#usize = ok (.Ok (), afterSkip) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem emit_wait : FnLift.lift_block afterSkip input 4#usize = ok (.Ok (), emitted) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MarkerReceive
