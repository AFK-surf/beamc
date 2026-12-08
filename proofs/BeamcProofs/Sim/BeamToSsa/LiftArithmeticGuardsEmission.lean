import BeamcProofs.Sim.BeamToSsa.LiftArithmeticGuardsLiveness

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ArithmeticGuards

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private theorem emit_less_32 (bits : System.Platform.numBits = 32) :
    FnLift.lift_block afterInfo input 1#usize = ok (.Ok (), afterLess) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem emit_less_64 (bits : System.Platform.numBits = 64) :
    FnLift.lift_block afterInfo input 1#usize = ok (.Ok (), afterLess) := by
  conv_lhs => cbv
  finish_lift_reduction

theorem emit_less :
    FnLift.lift_block afterInfo input 1#usize = ok (.Ok (), afterLess) :=
  System.Platform.numBits_eq.elim emit_less_32 emit_less_64

private theorem emit_nonnegative_32 (bits : System.Platform.numBits = 32) :
    FnLift.lift_block afterLess input 2#usize = ok (.Ok (), afterNonnegative) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem emit_nonnegative_64 (bits : System.Platform.numBits = 64) :
    FnLift.lift_block afterLess input 2#usize = ok (.Ok (), afterNonnegative) := by
  conv_lhs => cbv
  finish_lift_reduction

theorem emit_nonnegative :
    FnLift.lift_block afterLess input 2#usize = ok (.Ok (), afterNonnegative) :=
  System.Platform.numBits_eq.elim emit_nonnegative_32 emit_nonnegative_64

private theorem emit_equal_32 (bits : System.Platform.numBits = 32) :
    FnLift.lift_block afterNonnegative input 3#usize = ok (.Ok (), afterEqual) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem emit_equal_64 (bits : System.Platform.numBits = 64) :
    FnLift.lift_block afterNonnegative input 3#usize = ok (.Ok (), afterEqual) := by
  conv_lhs => cbv
  finish_lift_reduction

theorem emit_equal :
    FnLift.lift_block afterNonnegative input 3#usize = ok (.Ok (), afterEqual) :=
  System.Platform.numBits_eq.elim emit_equal_32 emit_equal_64

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ArithmeticGuards
