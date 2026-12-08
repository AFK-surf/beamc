import BeamcProofs.Sim.BeamToSsa.LiftIndirectCallEmissionSetup

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.IndirectCall

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift Eff)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000
set_option pp.maxSteps 600

private theorem emit_choice32 (bits : System.Platform.numBits = 32) :
    FnLift.lift_block (afterInfo true) input 1#usize = ok (.Ok (), afterChoice) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem emit_choice64 (bits : System.Platform.numBits = 64) :
    FnLift.lift_block (afterInfo true) input 1#usize = ok (.Ok (), afterChoice) := by
  conv_lhs => cbv
  finish_lift_reduction

theorem emit_choice : FnLift.lift_block (afterInfo true) input 1#usize = ok (.Ok (), afterChoice) :=
  System.Platform.numBits_eq.elim emit_choice32 emit_choice64

private theorem emit_invoke32 (bits : System.Platform.numBits = 32) :
    FnLift.lift_block afterSupplied input 3#usize = ok (.Ok (), emitted true) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem emit_invoke64 (bits : System.Platform.numBits = 64) :
    FnLift.lift_block afterSupplied input 3#usize = ok (.Ok (), emitted true) := by
  conv_lhs => cbv
  finish_lift_reduction

theorem emit_invoke : FnLift.lift_block afterSupplied input 3#usize = ok (.Ok (), emitted true) :=
  System.Platform.numBits_eq.elim emit_invoke32 emit_invoke64

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.IndirectCall
