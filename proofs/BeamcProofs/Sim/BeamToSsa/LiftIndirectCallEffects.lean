import BeamcProofs.Sim.BeamToSsa.LiftIndirectCallAnalysis

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.IndirectCall

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift Eff)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000
set_option pp.maxSteps 600

private def writesX0 : Eff := { echoEffect with uses := vec [0#u32], defs := vec [0#u32] }
private def ret : Eff := { echoEffect with uses := vec [0#u32], terminator := true }

def effects (isCaller : Bool) : FnLift :=
  { layout isCaller with
    effs := if isCaller then vec [echoEffect, { echoEffect with terminator := true }, echoEffect,
      { echoEffect with uses := vec [1#u32], edges := vec [3#u32] }, writesX0,
      { echoEffect with edges := vec [4#u32], terminator := true }, echoEffect,
      { writesX0 with uses := vec [1#u32] }, echoEffect, { writesX0 with kill_x := true, raises := true },
      writesX0, ret]
    else vec [echoEffect, { echoEffect with terminator := true }, echoEffect, ret] }

private theorem effects32 (isCaller : Bool) (bits : System.Platform.numBits = 32) :
    FnLift.compute_effects (layout isCaller) input = ok (.Ok (), effects isCaller) := by
  cases isCaller
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

private theorem effects64 (isCaller : Bool) (bits : System.Platform.numBits = 64) :
    FnLift.compute_effects (layout isCaller) input = ok (.Ok (), effects isCaller) := by
  cases isCaller
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem effects_ok (isCaller : Bool) :
    FnLift.compute_effects (layout isCaller) input = ok (.Ok (), effects isCaller) :=
  System.Platform.numBits_eq.elim (effects32 isCaller) (effects64 isCaller)

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.IndirectCall
