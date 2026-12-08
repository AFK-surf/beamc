import BeamcProofs.Sim.BeamToSsa.LiftCatchArityAnalysis

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchArity

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift Eff)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

def handlerRow : U32 × U32 × Bool := (0#u32, 6#u32, true)

def effects : FnLift :=
  let frame : Eff := { echoEffect with kill_y := true }
  let mov : Eff := { echoEffect with defs := vec [0#u32] }
  let jump : Eff := { echoEffect with edges := vec [6#u32], terminator := true }
  { layout with effs := vec [echoEffect, { echoEffect with terminator := true }, echoEffect, frame,
    { echoEffect with defs := vec [3#u32], push := some handlerRow },
    { echoEffect with uses := vec [0#u32], edges := vec [5#u32, 3#u32, 4#u32], terminator := true },
    echoEffect, mov, jump, echoEffect, mov, jump,
    echoEffect, { echoEffect with uses := vec [0#u32], raises := true, terminator := true },
    echoEffect, { echoEffect with kills := vec [3#u32], pop := some 0#u32 }, frame,
    { echoEffect with uses := vec [0#u32], terminator := true }] }

private theorem effects32 (bits : System.Platform.numBits = 32) :
    FnLift.compute_effects layout input = ok (.Ok (), effects) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem effects64 (bits : System.Platform.numBits = 64) :
    FnLift.compute_effects layout input = ok (.Ok (), effects) := by
  conv_lhs => cbv
  finish_lift_reduction

theorem effects_ok : FnLift.compute_effects layout input = ok (.Ok (), effects) :=
  System.Platform.numBits_eq.elim effects32 effects64

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchArity
