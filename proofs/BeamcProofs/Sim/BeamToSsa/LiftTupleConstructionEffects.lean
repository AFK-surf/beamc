import BeamcProofs.Sim.BeamToSsa.LiftTupleConstructionAnalysis

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TupleConstruction

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift Eff)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private def ret : Eff :=
  { echoEffect with uses := vec [0#u32], terminator := true }

private def element (dest : U32) : Eff :=
  { echoEffect with uses := vec [0#u32], defs := vec [dest] }

private def tuple (fields : alloc.vec.Vec U32) : Eff :=
  { echoEffect with uses := fields, defs := vec [0#u32] }

def effects : FnLift :=
  { layout with effs := vec [echoEffect, { echoEffect with terminator := true }, echoEffect,
    { echoEffect with uses := vec [0#u32], edges := vec [5#u32, 3#u32, 4#u32], terminator := true },
    echoEffect, element 1#u32, element 2#u32, tuple (vec [2#u32, 1#u32]), ret,
    echoEffect, element 1#u32, element 2#u32, element 3#u32, tuple (vec [3#u32, 1#u32, 2#u32]), ret,
    echoEffect, { echoEffect with uses := vec [0#u32], raises := true, terminator := true }] }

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

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TupleConstruction
