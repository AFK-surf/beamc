import BeamcProofs.Sim.BeamToSsa.LiftTryClosureAnalysis

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift Eff)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000
set_option pp.maxSteps 600

def tryRow : U32 × U32 × Bool := (1#u32, 3#u32, false)

private def callerEffects : alloc.vec.Vec Eff :=
  let alloc : Eff := { echoEffect with kill_y := true }
  let ret : Eff := { echoEffect with uses := vec [0#u32], terminator := true }
  let enterCase : Eff := {
    echoEffect with
    defs := vec [0#u32, 1#u32, 2#u32]
    kills := vec [4#u32]
    kill_x := true
    pop := some 1#u32 }
  vec [echoEffect, { echoEffect with terminator := true }, echoEffect, alloc,
    { echoEffect with uses := vec [1#u32], defs := vec [3#u32] },
    { echoEffect with defs := vec [4#u32], push := some tryRow },
    { echoEffect with uses := vec [0#u32], defs := vec [0#u32] },
    { echoEffect with uses := vec [0#u32], defs := vec [0#u32], kill_x := true, raises := true },
    { echoEffect with kills := vec [4#u32], pop := some 1#u32 }, alloc, ret, echoEffect, enterCase,
    { echoEffect with uses := vec [3#u32, 1#u32], defs := vec [0#u32] }, alloc, ret]

def effects (raises isCaller : Bool) : FnLift :=
  { layout raises isCaller with
    effs := if isCaller then callerEffects else
      vec [echoEffect, { echoEffect with terminator := true }, echoEffect,
        { echoEffect with uses := vec [0#u32], raises := raises, terminator := true }] }

private theorem caller_effects32 (raises : Bool) (bits : System.Platform.numBits = 32) :
    FnLift.compute_effects (layout raises true) (input raises) = ok (.Ok (), effects raises true) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem caller_effects64 (raises : Bool) (bits : System.Platform.numBits = 64) :
    FnLift.compute_effects (layout raises true) (input raises) = ok (.Ok (), effects raises true) := by
  conv_lhs => cbv
  finish_lift_reduction

theorem caller_effects (raises : Bool) :
    FnLift.compute_effects (layout raises true) (input raises) = ok (.Ok (), effects raises true) := by
  rcases System.Platform.numBits_eq with bits | bits
  · exact caller_effects32 raises bits
  · exact caller_effects64 raises bits

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure
