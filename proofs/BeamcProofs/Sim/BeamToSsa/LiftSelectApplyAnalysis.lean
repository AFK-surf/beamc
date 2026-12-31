import BeamcProofs.Sim.BeamToSsa.LiftSelectApplyFixture

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.SelectApply

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift Eff)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

def labels : alloc.vec.Vec U32 := vec (List.replicate 8 ssa.program.NONE)

def split (isCaller : Bool) : FnLift :=
  let none := ssa.program.NONE
  { LiftFunction.initialState input (info isCaller) labels with
    lit_base := 0#u32
    label_block := if isCaller then vec [none, 0#u32, 1#u32, 2#u32, 3#u32, 4#u32, none, none]
      else vec [none, none, none, none, none, none, 0#u32, 1#u32]
    bstart := if isCaller then vec [0#usize, 2#usize, 4#usize, 7#usize, 10#usize] else vec [16#usize, 18#usize]
    bend := if isCaller then vec [2#usize, 4#usize, 7#usize, 10#usize, 16#usize] else vec [18#usize, 20#usize] }

def layout (isCaller : Bool) : FnLift := { split isCaller with lay := ⟨3#u32, 0#u32, 0#u32⟩ }

theorem analyzed (isCaller : Bool) :
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (UScalar.cast .Usize input.m.label_count) ssa.program.NONE = ok labels ∧
    FnLift.split_blocks (LiftFunction.initialState input (info isCaller) labels) input = ok (.Ok (), split isCaller) ∧
    FnLift.compute_layout (split isCaller) input = ok (layout isCaller) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private def ret : Eff := { echoEffect with uses := vec [0#u32], terminator := true }
private def funcInfo : Eff := { echoEffect with terminator := true }

private def callerEffects : alloc.vec.Vec Eff :=
  let mov := { echoEffect with defs := vec [0#u32] }
  let frame := { echoEffect with kill_y := true }
  vec [echoEffect, funcInfo, echoEffect,
    { echoEffect with uses := vec [0#u32], edges := vec [5#u32, 3#u32, 4#u32], terminator := true },
    echoEffect, mov, ret, echoEffect, mov, ret, echoEffect, frame,
    { echoEffect with uses := vec [0#u32, 1#u32, 2#u32], defs := vec [0#u32], kill_x := true, raises := true },
    { mov with uses := vec [0#u32] }, frame, ret]

def effects (isCaller : Bool) : FnLift :=
  { layout isCaller with effs := if isCaller then callerEffects else vec [echoEffect, funcInfo, echoEffect, ret] }

private theorem caller_effects32 (bits : System.Platform.numBits = 32) :
    FnLift.compute_effects (layout true) input = ok (.Ok (), effects true) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem caller_effects64 (bits : System.Platform.numBits = 64) :
    FnLift.compute_effects (layout true) input = ok (.Ok (), effects true) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem callee_effects : FnLift.compute_effects (layout false) input = ok (.Ok (), effects false) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem effects_ok (isCaller : Bool) : FnLift.compute_effects (layout isCaller) input = ok (.Ok (), effects isCaller) := by
  cases isCaller
  · exact callee_effects
  · rcases System.Platform.numBits_eq with bits | bits
    · exact caller_effects32 bits
    · exact caller_effects64 bits

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.SelectApply
