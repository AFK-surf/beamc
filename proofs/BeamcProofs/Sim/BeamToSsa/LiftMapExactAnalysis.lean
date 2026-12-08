import BeamcProofs.Sim.BeamToSsa.LiftMapExactFixture

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapExact

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift Eff)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

def labels : alloc.vec.Vec U32 := vec (List.replicate 4 ssa.program.NONE)

def split : FnLift :=
  { LiftFunction.initialState input info labels with
    lit_base := 0#u32
    label_block := vec [ssa.program.NONE, 0#u32, 1#u32, 2#u32]
    bstart := vec [0#usize, 2#usize, 9#usize]
    bend := vec [2#usize, 9#usize, 14#usize] }

def layout : FnLift := { split with lay := ⟨3#u32, 1#u32, 0#u32⟩ }

theorem analyzed :
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (UScalar.cast .Usize input.m.label_count) ssa.program.NONE = ok labels ∧
    FnLift.split_blocks (LiftFunction.initialState input info labels) input = ok (.Ok (), split) ∧
    FnLift.compute_layout split input = ok layout := by
  refine ⟨?_, ?_, ?_⟩
  all_goals rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

def tryRow : U32 × U32 × Bool := (0#u32, 3#u32, false)

private def ret : Eff := { echoEffect with uses := vec [0#u32], terminator := true }

def effects : FnLift :=
  let frame : Eff := { echoEffect with kill_y := true }
  { layout with effs := vec [echoEffect, { echoEffect with terminator := true }, echoEffect, frame,
    { echoEffect with defs := vec [3#u32], push := some tryRow },
    { echoEffect with uses := vec [0#u32, 1#u32], defs := vec [0#u32], raises := true },
    { echoEffect with kills := vec [3#u32], pop := some 0#u32 }, frame, ret, echoEffect,
    { echoEffect with defs := vec [0#u32, 1#u32, 2#u32], kills := vec [3#u32], kill_x := true, pop := some 0#u32 },
    { echoEffect with uses := vec [0#u32, 1#u32], defs := vec [0#u32] }, frame, ret] }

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

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapExact
