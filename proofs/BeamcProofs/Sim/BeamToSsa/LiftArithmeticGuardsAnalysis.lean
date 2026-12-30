import BeamcProofs.Sim.BeamToSsa.LiftArithmeticGuardsFixture

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ArithmeticGuards

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift Eff)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

def labels : alloc.vec.Vec U32 := vec (List.replicate 6 ssa.program.NONE)

def split : FnLift :=
  { LiftFunction.initialState input info labels with
    lit_base := 0#u32
    label_block := vec [ssa.program.NONE, 0#u32, 1#u32, 2#u32, 3#u32, 4#u32]
    bstart := vec [0#usize, 2#usize, 9#usize, 13#usize, 17#usize]
    bend := vec [2#usize, 9#usize, 13#usize, 17#usize, 20#usize] }

def layout : FnLift := { split with lay := ⟨5#u32, 0#u32, 0#u32⟩ }

theorem splitBlocks :
    FnLift.split_blocks (LiftFunction.initialState input info labels) input = ok (.Ok (), split) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private def ret : Eff := { echoEffect with uses := vec [0#u32], terminator := true }
private def move (src : U32) : Eff := { echoEffect with uses := vec [src], defs := vec [0#u32] }
private def arith (dst : U32) : Eff :=
  { echoEffect with uses := vec [0#u32, 1#u32], defs := vec [dst], raises := true }
private def compare (reg label : U32) : Eff :=
  { echoEffect with uses := vec [reg], edges := vec [label] }

def effects : FnLift :=
  { layout with effs := vec [echoEffect, { echoEffect with terminator := true }, echoEffect,
    arith 2#u32, arith 3#u32, arith 4#u32, compare 0#u32 3#u32, move 2#u32, ret,
    echoEffect, compare 1#u32 4#u32, move 3#u32, ret,
    echoEffect, compare 0#u32 5#u32, move 2#u32, ret, echoEffect, move 4#u32, ret] }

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

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ArithmeticGuards
