import BeamcProofs.Sim.BeamToSsa.LiftReceiveFixture

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Receive

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped Evaluation

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

def labels : alloc.vec.Vec U32 := vec (List.replicate 5 ssa.program.NONE)

def split : FnLift :=
  { LiftFunction.initialState input info labels with
    lit_base := 0#u32
    bstart := vec [0#usize, 2#usize, 7#usize, 9#usize]
    bend := vec [2#usize, 7#usize, 9#usize, 12#usize]
    label_block := vec [ssa.program.NONE, 0#u32, 1#u32, 2#u32, 3#u32] }

def layout : FnLift := { split with lay := ⟨3#u32, 0#u32, 0#u32⟩ }

def effects : FnLift :=
  { layout with effs := vec [
    echoEffect, { echoEffect with terminator := true }, echoEffect,
    { echoEffect with edges := vec [4#u32], defs := vec [0#u32] },
    { echoEffect with edges := vec [3#u32], uses := vec [0#u32] },
    echoEffect, { echoEffect with uses := vec [0#u32], terminator := true },
    echoEffect, { echoEffect with edges := vec [2#u32], terminator := true },
    echoEffect, { echoEffect with defs := vec [0#u32] },
    { echoEffect with uses := vec [0#u32], terminator := true }] }

def handled : FnLift := { effects with entry_state := vec (List.replicate 4 (some (vec []))) }
def ready : FnLift := { handled with live := vec [0#u64, 0#u64, 0#u64, 0#u64] }

theorem analyze :
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (UScalar.cast .Usize input.m.label_count) ssa.program.NONE = ok labels ∧
    FnLift.split_blocks (LiftFunction.initialState input info labels) input = ok (.Ok (), split) ∧
    FnLift.compute_layout split input = ok layout ∧
    FnLift.compute_effects layout input = ok (.Ok (), effects) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Receive
