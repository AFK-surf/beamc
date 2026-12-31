import BeamcProofs.Sim.BeamToSsa.LiftCatchArityFixture

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchArity

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

def labels : alloc.vec.Vec U32 := vec (List.replicate 7 ssa.program.NONE)

def split : FnLift :=
  { LiftFunction.initialState input info labels with
    lit_base := 0#u32
    label_block := vec [ssa.program.NONE, 0#u32, 1#u32, 2#u32, 3#u32, 4#u32, 5#u32]
    bstart := vec [0#usize, 2#usize, 6#usize, 9#usize, 12#usize, 14#usize]
    bend := vec [2#usize, 6#usize, 9#usize, 12#usize, 14#usize, 18#usize] }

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

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchArity
