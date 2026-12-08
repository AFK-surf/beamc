import BeamcProofs.Sim.BeamToSsa.LiftTryClosureFixture

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift Eff)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000
set_option pp.maxSteps 600

def labels : alloc.vec.Vec U32 := vec (List.replicate 6 ssa.program.NONE)

def split (raises isCaller : Bool) : FnLift :=
  let noBlock := ssa.program.NONE
  { LiftFunction.initialState (input raises) (info isCaller) labels with
    lit_base := 0#u32
    label_block := if isCaller then vec [noBlock, 0#u32, 1#u32, 2#u32, noBlock, noBlock]
      else vec [noBlock, noBlock, noBlock, noBlock, 0#u32, 1#u32]
    bstart := if isCaller then vec [0#usize, 2#usize, 11#usize] else vec [16#usize, 18#usize]
    bend := if isCaller then vec [2#usize, 11#usize, 16#usize] else vec [18#usize, 20#usize] }

def layout (raises isCaller : Bool) : FnLift :=
  { split raises isCaller with lay := ⟨3#u32, if isCaller then 2#u32 else 0#u32, 0#u32⟩ }

theorem labels_ok (raises : Bool) :
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (UScalar.cast .Usize (input raises).m.label_count) ssa.program.NONE = ok labels := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

theorem split_ok (raises isCaller : Bool) :
    FnLift.split_blocks (LiftFunction.initialState (input raises) (info isCaller) labels) (input raises) =
      ok (.Ok (), split raises isCaller) := by
  cases isCaller
  · cases raises <;> rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl
  · rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl

theorem layout_ok (raises isCaller : Bool) :
    FnLift.compute_layout (split raises isCaller) (input raises) = ok (layout raises isCaller) := by
  cases isCaller
  · cases raises <;> rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl
  · rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl


end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure
