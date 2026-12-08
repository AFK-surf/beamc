import BeamcProofs.Sim.BeamToSsa.LiftIndirectCallFixture

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.IndirectCall

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift Eff)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000
set_option pp.maxSteps 600

def labels : alloc.vec.Vec U32 := vec (List.replicate 7 ssa.program.NONE)

private def blockLabels (isCaller : Bool) : alloc.vec.Vec U32 :=
  let none := ssa.program.NONE
  if isCaller then vec [none, 0#u32, 1#u32, 2#u32, 3#u32, none, none]
  else vec [none, none, none, none, none, 0#u32, 1#u32]

def split (isCaller : Bool) : FnLift :=
  { LiftFunction.initialState input (info isCaller) labels with
    lit_base := 0#u32
    label_block := blockLabels isCaller
    bstart := if isCaller then vec [0#usize, 2#usize, 6#usize, 8#usize] else vec [12#usize, 14#usize]
    bend := if isCaller then vec [2#usize, 6#usize, 8#usize, 12#usize] else vec [14#usize, 16#usize] }

def layout (isCaller : Bool) : FnLift :=
  { split isCaller with lay := ⟨3#u32, 0#u32, 0#u32⟩ }

theorem analyzed (isCaller : Bool) :
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (UScalar.cast .Usize input.m.label_count) ssa.program.NONE = ok labels ∧
    FnLift.split_blocks (LiftFunction.initialState input (info isCaller) labels) input = ok (.Ok (), split isCaller) ∧
    FnLift.compute_layout (split isCaller) input = ok (layout isCaller) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.IndirectCall
