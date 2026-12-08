import BeamcProofs.Sim.BeamToSsa.LiftClosureFixture

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ClosureCall

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped Evaluation

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000
set_option pp.maxSteps 600

def splitState (isCaller : Bool) : FnLift :=
  { LiftFunction.initialState input (info isCaller) TailCall.initialLabels with
    lit_base := 0#u32
    label_block := TailCall.blockLabels isCaller
    bstart := if isCaller then vec [0#usize, 2#usize] else vec [7#usize, 9#usize]
    bend := if isCaller then vec [2#usize, 7#usize] else vec [9#usize, 11#usize] }

def layout (isCaller : Bool) : FnLift := { splitState isCaller with lay := ⟨3#u32, 0#u32, 0#u32⟩ }

private def writeX0 : ssa.lift.Eff := { echoEffect with uses := vec [0#u32], defs := vec [0#u32] }
private def callX0 : ssa.lift.Eff := { writeX0 with kill_x := true, raises := true }
private def returnX0 : ssa.lift.Eff := { echoEffect with uses := vec [0#u32], terminator := true }

def effects (isCaller : Bool) : FnLift :=
  { layout isCaller with
    effs := vec ([echoEffect, { echoEffect with terminator := true }, echoEffect] ++
      (if isCaller then [writeX0, callX0, writeX0] else []) ++ [returnX0]) (by
        cases isCaller <;> scalar_tac) }

def handled (isCaller : Bool) : FnLift := { effects isCaller with entry_state := vec [some (vec []), some (vec [])] }
def ready (isCaller : Bool) : FnLift := { handled isCaller with live := vec [0#u64, 1#u64] }

theorem analyzed (isCaller : Bool) :
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (UScalar.cast .Usize input.m.label_count) ssa.program.NONE = ok TailCall.initialLabels ∧
    FnLift.split_blocks (LiftFunction.initialState input (info isCaller) TailCall.initialLabels) input =
      ok (.Ok (), splitState isCaller) ∧
    FnLift.compute_layout (splitState isCaller) input = ok (layout isCaller) ∧
    FnLift.compute_effects (layout isCaller) input = ok (.Ok (), effects isCaller) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ClosureCall
