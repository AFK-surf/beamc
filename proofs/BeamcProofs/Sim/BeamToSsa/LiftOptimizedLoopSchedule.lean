import BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopEmission

/-! The loop example's block starts, cursors and compaction, evaluated. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Lean Meta
open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift
open beamc_core
open BeamcCore.Lift.ssa.program
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open scoped Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace Loop
theorem compact : ssa.verify.compact_and_mark_loops_core blocks = ok (.Ok function.blocks) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem blockStart (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    let l := liftInput plan mc
    LiftLiteral.BlockStarts (afterInfo l) 1#usize (beforeJump l, 3#usize) ∧
    LiftLiteral.BlockStarts (afterJump l) 2#usize (beforeFall l, 5#usize) ∧
    LiftLiteral.BlockStarts (afterFall l) 3#usize (beforeBack l, 6#usize) := by
  dsimp only
  unfold LiftLiteral.BlockStarts
  rcases System.Platform.numBits_eq with bits | bits <;>
    refine ⟨⟨vec [none, none, none], ?_, ?_⟩, ⟨vec [none, none, none], ?_, ?_⟩,
      ⟨vec [none, none, none], ?_, ?_⟩⟩
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem cursorSteps (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    let l := liftInput plan mc
    LiftCfgSim.EmissionSteps l 1#usize (beforeJump l, 3#usize) (afterJump l, 4#usize) ∧
    LiftCfgSim.EmissionSteps l 3#usize (beforeBack l, 6#usize) (emitted l, 7#usize) := by
  dsimp only
  refine ⟨.next .refl ?_ (dispatchJump plan mc) rfl, .next .refl ?_ (dispatchBack plan mc) rfl⟩
  all_goals
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      finish_lift_reduction

theorem blockDone (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    let l := liftInput plan mc
    LiftCfgSim.blockBody l 1#usize (afterJump l, 4#usize) = ok (.done (.Ok (), afterJump l)) ∧
    LiftCfgSim.blockBody l 2#usize (beforeFall l, 5#usize) = ok (.done (.Ok (), afterFall l)) ∧
    LiftCfgSim.blockBody l 3#usize (emitted l, 7#usize) = ok (.done (.Ok (), emitted l)) := by
  dsimp only
  rcases System.Platform.numBits_eq with bits | bits <;>
    refine ⟨?_, ?_, ?_⟩
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end Loop

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
