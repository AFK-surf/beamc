import BeamcProofs.Sim.BeamToSsa.LiftLiteral
import BeamcProofs.Sim.BeamToSsa.LiftBranchDispatch

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Lean Meta
open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift
open beamc_core
open BeamcCore.Lift.ssa.program

open scoped Evaluation
open Evaluation (replicateValTypes)

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted

namespace Branch

attribute [local cbv_eval] dispatchSelect dispatchDefault dispatchHit dispatchReturnDefault dispatchReturnHit

theorem blockStart (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    let l := liftInput plan mc
    LiftLiteral.BlockStarts (afterInfo l) 1#usize (beforeSelect l, 3#usize) ∧
    LiftLiteral.BlockStarts (afterSelect l) 2#usize (beforeDefault l, 5#usize) ∧
    LiftLiteral.BlockStarts (afterDefault l) 3#usize (beforeHit l, 8#usize) := by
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
    LiftCfgSim.EmissionSteps l 1#usize (beforeSelect l, 3#usize) (afterSelect l, 4#usize) ∧
    LiftCfgSim.EmissionSteps l 2#usize (beforeDefault l, 5#usize) (defaultReturn l, 6#usize) ∧
    LiftCfgSim.EmissionSteps l 2#usize (defaultReturn l, 6#usize) (afterDefault l, 7#usize) ∧
    LiftCfgSim.EmissionSteps l 3#usize (beforeHit l, 8#usize) (hitReturn l, 9#usize) ∧
    LiftCfgSim.EmissionSteps l 3#usize (hitReturn l, 9#usize) (emitted l, 10#usize) := by
  dsimp only
  refine ⟨.next .refl ?_ (dispatchSelect plan mc) rfl, .next .refl ?_ (dispatchDefault plan mc) rfl,
    .next .refl ?_ (dispatchReturnDefault plan mc) rfl, .next .refl ?_ (dispatchHit plan mc) rfl,
    .next .refl ?_ (dispatchReturnHit plan mc) rfl⟩
  all_goals
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      finish_lift_reduction

theorem blockDone (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    let l := liftInput plan mc
    LiftCfgSim.blockBody l 1#usize (afterSelect l, 4#usize) = ok (.done (.Ok (), afterSelect l)) ∧
    LiftCfgSim.blockBody l 2#usize (afterDefault l, 7#usize) = ok (.done (.Ok (), afterDefault l)) ∧
    LiftCfgSim.blockBody l 3#usize (emitted l, 10#usize) = ok (.done (.Ok (), emitted l)) := by
  dsimp only
  rcases System.Platform.numBits_eq with bits | bits <;>
    refine ⟨?_, ?_, ?_⟩
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end Branch

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
