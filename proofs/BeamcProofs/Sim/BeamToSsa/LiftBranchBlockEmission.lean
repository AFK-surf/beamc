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

theorem emitBlock (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    let l := liftInput plan mc
    FnLift.lift_block (scheduled l) l 0#usize = ok (.Ok (), afterInfo l) ∧
    FnLift.lift_block (afterInfo l) l 1#usize = ok (.Ok (), afterSelect l) ∧
    FnLift.lift_block (afterSelect l) l 2#usize = ok (.Ok (), afterDefault l) ∧
    FnLift.lift_block (afterDefault l) l 3#usize = ok (.Ok (), emitted l) := by
  dsimp only
  rcases System.Platform.numBits_eq with bits | bits <;>
    refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    conv_lhs => cbv
    finish_lift_reduction


theorem emitInfoBlock (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_block (scheduled (liftInput plan mc)) (liftInput plan mc) 0#usize =
      ok (.Ok (), afterInfo (liftInput plan mc)) :=
  (emitBlock plan mc).1

theorem emitSelectBlock (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_block (afterInfo (liftInput plan mc)) (liftInput plan mc) 1#usize =
      ok (.Ok (), afterSelect (liftInput plan mc)) :=
  (emitBlock plan mc).2.1

theorem emitDefaultBlock (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_block (afterSelect (liftInput plan mc)) (liftInput plan mc) 2#usize =
      ok (.Ok (), afterDefault (liftInput plan mc)) :=
  (emitBlock plan mc).2.2.1

theorem emitHitBlock (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_block (afterDefault (liftInput plan mc)) (liftInput plan mc) 3#usize =
      ok (.Ok (), emitted (liftInput plan mc)) :=
  (emitBlock plan mc).2.2.2

end Branch

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
