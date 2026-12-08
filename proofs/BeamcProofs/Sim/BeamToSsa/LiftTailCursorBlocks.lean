import BeamcProofs.Sim.BeamToSsa.LiftTailCursorData

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Lean Meta
open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift
open beamc_core
open BeamcCore.Lift.ssa.program

open scoped Evaluation
open Evaluation (replicateValTypes)

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted

namespace TailCursor

theorem firstBlock (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_block (scheduled f plan mc) (input f plan mc) 0#usize =
      ok (.Ok (), afterInfo f plan mc) := by
  cases f <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

theorem lastBlock (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_block (afterInfo f plan mc) (input f plan mc) 1#usize =
      ok (.Ok (), emitted f plan mc) := by
  cases f <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

end TailCursor

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
