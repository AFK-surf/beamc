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
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted

namespace TailCursor

theorem analysis (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftFunction.Prepared (input f plan mc) echoInfo (analyzed f plan mc) := by
  let initial := vec (List.replicate f.beam.label_count.val ssa.program.NONE)
  let l := input f plan mc
  refine ⟨initial, split f l, layout f l, effects f l, effects f l, handlers f l, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    cases f <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    first | with_unfolding_all rfl | finish_lift_reduction

end TailCursor

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
