import BeamcProofs.Sim.BeamToSsa.LiftLiteral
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

theorem started (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftLiteral.BlockStarts (afterInfo f plan mc) 1#usize (cursor f plan mc, 3#usize) := by
  unfold LiftLiteral.BlockStarts
  refine ⟨vec [none, none, none], ?_, ?_⟩
  all_goals
    cases f <;> rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      with_unfolding_all rfl

theorem tailSteps (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftCfgSim.EmissionSteps (input f plan mc) 1#usize
      (cursor f plan mc, 3#usize) (emitted f plan mc, 4#usize) := by
  refine .next (skip := 0#usize) .refl ?_ ?_ rfl
  all_goals
    cases f <;> rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      finish_lift_reduction

theorem tailDone (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftCfgSim.blockBody (input f plan mc) 1#usize (emitted f plan mc, 4#usize) =
      ok (.done (.Ok (), emitted f plan mc)) := by
  cases f <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem body_successors (f : CallFixture) :
    ssa.verify.block_succs (bodyRow f) (alloc.vec.Vec.new U32) = ok (vec []) := by
  cases f <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem compact (f : CallFixture) :
    ssa.verify.compact_and_mark_loops_core (rawRows f) = ok (.Ok f.fn.blocks) := by
  cases f <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end TailCursor

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
