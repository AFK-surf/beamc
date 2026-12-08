import BeamcProofs.Sim.BeamToSsa.LiftBranchRows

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

namespace Branch

theorem allocateAndSplit (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    let l := liftInput plan mc
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (UScalar.cast .Usize l.m.label_count) ssa.program.NONE = ok (vec (List.replicate 5 ssa.program.NONE)) ∧
    FnLift.split_blocks (LiftFunction.initialState l info (vec (List.replicate 5 ssa.program.NONE))) l =
      ok (.Ok (), split l) ∧ FnLift.compute_layout (split l) l = ok (layout l) := by
  dsimp only
  rcases System.Platform.numBits_eq with bits | bits <;> refine ⟨?_, ?_, ?_⟩
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end Branch

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
