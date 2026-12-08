import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailRows
import BeamcProofs.Sim.BeamToSsa.LiftCfgSim

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift beamc_core BeamcCore.Lift.ssa.program
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450

namespace NonTailSum

theorem firstBlock (isCaller : Bool) (prep : Prepared) :
    FnLift.lift_block (scheduled isCaller (input prep)) (input prep) 0#usize =
      ok (.Ok (), afterInfo isCaller (input prep)) := by
  cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

theorem lastBlock (isCaller : Bool) (prep : Prepared) :
    FnLift.lift_block (afterInfo isCaller (input prep)) (input prep) 1#usize =
      ok (.Ok (), emitted isCaller (input prep)) := by
  cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

theorem body_successors (isCaller : Bool) :
    ssa.verify.block_succs (original isCaller) (alloc.vec.Vec.new U32) = ok (vec []) := by
  cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem calleeSteps (prep : Prepared) :
    LiftCfgSim.EmissionSteps (input prep) 1#usize (calleeCursor (input prep), 13#usize)
      (emitted false (input prep), 14#usize) := by
  refine .next (skip := 0#usize) .refl ?_ ?_ rfl
  all_goals
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      finish_lift_reduction

/-- The caller's function entry state, its entry edge into the body block, and
that block's initial cursor. -/
def callerEntry (l : LiftInput) : FnLift := scheduled true l

theorem caller_entry_edge (prep : Prepared) :
    FnLift.edge_args (callerEntry (input prep)) (input prep) 1#usize none 1#usize = ok (.Ok (vec [0#u32])) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end NonTailSum

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
