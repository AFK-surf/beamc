import BeamcProofs.Sim.BeamToSsa.LiftTailCallPlan

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TailCall

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Lift BeamcCore.Opt beamc_core BeamcCore.Lift.ssa.program
open scoped LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem verifyCaller : ssa.verify.verify_function caller = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv

theorem verifyCallee : ssa.verify.verify_function callee = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv

/-- The fixture's atom names as the lifter's table holds them. -/
def namesVec : alloc.vec.Vec String := vec atoms (by change 35 ≤ Usize.max; scalar_tac)

theorem finishFromAtoms (table : ssa.atoms.AtomTable) (names : table.names = namesVec) :
    lift_finish (planFromAtoms table) functions pools = ok (.Ok (core namesVec)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TailCall
