import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailRows
import BeamcProofs.Sim.BeamToSsa.LiftLiteral

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift beamc_core BeamcCore.Lift.ssa.program
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450

namespace NonTailSum

private def firstIndex (isCaller : Bool) : Usize :=
  if isCaller then 3#usize else 13#usize

theorem started (isCaller : Bool) (prep : Prepared) :
    LiftLiteral.BlockStarts (afterInfo isCaller (input prep)) 1#usize
      (beforeBody isCaller (input prep), firstIndex isCaller) := by
  unfold LiftLiteral.BlockStarts
  refine ⟨initialRegisters isCaller none, ?_, ?_⟩
  all_goals cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end NonTailSum

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
