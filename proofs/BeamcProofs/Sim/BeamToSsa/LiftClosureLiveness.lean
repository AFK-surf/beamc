import BeamcProofs.Sim.BeamToSsa.LiftClosureAnalysis

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ClosureCall

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open scoped Evaluation

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

theorem prepared (isCaller : Bool) : LiftFunction.Prepared input (info isCaller) (ready isCaller) := by
  have checked := analyzed isCaller
  refine ⟨TailCall.initialLabels, splitState isCaller, layout isCaller, effects isCaller,
    effects isCaller, handled isCaller, checked.1, checked.2.1, checked.2.2.1, checked.2.2.2, ?_, ?_, ?_⟩
  all_goals cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ClosureCall
