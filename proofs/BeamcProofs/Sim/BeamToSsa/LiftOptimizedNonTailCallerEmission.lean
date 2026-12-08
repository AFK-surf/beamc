import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailCallerEmission32
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailCallerEmission64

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

theorem callerEmission (prep : Prepared) :
    FnLift.lift_all (analyzed true (input prep)) (input prep) = ok (.Ok (), emitted true (input prep)) :=
  System.Platform.numBits_eq.elim
    (fun bits => callerEmission32 bits prep) (fun bits => callerEmission64 bits prep)

theorem compact (isCaller : Bool) :
    ssa.verify.compact_and_mark_loops_core (rawRows isCaller) = ok (.Ok (fn isCaller).blocks) := by
  cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end NonTailSum

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
