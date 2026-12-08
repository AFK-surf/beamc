import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailRows
import BeamcProofs.Sim.BeamToSsa.LiftCfgSim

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

private def stopIndex (isCaller : Bool) : Usize :=
  if isCaller then 10#usize else 14#usize

theorem done (isCaller : Bool) (prep : Prepared) :
    LiftCfgSim.blockBody (input prep) 1#usize (emitted isCaller (input prep), stopIndex isCaller) =
      ok (.done (.Ok (), emitted isCaller (input prep))) := by
  cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

def CallerSite.next : CallerSite → Option CallerSite
  | .allocate => some .save
  | .save => some .argument
  | .argument => some .call
  | .call => some .combine
  | .combine => some .deallocate
  | .deallocate => some .returning
  | .returning => none

/-- The production dispatcher at each caller cursor. It stays in the body
row and leads to the next cursor, or to the closed block after the return. -/
theorem caller_dispatch (prep : Prepared) (site : CallerSite) :
    let after := (site.next.map (fun next => next.cursor (input prep))).getD (emitted true (input prep))
    FnLift.lift_instr (site.cursor (input prep)) (input prep) site.index 1#usize = ok (.Ok 0#usize, after) := by
  cases site <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    dsimp only
    conv_lhs => cbv
    finish_lift_reduction

theorem callerCursorSteps (prep : Prepared) (site : CallerSite) :
    let l := input prep
    let after := (site.next.map (fun next => (next.cursor l, next.index))).getD (emitted true l, 10#usize)
    LiftCfgSim.EmissionSteps l 1#usize (site.cursor l, site.index) after := by
  have lifted := caller_dispatch prep site
  cases site
  all_goals
    refine .next (skip := 0#usize) .refl ?_ lifted rfl
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      finish_lift_reduction

end NonTailSum

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
