import BeamcProofs.Sim.BeamToSsa.LiftTryCallPlusBif
import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedData

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt beamc_core BeamcCore.Lift.ssa.program
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def unresolved : ssa.program.ModCtx := { moduleContext with imports := vec [] }

theorem built_tables : build_module_tables beamProgram plan.ctx.atoms
    (vec [32#u32]).deref (vec [vec []]).deref ⟨vec [], vec [], vec [], vec []⟩ =
    ok (.Ok (vec [unresolved], vec [(31#u64, 0#u32)]), ⟨vec [], infos, plan.fun_keys, plan.exports_in_order⟩) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.PlusBifEvaluation in
theorem resolved_tables : resolve_module_tables beamProgram plan.exports_in_order.deref
    (vec []).deref (vec [unresolved]).deref (vec []) =
    ok (.Ok (vec []), (vec [moduleContext]).deref, vec []) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested
