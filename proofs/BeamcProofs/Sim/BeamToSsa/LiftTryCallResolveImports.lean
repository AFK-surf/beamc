import BeamcProofs.Sim.BeamToSsa.LiftTryCallPrepareTables
import BeamcProofs.Sim.BeamToSsa.LiftTryCallPlusBif

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open Aeneas Aeneas.Std Result BeamcCore.Lift beamc_core BeamcCore.Lift.ssa.program
open scoped LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

open scoped PlusBifEvaluation

theorem resolved_tables :
    resolve_module_tables_loop beamProgram plan.exports_in_order.deref
      (vec []).deref (vec [unresolved]).deref (vec []) (vec []) 0#usize =
    ok (.Ok (vec []), (vec [moduleContext]).deref, vec []) := by
  unfold resolve_module_tables_loop
  rcases System.Platform.numBits_eq with bits | bits <;>
    (conv_lhs => cbv) <;> with_unfolding_all rfl

namespace ResolveImportsEvaluation

attribute [scoped cbv_opaque] resolve_module_tables_loop

open Lean Meta in
/-- Replay a fixture's checked import resolution equation for the same call. -/
def evalResolvedImports (equation : Name) : Sym.Simp.Simproc := fun call => do
  let proof := mkConst equation
  let some (_, input, output) := (← inferType proof).eq? | return .rfl
  unless ← withTransparency .all (isDefEq call input) do return .rfl
  return .step output proof

scoped cbv_simproc ↓ useResolvedImports (resolve_module_tables_loop _ _ _ _ _ _ _) :=
  evalResolvedImports ``resolved_tables

end ResolveImportsEvaluation

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
