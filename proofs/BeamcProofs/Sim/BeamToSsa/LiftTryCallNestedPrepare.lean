import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedAtoms
import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedInput
import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedTables

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt beamc_core BeamcCore.Lift.ssa.program
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

private theorem resolved_loop : resolve_module_tables_loop beamProgram plan.exports_in_order.deref
    (vec []).deref (vec [{ moduleContext with imports := vec [] }]).deref (vec []) (vec []) 0#usize =
    ok (.Ok (vec []), (vec [moduleContext]).deref, vec []) := resolved_tables

attribute [local cbv_opaque] resolve_module_tables_loop

open Lean Meta in
local cbv_simproc ↓ useResolvedImports (resolve_module_tables_loop _ _ _ _ _ _ _) := fun call => do
  let proof := mkConst ``resolved_loop
  let some (_, input, output) := (← inferType proof).eq? | return .rfl
  unless ← withTransparency .all (isDefEq call input) do return .rfl
  return .step output proof

-- Keep the next preparation action at the head while reducing the tuple
-- patterns of the preceding successful bind.
open Lean Meta Elab Tactic in
local elab "expose_lift_bind" : tactic => withMainContext do
  let goal ← getMainGoal
  let some (_, left, right) := (← goal.getType).eq? | throwError "expected an equation"
  let left ← withTransparency .all <| withCanUnfoldPred (fun _ info =>
    pure (info.name != ``Aeneas.Std.bind && info.name != ``Data.Coinductive.ITree.bind &&
      info.name != ``Aeneas.Std.Result.ok)) <| whnf left
  let goal ← goal.replaceTargetDefEq (← mkEq left right)
  replaceMainGoal [goal]

theorem prepared : lift_prepare beamProgram = ok (.Ok plan) := by
  simp only [lift_prepare, lift_prepare_with_on_load, ssa.atoms.AtomCollector.new, bind_ok, seeded]
  change Std.bind (collect_input_modules beamProgram _) _ = _
  rw [collected, bind_ok]
  expose_lift_bind
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  expose_lift_bind
  rw [atoms_ready, bind_ok]
  rw [extra_ready, bind_ok]
  with_unfolding_all
    change Std.bind (build_module_tables beamProgram plan.ctx.atoms
      (vec [32#u32]).deref (vec [vec []]).deref ⟨vec [], vec [], vec [], vec []⟩) _ = _
  rw [built_tables, bind_ok]
  expose_lift_bind
  rw [bind_ok]
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested
