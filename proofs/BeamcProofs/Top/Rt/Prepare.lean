import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomTable32
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomTable64
import BeamcProofs.Sim.BeamToSsa.LiftFixtureCompilation
import BeamcProofs.Top.Rt.Bifs
import BeamcProofs.Top.Rt.Atoms32C
import BeamcProofs.Top.Rt.Atoms64C

/-!
# The lift hop's witness: the lift plan

`lift_prepare` on `rt.beam` is `Data.plan`: the atom table, the module's tables and its two imports, both of which are
builtins.
-/

namespace BeamcProofs.Top.Rt.Prepare

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Lift beamc_core BeamcCore.Lift.ssa.program
open BeamcProofs.Sim.BeamToSsa BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms
open BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture (vec)
open BeamcProofs.Top.Rt BeamcProofs.Top.Rt.Data
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation BeamcProofs.Top.Rt.Bifs

set_option Elab.async false
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-! ## The tables -/

/-- The module's context before its imports are resolved. -/
def unresolved : BeamcCore.Opt.ssa.program.ModCtx := { moduleContext with imports := vec [] }

/-- The exports, sorted. -/
def sortedExports : alloc.vec.Vec (U64 × U32) :=
  vec [(2130303787009#u64, 0#u32), (2130303787776#u64, 2#u32), (2130303787777#u64, 3#u32)]

private theorem built_tables32 (bits : System.Platform.numBits = 32) :
    build_module_tables beamProgram plan.ctx.atoms (vec [32#u32]).deref (vec [vec []]).deref
      ⟨vec [], vec [], vec [], vec []⟩ =
    ok (.Ok (vec [unresolved], vec [(31#u64, 0#u32)]), ⟨vec [], infos, plan.fun_keys, plan.exports_in_order⟩) := by
  check_fixture_stage

private theorem built_tables64 (bits : System.Platform.numBits = 64) :
    build_module_tables beamProgram plan.ctx.atoms (vec [32#u32]).deref (vec [vec []]).deref
      ⟨vec [], vec [], vec [], vec []⟩ =
    ok (.Ok (vec [unresolved], vec [(31#u64, 0#u32)]), ⟨vec [], infos, plan.fun_keys, plan.exports_in_order⟩) := by
  check_fixture_stage

theorem built_tables :
    build_module_tables beamProgram plan.ctx.atoms (vec [32#u32]).deref (vec [vec []]).deref
      ⟨vec [], vec [], vec [], vec []⟩ =
    ok (.Ok (vec [unresolved], vec [(31#u64, 0#u32)]), ⟨vec [], infos, plan.fun_keys, plan.exports_in_order⟩) :=
  System.Platform.numBits_eq.elim built_tables32 built_tables64

private theorem resolved_tables32 (bits : System.Platform.numBits = 32) :
    resolve_module_tables_loop beamProgram sortedExports.deref (vec []).deref (vec [unresolved]).deref
      (vec []) (vec []) 0#usize = ok (.Ok (vec []), (vec [moduleContext]).deref, vec []) := by
  check_fixture_stage

private theorem resolved_tables64 (bits : System.Platform.numBits = 64) :
    resolve_module_tables_loop beamProgram sortedExports.deref (vec []).deref (vec [unresolved]).deref
      (vec []) (vec []) 0#usize = ok (.Ok (vec []), (vec [moduleContext]).deref, vec []) := by
  check_fixture_stage

theorem resolved_tables :
    resolve_module_tables_loop beamProgram sortedExports.deref (vec []).deref (vec [unresolved]).deref
      (vec []) (vec []) 0#usize = ok (.Ok (vec []), (vec [moduleContext]).deref, vec []) :=
  System.Platform.numBits_eq.elim resolved_tables32 resolved_tables64

namespace Imports

attribute [scoped cbv_opaque] resolve_module_tables_loop

open Lean Meta in
/-- Use `resolved_tables` for the same call. -/
scoped cbv_simproc ↓ useResolvedTables (resolve_module_tables_loop _ _ _ _ _ _ _) := fun call => do
  let proof := mkConst ``resolved_tables
  let some (_, input, output) := (← inferType proof).eq? | return .rfl
  unless ← withTransparency .all (isDefEq call input) do return .rfl
  return .step output proof

end Imports

open scoped Imports

/-! ## The plan -/

theorem extra_ready32 (bits : System.Platform.numBits = 32) :
    lift_prepare_with_on_load_loop0 (seeded32 bits).1.1 plan.ctx.atoms (Array.repeat 7#usize 0#u32) 0#usize =
      ok (plan.ctx.atoms, plan.ctx.extra) := by
  check_fixture_stage

theorem prepared32 (bits : System.Platform.numBits = 32) : lift_prepare beamProgram = ok (.Ok plan) := by
  unfold lift_prepare lift_prepare_with_on_load
  dsimp only
  obtain ⟨fresh, new, seeded⟩ := seed32 bits
  simp only [new, seeded, bind_ok]
  show (collect_input_modules beamProgram (seeded32 bits).1.2 >>= _) = _
  simp only [(Atoms32.collected bits).2, bind_tc_ok]
  show (core.result.Result.Insts.CoreOpsTry.branch (Atoms32.collected bits).1.1 >>= _) = _
  simp only [Atoms32.collect_success bits, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  show (ssa.atoms.AtomCollector.finish (Atoms32.collected bits).1.2 >>= _) = _
  simp only [Atoms32.finished bits, bind_tc_ok]
  show (lift_prepare_with_on_load_loop0 (seeded32 bits).1.1 plan.ctx.atoms (Array.repeat 7#usize 0#u32) 0#usize >>= _)
    = _
  simp only [extra_ready32 bits, bind_tc_ok]
  show (build_module_tables beamProgram plan.ctx.atoms (vec [32#u32]).deref (vec [vec []]).deref
    ⟨vec [], vec [], vec [], vec []⟩ >>= _) = _
  simp only [built_tables, bind_tc_ok]
  conv_lhs => cbv
  with_unfolding_all rfl

theorem extra_ready64 (bits : System.Platform.numBits = 64) :
    lift_prepare_with_on_load_loop0 (seeded64 bits).1.1 plan.ctx.atoms (Array.repeat 7#usize 0#u32) 0#usize =
      ok (plan.ctx.atoms, plan.ctx.extra) := by
  check_fixture_stage

theorem prepared64 (bits : System.Platform.numBits = 64) : lift_prepare beamProgram = ok (.Ok plan) := by
  unfold lift_prepare lift_prepare_with_on_load
  dsimp only
  obtain ⟨fresh, new, seeded⟩ := seed64 bits
  simp only [new, seeded, bind_ok]
  show (collect_input_modules beamProgram (seeded64 bits).1.2 >>= _) = _
  simp only [(Atoms64.collected bits).2, bind_tc_ok]
  show (core.result.Result.Insts.CoreOpsTry.branch (Atoms64.collected bits).1.1 >>= _) = _
  simp only [Atoms64.collect_success bits, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  show (ssa.atoms.AtomCollector.finish (Atoms64.collected bits).1.2 >>= _) = _
  simp only [Atoms64.finished bits, bind_tc_ok]
  show (lift_prepare_with_on_load_loop0 (seeded64 bits).1.1 plan.ctx.atoms (Array.repeat 7#usize 0#u32) 0#usize >>= _)
    = _
  simp only [extra_ready64 bits, bind_tc_ok]
  show (build_module_tables beamProgram plan.ctx.atoms (vec [32#u32]).deref (vec [vec []]).deref
    ⟨vec [], vec [], vec [], vec []⟩ >>= _) = _
  simp only [built_tables, bind_tc_ok]
  conv_lhs => cbv
  with_unfolding_all rfl

/-- **`lift_prepare` on `rt.beam`.** -/
theorem prepared : lift_prepare beamProgram = ok (.Ok plan) :=
  System.Platform.numBits_eq.elim prepared32 prepared64

end BeamcProofs.Top.Rt.Prepare
