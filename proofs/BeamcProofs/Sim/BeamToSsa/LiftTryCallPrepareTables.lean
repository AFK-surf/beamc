import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomSeed
import BeamcProofs.Sim.BeamToSsa.LiftTryCallFixture

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open Aeneas Aeneas.Std Result BeamcCore.Lift beamc_core BeamcCore.Lift.ssa.program
open scoped LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def unresolved : BeamcCore.Opt.ssa.program.ModCtx := { moduleContext with imports := vec [] }

theorem built_tables (bits : System.Platform.numBits = 64) :
    build_module_tables beamProgram plan.ctx.atoms
      (vec [32#u32]).deref (vec [vec []]).deref ⟨vec [], vec [], vec [], vec []⟩ =
    ok (.Ok (vec [unresolved], vec [(31#u64, 0#u32)]),
      ⟨vec [], infos, plan.fun_keys, plan.exports_in_order⟩) := by
  conv_lhs => cbv
  with_unfolding_all rfl


theorem extra_ready (bits : System.Platform.numBits = 64) :
    lift_prepare_with_on_load_loop0 (LiftFixtureAtoms.seeded64 bits).1.1 plan.ctx.atoms
      (Array.repeat 7#usize 0#u32) 0#usize = ok (plan.ctx.atoms, plan.ctx.extra) := by
  conv_lhs => cbv
  with_unfolding_all rfl


theorem extra_ready32 (bits : System.Platform.numBits = 32) :
    lift_prepare_with_on_load_loop0 (LiftFixtureAtoms.seeded32 bits).1.1 plan.ctx.atoms
      (Array.repeat 7#usize 0#u32) 0#usize = ok (plan.ctx.atoms, plan.ctx.extra) := by
  conv_lhs => cbv
  with_unfolding_all rfl


theorem built_tables32 (bits : System.Platform.numBits = 32) :
    build_module_tables beamProgram plan.ctx.atoms
      (vec [32#u32]).deref (vec [vec []]).deref ⟨vec [], vec [], vec [], vec []⟩ =
    ok (.Ok (vec [unresolved], vec [(31#u64, 0#u32)]),
      ⟨vec [], infos, plan.fun_keys, plan.exports_in_order⟩) := by
  conv_lhs => cbv
  with_unfolding_all rfl


end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
