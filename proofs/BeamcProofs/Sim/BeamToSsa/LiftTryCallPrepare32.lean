import BeamcProofs.Sim.BeamToSsa.LiftTryCallAtomTable32
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomTable32
import BeamcProofs.Sim.BeamToSsa.LiftTryCallPrepareTables
import BeamcProofs.Sim.BeamToSsa.LiftTryCallResolveImports

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Lift beamc_core BeamcCore.Lift.ssa.program
open scoped LiftOptimizedEcho.Fixture.Evaluation
open LiftFixtureAtoms
open LiftFixtureAtoms.TryCallAtoms32

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

open scoped ResolveImportsEvaluation

theorem prepare32 (bits : System.Platform.numBits = 32) :
    lift_prepare beamProgram = ok (.Ok plan) := by
  unfold lift_prepare lift_prepare_with_on_load
  dsimp only
  obtain ⟨fresh, new, seeded⟩ := LiftFixtureAtoms.seed32 bits
  simp only [new, seeded, bind_ok]
  show (collect_input_modules beamProgram (seeded32 bits).1.2 >>= _) = _
  simp only [(collected bits).2, bind_tc_ok]
  show (core.result.Result.Insts.CoreOpsTry.branch (collected bits).1.1 >>= _) = _
  simp only [collect_success bits, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  show (ssa.atoms.AtomCollector.finish (collected bits).1.2 >>= _) = _
  simp only [finished bits, bind_tc_ok]
  show (lift_prepare_with_on_load_loop0 (seeded32 bits).1.1 plan.ctx.atoms
    (Array.repeat 7#usize 0#u32) 0#usize >>= _) = _
  simp only [extra_ready32 bits, bind_tc_ok]
  show (build_module_tables beamProgram plan.ctx.atoms
    (vec [32#u32]).deref (vec [vec []]).deref ⟨vec [], vec [], vec [], vec []⟩ >>= _) = _
  simp only [built_tables32 bits, bind_tc_ok]
  conv_lhs => cbv
  with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
