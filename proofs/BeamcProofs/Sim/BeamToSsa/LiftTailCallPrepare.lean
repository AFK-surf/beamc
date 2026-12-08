import BeamcProofs.Sim.BeamToSsa.LiftTailCallAtomTable32
import BeamcProofs.Sim.BeamToSsa.LiftTailCallAtomTable64
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomTable32
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomTable64
import BeamcProofs.Sim.BeamToSsa.LiftTailCallPlan

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TailCall

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Lift BeamcCore.Opt beamc_core BeamcCore.Lift.ssa.program
open LiftFixtureAtoms
open scoped LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

structure Prepared where
  plan : LiftPlan
  context : ssa.program.ModCtx
  ready : lift_prepare beamProgram = ok (.Ok plan)
  moduleAt : plan.prog.modules.val = [beamModule]
  contextAt : plan.ctx.mods.val = [context]
  moduleName : context.mod_atom.val = 31
  atomNames : plan.ctx.atoms.names.val = atoms
  noLiterals : plan.literals.val = []

private theorem prepare32_checked (bits : System.Platform.numBits = 32) :
    lift_prepare beamProgram = ok (.Ok (planFromAtoms (TailCallAtoms32.table bits))) := by
  unfold lift_prepare lift_prepare_with_on_load
  dsimp only
  obtain ⟨_, fresh, seeded⟩ := seed32 bits
  simp only [fresh, seeded, bind_ok]
  show (collect_input_modules beamProgram (seeded32 bits).1.2 >>= _) = _
  simp only [(TailCallAtoms32.collected bits).2, bind_tc_ok]
  show (core.result.Result.Insts.CoreOpsTry.branch (TailCallAtoms32.collected bits).1.1 >>= _) = _
  simp only [TailCallAtoms32.collect_success bits, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  show (ssa.atoms.AtomCollector.finish (TailCallAtoms32.collected bits).1.2 >>= _) = _
  simp only [TailCallAtoms32.finished bits, bind_tc_ok]
  conv_lhs => cbv
  with_unfolding_all rfl

noncomputable def prepared32 (bits : System.Platform.numBits = 32) : Prepared :=
  ⟨planFromAtoms (TailCallAtoms32.table bits), plannedContext, prepare32_checked bits,
    rfl, rfl, rfl, by with_unfolding_all rfl, rfl⟩

private theorem prepare64_checked (bits : System.Platform.numBits = 64) :
    lift_prepare beamProgram = ok (.Ok (planFromAtoms (TailCallAtoms64.table bits))) := by
  unfold lift_prepare lift_prepare_with_on_load
  dsimp only
  obtain ⟨_, fresh, seeded⟩ := seed64 bits
  simp only [fresh, seeded, bind_ok]
  show (collect_input_modules beamProgram (seeded64 bits).1.2 >>= _) = _
  simp only [(TailCallAtoms64.collected bits).2, bind_tc_ok]
  show (core.result.Result.Insts.CoreOpsTry.branch (TailCallAtoms64.collected bits).1.1 >>= _) = _
  simp only [TailCallAtoms64.collect_success bits, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  show (ssa.atoms.AtomCollector.finish (TailCallAtoms64.collected bits).1.2 >>= _) = _
  simp only [TailCallAtoms64.finished bits, bind_tc_ok]
  conv_lhs => cbv
  with_unfolding_all rfl

noncomputable def prepared64 (bits : System.Platform.numBits = 64) : Prepared :=
  ⟨planFromAtoms (TailCallAtoms64.table bits), plannedContext, prepare64_checked bits,
    rfl, rfl, rfl, by with_unfolding_all rfl, rfl⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TailCall
