import BeamcProofs.Sim.BeamToSsa.LiftTupleConstructionFixture
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomCollect
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomTable32
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomTable64
import BeamcProofs.Sim.BeamToSsa.LiftTailCallAtomTable32
import BeamcProofs.Sim.BeamToSsa.LiftTailCallAtomTable64

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TupleConstruction

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.program LiftFixtureAtoms
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private theorem collect (collector : ssa.atoms.AtomCollector) :
    collect_input_modules beamProgram collector = collect_input_modules TailCall.beamProgram collector :=
  collect_singleton_fields (left := beamModule) (right := TailCall.beamModule) rfl rfl collector

private theorem prepare32 (bits : System.Platform.numBits = 32) :
    lift_prepare beamProgram = ok (.Ok (planFromAtoms (TailCallAtoms32.table bits))) := by
  unfold lift_prepare lift_prepare_with_on_load
  dsimp only
  obtain ⟨_, fresh, seeded⟩ := seed32 bits
  simp only [fresh, seeded, bind_ok]
  show (collect_input_modules beamProgram (seeded32 bits).1.2 >>= _) = _
  simp only [collect, (TailCallAtoms32.collected bits).2, bind_tc_ok]
  show (core.result.Result.Insts.CoreOpsTry.branch (TailCallAtoms32.collected bits).1.1 >>= _) = _
  simp only [TailCallAtoms32.collect_success bits, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  show (ssa.atoms.AtomCollector.finish (TailCallAtoms32.collected bits).1.2 >>= _) = _
  simp only [TailCallAtoms32.finished bits, bind_tc_ok]
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem prepare64 (bits : System.Platform.numBits = 64) :
    lift_prepare beamProgram = ok (.Ok (planFromAtoms (TailCallAtoms64.table bits))) := by
  unfold lift_prepare lift_prepare_with_on_load
  dsimp only
  obtain ⟨_, fresh, seeded⟩ := seed64 bits
  simp only [fresh, seeded, bind_ok]
  show (collect_input_modules beamProgram (seeded64 bits).1.2 >>= _) = _
  simp only [collect, (TailCallAtoms64.collected bits).2, bind_tc_ok]
  show (core.result.Result.Insts.CoreOpsTry.branch (TailCallAtoms64.collected bits).1.1 >>= _) = _
  simp only [TailCallAtoms64.collect_success bits, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  show (ssa.atoms.AtomCollector.finish (TailCallAtoms64.collected bits).1.2 >>= _) = _
  simp only [TailCallAtoms64.finished bits, bind_tc_ok]
  conv_lhs => cbv
  with_unfolding_all rfl

theorem prepare : ∃ table, lift_prepare beamProgram = ok (.Ok (planFromAtoms table)) ∧ table.names = ClosureCall.atoms := by
  rcases System.Platform.numBits_eq with bits | bits
  · exact ⟨_, prepare32 bits, by with_unfolding_all rfl⟩
  · exact ⟨_, prepare64 bits, by with_unfolding_all rfl⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TupleConstruction
