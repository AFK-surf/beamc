import BeamcProofs.Sim.BeamToSsa.LiftTryClosureFixture
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomCollect
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomTable32
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomTable64
import BeamcProofs.Sim.BeamToSsa.LiftTailCallAtomTable32
import BeamcProofs.Sim.BeamToSsa.LiftTailCallAtomTable64

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.program LiftFixtureAtoms
open scoped Evaluation

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private theorem collect (raises : Bool) (collector : ssa.atoms.AtomCollector) :
    collect_input_modules (beamProgram raises) collector = collect_input_modules TailCall.beamProgram collector :=
  collect_singleton_fields (left := beamModule raises) (right := TailCall.beamModule) rfl rfl collector

private theorem prepare32 (raises : Bool) (bits : System.Platform.numBits = 32) :
    lift_prepare (beamProgram raises) = ok (.Ok (planFromAtoms raises (TailCallAtoms32.table bits))) := by
  unfold lift_prepare lift_prepare_with_on_load
  dsimp only
  obtain ⟨_, fresh, seeded⟩ := seed32 bits
  simp only [fresh, seeded, bind_ok]
  show (collect_input_modules (beamProgram raises) (seeded32 bits).1.2 >>= _) = _
  simp only [collect raises, (TailCallAtoms32.collected bits).2, bind_tc_ok]
  show (core.result.Result.Insts.CoreOpsTry.branch (TailCallAtoms32.collected bits).1.1 >>= _) = _
  simp only [TailCallAtoms32.collect_success bits, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  show (ssa.atoms.AtomCollector.finish (TailCallAtoms32.collected bits).1.2 >>= _) = _
  simp only [TailCallAtoms32.finished bits, bind_tc_ok]
  cases raises <;> (conv_lhs => cbv) <;> with_unfolding_all rfl

private theorem prepare64 (raises : Bool) (bits : System.Platform.numBits = 64) :
    lift_prepare (beamProgram raises) = ok (.Ok (planFromAtoms raises (TailCallAtoms64.table bits))) := by
  unfold lift_prepare lift_prepare_with_on_load
  dsimp only
  obtain ⟨_, fresh, seeded⟩ := seed64 bits
  simp only [fresh, seeded, bind_ok]
  show (collect_input_modules (beamProgram raises) (seeded64 bits).1.2 >>= _) = _
  simp only [collect raises, (TailCallAtoms64.collected bits).2, bind_tc_ok]
  show (core.result.Result.Insts.CoreOpsTry.branch (TailCallAtoms64.collected bits).1.1 >>= _) = _
  simp only [TailCallAtoms64.collect_success bits, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  show (ssa.atoms.AtomCollector.finish (TailCallAtoms64.collected bits).1.2 >>= _) = _
  simp only [TailCallAtoms64.finished bits, bind_tc_ok]
  cases raises <;> (conv_lhs => cbv) <;> with_unfolding_all rfl

theorem prepare (raises : Bool) : ∃ table, lift_prepare (beamProgram raises) = ok (.Ok (planFromAtoms raises table)) ∧ table.names = ClosureCall.atoms := by
  rcases System.Platform.numBits_eq with bits | bits
  · exact ⟨_, prepare32 raises bits, by with_unfolding_all rfl⟩
  · exact ⟨_, prepare64 raises bits, by with_unfolding_all rfl⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure
