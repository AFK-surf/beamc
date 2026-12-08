import BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopPrepare
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomTable64

/-! The loop example's `lift_prepare`, 64-bit, without evaluating the atom
table: the seeding, collection and finished table are the shared
`LiftFixtureAtoms` values (the loop module only replaces `fixture`'s code),
and only the code-dependent phases are evaluated here. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Loop

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Lift
open beamc_core
open BeamcCore.Lift.ssa.program
open LiftFixtureAtoms
open scoped LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- Collecting the loop module's atoms is collecting `fixture`'s. -/
theorem collect64 (bits : System.Platform.numBits = 64) :
    collect_input_modules beamProgram (seeded64 bits).1.2 = ok (collected64 bits).1 := by
  rw [← (collected64 bits).2]
  conv_lhs => cbv
  conv_rhs => cbv

theorem seed64 (bits : System.Platform.numBits = 64) :
    ∃ c0, ssa.atoms.AtomCollector.new = ok c0 ∧ seed_atom_names c0 = ok (seeded64 bits).1 := by
  have run := (seeded64 bits).2
  simp only [ssa.atoms.AtomCollector.new, bind_ok] at run
  exact ⟨_, rfl, run⟩

noncomputable def collectedOk64 (bits : System.Platform.numBits = 64) :
    Σ' v, (collected64 bits).1.1 = .Ok v := ⟨_, rfl⟩

/-- The plan, from the shared atom table and the evaluated code phases. -/
noncomputable def prepared64 (bits : System.Platform.numBits = 64) :
    Σ' plan, lift_prepare beamProgram = ok (.Ok plan) := ⟨_, by
  unfold lift_prepare lift_prepare_with_on_load
  dsimp only
  obtain ⟨c0, fresh, seeded⟩ := seed64 bits
  simp only [fresh, seeded, bind_ok]
  show (collect_input_modules beamProgram (seeded64 bits).1.2 >>= _) = _
  simp only [collect64 bits, bind_tc_ok]
  show (core.result.Result.Insts.CoreOpsTry.branch (collected64 bits).1.1 >>= _) = _
  simp only [(collectedOk64 bits).2, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  show (ssa.atoms.AtomCollector.finish (collected64 bits).1.2 >>= _) = _
  simp only [table64 bits, bind_tc_ok]
  conv_lhs => cbv⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Loop
