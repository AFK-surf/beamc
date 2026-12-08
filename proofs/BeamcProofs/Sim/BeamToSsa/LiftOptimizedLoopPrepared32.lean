import BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopPrepare
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomTable32

/-! The loop example's `lift_prepare`, 32-bit, without evaluating the atom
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
theorem collect32 (bits : System.Platform.numBits = 32) :
    collect_input_modules beamProgram (seeded32 bits).1.2 = ok (collected32 bits).1 := by
  rw [← (collected32 bits).2]
  conv_lhs => cbv
  conv_rhs => cbv

theorem seed32 (bits : System.Platform.numBits = 32) :
    ∃ c0, ssa.atoms.AtomCollector.new = ok c0 ∧ seed_atom_names c0 = ok (seeded32 bits).1 := by
  have run := (seeded32 bits).2
  simp only [ssa.atoms.AtomCollector.new, bind_ok] at run
  exact ⟨_, rfl, run⟩

noncomputable def collectedOk32 (bits : System.Platform.numBits = 32) :
    Σ' v, (collected32 bits).1.1 = .Ok v := ⟨_, rfl⟩

/-- The plan, from the shared atom table and the evaluated code phases. -/
noncomputable def prepared32 (bits : System.Platform.numBits = 32) :
    Σ' plan, lift_prepare beamProgram = ok (.Ok plan) := ⟨_, by
  unfold lift_prepare lift_prepare_with_on_load
  dsimp only
  obtain ⟨c0, fresh, seeded⟩ := seed32 bits
  simp only [fresh, seeded, bind_ok]
  show (collect_input_modules beamProgram (seeded32 bits).1.2 >>= _) = _
  simp only [collect32 bits, bind_tc_ok]
  show (core.result.Result.Insts.CoreOpsTry.branch (collected32 bits).1.1 >>= _) = _
  simp only [(collectedOk32 bits).2, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  show (ssa.atoms.AtomCollector.finish (collected32 bits).1.2 >>= _) = _
  simp only [table32 bits, bind_tc_ok]
  conv_lhs => cbv⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Loop
