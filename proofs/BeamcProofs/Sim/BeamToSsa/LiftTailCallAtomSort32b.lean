import BeamcProofs.Sim.BeamToSsa.LiftTailCallAtomSort32a

namespace BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Lift beamc_core
open scoped LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace TailCallAtoms32

noncomputable def fourth (bits : System.Platform.numBits = 32) :=
  fixture_atom_sort_pass (names bits) (Slice.len (indices bits)) (third bits).1

noncomputable def fifth (bits : System.Platform.numBits = 32) :=
  fixture_atom_sort_pass (names bits) (Slice.len (indices bits)) (fourth bits).1

noncomputable def sixth (bits : System.Platform.numBits = 32) :=
  fixture_atom_sort_pass (names bits) (Slice.len (indices bits)) (fifth bits).1

noncomputable def last (bits : System.Platform.numBits = 32) :
    Σ' out, ssa.atoms.sort_by_name_loop0.body (names bits) (Slice.len (indices bits))
      (sixth bits).1.1 (sixth bits).1.2.1 (sixth bits).1.2.2 = ok (ControlFlow.done out) :=
  ⟨_, by conv_lhs => cbv⟩

theorem sorted (bits : System.Platform.numBits = 32) :
    ssa.atoms.sort_by_name (indices bits) (names bits) = ok (last bits).1 := by
  unfold ssa.atoms.sort_by_name
  dsimp only
  simp only [(buffer bits).2, bind_ok]
  unfold ssa.atoms.sort_by_name_loop0
  rw [loop.eq_1]
  simp only [(first bits).2, bind_ok]
  rw [loop.eq_1]
  simp only [(second bits).2, bind_ok]
  rw [loop.eq_1]
  simp only [(third bits).2, bind_ok]
  rw [loop.eq_1]
  simp only [(fourth bits).2, bind_ok]
  rw [loop.eq_1]
  simp only [(fifth bits).2, bind_ok]
  rw [loop.eq_1]
  simp only [(sixth bits).2, bind_ok]
  rw [loop.eq_1]
  simp only [(last bits).2, bind_ok]

end TailCallAtoms32

end BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms
