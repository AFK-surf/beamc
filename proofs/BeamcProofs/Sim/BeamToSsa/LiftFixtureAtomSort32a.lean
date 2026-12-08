import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomSeed

/-! The first three passes of the atom table's merge sort, 32-bit. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Lift
open beamc_core
open LiftOptimizedEcho.Fixture
open scoped LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable def pass32_1 (bits : System.Platform.numBits = 32) :
    Σ' t, ssa.atoms.sort_by_name_loop0.body (names32 bits) (Slice.len (index32 bits))
      (index32 bits) (buffer32 bits).1 1#usize = ok (ControlFlow.cont t) :=
  ⟨_, by conv_lhs => cbv⟩

noncomputable def pass32_2 (bits : System.Platform.numBits = 32) :
    Σ' t, ssa.atoms.sort_by_name_loop0.body (names32 bits) (Slice.len (index32 bits))
      (pass32_1 bits).1.1 (pass32_1 bits).1.2.1 (pass32_1 bits).1.2.2 = ok (ControlFlow.cont t) :=
  ⟨_, by conv_lhs => cbv⟩

noncomputable def pass32_3 (bits : System.Platform.numBits = 32) :
    Σ' t, ssa.atoms.sort_by_name_loop0.body (names32 bits) (Slice.len (index32 bits))
      (pass32_2 bits).1.1 (pass32_2 bits).1.2.1 (pass32_2 bits).1.2.2 = ok (ControlFlow.cont t) :=
  ⟨_, by conv_lhs => cbv⟩

end BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms
