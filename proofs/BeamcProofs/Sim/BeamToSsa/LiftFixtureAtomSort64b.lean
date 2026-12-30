import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomSort64a

/-! The last three passes of the atom table's merge sort, 64-bit. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Lift
open beamc_core
open LiftOptimizedEcho.Fixture
open scoped LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

noncomputable def pass64_4 (bits : System.Platform.numBits = 64) :
    Σ' t, ssa.atoms.sort_by_name_loop0.body (names64 bits) (Slice.len (index64 bits))
      (pass64_3 bits).1.1 (pass64_3 bits).1.2.1 (pass64_3 bits).1.2.2 = ok (ControlFlow.cont t) :=
  ⟨_, by conv_lhs => cbv⟩

noncomputable def pass64_5 (bits : System.Platform.numBits = 64) :
    Σ' t, ssa.atoms.sort_by_name_loop0.body (names64 bits) (Slice.len (index64 bits))
      (pass64_4 bits).1.1 (pass64_4 bits).1.2.1 (pass64_4 bits).1.2.2 = ok (ControlFlow.cont t) :=
  ⟨_, by conv_lhs => cbv⟩

noncomputable def pass64_6 (bits : System.Platform.numBits = 64) :
    Σ' t, ssa.atoms.sort_by_name_loop0.body (names64 bits) (Slice.len (index64 bits))
      (pass64_5 bits).1.1 (pass64_5 bits).1.2.1 (pass64_5 bits).1.2.2 = ok (ControlFlow.cont t) :=
  ⟨_, by conv_lhs => cbv⟩

noncomputable def passDone64 (bits : System.Platform.numBits = 64) :
    Σ' r, ssa.atoms.sort_by_name_loop0.body (names64 bits) (Slice.len (index64 bits))
      (pass64_6 bits).1.1 (pass64_6 bits).1.2.1 (pass64_6 bits).1.2.2 = ok (ControlFlow.done r) :=
  ⟨_, by conv_lhs => cbv⟩

end BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms
