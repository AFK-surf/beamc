import BeamcProofs.Sim.BeamToSsa.LiftTryCallAtomRepresentatives32Prefix


namespace BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms.TryCallAtoms32

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Lift beamc_core
open LiftOptimizedEcho.Fixture
open scoped LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

noncomputable def representatives (bits : System.Platform.numBits = 32) :
    Σ' r, ssa.atoms.AtomCollector.finish_loop1 (collected bits).1.2.appearances
      (collected bits).1.2.appearances.len { slice := (last bits).1 } (zeroIds bits).1
      0#usize = ok r :=
  ⟨_, by
    rw [continue_marking bits]
    conv_lhs => cbv⟩

end BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms.TryCallAtoms32
