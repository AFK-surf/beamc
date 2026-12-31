import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomSortPass
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomSeed
import BeamcProofs.Sim.BeamToSsa.LiftTryCallFixture

namespace BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Lift beamc_core BeamcCore.Lift.ssa.program
open LiftOptimizedEcho.Fixture
open scoped LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace TryCallAtoms32

noncomputable def collected (bits : System.Platform.numBits = 32) :
    Σ' r, collect_input_modules TryCall.beamProgram (seeded32 bits).1.2 = ok r :=
  ⟨_, by conv_lhs => cbv⟩

noncomputable def order (bits : System.Platform.numBits = 32) :
    Σ' r, ssa.atoms.AtomCollector.finish_loop0 (collected bits).1.2.appearances.len
      (alloc.vec.Vec.with_capacity U32 (collected bits).1.2.appearances.len) 0#usize = ok r :=
  ⟨_, by conv_lhs => cbv⟩

noncomputable abbrev indices (bits : System.Platform.numBits = 32) : Slice U32 :=
  (order bits).1.slice

noncomputable abbrev names (bits : System.Platform.numBits = 32) : Slice String :=
  (collected bits).1.2.appearances.deref

noncomputable def buffer (bits : System.Platform.numBits = 32) :
    Σ' r, alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (Slice.len (indices bits)) 0#u32 = ok r :=
  ⟨_, by conv_lhs => cbv⟩

noncomputable def first (bits : System.Platform.numBits = 32) :=
  fixture_atom_sort_pass (names bits) (Slice.len (indices bits)) (indices bits, (buffer bits).1, 1#usize)

end TryCallAtoms32

end BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms
