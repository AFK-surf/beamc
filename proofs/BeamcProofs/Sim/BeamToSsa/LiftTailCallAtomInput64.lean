import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomSortPass
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomSeed
import BeamcProofs.Sim.BeamToSsa.LiftFixtureData

namespace BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Lift beamc_core BeamcCore.Lift.ssa.program
open LiftOptimizedEcho.Fixture
open scoped LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace TailCallAtoms64

noncomputable def collected (bits : System.Platform.numBits = 64) :
    Σ' r, collect_input_modules TailCall.beamProgram (seeded64 bits).1.2 = ok r :=
  ⟨_, by conv_lhs => cbv⟩

noncomputable def order (bits : System.Platform.numBits = 64) :
    Σ' r, ssa.atoms.AtomCollector.finish_loop0 (collected bits).1.2.appearances.len
      (alloc.vec.Vec.with_capacity U32 (collected bits).1.2.appearances.len) 0#usize = ok r :=
  ⟨_, by conv_lhs => cbv⟩

noncomputable abbrev indices (bits : System.Platform.numBits = 64) : Slice U32 :=
  (order bits).1.slice

noncomputable abbrev names (bits : System.Platform.numBits = 64) : Slice String :=
  (collected bits).1.2.appearances.deref

noncomputable def buffer (bits : System.Platform.numBits = 64) :
    Σ' r, alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (Slice.len (indices bits)) 0#u32 = ok r :=
  ⟨_, by conv_lhs => cbv⟩

end TailCallAtoms64

end BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms
