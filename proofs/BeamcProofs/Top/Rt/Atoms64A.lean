import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomSortPass
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomSeed
import BeamcProofs.Top.Rt.Data

/-!
# The lift hop's witness: the atoms it reads, and the first sort passes (64-bit host)

The collector's stages on `rt.beam`, as for the fixture of `Sim/BeamToSsa/LiftTryCallAtom*.lean`.
-/

namespace BeamcProofs.Top.Rt.Atoms64

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Lift beamc_core BeamcCore.Lift.ssa.program
open BeamcProofs.Sim.BeamToSsa BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms
open BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture (vec)
open BeamcProofs.Top.Rt.Data
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

noncomputable def collected (bits : System.Platform.numBits = 64) :
    Σ' r, collect_input_modules beamProgram (seeded64 bits).1.2 = ok r :=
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

noncomputable def first (bits : System.Platform.numBits = 64) :=
  fixture_atom_sort_pass (names bits) (Slice.len (indices bits)) (indices bits, (buffer bits).1, 1#usize)

noncomputable def second (bits : System.Platform.numBits = 64) :=
  fixture_atom_sort_pass (names bits) (Slice.len (indices bits)) (first bits).1

noncomputable def third (bits : System.Platform.numBits = 64) :=
  fixture_atom_sort_pass (names bits) (Slice.len (indices bits)) (second bits).1

end BeamcProofs.Top.Rt.Atoms64
