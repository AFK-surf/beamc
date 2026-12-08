import BeamcProofs.Sim.BeamToSsa.LiftTailCallAtomInput64

namespace BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms.TailCallAtoms64

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Lift beamc_core
open scoped LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable def first (bits : System.Platform.numBits = 64) :=
  fixture_atom_sort_pass (names bits) (Slice.len (indices bits)) (indices bits, (buffer bits).1, 1#usize)

noncomputable def second (bits : System.Platform.numBits = 64) :=
  fixture_atom_sort_pass (names bits) (Slice.len (indices bits)) (first bits).1

noncomputable def third (bits : System.Platform.numBits = 64) :=
  fixture_atom_sort_pass (names bits) (Slice.len (indices bits)) (second bits).1

end BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms.TailCallAtoms64
