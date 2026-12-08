import BeamcProofs.Sim.BeamToSsa.LiftTailCallAtomInput32

namespace BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms.TailCallAtoms32

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Lift beamc_core
open scoped LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable def first (bits : System.Platform.numBits = 32) :=
  fixture_atom_sort_pass (names bits) (Slice.len (indices bits)) (indices bits, (buffer bits).1, 1#usize)
end BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms.TailCallAtoms32
