import BeamcProofs.Sim.BeamToSsa.LiftTailCallAtomSort32b

namespace BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms.TailCallAtoms32

open Aeneas Aeneas.Std Result
open BeamcCore.Lift beamc_core
open LiftOptimizedEcho.Fixture
open scoped LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable def zeroIds (bits : System.Platform.numBits = 32) :
    Σ' r, alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (collected bits).1.2.appearances.len 0#u32 = ok r :=
  ⟨_, by conv_lhs => cbv⟩

noncomputable def representatives (bits : System.Platform.numBits = 32) :
    Σ' r, ssa.atoms.AtomCollector.finish_loop1 (collected bits).1.2.appearances
      (collected bits).1.2.appearances.len { slice := (last bits).1 } (zeroIds bits).1
      0#usize = ok r :=
  ⟨_, by conv_lhs => cbv⟩

end BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms.TailCallAtoms32
