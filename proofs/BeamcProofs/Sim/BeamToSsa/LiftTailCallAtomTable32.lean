import BeamcProofs.Sim.BeamToSsa.LiftTailCallAtomRepresentatives32

namespace BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms.TailCallAtoms32

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Lift beamc_core BeamcCore.Lift.ssa.program
open LiftOptimizedEcho.Fixture
open scoped LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

noncomputable def named (bits : System.Platform.numBits = 32) :
    Σ' r, ssa.atoms.AtomCollector.finish_loop2 (collected bits).1.2.appearances
      (collected bits).1.2.appearances.len 0#usize (representatives bits).1 (zeroIds bits).1
      (alloc.vec.Vec.new String) = ok r :=
  ⟨_, by conv_lhs => cbv⟩

noncomputable def ranked (bits : System.Platform.numBits = 32) :
    Σ' r, ssa.atoms.AtomCollector.finish_loop3 (collected bits).1.2.appearances.len
      { slice := (last bits).1 } (representatives bits).1 0#usize (named bits).1.1
      (alloc.vec.Vec.with_capacity U32 (named bits).1.2.len) = ok r :=
  ⟨_, by conv_lhs => cbv⟩

noncomputable abbrev table (bits : System.Platform.numBits = 32) :
    ssa.atoms.AtomTable :=
  { names := (named bits).1.2, sorted := (ranked bits).1, appearance_ids := (named bits).1.1 }

theorem finished (bits : System.Platform.numBits = 32) :
    ssa.atoms.AtomCollector.finish (collected bits).1.2 = ok (table bits) := by
  have pairs : ssa.atoms.AtomCollector.finish_loop2 (collected bits).1.2.appearances
      (collected bits).1.2.appearances.len 0#usize (representatives bits).1 (zeroIds bits).1
      (alloc.vec.Vec.new String) = ok ((named bits).1.1, (named bits).1.2) := (named bits).2
  unfold ssa.atoms.AtomCollector.finish
  dsimp only
  simp only [(order bits).2, bind_ok, lift, alloc.vec.Vec.deref_mut]
  show (do let sorted ← ssa.atoms.sort_by_name (indices bits) (names bits); _) = _
  simp only [sorted bits, (zeroIds bits).2, (representatives bits).2, pairs, bind_ok, bind_tc_ok]
  show (ssa.atoms.AtomCollector.finish_loop3 (collected bits).1.2.appearances.len
    { slice := (last bits).1 } (representatives bits).1 0#usize (named bits).1.1
    (alloc.vec.Vec.with_capacity U32 (named bits).1.2.len) >>= _) = _
  simp only [(ranked bits).2, bind_tc_ok]

theorem collect_success (bits : System.Platform.numBits = 32) :
    (collected bits).1.1 = .Ok (vec [32#u32], vec [vec []]) := rfl

end BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms.TailCallAtoms32
