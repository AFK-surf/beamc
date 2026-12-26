import BeamcProofs.Top.Rt.Atoms64B

/-!
# The lift hop's witness: the atom table (64-bit host)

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

noncomputable def zeroIds (bits : System.Platform.numBits = 64) :
    Σ' r, alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (collected bits).1.2.appearances.len 0#u32 = ok r :=
  ⟨_, by conv_lhs => cbv⟩

noncomputable def representatives (bits : System.Platform.numBits = 64) :
    Σ' r, ssa.atoms.AtomCollector.finish_loop1 (collected bits).1.2.appearances
      (collected bits).1.2.appearances.len { slice := (last bits).1 } (zeroIds bits).1
      0#usize = ok r :=
  ⟨_, by conv_lhs => cbv⟩

noncomputable def named (bits : System.Platform.numBits = 64) :
    Σ' r, ssa.atoms.AtomCollector.finish_loop2 (collected bits).1.2.appearances
      (collected bits).1.2.appearances.len 0#usize (representatives bits).1 (zeroIds bits).1
      (alloc.vec.Vec.new String) = ok r :=
  ⟨_, by conv_lhs => cbv⟩

noncomputable def ranked (bits : System.Platform.numBits = 64) :
    Σ' r, ssa.atoms.AtomCollector.finish_loop3 (collected bits).1.2.appearances.len
      { slice := (last bits).1 } (representatives bits).1 0#usize (named bits).1.1
      (alloc.vec.Vec.with_capacity U32 (named bits).1.2.len) = ok r :=
  ⟨_, by conv_lhs => cbv⟩

theorem finished (bits : System.Platform.numBits = 64) :
    ssa.atoms.AtomCollector.finish (collected bits).1.2 = ok plan.ctx.atoms := by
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
  with_unfolding_all rfl

theorem collect_success (bits : System.Platform.numBits = 64) :
    (collected bits).1.1 = .Ok (vec [32#u32], vec [vec []]) := rfl

end BeamcProofs.Top.Rt.Atoms64
