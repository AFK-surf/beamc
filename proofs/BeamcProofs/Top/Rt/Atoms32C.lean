import BeamcProofs.Top.Rt.Atoms32B

/-!
# The lift hop's witness: the atom table (32-bit host)

The collector's stages on `rt.beam`, as for the fixture of `Sim/BeamToSsa/LiftTryCallAtom*.lean`.
-/

namespace BeamcProofs.Top.Rt.Atoms32

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Lift beamc_core BeamcCore.Lift.ssa.program
open BeamcProofs.Sim.BeamToSsa BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms
open BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture (vec)
open BeamcProofs.Top.Rt.Data
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

noncomputable def zeroIds (bits : System.Platform.numBits = 32) :
    Σ' r, alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (collected bits).1.2.appearances.len 0#u32 = ok r :=
  ⟨_, by conv_lhs => cbv⟩

private def runPrefix (body : α → Result (ControlFlow α β)) :
    Nat → α → Result (ControlFlow α β)
  | 0, x => ok (.cont x)
  | n + 1, x => do
    let step ← body x
    match step with
    | .cont next => runPrefix body n next
    | .done value => ok (.done value)

private theorem resume_after_prefix (body : α → Result (ControlFlow α β)) (n : Nat) (x : α) :
    loop body x = (do
      let step ← runPrefix body n x
      match step with
      | .cont next => loop body next
      | .done value => ok value) := by
  induction n generalizing x with
  | zero => simp only [runPrefix, bind_ok]
  | succ n ih =>
    conv_lhs => rw [loop.eq_1]
    simp only [runPrefix, Std.bind_assoc]
    congr 1
    funext step
    cases step with
    | cont next => exact ih next
    | done value => simp only [bind_ok]

private noncomputable def markStep (bits : System.Platform.numBits = 32)
    (cursor : alloc.vec.Vec U32 × Usize) :
    Result (ControlFlow (alloc.vec.Vec U32 × Usize) (alloc.vec.Vec U32)) :=
  ssa.atoms.AtomCollector.finish_loop1.body (collected bits).1.2.appearances
    (collected bits).1.2.appearances.len { slice := (last bits).1 } cursor.1 cursor.2

noncomputable def halfway (bits : System.Platform.numBits = 32) :
    Σ' state, runPrefix (markStep bits) 19 ((zeroIds bits).1, 0#usize) = ok (.cont state) :=
  ⟨_, by conv_lhs => cbv⟩

theorem continue_marking (bits : System.Platform.numBits = 32) :
    ssa.atoms.AtomCollector.finish_loop1 (collected bits).1.2.appearances
      (collected bits).1.2.appearances.len { slice := (last bits).1 } (zeroIds bits).1 0#usize =
    loop (markStep bits) (halfway bits).1 := by
  change loop (markStep bits) ((zeroIds bits).1, 0#usize) = _
  conv_lhs => rw [resume_after_prefix (n := 19)]
  simp only [(halfway bits).2, bind_ok]

noncomputable def representatives (bits : System.Platform.numBits = 32) :
    Σ' r, ssa.atoms.AtomCollector.finish_loop1 (collected bits).1.2.appearances
      (collected bits).1.2.appearances.len { slice := (last bits).1 } (zeroIds bits).1
      0#usize = ok r :=
  ⟨_, by
    rw [continue_marking bits]
    conv_lhs => cbv⟩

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

theorem finished (bits : System.Platform.numBits = 32) :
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

theorem collect_success (bits : System.Platform.numBits = 32) :
    (collected bits).1.1 = .Ok (vec [32#u32], vec [vec []]) := rfl

end BeamcProofs.Top.Rt.Atoms32
