import BeamcProofs.Top.Rt.States
import BeamcProofs.Sim.BeamToSsa.LiftFixtureCompilation
import BeamcProofs.Sim.BeamToSsa.LiftCfgSim

/-!
# The lift hop's witness: running a function lift in parts

The loops of the function lifter, cut so that each part fits one kernel evaluation.
-/

namespace BeamcProofs.Top.Rt.Run

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture (vec)
open BeamcProofs.Top.Rt BeamcProofs.Top.Rt.Data BeamcProofs.Top.Rt.States
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option Elab.async false
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option pp.maxSteps 500

/-- `n` turns of a loop body. -/
def runPrefix {α β : Type} (body : α → Result (ControlFlow α β)) : Nat → α → Result (ControlFlow α β)
  | 0, x => ok (.cont x)
  | n + 1, x => do
    let step ← body x
    match step with
    | .cont next => runPrefix body n next
    | .done value => ok (.done value)

/-- A loop is its first `n` turns, then the loop. -/
theorem resume_after_prefix {α β : Type} (body : α → Result (ControlFlow α β)) (n : Nat) (x : α) :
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

theorem loop_after_prefix {α β : Type} {body : α → Result (ControlFlow α β)} (n : Nat) {x y : α}
    (run : runPrefix body n x = ok (.cont y)) : loop body x = loop body y := by
  rw [resume_after_prefix (n := n), run, bind_ok]

/-- The body of the loop of `compute_effects` on the state `l`. -/
def effectsBody (l : FnLift) (cursor : alloc.vec.Vec ssa.lift.Eff × Usize) :=
  FnLift.compute_effects_loop.body l.new_lits l.lit_base l.fi.module l.fi.start l.fi.info_idx l.fi.end
    l.fi.fun_atom l.fi.arity l.lay l.bstart l.bend l.label_block l.entry_state l.live l.blocks l.val_types l.ssa_of l.param_regs
    l.regs l.cur l.hstack input.atoms input.extra input.m input.mc input.lits cursor.1 cursor.2

theorem effects_of_loop {l : FnLift} {effs : alloc.vec.Vec ssa.lift.Eff}
    (run : loop (effectsBody l) (l.effs, l.fi.start) = ok (.Ok (), effs)) :
    FnLift.compute_effects l input = ok (.Ok (), { l with effs := effs }) := by
  change Std.bind (loop (effectsBody l) (l.effs, l.fi.start)) _ = _
  rw [run, bind_ok]
  rfl

/-- One block of the block loop. -/
theorem next_block {n : Usize} {before after : FnLift} {b next : Usize} {id : U32} (inside : b < n)
    (found : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) before.ssa_of b = ok id)
    (active : id ≠ ssa.program.NONE) (run : FnLift.lift_block before input b = ok (.Ok (), after))
    (advance : b + 1#usize = ok next) :
    loop (LiftCfgSim.functionBody input n) (before, b) = loop (LiftCfgSim.functionBody input n) (after, next) := by
  conv_lhs => rw [loop.eq_1]
  simp only [LiftCfgSim.functionBody, FnLift.lift_all_loop2.body, ite_eq_left inside, found, bind_ok]
  change Std.bind (if id != ssa.program.NONE then _ else _) _ = _
  simp [active, run, advance, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]

theorem blocks_done {n : Usize} {last : FnLift} :
    loop (LiftCfgSim.functionBody input n) (last, n) = ok (.Ok (), last) := by
  rw [loop.eq_1]
  simp [LiftCfgSim.functionBody, FnLift.lift_all_loop2.body]

theorem add_one {i j : Usize} (next : j.val = i.val + 1) : i + 1#usize = ok j := by
  obtain ⟨k, run, val⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  have same : k = j := UScalar.eq_of_val_eq (by rw [val, next]; simp)
  rw [run, same]

private theorem labels_made32 (bits : System.Platform.numBits = 32) :
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (UScalar.cast .Usize input.m.label_count) ssa.program.NONE = ok labels := by
  check_fixture_stage

private theorem labels_made64 (bits : System.Platform.numBits = 64) :
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (UScalar.cast .Usize input.m.label_count) ssa.program.NONE = ok labels := by
  check_fixture_stage

theorem labels_made :
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (UScalar.cast .Usize input.m.label_count) ssa.program.NONE = ok labels :=
  System.Platform.numBits_eq.elim labels_made32 labels_made64

end BeamcProofs.Top.Rt.Run
