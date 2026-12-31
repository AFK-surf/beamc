import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedFixture
import BeamcProofs.Sim.BeamToSsa.LiftTryCallAnalyze

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Lift beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option Elab.async false
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def input : LiftInput := ⟨atomVector.deref, extraAtoms, beamModule, moduleContext, plan.literals.deref⟩

def analyzed : FnLift :=
  { TryCall.analyzed with label_block := vec [ssa.program.NONE, 0#u32, 1#u32, 2#u32,
      ssa.program.NONE, ssa.program.NONE, ssa.program.NONE, ssa.program.NONE] }

namespace CallerEffects

def handled : FnLift := { analyzed with live := vec [] }
def effects : FnLift := { handled with entry_state := vec [] }
def layout : FnLift := { effects with effs := vec [] }

-- Bound the expensive instruction-effects traversal without changing its loop body.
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

private def effectsBody (cursor : alloc.vec.Vec ssa.lift.Eff × Usize) :=
  FnLift.compute_effects_loop.body layout.new_lits layout.lit_base layout.fi.module
    layout.fi.start layout.fi.info_idx layout.fi.end layout.fi.fun_atom layout.fi.arity
    layout.lay layout.bstart layout.bend layout.label_block layout.entry_state layout.live
    layout.blocks layout.val_types layout.ssa_of layout.param_regs layout.regs layout.cur
    layout.hstack input.atoms input.extra input.m input.mc input.lits cursor.1 cursor.2

private def firstEffects : alloc.vec.Vec ssa.lift.Eff :=
  vec (effects.effs.val.take 8) (by simp)

private theorem effects_prefix32 (bits : System.Platform.numBits = 32) :
    runPrefix effectsBody 8 (layout.effs, 0#usize) = ok (.cont (firstEffects, 8#usize)) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem effects_prefix64 (bits : System.Platform.numBits = 64) :
    runPrefix effectsBody 8 (layout.effs, 0#usize) = ok (.cont (firstEffects, 8#usize)) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem effects_tail32 (bits : System.Platform.numBits = 32) :
    loop effectsBody (firstEffects, 8#usize) = ok (.Ok (), effects.effs) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem effects_tail64 (bits : System.Platform.numBits = 64) :
    loop effectsBody (firstEffects, 8#usize) = ok (.Ok (), effects.effs) := by
  conv_lhs => cbv
  finish_lift_reduction

theorem effects_ready :
    FnLift.compute_effects layout input = ok (.Ok (), effects) := by
  have firstRun := System.Platform.numBits_eq.elim effects_prefix32 effects_prefix64
  have restRun := System.Platform.numBits_eq.elim effects_tail32 effects_tail64
  change Std.bind (loop effectsBody (layout.effs, 0#usize)) _ = _
  rw [resume_after_prefix (n := 8), firstRun, bind_ok]
  change Std.bind (loop effectsBody (firstEffects, 8#usize)) _ = _
  rw [restRun, bind_ok]
  rfl

end CallerEffects

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested
