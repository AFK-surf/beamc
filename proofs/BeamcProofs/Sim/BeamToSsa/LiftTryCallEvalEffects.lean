import BeamcProofs.Sim.BeamToSsa.LiftTryCallFixture
import BeamcProofs.Sim.BeamToSsa.LiftEchoRows

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift Eff)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option Elab.async false
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option pp.maxSteps 500

def callerInfo : ssa.program.FuncInfo := infos.val[0]

def callerLabels : alloc.vec.Vec U32 := vec (List.replicate 6 ssa.program.NONE)

/-- The state `LiftFunction.initialState` builds for the caller. -/
def callerInitial : FnLift :=
  { new_lits := alloc.vec.Vec.new _, lit_base := UScalar.cast .U32 (Slice.len input.lits), fi := callerInfo,
    lay := ⟨0#u32, 0#u32, 0#u32⟩, bstart := alloc.vec.Vec.new _, bend := alloc.vec.Vec.new _,
    label_block := callerLabels, effs := alloc.vec.Vec.new _, entry_state := alloc.vec.Vec.new _,
    live := alloc.vec.Vec.new _, blocks := alloc.vec.Vec.new _, val_types := alloc.vec.Vec.new _,
    ssa_of := alloc.vec.Vec.new _, param_regs := alloc.vec.Vec.new _, regs := alloc.vec.Vec.new _,
    cur := none, hstack := alloc.vec.Vec.new _ }

def callerSplit : FnLift :=
  let noBlock := ssa.program.NONE
  { callerInitial with
    lit_base := 0#u32
    bstart := vec [0#usize, 2#usize, 11#usize]
    bend := vec [2#usize, 11#usize, 16#usize]
    label_block := vec [noBlock, 0#u32, 1#u32, 2#u32, noBlock, noBlock] }

def callerLayout : FnLift := { callerSplit with lay := ⟨3#u32, 2#u32, 0#u32⟩ }

def tryRow : U32 × U32 × Bool := (1#u32, 3#u32, false)

def commonEffects : List Eff :=
  [echoEffect, { echoEffect with terminator := true }, echoEffect,
    { echoEffect with kill_y := true },
    { echoEffect with uses := vec [0#u32], defs := vec [3#u32] },
    { echoEffect with defs := vec [4#u32], push := some tryRow },
    { echoEffect with defs := vec [0#u32] },
    { echoEffect with uses := vec [0#u32], defs := vec [0#u32], kill_x := true, raises := true },
    { echoEffect with kills := vec [4#u32], pop := some 1#u32 }]

def restoreEffect : Eff := { echoEffect with uses := vec [3#u32], defs := vec [0#u32] }
def resetEffect : Eff := { echoEffect with kill_y := true }
def returnEffect : Eff := { echoEffect with uses := vec [0#u32], terminator := true }

def caseEffect : Eff :=
  { echoEffect with
    defs := vec [0#u32, 1#u32, 2#u32]
    kills := vec [4#u32]
    kill_x := true
    pop := some 1#u32 }

def callerEffects : FnLift :=
  { callerLayout with
    effs := vec (commonEffects ++
      [resetEffect, returnEffect, echoEffect, caseEffect, restoreEffect, resetEffect, returnEffect]) (by
        change 16 ≤ Usize.max
        scalar_tac) }

def callerHandlers : FnLift :=
  { callerEffects with entry_state := vec [some (vec []), some (vec []), some (vec [tryRow])] }

def analyzed : FnLift := { callerHandlers with live := vec [0#u64, 1#u64, 8#u64] }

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
  FnLift.compute_effects_loop.body callerLayout.new_lits callerLayout.lit_base callerLayout.fi.module
    callerLayout.fi.start callerLayout.fi.info_idx callerLayout.fi.end callerLayout.fi.fun_atom callerLayout.fi.arity
    callerLayout.lay callerLayout.bstart callerLayout.bend callerLayout.label_block callerLayout.entry_state callerLayout.live
    callerLayout.blocks callerLayout.val_types callerLayout.ssa_of callerLayout.param_regs callerLayout.regs callerLayout.cur
    callerLayout.hstack input.atoms input.extra input.m input.mc input.lits cursor.1 cursor.2

private def firstEffects : alloc.vec.Vec ssa.lift.Eff :=
  vec (callerEffects.effs.val.take 8) (by simp)

private theorem effects_prefix32 (bits : System.Platform.numBits = 32) :
    runPrefix effectsBody 8 (callerLayout.effs, 0#usize) = ok (.cont (firstEffects, 8#usize)) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem effects_prefix64 (bits : System.Platform.numBits = 64) :
    runPrefix effectsBody 8 (callerLayout.effs, 0#usize) = ok (.cont (firstEffects, 8#usize)) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem effects_tail32 (bits : System.Platform.numBits = 32) :
    loop effectsBody (firstEffects, 8#usize) = ok (.Ok (), callerEffects.effs) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem effects_tail64 (bits : System.Platform.numBits = 64) :
    loop effectsBody (firstEffects, 8#usize) = ok (.Ok (), callerEffects.effs) := by
  conv_lhs => cbv
  finish_lift_reduction

theorem caller_effects :
    FnLift.compute_effects callerLayout input = ok (.Ok (), callerEffects) := by
  have firstRun := System.Platform.numBits_eq.elim effects_prefix32 effects_prefix64
  have restRun := System.Platform.numBits_eq.elim effects_tail32 effects_tail64
  change Std.bind (loop effectsBody (callerLayout.effs, 0#usize)) _ = _
  rw [resume_after_prefix (n := 8), firstRun, bind_ok]
  change Std.bind (loop effectsBody (firstEffects, 8#usize)) _ = _
  rw [restRun, bind_ok]
  rfl



end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
