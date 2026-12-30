import BeamcProofs.Sim.BeamToSsa.LiftTryCallEvalEmission
import BeamcProofs.Sim.BeamToSsa.LiftCfgSim

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift Eff)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option Elab.async false
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option pp.maxSteps 500

private abbrev emissionBody := LiftCfgSim.functionBody input 3#usize

attribute [local cbv_opaque] FnLift.lift_all_loop2 in
private theorem emission_start :
    FnLift.lift_all analyzed input = loop emissionBody (scheduled, 0#usize) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem next_block {before after : FnLift} {b next : Usize} {id : U32}
    (inside : b < 3#usize)
    (found : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) before.ssa_of b = ok id)
    (active : id ≠ ssa.program.NONE)
    (run : FnLift.lift_block before input b = ok (.Ok (), after))
    (advance : b + 1#usize = ok next) :
    loop emissionBody (before, b) = loop emissionBody (after, next) := by
  conv_lhs => rw [loop.eq_1]
  simp only [emissionBody, LiftCfgSim.functionBody, FnLift.lift_all_loop2.body, ite_eq_left inside,
    found, bind_ok]
  change Std.bind (if id != ssa.program.NONE then _ else _) _ = _
  simp [active, run, advance, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]

theorem all_emit : FnLift.lift_all analyzed input = ok (.Ok (), callerEmitted) := by
  have add (i j : Usize) (jVal : j.val = i.val + (1#usize).val)
      (bound : i.val + (1#usize).val ≤ UScalar.max .Usize) :
      i + 1#usize = ok j := by
    obtain ⟨next, run, val⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
      (UScalar.add_spec (x := i) (y := 1#usize) bound)
    have same : next = j := UScalar.eq_of_val_eq (by simpa only [jVal] using val)
    simpa only [same] using run
  rw [emission_start]
  rw [next_block (id := 1#u32) (next := 1#usize) (by scalar_tac)
    (by with_unfolding_all rfl) (by with_unfolding_all decide) info_emit (add 0#usize 1#usize (by simp) (by scalar_tac))]
  rw [next_block (id := 2#u32) (next := 2#usize) (by scalar_tac)
    (by with_unfolding_all rfl) (by with_unfolding_all decide) body_emit (add 1#usize 2#usize (by simp) (by scalar_tac))]
  rw [next_block (id := 3#u32) (next := 3#usize) (by scalar_tac)
    (by with_unfolding_all rfl) (by with_unfolding_all decide) handler_emit (add 2#usize 3#usize (by simp) (by scalar_tac))]
  have stop : emissionBody (callerEmitted, 3#usize) =
      ok (.done (.Ok (), callerEmitted)) := by
    with_unfolding_all rfl
  conv_lhs => rw [loop.eq_1]
  rw [stop, bind_ok]

def bodyCursor : Nat → FnLift
  | 0 | 1 => beforeBody
  | 2 => saved
  | 3 => protectedFrame
  | 4 => beforeCall
  | 5 => resumeCursor
  | 6 => afterEnd
  | 7 => beforeReturn
  | _ => afterBody

def bodyIndex : Nat → Usize
  | 0 => 3#usize
  | 1 => 4#usize
  | 2 => 5#usize
  | 3 => 6#usize
  | 4 => 7#usize
  | 5 => 8#usize
  | 6 => 9#usize
  | 7 => 10#usize
  | _ => 11#usize

/-- One production dispatch step of the protected body, as reduced by the
block loop. -/
theorem body_block (i : Nat) (inside : i < 8) :
    FnLift.lift_block_loop2.body input.atoms input.extra input.m input.mc input.lits 1#usize
      (bodyCursor i) (bodyIndex i) = ok (.cont (bodyCursor (i + 1), bodyIndex (i + 1))) := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals try omega
  all_goals
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      finish_lift_reduction

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
