import BeamcProofs.Sim.BeamToSsa.LiftExceptionClassesAnalysis

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ExceptionClasses

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift Eff)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

def handlerRow : U32 × U32 × Bool := (0#u32, 3#u32, false)

private def ret : Eff := { echoEffect with uses := vec [0#u32], terminator := true }
private def frame : Eff := { echoEffect with kill_y := true }
private def leave : Eff := { echoEffect with kills := vec [4#u32], pop := some 0#u32 }
private def land : Eff := { leave with defs := vec [0#u32, 1#u32, 2#u32], kill_x := true }
private def move (src dest : U32) : Eff := { echoEffect with uses := vec [src], defs := vec [dest] }

private def rows : List Eff :=
  [echoEffect, { echoEffect with terminator := true }, echoEffect, frame,
   move 3#u32 5#u32, { echoEffect with defs := vec [4#u32], push := some handlerRow },
   { echoEffect with uses := vec [0#u32, 1#u32, 2#u32], defs := vec [0#u32], raises := true },
   leave, move 1#u32 0#u32, frame, ret, echoEffect, land,
   { echoEffect with uses := vec [0#u32, 5#u32], edges := vec [4#u32] },
   { echoEffect with uses := vec [0#u32, 1#u32, 2#u32], defs := vec [5#u32] },
   move 2#u32 0#u32, { move 0#u32 0#u32 with kill_x := true },
   { echoEffect with uses := vec [5#u32, 0#u32], defs := vec [0#u32] }, frame, ret,
   echoEffect, { echoEffect with uses := vec [2#u32, 1#u32], raises := true, terminator := true }]

private theorem rowsFit : rows.length ≤ Usize.max := by
  change 22 ≤ Usize.max
  scalar_tac

def effects : FnLift := { layout with effs := vec rows rowsFit }

abbrev Cursor := alloc.vec.Vec Eff × Usize
abbrev EffectResult := core.result.Result Unit beamc_core.CompileError × alloc.vec.Vec Eff

def effectStep : Cursor → Result (ControlFlow Cursor EffectResult)
  | (past, index) =>
    let s := layout
    FnLift.compute_effects_loop.body s.new_lits s.lit_base s.fi.module s.fi.start s.fi.info_idx s.fi.end
      s.fi.fun_atom s.fi.arity s.lay s.bstart s.bend s.label_block s.entry_state s.live s.blocks
      s.val_types s.ssa_of s.param_regs s.regs s.cur s.hstack input.atoms input.extra input.m input.mc input.lits
      past index

/-- Evaluate a bounded prefix of the extracted effect-table loop. -/
def advance : Nat → Cursor → Result (Option Cursor)
  | 0, cursor => ok (some cursor)
  | n + 1, cursor => do
    let result ← effectStep cursor
    match result with
    | .cont next => advance n next
    | .done _ => ok none

theorem loop_after {n : Nat} {before after : Cursor}
    (steps : advance n before = ok (some after)) : loop effectStep before = loop effectStep after := by
  induction n generalizing before with
  | zero =>
    have same := Option.some.inj (Result.ok_injective steps)
    rw [same]
  | succ n ih =>
    rw [advance] at steps
    obtain ⟨result, head, tail⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp steps
    cases result with
    | done output => cases Result.ok_injective tail
    | cont next =>
      rw [loop.eq_1, head, bind_ok]
      exact ih tail

def atIndex (i : Usize) : Cursor :=
  (vec (rows.take i.val) (Nat.le_trans (by rw [List.length_take]; exact Nat.min_le_right _ _) rowsFit), i)

theorem effects_0_6 :
    advance 6 (atIndex 0#usize) = ok (some (atIndex 6#usize)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem effects_6_12 :
    advance 6 (atIndex 6#usize) = ok (some (atIndex 12#usize)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ExceptionClasses
