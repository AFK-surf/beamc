import BeamcProofs.Sim.BeamToSsa.LiftMarkerReceiveEmissionScan
import BeamcProofs.Sim.BeamToSsa.LiftMarkerReceiveLiveness
import BeamcProofs.Sim.BeamToSsa.LiftCfgSim

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MarkerReceive

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private def runScheduled : Result (core.result.Result Unit beamc_core.CompileError × FnLift) :=
  FnLift.lift_all_loop2 scheduled input.atoms input.extra input.m.name input.m.atoms input.m.exports
    input.m.imports input.m.funs input.m.literals input.m.records input.m.lines input.m.type_chunk
    input.m.code input.m.max_opcode input.m.label_count input.m.function_count input.m.locals
    input.m.strings input.m.line_files input.m.meta_chunk input.m.attr_chunk input.m.cinf_chunk
    input.m.on_load input.m.nifs input.m.code_format input.mc input.lits 5#usize 0#usize

section
attribute [local cbv_opaque] FnLift.lift_all_loop2
private theorem initialize_emit : FnLift.lift_all ready input = runScheduled := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl
end

private theorem emit_step {before after : FnLift} {i j : Usize} {id : U32}
    (inside : i < 5#usize)
    (row : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) before.ssa_of i = ok id)
    (present : id ≠ ssa.program.NONE)
    (runs : FnLift.lift_block before input i = ok (.Ok (), after))
    (next : i + 1#usize = ok j) :
    LiftCfgSim.functionBody input 5#usize (before, i) = ok (.cont (after, j)) := by
  simp only [LiftCfgSim.functionBody, FnLift.lift_all_loop2.body, ite_eq_left inside, row, bind_ok,
    bne_iff_ne, ite_eq_left present]
  change Aeneas.Std.bind (FnLift.lift_block before input i) _ = _
  rw [runs, bind_ok]
  change Aeneas.Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _
  rw [bind_ok]
  simp only [next, bind_ok]

private theorem run_blocks : runScheduled = ok (.Ok (), emitted) := by
  change loop (LiftCfgSim.functionBody input 5#usize) (scheduled, 0#usize) = _
  have row0 : LiftCfgSim.functionBody input 5#usize (scheduled, 0#usize) =
      ok (.cont (afterInfo, 1#usize)) := by
    refine emit_step (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) emit_info ?_
    rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl
  have row1 : LiftCfgSim.functionBody input 5#usize (afterInfo, 1#usize) =
      ok (.cont (afterMark, 2#usize)) := by
    refine emit_step (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) emit_mark ?_
    rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl
  have row2 : LiftCfgSim.functionBody input 5#usize (afterMark, 2#usize) =
      ok (.cont (afterMatch, 3#usize)) := by
    refine emit_step (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) emit_match ?_
    rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl
  have row3 : LiftCfgSim.functionBody input 5#usize (afterMatch, 3#usize) =
      ok (.cont (afterSkip, 4#usize)) := by
    refine emit_step (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) emit_skip ?_
    rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl
  have row4 : LiftCfgSim.functionBody input 5#usize (afterSkip, 4#usize) =
      ok (.cont (emitted, 5#usize)) := by
    refine emit_step (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) emit_wait ?_
    rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl
  have done : LiftCfgSim.functionBody input 5#usize (emitted, 5#usize) = ok (.done (.Ok (), emitted)) := by
    simp [LiftCfgSim.functionBody, FnLift.lift_all_loop2.body]
  rw [loop.eq_1, row0, bind_ok]
  change loop (LiftCfgSim.functionBody input 5#usize) (afterInfo, 1#usize) = _
  rw [loop.eq_1, row1, bind_ok]
  change loop (LiftCfgSim.functionBody input 5#usize) (afterMark, 2#usize) = _
  rw [loop.eq_1, row2, bind_ok]
  change loop (LiftCfgSim.functionBody input 5#usize) (afterMatch, 3#usize) = _
  rw [loop.eq_1, row3, bind_ok]
  change loop (LiftCfgSim.functionBody input 5#usize) (afterSkip, 4#usize) = _
  rw [loop.eq_1, row4, bind_ok]
  change loop (LiftCfgSim.functionBody input 5#usize) (emitted, 5#usize) = _
  rw [loop.eq_1, done, bind_ok]

theorem emitted_ok : FnLift.lift_all ready input = ok (.Ok (), emitted) :=
  initialize_emit.trans run_blocks

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MarkerReceive
