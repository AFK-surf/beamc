import BeamcProofs.Sim.BeamToSsa.LiftSelectApplyEmission
import BeamcProofs.Sim.BeamToSsa.LiftCfgSim

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.SelectApply

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private def blockCount (isCaller : Bool) : Usize := if isCaller then 5#usize else 2#usize

private def runScheduled (isCaller : Bool) : Result (core.result.Result Unit beamc_core.CompileError × FnLift) :=
  let i := input
  FnLift.lift_all_loop2 (scheduled isCaller) i.atoms i.extra i.m.name i.m.atoms i.m.exports
    i.m.imports i.m.funs i.m.literals i.m.records i.m.lines i.m.type_chunk i.m.code i.m.max_opcode
    i.m.label_count i.m.function_count i.m.locals i.m.strings i.m.line_files i.m.meta_chunk
    i.m.attr_chunk i.m.cinf_chunk i.m.on_load i.m.nifs i.m.code_format i.mc i.lits (blockCount isCaller) 0#usize

section
attribute [local cbv_opaque] FnLift.lift_all_loop2
private theorem initialize_caller32 (bits : System.Platform.numBits = 32) :
    FnLift.lift_all (ready true) input = runScheduled true := by
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem initialize_caller64 (bits : System.Platform.numBits = 64) :
    FnLift.lift_all (ready true) input = runScheduled true := by
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem initialize_callee : FnLift.lift_all (ready false) input = runScheduled false := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem initialize_emission (isCaller : Bool) :
    FnLift.lift_all (ready isCaller) input = runScheduled isCaller := by
  cases isCaller
  · exact initialize_callee
  · rcases System.Platform.numBits_eq with bits | bits
    · exact initialize_caller32 bits
    · exact initialize_caller64 bits
end

private theorem emit_step {before after : FnLift} {bound i j : Usize} {id : U32}
    (inside : i < bound)
    (row : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) before.ssa_of i = ok id)
    (present : id ≠ ssa.program.NONE)
    (runs : FnLift.lift_block before input i = ok (.Ok (), after))
    (next : i + 1#usize = ok j) :
    LiftCfgSim.functionBody input bound (before, i) = ok (.cont (after, j)) := by
  simp only [LiftCfgSim.functionBody, FnLift.lift_all_loop2.body, ite_eq_left inside, row, bind_ok,
    bne_iff_ne, ite_eq_left present]
  change Aeneas.Std.bind (FnLift.lift_block before input i) _ = _
  rw [runs, bind_ok]
  change Aeneas.Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _
  rw [bind_ok]
  simp only [next, bind_ok]

private theorem enterCaller :
    LiftCfgSim.functionBody input (blockCount true) (scheduled true, 0#usize) =
      ok (.cont (afterInfo true, 1#usize)) := by
  refine emit_step (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) (emit_info true) ?_
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem enterCallee :
    LiftCfgSim.functionBody input (blockCount false) (scheduled false, 0#usize) =
      ok (.cont (afterInfo false, 1#usize)) := by
  refine emit_step (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) (emit_info false) ?_
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem selectBlock :
    LiftCfgSim.functionBody input (blockCount true) (afterInfo true, 1#usize) =
      ok (.cont (afterDispatch, 2#usize)) := by
  refine emit_step (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) (emit_dispatch) ?_
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem firstBlock :
    LiftCfgSim.functionBody input (blockCount true) (afterDispatch, 2#usize) =
      ok (.cont (afterFirst, 3#usize)) := by
  refine emit_step (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) (emit_first) ?_
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem secondBlock :
    LiftCfgSim.functionBody input (blockCount true) (afterFirst, 3#usize) =
      ok (.cont (afterSecond, 4#usize)) := by
  refine emit_step (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) (emit_second) ?_
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem defaultBlock :
    LiftCfgSim.functionBody input (blockCount true) (afterSecond, 4#usize) =
      ok (.cont (emitted true, 5#usize)) := by
  refine emit_step (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) (emit_default) ?_
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem returnBlock :
    LiftCfgSim.functionBody input (blockCount false) (afterInfo false, 1#usize) =
      ok (.cont (emitted false, 2#usize)) := by
  refine emit_step (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) (emit_callee) ?_
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem done_step (isCaller : Bool) :
    LiftCfgSim.functionBody input (blockCount isCaller) (emitted isCaller, blockCount isCaller) =
      ok (.done (.Ok (), emitted isCaller)) := by
  simp [LiftCfgSim.functionBody, FnLift.lift_all_loop2.body]

theorem emitted_ok (isCaller : Bool) : FnLift.lift_all (ready isCaller) input = ok (.Ok (), emitted isCaller) := by
  rw [initialize_emission]
  cases isCaller
  · change loop (LiftCfgSim.functionBody input (blockCount false)) (scheduled false, 0#usize) = _
    rw [loop.eq_1, enterCallee, bind_ok]
    change loop (LiftCfgSim.functionBody input (blockCount false)) (afterInfo false, 1#usize) = _
    rw [loop.eq_1, returnBlock, bind_ok]
    change loop (LiftCfgSim.functionBody input (blockCount false)) (emitted false, blockCount false) = _
    rw [loop.eq_1, done_step, bind_ok]
  · change loop (LiftCfgSim.functionBody input (blockCount true)) (scheduled true, 0#usize) = _
    rw [loop.eq_1, enterCaller, bind_ok]
    change loop (LiftCfgSim.functionBody input (blockCount true)) (afterInfo true, 1#usize) = _
    rw [loop.eq_1, selectBlock, bind_ok]
    change loop (LiftCfgSim.functionBody input (blockCount true)) (afterDispatch, 2#usize) = _
    rw [loop.eq_1, firstBlock, bind_ok]
    change loop (LiftCfgSim.functionBody input (blockCount true)) (afterFirst, 3#usize) = _
    rw [loop.eq_1, secondBlock, bind_ok]
    change loop (LiftCfgSim.functionBody input (blockCount true)) (afterSecond, 4#usize) = _
    rw [loop.eq_1, defaultBlock, bind_ok]
    change loop (LiftCfgSim.functionBody input (blockCount true)) (emitted true, blockCount true) = _
    rw [loop.eq_1, done_step, bind_ok]

private theorem compact_caller :
    ssa.verify.compact_and_mark_loops_core (emitted true).blocks = ok (.Ok caller.blocks) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem compact_callee :
    ssa.verify.compact_and_mark_loops_core (emitted false).blocks = ok (.Ok TailCall.callee.blocks) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

theorem compacted (isCaller : Bool) :
    ssa.verify.compact_and_mark_loops_core (emitted isCaller).blocks = ok (.Ok (function isCaller).blocks) := by
  cases isCaller
  · exact compact_callee
  · exact compact_caller

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.SelectApply
