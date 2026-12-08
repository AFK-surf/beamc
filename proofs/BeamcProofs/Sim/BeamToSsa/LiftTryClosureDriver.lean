import BeamcProofs.Sim.BeamToSsa.LiftTryClosureLambda
import BeamcProofs.Sim.BeamToSsa.LiftCfgSim

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private def blockCount (isCaller : Bool) : Usize := if isCaller then 3#usize else 2#usize

private def runScheduled (raises isCaller : Bool) : Result (core.result.Result Unit beamc_core.CompileError × FnLift) :=
  let i := input raises
  FnLift.lift_all_loop2 (scheduled raises isCaller) i.atoms i.extra i.m.name i.m.atoms i.m.exports
    i.m.imports i.m.funs i.m.literals i.m.records i.m.lines i.m.type_chunk i.m.code i.m.max_opcode
    i.m.label_count i.m.function_count i.m.locals i.m.strings i.m.line_files i.m.meta_chunk
    i.m.attr_chunk i.m.cinf_chunk i.m.on_load i.m.nifs i.m.code_format i.mc i.lits (blockCount isCaller) 0#usize

section
attribute [local cbv_opaque] FnLift.lift_all_loop2
private theorem initialize_emission (raises isCaller : Bool) :
    FnLift.lift_all (ready raises isCaller) (input raises) = runScheduled raises isCaller := by
  cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl
end

private theorem emit_step {raises : Bool} {before after : FnLift} {bound i j : Usize} {id : U32}
    (inside : i < bound)
    (row : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) before.ssa_of i = ok id)
    (present : id ≠ ssa.program.NONE)
    (runs : FnLift.lift_block before (input raises) i = ok (.Ok (), after))
    (next : i + 1#usize = ok j) :
    LiftCfgSim.functionBody (input raises) bound (before, i) = ok (.cont (after, j)) := by
  simp only [LiftCfgSim.functionBody, FnLift.lift_all_loop2.body, ite_eq_left inside, row, bind_ok,
    bne_iff_ne, ite_eq_left present]
  change Aeneas.Std.bind (FnLift.lift_block before (input raises) i) _ = _
  rw [runs, bind_ok]
  change Aeneas.Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _
  rw [bind_ok]
  simp only [next, bind_ok]

private theorem first_step (raises isCaller : Bool) :
    LiftCfgSim.functionBody (input raises) (blockCount isCaller) (scheduled raises isCaller, 0#usize) =
      ok (.cont (afterInfo raises isCaller, 1#usize)) := by
  cases isCaller <;> refine emit_step (by decide) (by with_unfolding_all rfl)
    (by with_unfolding_all decide) (emit_info raises _) ?_
  all_goals rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem second_step (raises isCaller : Bool) :
    LiftCfgSim.functionBody (input raises) (blockCount isCaller) (afterInfo raises isCaller, 1#usize) =
      ok (.cont (afterBody raises isCaller, 2#usize)) := by
  cases isCaller
  · refine emit_step (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) (emit_lambda raises) ?_
    rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl
  · refine emit_step (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) (emit_protected raises) ?_
    rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl

private theorem third_step (raises : Bool) :
    LiftCfgSim.functionBody (input raises) 3#usize (afterBody raises true, 2#usize) =
      ok (.cont (emitted raises true, 3#usize)) := by
  refine emit_step (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) (emit_handler raises) ?_
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem done_step (raises isCaller : Bool) :
    LiftCfgSim.functionBody (input raises) (blockCount isCaller) (emitted raises isCaller, blockCount isCaller) =
      ok (.done (.Ok (), emitted raises isCaller)) := by
  simp [LiftCfgSim.functionBody, FnLift.lift_all_loop2.body]

theorem emitted_ok (raises isCaller : Bool) :
    FnLift.lift_all (ready raises isCaller) (input raises) = ok (.Ok (), emitted raises isCaller) := by
  rw [initialize_emission]
  change loop (LiftCfgSim.functionBody (input raises) (blockCount isCaller)) (scheduled raises isCaller, 0#usize) = _
  rw [loop.eq_1, first_step, bind_ok]
  change loop (LiftCfgSim.functionBody (input raises) (blockCount isCaller)) (afterInfo raises isCaller, 1#usize) = _
  rw [loop.eq_1, second_step, bind_ok]
  change loop (LiftCfgSim.functionBody (input raises) (blockCount isCaller)) (afterBody raises isCaller, 2#usize) = _
  cases isCaller
  · change loop (LiftCfgSim.functionBody (input raises) (blockCount false)) (emitted raises false, blockCount false) = _
    rw [loop.eq_1, done_step, bind_ok]
  · change loop (LiftCfgSim.functionBody (input raises) 3#usize) (afterBody raises true, 2#usize) = _
    rw [loop.eq_1, third_step, bind_ok]
    change loop (LiftCfgSim.functionBody (input raises) (blockCount true)) (emitted raises true, blockCount true) = _
    rw [loop.eq_1, done_step, bind_ok]

private theorem compact_caller (raises : Bool) :
    ssa.verify.compact_and_mark_loops_core (emitted raises true).blocks =
      ok (.Ok caller.blocks) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem compact_callee (raises : Bool) :
    ssa.verify.compact_and_mark_loops_core (emitted raises false).blocks =
      ok (.Ok (callee raises).blocks) := by
  cases raises <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

theorem compacted (raises isCaller : Bool) :
    ssa.verify.compact_and_mark_loops_core (emitted raises isCaller).blocks =
      ok (.Ok (function raises isCaller).blocks) := by
  cases isCaller
  · exact compact_callee raises
  · exact compact_caller raises

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure
