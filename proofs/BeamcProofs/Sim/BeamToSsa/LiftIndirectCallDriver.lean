import BeamcProofs.Sim.BeamToSsa.LiftIndirectCallEmission
import BeamcProofs.Sim.BeamToSsa.LiftCfgSim

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.IndirectCall

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private def runScheduled (isCaller : Bool) : Result (core.result.Result Unit beamc_core.CompileError × FnLift) :=
  FnLift.lift_all_loop2 (scheduled isCaller) input.atoms input.extra input.m.name input.m.atoms input.m.exports
    input.m.imports input.m.funs input.m.literals input.m.records input.m.lines input.m.type_chunk
    input.m.code input.m.max_opcode input.m.label_count input.m.function_count input.m.locals
    input.m.strings input.m.line_files input.m.meta_chunk input.m.attr_chunk input.m.cinf_chunk
    input.m.on_load input.m.nifs input.m.code_format input.mc input.lits (blockCount isCaller) 0#usize

section
attribute [local cbv_opaque] FnLift.lift_all_loop2
private theorem initialize_emission (isCaller : Bool) : FnLift.lift_all (ready isCaller) input = runScheduled isCaller := by
  cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl
end

private theorem emit_step {before after : FnLift} {count i j : Usize} {id : U32}
    (inside : i < count)
    (row : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) before.ssa_of i = ok id)
    (present : id ≠ ssa.program.NONE)
    (runs : FnLift.lift_block before input i = ok (.Ok (), after))
    (next : i + 1#usize = ok j) :
    LiftCfgSim.functionBody input count (before, i) = ok (.cont (after, j)) := by
  simp only [LiftCfgSim.functionBody, FnLift.lift_all_loop2.body, ite_eq_left inside, row, bind_ok,
    bne_iff_ne, ite_eq_left present]
  change Aeneas.Std.bind (FnLift.lift_block before input i) _ = _
  rw [runs, bind_ok]
  change Aeneas.Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _
  rw [bind_ok]
  simp only [next, bind_ok]

private theorem run_callee : runScheduled false = ok (.Ok (), emitted false) := by
  change loop (LiftCfgSim.functionBody input 2#usize) (scheduled false, 0#usize) = _
  have first : LiftCfgSim.functionBody input 2#usize (scheduled false, 0#usize) =
      ok (.cont (afterInfo false, 1#usize)) := by
    refine emit_step (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) (emit_info false) ?_
    rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl
  have second : LiftCfgSim.functionBody input 2#usize (afterInfo false, 1#usize) =
      ok (.cont (emitted false, 2#usize)) := by
    refine emit_step (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) (emit_callee) ?_
    rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl
  have done : LiftCfgSim.functionBody input 2#usize (emitted false, 2#usize) =
      ok (.done (.Ok (), emitted false)) := by
    simp [LiftCfgSim.functionBody, FnLift.lift_all_loop2.body]
  rw [loop.eq_1, first, bind_ok]
  change loop (LiftCfgSim.functionBody input 2#usize) (afterInfo false, 1#usize) = _
  rw [loop.eq_1, second, bind_ok]
  change loop (LiftCfgSim.functionBody input 2#usize) (emitted false, 2#usize) = _
  rw [loop.eq_1, done, bind_ok]

private theorem run_caller : runScheduled true = ok (.Ok (), emitted true) := by
  have row0 : LiftCfgSim.functionBody input 4#usize ((scheduled true), 0#usize) =
      ok (.cont ((afterInfo true), 1#usize)) := by
    refine emit_step (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) (emit_info true) ?_
    rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl
  have row1 : LiftCfgSim.functionBody input 4#usize ((afterInfo true), 1#usize) =
      ok (.cont (afterChoice, 2#usize)) := by
    refine emit_step (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) (emit_choice) ?_
    rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl
  have row2 : LiftCfgSim.functionBody input 4#usize (afterChoice, 2#usize) =
      ok (.cont (afterSupplied, 3#usize)) := by
    refine emit_step (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) (emit_supplied) ?_
    rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl
  have row3 : LiftCfgSim.functionBody input 4#usize (afterSupplied, 3#usize) =
      ok (.cont ((emitted true), 4#usize)) := by
    refine emit_step (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) (emit_invoke) ?_
    rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl
  have done : LiftCfgSim.functionBody input 4#usize (emitted true, 4#usize) =
      ok (.done (.Ok (), emitted true)) := by
    simp [LiftCfgSim.functionBody, FnLift.lift_all_loop2.body]
  change loop (LiftCfgSim.functionBody input 4#usize) ((scheduled true), 0#usize) = _
  rw [loop.eq_1, row0, bind_ok]
  change loop (LiftCfgSim.functionBody input 4#usize) ((afterInfo true), 1#usize) = _
  rw [loop.eq_1, row1, bind_ok]
  change loop (LiftCfgSim.functionBody input 4#usize) (afterChoice, 2#usize) = _
  rw [loop.eq_1, row2, bind_ok]
  change loop (LiftCfgSim.functionBody input 4#usize) (afterSupplied, 3#usize) = _
  rw [loop.eq_1, row3, bind_ok]
  change loop (LiftCfgSim.functionBody input 4#usize) (emitted true, 4#usize) = _
  rw [loop.eq_1, done, bind_ok]

theorem emitted_ok (isCaller : Bool) : FnLift.lift_all (ready isCaller) input = ok (.Ok (), emitted isCaller) := by
  cases isCaller
  · exact (initialize_emission false).trans run_callee
  · exact (initialize_emission true).trans run_caller

theorem compacted (isCaller : Bool) :
    ssa.verify.compact_and_mark_loops_core (emitted isCaller).blocks = ok (.Ok (function isCaller).blocks) := by
  cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.IndirectCall
