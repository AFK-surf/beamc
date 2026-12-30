import BeamcProofs.Sim.BeamToSsa.LiftCatchArityLanding
import BeamcProofs.Sim.BeamToSsa.LiftCfgSim

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchArity
open Aeneas Aeneas.Std Result beamc_core BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation
set_option Elab.async false
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option pp.maxSteps 500

private def runScheduled : Result (core.result.Result Unit beamc_core.CompileError × FnLift) :=
  FnLift.lift_all_loop2 scheduled input.atoms input.extra input.m.name input.m.atoms input.m.exports
    input.m.imports input.m.funs input.m.literals input.m.records input.m.lines input.m.type_chunk
    input.m.code input.m.max_opcode input.m.label_count input.m.function_count input.m.locals
    input.m.strings input.m.line_files input.m.meta_chunk input.m.attr_chunk input.m.cinf_chunk
    input.m.on_load input.m.nifs input.m.code_format input.mc input.lits 6#usize 0#usize

section
attribute [local cbv_opaque] FnLift.lift_all_loop2
private theorem initialize32 (bits : System.Platform.numBits = 32) :
    FnLift.lift_all ready input = runScheduled := by
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem initialize64 (bits : System.Platform.numBits = 64) :
    FnLift.lift_all ready input = runScheduled := by
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem initialize_emit : FnLift.lift_all ready input = runScheduled :=
  System.Platform.numBits_eq.elim initialize32 initialize64
end

private theorem emit_step {before after : FnLift} {i j : Usize} {id : U32}
    (inside : i < 6#usize)
    (row : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) before.ssa_of i = ok id)
    (present : id ≠ ssa.program.NONE)
    (runs : FnLift.lift_block before input i = ok (.Ok (), after))
    (next : i + 1#usize = ok j) :
    LiftCfgSim.functionBody input 6#usize (before, i) = ok (.cont (after, j)) := by
  simp only [LiftCfgSim.functionBody, FnLift.lift_all_loop2.body, ite_eq_left inside, row, bind_ok,
    bne_iff_ne, ite_eq_left present]
  change Aeneas.Std.bind (FnLift.lift_block before input i) _ = _
  rw [runs, bind_ok]
  change Aeneas.Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _
  rw [bind_ok]
  simp only [next, bind_ok]

private theorem run_blocks : runScheduled = ok (.Ok (), emitted) := by
  have row0 := emit_step (i := 0#usize) (j := 1#usize) (id := 1#u32)
    (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) emit_info (by
      rcases System.Platform.numBits_eq with bits | bits <;> (conv_lhs => cbv) <;> rfl)
  have row1 := emit_step (i := 1#usize) (j := 2#usize) (id := 2#u32)
    (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) emit_dispatch (by
      rcases System.Platform.numBits_eq with bits | bits <;> (conv_lhs => cbv) <;> rfl)
  have row2 := emit_step (i := 2#usize) (j := 3#usize) (id := 3#u32)
    (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) emit_first (by
      rcases System.Platform.numBits_eq with bits | bits <;> (conv_lhs => cbv) <;> rfl)
  have row3 := emit_step (i := 3#usize) (j := 4#usize) (id := 4#u32)
    (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) emit_second (by
      rcases System.Platform.numBits_eq with bits | bits <;> (conv_lhs => cbv) <;> rfl)
  have row4 := emit_step (i := 4#usize) (j := 5#usize) (id := 5#u32)
    (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) emit_badmatch (by
      rcases System.Platform.numBits_eq with bits | bits <;> (conv_lhs => cbv) <;> rfl)
  have row5 := emit_step (i := 5#usize) (j := 6#usize) (id := 6#u32)
    (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) emit_end (by
      rcases System.Platform.numBits_eq with bits | bits <;> (conv_lhs => cbv) <;> rfl)
  have done : LiftCfgSim.functionBody input 6#usize (emitted, 6#usize) = ok (.done (.Ok (), emitted)) := by
    simp [LiftCfgSim.functionBody, FnLift.lift_all_loop2.body]
  change loop (LiftCfgSim.functionBody input 6#usize) (scheduled, 0#usize) = _
  rw [loop.eq_1, row0, bind_ok]
  change loop (LiftCfgSim.functionBody input 6#usize) (afterInfo, 1#usize) = _
  rw [loop.eq_1, row1, bind_ok]
  change loop (LiftCfgSim.functionBody input 6#usize) (afterDispatch, 2#usize) = _
  rw [loop.eq_1, row2, bind_ok]
  change loop (LiftCfgSim.functionBody input 6#usize) (afterFirst, 3#usize) = _
  rw [loop.eq_1, row3, bind_ok]
  change loop (LiftCfgSim.functionBody input 6#usize) (afterSecond, 4#usize) = _
  rw [loop.eq_1, row4, bind_ok]
  change loop (LiftCfgSim.functionBody input 6#usize) (afterRaise, 5#usize) = _
  rw [loop.eq_1, row5, bind_ok]
  change loop (LiftCfgSim.functionBody input 6#usize) (emitted, 6#usize) = _
  rw [loop.eq_1, done, bind_ok]

theorem emitted_ok : FnLift.lift_all ready input = ok (.Ok (), emitted) :=
  initialize_emit.trans run_blocks

theorem compacted : ssa.verify.compact_and_mark_loops_core emitted.blocks = ok (.Ok function.blocks) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchArity
