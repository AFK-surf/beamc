import BeamcProofs.Sim.BeamToSsa.LiftCatchLandingEmission
import BeamcProofs.Sim.BeamToSsa.LiftCfgSim

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchExample
open Aeneas Aeneas.Std Result beamc_core BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option pp.maxSteps 500

private def runScheduled : Result (core.result.Result Unit beamc_core.CompileError × FnLift) :=
  FnLift.lift_all_loop2 scheduled input.atoms input.extra input.m.name input.m.atoms input.m.exports
    input.m.imports input.m.funs input.m.literals input.m.records input.m.lines input.m.type_chunk
    input.m.code input.m.max_opcode input.m.label_count input.m.function_count input.m.locals
    input.m.strings input.m.line_files input.m.meta_chunk input.m.attr_chunk input.m.cinf_chunk
    input.m.on_load input.m.nifs input.m.code_format input.mc input.lits 3#usize 0#usize

section
attribute [local cbv_opaque] FnLift.lift_all_loop2
private theorem initialize_emit : FnLift.lift_all analyzed input = runScheduled := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl
end

private theorem emit_step {before after : FnLift} {i j : Usize} {id : U32}
    (inside : i < 3#usize)
    (row : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) before.ssa_of i = ok id)
    (present : id ≠ ssa.program.NONE)
    (runs : FnLift.lift_block before input i = ok (.Ok (), after))
    (next : i + 1#usize = ok j) :
    LiftCfgSim.functionBody input 3#usize (before, i) = ok (.cont (after, j)) := by
  simp only [LiftCfgSim.functionBody, FnLift.lift_all_loop2.body, ite_eq_left inside, row, bind_ok,
    bne_iff_ne, ite_eq_left present]
  change Aeneas.Std.bind (FnLift.lift_block before input i) _ = _
  rw [runs, bind_ok]
  change Aeneas.Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _
  rw [bind_ok]
  simp only [next, bind_ok]

private theorem run_blocks : runScheduled = ok (.Ok (), emitted) := by
  change loop (LiftCfgSim.functionBody input 3#usize) (scheduled, 0#usize) = _
  have first := emit_step (i := 0#usize) (j := 1#usize) (id := 1#u32)
    (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) info_emit (by
      rcases System.Platform.numBits_eq with bits | bits <;> (conv_lhs => cbv) <;> rfl)
  have second := emit_step (i := 1#usize) (j := 2#usize) (id := 2#u32)
    (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) protected_emit (by
      rcases System.Platform.numBits_eq with bits | bits <;> (conv_lhs => cbv) <;> rfl)
  have third := emit_step (i := 2#usize) (j := 3#usize) (id := 3#u32)
    (by decide) (by with_unfolding_all rfl) (by with_unfolding_all decide) landing_emit (by
      rcases System.Platform.numBits_eq with bits | bits <;> (conv_lhs => cbv) <;> rfl)
  have done : LiftCfgSim.functionBody input 3#usize (emitted, 3#usize) = ok (.done (.Ok (), emitted)) := by
    simp [LiftCfgSim.functionBody, FnLift.lift_all_loop2.body]
  rw [loop.eq_1, first, bind_ok]
  change loop (LiftCfgSim.functionBody input 3#usize) (afterInfo, 1#usize) = _
  rw [loop.eq_1, second, bind_ok]
  change loop (LiftCfgSim.functionBody input 3#usize) (afterBody, 2#usize) = _
  rw [loop.eq_1, third, bind_ok]
  change loop (LiftCfgSim.functionBody input 3#usize) (emitted, 3#usize) = _
  rw [loop.eq_1, done, bind_ok]

/-- Assemble the production driver run from the three checked block emissions. -/
theorem all_emit : FnLift.lift_all analyzed input = ok (.Ok (), emitted) :=
  initialize_emit.trans run_blocks

/-- The compacted rows of the actual lifted catch example. The catch value
from the failure edge is passed as the handler block's X0 parameter. -/
def fn : ssa.SsaFunction :=
  { echoFn with
    blocks := vec
      [{ entryRow with term := .Jump 1#u32 (vec [0#u32]) },
        { protectedRow true with
          id := 1#u32
          instrs := vec [.ConstSmall 4#u32 1#i64, .CallBif 6#u32 25#u32 35#u32 (vec [1#u32, 4#u32]) (some 3#u32)]
          term := .Jump 2#u32 (vec [6#u32]) },
        { landingRow true with id := 2#u32 },
        { trampoline with id := 3#u32, term := .Jump 2#u32 (vec [5#u32]) }]
    val_types := emitted.val_types }

def core : ssa.SsaProgram := { echoCore TryCall.atomVector with functions := vec [fn] }

theorem compacted : ssa.verify.compact_and_mark_loops_core emitted.blocks = ok (.Ok fn.blocks) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchExample
