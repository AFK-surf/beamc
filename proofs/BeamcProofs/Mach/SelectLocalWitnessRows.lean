import BeamcProofs.Mach.SelectFunction
import BeamcProofs.Mach.SelectLocalWitnessCode
import BeamcProofs.Mach.SelectLocalWitnessInput

namespace BeamcProofs.Mach.SelectRefinement.LocalWitness

open Aeneas Aeneas.Std Result BeamcCore.Mach BeamcCore.Opt beamc_core
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option cbv.maxSteps 2000000

/-- Keep only the actual postprocessing inputs needed by the proof. -/
structure Rows where
  ops : List mach.MachOp
  propagation : Bool
  skipped : List U32
  rejoin : alloc.vec.Vec (U32 × U64)
  tables : alloc.vec.Vec mach.JumpTable
  labels : U32

def expected : Rows := ⟨mergedRows, false, [], vec [], vec [], 4#u32⟩

def observed (selected : mach.Sel) (merged : alloc.vec.Vec mach.MachOp) : Rows :=
  ⟨merged.val, selected.propagate_used, selected.skipped_safepoints.val,
    selected.rejoin, selected.jump_tables, selected.next_label⟩

private def rowsFrom
    (initial : Result (mach.Sel × lower_rt.Liveness × Slice U32 × alloc.vec.Vec mach.MachSafepoint)) :
    Result Rows := do
  let state ← initial
  let entry ← mach.emit_function_prologue state.1
  match entry.1 with
  | .Err _ => fail .panic
  | .Ok grow =>
    let blocks ← mach.select_function_blocks entry.2 state.2.1 state.2.2.1 state.2.2.2.len
    match blocks with
    | .Err _ => fail .panic
    | .Ok selected =>
      let merged ← mach.merge_function_ops state.1.frame grow selected.ops selected.cold
      ok (observed selected merged)

private theorem projected_selection :
    rowsFrom (selectFunctionInit answerProgram 0#usize .LinuxX86_64 answerWitnesses flags true) =
      ok expected := by
  simp only [selectFunctionInit, atFunction, bind_ok, liveRun, websRun, chosenFixture]
  selector_eval

private theorem projected_frame :
    (do
      let state ← selectFunctionInit answerProgram 0#usize .LinuxX86_64 answerWitnesses flags true
      finishSelectedFrame state.1 0#u8 mergedOps) = ok (0#u32, raw) := by
  simp only [selectFunctionInit, atFunction, bind_ok, liveRun, websRun, chosenFixture]
  selector_eval

theorem selected_frame {s : mach.Sel} {live : lower_rt.Liveness} {offsets : Slice U32}
    {points : alloc.vec.Vec mach.MachSafepoint}
    (init : selectFunctionInit answerProgram 0#usize .LinuxX86_64 answerWitnesses flags true =
      ok (s, live, offsets, points)) :
    finishSelectedFrame s 0#u8 mergedOps = ok (0#u32, raw) := by
  simpa only [init, bind_ok] using projected_frame

/-- Identify the concrete production intermediate without unfolding the
    selector's proof state inside the final simulation. -/
theorem selected_rows {s entry selected : mach.Sel} {grow count : Usize}
    {live : lower_rt.Liveness} {offsets : Slice U32} {points : alloc.vec.Vec mach.MachSafepoint}
    {merged : alloc.vec.Vec mach.MachOp}
    (init : selectFunctionInit answerProgram 0#usize .LinuxX86_64 answerWitnesses flags true =
      ok (s, live, offsets, points))
    (prologue : mach.emit_function_prologue s = ok (.Ok grow, entry))
    (blocks : mach.select_function_blocks entry live offsets count = ok (.Ok selected))
    (merge : mach.merge_function_ops s.frame grow selected.ops selected.cold = ok merged)
    (countAt : points.len = count) :
    observed selected merged = expected := by
  have actual : rowsFrom (selectFunctionInit answerProgram 0#usize .LinuxX86_64
      answerWitnesses flags true) = ok (observed selected merged) := by
    simp only [rowsFrom, init, bind_ok, prologue, countAt, blocks, merge]
  exact Result.ok_injective (actual.symm.trans projected_selection)

end BeamcProofs.Mach.SelectRefinement.LocalWitness
