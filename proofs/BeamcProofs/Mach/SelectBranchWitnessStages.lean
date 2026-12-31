import BeamcProofs.Mach.SelectBranchWitnessSelected
import BeamcProofs.Mach.SelectBranchWitnessInit
import BeamcProofs.Mach.SelectBranchWitnessPrologue

namespace BeamcProofs.Mach.SelectRefinement.BranchWitness

open Aeneas Aeneas.Std Result BeamcCore.Mach BeamcCore.Opt beamc_core
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 2500000

structure PostInput where
  ops : alloc.vec.Vec mach.MachOp
  propagation : Bool
  skipped : List U32
  rejoin : alloc.vec.Vec (U32 × U64)
  tables : alloc.vec.Vec mach.JumpTable
  labels : U32

def expected : PostInput := ⟨mergedOps, false, [], vec [], vec [], 6#u32⟩

def observed (selected : mach.Sel) (merged : alloc.vec.Vec mach.MachOp) : PostInput :=
  ⟨merged, selected.propagate_used, selected.skipped_safepoints.val,
    selected.rejoin, selected.jump_tables, selected.next_label⟩

theorem selected_rows {s start selected : mach.Sel} {grow count : Usize}
    {live : lower_rt.Liveness} {starts : Slice U32} {points : alloc.vec.Vec mach.MachSafepoint}
    {merged : alloc.vec.Vec mach.MachOp}
    (init : selectFunctionInit subtractProgram 0#usize .LinuxX86_64 subtractWitnesses flags false =
      ok (s, live, starts, points))
    (prologueAt : mach.emit_function_prologue s = ok (.Ok grow, start))
    (blocks : mach.select_function_blocks start live starts count = ok (.Ok selected))
    (merge : mach.merge_function_ops s.frame grow selected.ops selected.cold = ok merged)
    (countAt : points.len = count) :
    observed selected merged = expected := by
  have initAt := Prod.mk.inj (Result.ok_injective (init.symm.trans initRun))
  have liveAt := Prod.mk.inj initAt.2
  have metadata := Prod.mk.inj liveAt.2
  rw [initAt.1] at prologueAt merge
  rw [liveAt.1, metadata.1] at blocks
  rw [metadata.2] at countAt
  have countZero : count = 0#usize := countAt.symm
  have prologueEq := Prod.mk.inj (Result.ok_injective (prologueAt.symm.trans prologueRun))
  have startAt := core.result.Result.Ok.inj prologueEq.1
  rw [startAt] at merge
  rw [prologueEq.2, countZero] at blocks
  have projected : selectBlockOutput prologue = ok (readOutput selected) := by
    simp only [selectBlockOutput, blocks, bind_ok]
  have selectedAt := Result.ok_injective (projected.symm.trans blockOutputRun)
  have hot := congrArg BlockOutput.hot selectedAt
  have cold := congrArg BlockOutput.cold selectedAt
  change selected.ops = blockOutput.hot at hot
  change selected.cold = blockOutput.cold at cold
  rw [hot, cold] at merge
  change mach.merge_function_ops 8#u32 0#usize blockOutput.hot blockOutput.cold = ok merged at merge
  have mergedAt := Result.ok_injective (merge.symm.trans mergedRun)
  rw [mergedAt]
  exact congrArg (fun rows => (⟨mergedOps, rows.propagation, rows.skipped.val, rows.rejoin,
    rows.tables, rows.labels⟩ : PostInput)) selectedAt

end BeamcProofs.Mach.SelectRefinement.BranchWitness
