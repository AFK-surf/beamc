import BeamcProofs.Sim.BeamToSsa.LiftSavedFramePassSites
import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedSsa

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine LiftReachableFrames
open BeamcProofs.Opt.Extracted
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

private def direct (edge : U32) : ssa.SsaInstr :=
  .CallDirect (vec [5#u32]) 1#u32 (vec [4#u32]) (some edge)

private def spliced : alloc.vec.Vec ssa.SsaBlock :=
  vec [mergedCaller.blocks.val[0], mergedCaller.blocks.val[1], caller.blocks.val[2], caller.blocks.val[3]]

private theorem spliced_entry :
    mergedCaller.blocks.val[0].instrs.val[2]? = some (direct 3#u32) := by
  let identity := vec [0#u32, 1#u32, 2#u32, 3#u32, 4#u32, 5#u32, 6#u32, 7#u32, 8#u32]
  let subst := vec [0#u32, 0#u32, 2#u32, 3#u32, 4#u32, 5#u32, 6#u32, 7#u32, 8#u32]
  let preds := vec [0#u32, 1#u32, 1#u32, 1#u32]
  have counted : opt.rewrite.pred_counts caller = ok preds := by
    rcases System.Platform.numBits_eq with bits | bits <;> conv_lhs => cbv
    all_goals with_unfolding_all rfl
  have initialized : opt.rewrite.identity_subst caller.val_types.len = ok identity := by
    rcases System.Platform.numBits_eq with bits | bits <;> conv_lhs => cbv
    all_goals with_unfolding_all rfl
  obtain ⟨production⟩ := MergeBlocks.production_output merge_caller
  have predEq := Result.ok_injective (production.predCounts.symm.trans counted)
  have firstJoin : opt.rewrite.merge_blocks_loop0_loop0.body 4#usize production.preds 0#usize caller.blocks
      0#u32 production.initial true 0#usize = ok (.cont (spliced, 1#u32, subst, true, 1#usize)) := by
    rw [predEq, Result.ok_injective (production.identity.symm.trans initialized)]
    rcases System.Platform.numBits_eq with bits | bits <;> conv_lhs => cbv
    all_goals with_unfolding_all rfl
  exact (merged_entry_instruction firstJoin (target := 1#u32) (i := 1)
    (predecessor := caller.blocks.val[0]) (successor := caller.blocks.val[1])
    (result := mergedCaller.blocks.val[0]) rfl rfl rfl rfl rfl).1

private theorem compacted_entry :
    compactedCaller.blocks.val[0].instrs.val[2]? = some (direct 1#u32) := by
  obtain ⟨edge, body, _, placed, handlerAt, atCall, distinct⟩ :=
    compacted_protected_entry compact_caller
      (offset := 2) (oldHandler := 3#u32)
      (caller := mergedCaller.blocks.val[0]) (handler := mergedCaller.blocks.val[3])
      rfl rfl (by
        change 3 < (UScalar.cast .U32 mergedCaller.blocks.len).val
        rw [UScalar.cast_val_eq]
        with_unfolding_all decide) spliced_entry
  have actual : body = compactedCaller.blocks.val[0] := Option.some.inj placed.symm
  rw [actual] at atCall
  have bound := (List.getElem?_eq_some_iff.mp handlerAt).1
  have nonzero := distinct (by decide)
  have row : edge = 1#u32 := UScalar.eq_of_val_eq (by
    change edge.val < 2 at bound
    change edge.val = 1
    omega)
  simpa only [row, direct] using atCall

/-- The call fetched by the exception proof comes from the original linked
row, the production splice, or the production compactor's retained row. -/
theorem linked_protected_call (stage : Stage) :
    (code stage).fetch ⟨31, stage.callPc⟩ =
      some (.caughtCall (.callDirect stage.entryPc [.param 6] (.keepMany [6])) stage.callEdge) := by
  cases stage
  · exact protected_call .lifted
  · exact linked_instruction_at (fn := mergedCaller) (base := 0) (row := 0) (offset := 2)
      (entry := mergedCaller.blocks.val[0]) (block := mergedCaller.blocks.val[0])
      (code_projected .merged) (List.mem_cons_self ..) (List.mem_cons_self ..)
      rfl rfl spliced_entry (by with_unfolding_all rfl)
  · exact linked_instruction_at (fn := compactedCaller) (base := 0) (row := 0) (offset := 2)
      (entry := compactedCaller.blocks.val[0]) (block := compactedCaller.blocks.val[0])
      (code_projected .compacted) (List.mem_cons_self ..) (List.mem_cons_self ..)
      rfl rfl compacted_entry (by with_unfolding_all rfl)

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested
