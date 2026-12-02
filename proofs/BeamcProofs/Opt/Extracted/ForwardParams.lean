import BeamcProofs.Opt.Extracted.Dce

namespace BeamcProofs.Opt.Extracted.ForwardParams

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)

private abbrev ScanResult :=
  alloc.vec.Vec ssa.SsaBlock × alloc.vec.Vec ssa.ValId × U32

private abbrev ScanStep :=
  ControlFlow (alloc.vec.Vec ssa.SsaBlock × alloc.vec.Vec ssa.ValId × U32 × Usize) ScanResult

private def blockCode (b : ssa.SsaBlock) : ssa.BlockId × alloc.vec.Vec ssa.SsaInstr :=
  (b.id, b.instrs)

/-- Block identifiers and instruction vectors in their original order. -/
def layout (blocks : alloc.vec.Vec ssa.SsaBlock) :
    List (ssa.BlockId × alloc.vec.Vec ssa.SsaInstr) :=
  blocks.val.map blockCode

private theorem layout_after_write {v : alloc.vec.Vec ssa.SsaBlock} {i : Usize}
    {old new : ssa.SsaBlock} {write : ssa.SsaBlock → alloc.vec.Vec ssa.SsaBlock}
    (opened : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) v i =
      ok (old, write)) (same : blockCode new = blockCode old) :
    layout (write new) = layout v := by
  obtain ⟨inside, selected, replace⟩ := vidx_mut_ok _ _ _ _ opened
  rw [replace]
  simp only [layout, alloc.vec.Vec.set_val_eq, List.map_set, same, selected]
  have inLayout : i.val < (v.val.map blockCode).length := by simpa using inside
  simpa only [List.getElem_map] using List.set_getElem_self inLayout

/-- The predecessor and normal arm selected by the production forwarding guard. -/
def Guard (edges : alloc.vec.Vec (alloc.vec.Vec (U32 × U32))) (preds : alloc.vec.Vec U32)
    (blocks : alloc.vec.Vec ssa.SsaBlock) (b : Usize) : Prop :=
  ∃ block pred arm incoming, blocks.val[b.val]? = some block ∧ block.params.val ≠ [] ∧
    edges.val[b.val]? = some incoming ∧ incoming.val = [(pred, arm)] ∧
    preds.val[b.val]? = some 1#u32 ∧ pred.val ≠ b.val

private def StepPost (edges : alloc.vec.Vec (alloc.vec.Vec (U32 × U32)))
    (preds : alloc.vec.Vec U32) (blocks : alloc.vec.Vec ssa.SsaBlock)
    (n : U32) (b : Usize) : ScanStep → Prop
  | cont (v, _, count, _) => layout v = layout blocks ∧
      (count ≠ n → Guard edges preds blocks b)
  | done (v, _, _) => layout v = layout blocks

/-- One forwarding iteration keeps the ordered block code. If it counts a
forward, the destination has parameters, exactly one normal incoming arm
and no other incoming edge, and the predecessor is a different block. -/
private theorem step_guard_and_shape
    {edges : alloc.vec.Vec (alloc.vec.Vec (U32 × U32))} {preds : alloc.vec.Vec U32}
    {blocks : alloc.vec.Vec ssa.SsaBlock} {subst : alloc.vec.Vec ssa.ValId}
    {n : U32} {b : Usize} {outcome : ScanStep}
    (step : opt.rewrite.forward_single_pred_params_loop0.body edges preds blocks subst n b =
      ok outcome) : StepPost edges preds blocks n b outcome := by
  have skip (rest : Std.bind (b + 1#usize) (fun j => ok (cont (blocks, subst, n, j))) =
      ok outcome) : StepPost edges preds blocks n b outcome := by
    rw [bind_eq_ok] at rest
    obtain ⟨_, _, rest⟩ := rest
    rw [← Result.ok_injective rest]
    exact ⟨rfl, fun changed => (changed rfl).elim⟩
  simp only [opt.rewrite.forward_single_pred_params_loop0.body] at step
  split at step
  · rw [bind_eq_ok] at step
    obtain ⟨block, readBlock, step⟩ := step
    simp only [alloc.vec.Vec.is_empty, bind_ok] at step
    split at step
    · exact skip step
    · rename_i nonempty
      rw [bind_eq_ok] at step
      obtain ⟨incoming, readEdges, step⟩ := step
      split at step
      · rename_i singleArm
        rw [bind_eq_ok] at step
        obtain ⟨count, readPreds, step⟩ := step
        split at step
        · rename_i singlePred
          rw [bind_eq_ok] at step
          obtain ⟨⟨pred, arm⟩, readArm, step⟩ := step
          simp only [lift, bind_ok] at step
          change (if (UScalar.cast .Usize pred != b) = true then _ else _) = _ at step
          split at step
          · rename_i different
            rw [bind_eq_ok] at step
            obtain ⟨⟨target, writeTarget⟩, openTarget, step⟩ := step
            simp only [core.mem.replace] at step
            change Std.bind _ _ = _ at step
            rw [bind_eq_ok] at step
            obtain ⟨⟨previous, writePrevious⟩, openPrevious, step⟩ := step
            change Std.bind _ _ = _ at step
            rw [bind_eq_ok] at step
            obtain ⟨⟨args, writeArgs⟩, _, step⟩ := step
            have guarded : Guard edges preds blocks b := by
              refine ⟨block, pred, arm, incoming, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · obtain ⟨inside, selected⟩ := vidx_ok _ _ _ readBlock
                simp [List.getElem?_eq_getElem inside, selected]
              · simpa using nonempty
              · obtain ⟨inside, selected⟩ := vidx_ok _ _ _ readEdges
                simp [List.getElem?_eq_getElem inside, selected]
              · have one := congrArg UScalar.val singleArm
                have length : incoming.val.length = 1 := by simpa using one
                obtain ⟨pair, singleton⟩ := List.length_eq_one_iff.mp length
                obtain ⟨inside, selected⟩ := vidx_ok _ _ _ readArm
                simpa [singleton] using congrArg (fun x => [x]) selected.symm
              · obtain ⟨inside, selected⟩ := vidx_ok _ _ _ readPreds
                simp [List.getElem?_eq_getElem inside, ← selected, singlePred]
              · intro same
                have equal : UScalar.cast .Usize pred = b := UScalar.eq_of_val_eq (by simpa using same)
                simp [equal] at different
            have retainsCode (term : ssa.SsaTerm) :
                layout (writePrevious { previous with term := term }) = layout blocks := by
              have previousCode := layout_after_write (new := { previous with term := term })
                openPrevious rfl
              exact previousCode.trans (layout_after_write
                (new := { target with params := alloc.vec.Vec.new ssa.ValId }) openTarget rfl)
            cases args <;> change Std.bind _ _ = _ at step <;> simp only [bind_eq_ok] at step
            · obtain ⟨_, _, _, _, result⟩ := step
              rw [← Result.ok_injective result]
              exact ⟨retainsCode _, fun _ => guarded⟩
            · obtain ⟨_, _, _, _, _, _, result⟩ := step
              rw [← Result.ok_injective result]
              exact ⟨retainsCode _, fun _ => guarded⟩
          · exact skip step
        · exact skip step
      · exact skip step
  · rw [← Result.ok_injective step]
    rfl

/-- A counted forward has a nonempty destination and one incoming arm,
with no additional predecessor or self edge. -/
theorem counted_forward_is_guarded
    {edges : alloc.vec.Vec (alloc.vec.Vec (U32 × U32))} {preds : alloc.vec.Vec U32}
    {blocks after : alloc.vec.Vec ssa.SsaBlock} {subst substAfter : alloc.vec.Vec ssa.ValId}
    {n nAfter : U32} {b next : Usize}
    (step : opt.rewrite.forward_single_pred_params_loop0.body edges preds blocks subst n b =
      ok (cont (after, substAfter, nAfter, next))) (counted : nAfter ≠ n) :
    Guard edges preds blocks b :=
  (step_guard_and_shape step).2 counted

/-- The complete forwarding scan preserves the order and instruction
vectors of the blocks. Unrolling and rematerialization follow this scan. -/
theorem scan_preserves_layout
    {edges : alloc.vec.Vec (alloc.vec.Vec (U32 × U32))} {preds : alloc.vec.Vec U32}
    {blocks after : alloc.vec.Vec ssa.SsaBlock} {subst substAfter : alloc.vec.Vec ssa.ValId}
    {n nAfter : U32} {b : Usize}
    (run : opt.rewrite.forward_single_pred_params_loop0 blocks edges preds subst n b =
      ok (after, substAfter, nAfter)) :
    layout after = layout blocks := by
  unfold opt.rewrite.forward_single_pred_params_loop0 at run
  refine loop_partial _ (fun (v, _, _, _) => layout v = layout blocks)
    (fun (v, _, _) => layout v = layout blocks) ?_ _ rfl _ run
  rintro ⟨v, subs, count, pos⟩ len
  constructor
  · rintro ⟨out, _, _⟩ step
    exact (step_guard_and_shape step).trans len
  · rintro ⟨out, subsAfter, countAfter, posAfter⟩ step
    exact (step_guard_and_shape step).1.trans len

end BeamcProofs.Opt.Extracted.ForwardParams
