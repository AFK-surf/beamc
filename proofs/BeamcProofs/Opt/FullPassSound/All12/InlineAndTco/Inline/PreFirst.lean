import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.Inline.PreFold
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.Inline.PreFoldCleanup
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.Inline.PreCleanup
import BeamcProofs.Opt.Extracted.KernelEvalHelpers
import BeamcProofs.Opt.Extracted.ValidatedSteps

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco.Inline

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.Extracted.KernelEval (k_vec_idx_mut0)

theorem cleanupFirst {st : opt.OptStats} (off : st.opt_verify_on = false) :
    opt.rewrite.cleanup_then_schedule inlinedMain st = ok (inlineMainAfterFn, st) :=
  BeamcProofs.Opt.Extracted.ValidatedSteps.cleanup_then_schedule_off off cleanupCoreFirst scheduleCollapsed

theorem cleanupCollapsed {st : opt.OptStats} (off : st.opt_verify_on = false) :
    opt.rewrite.cleanup_then_schedule inlineMainAfterFn st = ok (inlineMainAfterFn, st) :=
  BeamcProofs.Opt.Extracted.ValidatedSteps.cleanup_then_schedule_off off cleanupCoreCollapsed
    scheduleCollapsed

/-- The first visit to the caller collapses the inlined return join. -/
theorem preFirst :
    opt.scalar_pre prepared.p prepared.fx 0#usize prepared.st =
      ok (collapsed.p, collapsed.fx, collapsed.st) := by
  let replaceMain := fun fn : ssa.SsaFunction =>
    alloc.vec.Vec.from [fn, inlineHelperFn] (by scalar_tac)
  have selectInlined : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction)
      prepared.p.functions 0#usize = ok (inlinedMain, replaceMain) :=
    k_vec_idx_mut0 _ _ _
  have selectCollapsed : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction)
      collapsed.p.functions 0#usize = ok (inlineMainAfterFn, replaceMain) :=
    k_vec_idx_mut0 _ _ _
  have addPhis : prepared.st.sroa_phis + 0#u32 = ok collapsed.st.sroa_phis := rfl
  have addUnboxed : prepared.st.unboxed + 0#u32 = ok collapsed.st.unboxed := rfl
  rw [opt.scalar_pre, resetFirst, bind_ok, canonFirst, bind_ok]
  change Aeneas.Std.bind (opt.fold.local_fixpoint prepared.p 0#usize prepared.fx) _ = _
  rw [fixpointFirst, bind_ok]
  change Aeneas.Std.bind (opt.fold.fold_function prepared.p 0#usize collapsed.fx false) _ = _
  rw [foldFirst, bind_ok]
  change Aeneas.Std.bind
    (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction)
      prepared.p.functions 0#usize) _ = _
  rw [selectInlined, bind_ok]
  change Aeneas.Std.bind (opt.rewrite.cleanup_then_schedule inlinedMain _) _ = _
  rw [cleanupFirst, bind_ok]
  change Aeneas.Std.bind (opt.sroa.sroa_phis collapsed.p 0#usize collapsed.fx) _ = _
  rw [noPhisFirst, bind_ok]
  change Aeneas.Std.bind (prepared.st.sroa_phis + 0#u32) _ = _
  rw [addPhis, bind_ok, noUnboxFirst, bind_ok]
  change Aeneas.Std.bind (prepared.st.unboxed + 0#u32) _ = _
  rw [addUnboxed, bind_ok, selectCollapsed, bind_ok]
  change Aeneas.Std.bind (opt.rewrite.cleanup_then_schedule inlineMainAfterFn _) _ = _
  rw [cleanupCollapsed, bind_ok]
  all_goals rfl

end BeamcProofs.Opt.FullPassSound.InlineAndTco.Inline
