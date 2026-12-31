import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.PostLocal
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.PostLoop
import BeamcProofs.Opt.Extracted.KernelEvalHelpers

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.Extracted.KernelEval (k_vec_idx_mut0)

/-- The remaining scalar passes preserve the reduction-checked loop. -/
theorem postStable : opt.scalar_post stable.p stable.fx 0#usize stable.st =
    ok (stable.p, stable.fx, stable.st) := by
  let replaceLoop := fun fn : ssa.SsaFunction => alloc.vec.Vec.from [fn] (by scalar_tac)
  have selectLoop : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction)
      stable.p.functions 0#usize = ok (tcoAfterFn, replaceLoop) :=
    k_vec_idx_mut0 _ _ _
  have gvnCount : stable.st.gvn_removed + 0#u32 = ok stable.st.gvn_removed := rfl
  have licmCount : stable.st.licm_hoisted + 0#u32 = ok stable.st.licm_hoisted := rfl
  have sinkCount : stable.st.boxes_sunk + 0#u32 = ok stable.st.boxes_sunk := rfl
  rw [opt.scalar_post, peepholeStable, bind_ok]
  change Aeneas.Std.bind (opt.gvn.gvn stable.p 0#usize) _ = _
  rw [gvnStable, bind_ok]
  change Aeneas.Std.bind (stable.st.gvn_removed + 0#u32) _ = _
  rw [gvnCount, bind_ok, selectLoop, bind_ok]
  change Aeneas.Std.bind (opt.rewrite.cleanup_then_schedule tcoAfterFn _) _ = _
  rw [cleanupStable, bind_ok]
  change Aeneas.Std.bind (opt.fold.local_fixpoint stable.p 0#usize stable.fx) _ = _
  rw [localFixpointStable, bind_ok]
  change Aeneas.Std.bind (opt.licm.licm stable.p 0#usize stable.fx) _ = _
  rw [licmStable, bind_ok]
  change Aeneas.Std.bind (stable.st.licm_hoisted + 0#u32) _ = _
  rw [licmCount, bind_ok, selectLoop, bind_ok]
  change Aeneas.Std.bind (opt.rewrite.cleanup_then_schedule tcoAfterFn _) _ = _
  rw [cleanupStable, bind_ok]
  change Aeneas.Std.bind
    (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction)
      stable.p.functions 0#usize) _ = _
  rw [selectLoop, bind_ok]
  change Aeneas.Std.bind (opt.sink.sink_boxes tcoAfterFn) _ = _
  rw [sinkStable, bind_ok]
  change Aeneas.Std.bind (stable.st.boxes_sunk + 0#u32) _ = _
  rw [sinkCount, bind_ok]
  all_goals rfl

end BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall
