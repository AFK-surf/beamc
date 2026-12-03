import BeamcProofs.Opt.Extracted.EscapeClaimChecks

namespace BeamcProofs.Opt.Extracted.EscapeFlags

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt

private theorem claim_site_same {p q : ssa.SsaProgram} (rows : ProgramRows SameOperands p q)
    (fi : Usize) (param : U32) (index : ClaimIndex) (live : Slice Bool)
    (flags : alloc.vec.Vec Bool) :
    (do
      let f ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) p.functions fi
      let b ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) f.blocks 0#usize
      let i ← lift (UScalar.cast .Usize param)
      let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) b.params i
      let good ← opt.escape.read_only_uses_idx f v index live
      ok (flags, good)) = (do
      let f ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) q.functions fi
      let b ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) f.blocks 0#usize
      let i ← lift (UScalar.cast .Usize param)
      let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) b.params i
      let good ← opt.escape.read_only_uses_idx f v index live
      ok (flags, good)) := by
  apply bind_rows rows.2
  intro f g related
  apply bind_rows related.2
  intro a b same
  rw [same.params_eq]
  apply congrArg (Std.bind (lift (UScalar.cast .Usize param)))
  funext k
  apply congrArg (Std.bind
    (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) a.params k))
  funext value
  rw [read_only_uses_idx_same related]
  rfl

private theorem step_same {p q : ssa.SsaProgram} (rows : ProgramRows SameOperands p q)
    (self : opt.escape.NoescapeRun) (claims : Slice witness.NoEscapeParam) :
    opt.escape.NoescapeRun.step self p claims none = opt.escape.NoescapeRun.step self q claims none := by
  simp only [opt.escape.NoescapeRun.step, len_eq_of_rows rows.2]
  by_cases done : self.head ≥ self.tail
  · simp only [ite_eq_left done]
  · simp only [ite_eq_right done]
    apply congrArg (Std.bind
      (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) self.work self.head))
    funext id
    apply congrArg (Std.bind (lift (UScalar.cast .Usize id)))
    funext index
    apply congrArg (Std.bind (self.head + 1#usize))
    funext next
    apply congrArg (Std.bind
      (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) self.queued index))
    funext pair
    obtain ⟨prior, write⟩ := pair
    apply congrArg (Std.bind
      (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) self.live index))
    funext active
    cases active
    · rfl
    · simp only [↓reduceIte]
      apply congrArg (Std.bind (Slice.index_usize claims index))
      funext claim
      apply congrArg (Std.bind (lift (UScalar.cast .Usize claim.func)))
      funext fi
      by_cases outside : fi ≥ q.functions.len
      · simp only [ite_eq_left outside]
      · simp only [ite_eq_right outside]
        exact congrArg (fun accepted => Std.bind accepted _)
          (claim_site_same rows fi claim.param self.idx self.live.deref (write false))


private theorem finish_loop_same {p q : ssa.SsaProgram} (rows : ProgramRows SameOperands p q)
    (self : opt.escape.NoescapeRun) (claims : Slice witness.NoEscapeParam) :
    opt.escape.NoescapeRun.finish_loop self p claims true =
      opt.escape.NoescapeRun.finish_loop self q claims true := by
  unfold opt.escape.NoescapeRun.finish_loop
  apply congrArg (fun step => loop step (self, true))
  funext state
  obtain ⟨current, more⟩ := state
  simp only [opt.escape.NoescapeRun.finish_loop.body, step_same rows]

theorem finish_preserved {p q : ssa.SsaProgram} (rows : ProgramRows SameOperands p q)
    {self : opt.escape.NoescapeRun} {claims : Slice witness.NoEscapeParam} {live : alloc.vec.Vec Bool}
    (run : opt.escape.NoescapeRun.finish self p claims = ok live) :
    opt.escape.NoescapeRun.finish self q claims = ok live := by
  have same : opt.escape.NoescapeRun.finish self p claims =
      opt.escape.NoescapeRun.finish self q claims := by
    unfold opt.escape.NoescapeRun.finish
    rw [finish_loop_same rows]
    apply congrArg (Std.bind (opt.escape.NoescapeRun.finish_loop self q claims true))
    funext state
    exact close_live_same rows claims state.idx state.live
  exact same.symm.trans run

end BeamcProofs.Opt.Extracted.EscapeFlags
