import BeamcProofs.Opt.EscapeNoEscapeQueue
import BeamcProofs.Opt.EscapeCommon

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Opt.Escape
open BeamcCore.Opt BeamcProofs.Ssa

def LiveSubset (later earlier : alloc.vec.Vec Bool) : Prop :=
  ∀ i : Nat, later.val[i]? = some true → earlier.val[i]? = some true

private theorem clear_bit_subset (bits : alloc.vec.Vec Bool) (i : Std.Usize) (old : Bool)
    (back : Bool → alloc.vec.Vec Bool)
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) bits i = ok (old, back)) :
    LiveSubset (back false) bits := by
  obtain ⟨hbound, _, rfl⟩ := vidx_mut_ok bits i old back h
  intro j hj
  rw [alloc.vec.Vec.set_val_eq, List.getElem?_set] at hj
  by_cases hsame : i.val = j
  · subst j
    simp [hbound] at hj
  · simpa [hsame] using hj

theorem step_claim_state (s next : Run) (p : ssa.SsaProgram) (claims : Slice witness.NoEscapeParam)
    (more : Bool) (h : opt.escape.NoescapeRun.step s p claims none = ok (more, next)) :
    next.idx = s.idx ∧ LiveSubset next.live s.live := by
  have output_state (flag : Bool) (out : Run) (he : ok (flag, out) = ok (more, next)) :
      claimState next = claimState out := congrArg (fun pair : Bool × Run => claimState pair.2)
        (Result.ok_injective he).symm
  have output_live (flag : Bool) (out : Run) (he : ok (flag, out) = ok (more, next)) :
      next.live = out.live := congrArg Prod.snd (output_state flag out he)
  have output_index (flag : Bool) (out : Run) (he : ok (flag, out) = ok (more, next)) :
      next.idx = out.idx := congrArg Prod.fst (output_state flag out he)
  unfold opt.escape.NoescapeRun.step at h
  split at h
  · have hl := output_live _ _ h
    change next.live = s.live at hl
    exact ⟨(output_index _ _ h).trans rfl, hl.symm ▸ fun _ e => e⟩
  · rw [bind_eq_ok] at h; obtain ⟨cid32, _, h⟩ := h
    simp only [lift, bind_ok] at h
    rw [bind_eq_ok] at h; obtain ⟨head', _, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨⟨oldq, backq⟩, _, h⟩ := h
    change Std.bind (alloc.vec.Vec.index _ s.live _) _ = ok (more, next) at h
    rw [bind_eq_ok] at h; obtain ⟨active, _, h⟩ := h
    split at h
    · rw [bind_eq_ok] at h; obtain ⟨claim, _, h⟩ := h
      change (if (UScalar.cast .Usize claim.func) >= alloc.vec.Vec.len p.functions then _ else _) = _ at h
      split at h
      · rw [bind_eq_ok] at h; obtain ⟨⟨bit, back⟩, hback, h⟩ := h
        refine ⟨(output_index _ _ h).trans rfl, ?_⟩
        rw [output_live _ _ h]
        exact clear_bit_subset _ _ _ _ hback
      · rw [bind_eq_ok] at h; obtain ⟨⟨queued, good⟩, _, h⟩ := h
        change (if good = true then ok (true, { s with queued, head := head' }) else _) = _ at h
        split at h
        · have hl := output_live _ _ h
          change next.live = s.live at hl
          exact ⟨(output_index _ _ h).trans rfl, hl.symm ▸ fun _ e => e⟩
        · rw [bind_eq_ok] at h; obtain ⟨⟨bit, back⟩, hback, h⟩ := h
          change Std.bind (opt.escape.NoescapeRun.recheck_callers _ _) _ = _ at h
          rw [bind_eq_ok] at h; obtain ⟨out, hout, h⟩ := h
          have heq := recheck_callers_preserves_claim_state _ _ _ hout
          refine ⟨(output_index _ _ h).trans (congrArg Prod.fst heq), ?_⟩
          have hl : out.live = back false := congrArg Prod.snd heq
          rw [output_live _ _ h, hl]
          exact clear_bit_subset _ _ _ _ hback
    · have hl := output_live _ _ h
      change next.live = s.live at hl
      exact ⟨(output_index _ _ h).trans rfl, hl.symm ▸ fun _ e => e⟩

theorem finish_worklist_claim_state (s : Run) (p : ssa.SsaProgram) (claims : Slice witness.NoEscapeParam)
    (out : Run) (hloop : opt.escape.NoescapeRun.finish_loop s p claims true = ok out) :
    out.idx = s.idx ∧ LiveSubset out.live s.live := by
  unfold opt.escape.NoescapeRun.finish_loop at hloop
  refine loop_success _ (fun (st : Run × Bool) => st.1.idx = s.idx ∧ LiveSubset st.1.live s.live)
    (fun r => r.idx = s.idx ∧ LiveSubset r.live s.live) ?_ ?_ _ _ ⟨rfl, fun _ e => e⟩ hloop
  · rintro ⟨current, more⟩ next ⟨hidx, hinv⟩ hstep
    simp only [opt.escape.NoescapeRun.finish_loop.body] at hstep
    split at hstep
    · rw [bind_eq_ok] at hstep; obtain ⟨⟨keep, after⟩, hafter, hstep⟩ := hstep
      change ok (cont (after, keep)) = ok (cont next) at hstep
      simp at hstep
      subst next
      obtain ⟨he, hl⟩ := step_claim_state _ _ _ _ _ hafter
      exact ⟨he.trans hidx, fun i hi => hinv i (hl i hi)⟩
    · simp at hstep
  · rintro ⟨current, more⟩ out hinv hdone
    simp only [opt.escape.NoescapeRun.finish_loop.body] at hdone
    split at hdone
    · simp [bind_eq_ok] at hdone
    · simp at hdone
      subst out
      exact hinv

end BeamcProofs.Opt.Escape
