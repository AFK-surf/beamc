import BeamcProofs.CertCheck.CutTrace
import BeamcProofs.CertCheck.CutWalk

/-! # The tgt walk's cursor at events (LV, `cut_sound` rank: the end cut from `find_cut`)

Pieces for tying `path_loop1`'s end label to the path's arm trace:

* `finishBarrierLoop0_next`: `finish_barrier`'s first loop hands back the barrier step's kind and
  `next`;
* `finishBarrier_cur`: an accepted barrier moves the cursor to the barrier step's `next`;
* `tgtEvent_cur`: `tgt_event` with `VALID` and no end moves the cursor only at a barrier (to the
  step's `next`); every other event keeps it.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutEndLabel

open BeamcCore.CertCheck

theorem finishBarrierLoop0_next {results : Slice Std.U32} {stp : opt_verify.seg.SymStep}
    {ws : alloc.vec.Vec opt_verify.seg.Write} {k i : Std.Usize} {ok1 : Bool} {r}
    (h : certcheck_mach.finish_barrier_loop0 results stp ws k i ok1 = ok r) :
    r.1 = stp.kind ∧ r.2.1 = stp.next := by
  unfold certcheck_mach.finish_barrier_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun _ => True)
    (fun r => r.1 = stp.kind ∧ r.2.1 = stp.next)
    (fun _ _ _ _ => trivial) ?_ _ _ trivial h
  rintro ⟨ws1, k1, i1, o1⟩ y - step
  unfold certcheck_mach.finish_barrier_loop0.body at step
  dsimp only at step
  split at step
  · split at step
    · peel_bind step
      peel_bind step
      peel_bind step
      simp at step
    · ok_inj step; subst step; exact ⟨rfl, rfl⟩
  · ok_inj step; subst step; exact ⟨rfl, rfl⟩

/-- **An accepted barrier moves the cursor to the step's `next`.** -/
theorem finishBarrier_cur {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {s : opt_verify.seg.Segment}
    {st st' : certcheck_mach.MState} {step : Std.U32} {results : Slice Std.U32}
    {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results cur = ok (true, ar', st', cur')) :
    ∃ stp, s.steps.val[step.val]? = some stp ∧ cur' = { cur with step := stp.next } := by
  unfold certcheck_mach.finish_barrier at h
  peel_bind h as i with hi
  peel_bind h as stp with hstp
  obtain ⟨hl, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hstp
  peel_bind h as ⟨sk, i1, ws, k, ok1⟩ with h0
  obtain ⟨-, hnext⟩ := finishBarrierLoop0_next h0
  simp only at hnext
  have hi' := Result.ok_injective hi
  have hcv : i.val = step.val := by
    rw [← hi']; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  refine ⟨_, by rw [← hcv]; exact List.getElem?_eq_getElem hl, ?_⟩
  change (if ok1 = true then _ else _) = _ at h
  split at h
  · change (if k = Slice.len results then _ else _) = _ at h
    split at h
    · peel_bind h as ⟨o, ar1, st1⟩
      cases o with
      | none => first | simp_all | (ok_inj h <;> simp_all) | simp at h
      | some c =>
        try simp only at h
        peel_bind h
        peel_bind h
        peel_bind h as ⟨ar2, st3, ok2⟩
        peel_bind h
        ok_inj h
        obtain ⟨-, -, -, rfl⟩ := h
        rw [hnext]
    · ok_inj h <;> simp_all
  · ok_inj h <;> simp_all

/-- **`tgt_event`'s cursor** when it returns `VALID` with no end: a barrier moves it to the barrier
step's `next`, every other event keeps it. -/
theorem tgtEvent_cur {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {seg : opt_verify.seg.Segment}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    (∀ step op imm args, ev = .Barrier step op imm args →
      ∃ stp, seg.steps.val[step.val]? = some stp ∧ cur2 = { cur with step := stp.next }) ∧
    ((∀ step op imm args, ev ≠ .Barrier step op imm args) → cur2 = cur) := by
  unfold certcheck_mach.path_check.tgt_event at h
  cases ev with
  | Barrier step op imm args =>
    refine ⟨fun step' op' imm' args' he => ?_, fun hn => absurd rfl (hn step op imm args)⟩
    cases he
    simp only at h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h as ⟨v, v1, l, v2, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, v6, v7', v8', vals⟩
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨ar1, res⟩
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨b, ar3, st1, cur1⟩ with hf
    change (if b = true then _ else _) = _ at h
    split at h
    · rename_i hb
      subst hb
      peel_bind h
      peel_bind h as ⟨st3, l1⟩
      peel_bind h
      ok_inj h
      obtain ⟨-, -, -, -, rfl⟩ := h
      exact finishBarrier_cur hf
    · ok_inj h
      exact absurd h.1.1 (by unfold certcheck.CC_SYNC opt_verify.VALID; decide)
  | Branch step cond taken =>
    refine ⟨(fun _ _ _ _ he => by cases he), fun _ => ?_⟩
    simp only at h
    peel_bind h
    peel_bind h
    ok_inj h; exact h.2.2.2.2.symm
  | Fails step fails failed =>
    refine ⟨(fun _ _ _ _ he => by cases he), fun _ => ?_⟩
    simp only at h
    peel_bind h
    peel_bind h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> (ok_inj h; first | exact h.2.2.2.2.symm | exact absurd h.1.1 (by unfold certcheck.CC_END opt_verify.VALID; decide))
  | Gc _ =>
    refine ⟨(fun _ _ _ _ he => by cases he), fun _ => ?_⟩
    try simp only at h
    peel_bind h
    ok_inj h; exact h.2.2.2.2.symm
  | End _ e =>
    simp only at h; ok_inj h <;> simp at h
  | Bad x =>
    refine ⟨(fun _ _ _ _ he => by cases he), fun _ => ?_⟩
    simp only at h; ok_inj h; exact h.2.2.2.2.symm

end BeamcProofs.CertCheck.CutEndLabel
