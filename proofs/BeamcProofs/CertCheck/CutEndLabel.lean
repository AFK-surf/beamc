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


open BeamcProofs.CertCheck.CutWalk (Avoid avoid_ok avoid_bind avoid_ite)

theorem avoid_elim {β : Type} {bad : β → Prop} {x : Result β} {y : β} (hav : Avoid bad x)
    (h : x = ok y) (hb : bad y) : False := hav y h hb

/-- An `Edge` end (every constructor listed, so `simp` reduces it). -/
@[simp] def segEdge : opt_verify.seg.SegEnd → Bool
  | .Edge _ _ => true
  | .Return _ => false
  | .TailCall _ _ _ => false
  | .Raise _ _ => false
  | .Unreachable => false

@[simp] def isEdge : Option opt_verify.seg.SegEnd → Bool
  | some e => segEdge e
  | none => false

/-- An `End` event (every constructor listed). -/
@[simp] def evEnd : certcheck_mach.Ev → Bool
  | .Barrier _ _ _ _ => false
  | .Branch _ _ _ => false
  | .Fails _ _ _ => false
  | .Gc _ => false
  | .End _ _ => true
  | .Bad _ => false

/-- A walk iteration that continues with an `End` event. -/
@[simp] def isEndCont : ControlFlow (BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState ×
    certcheck_mach.Cursor × certcheck_mach.Ev × Bool) (certcheck_mach.Ev ×
    BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState × certcheck_mach.Cursor) → Bool
  | cont x => evEnd x.2.2.2.1
  | done _ => false

/-- `resolve_end` gives an `Edge` end only from an `Edge` end, with the same block. -/
theorem resolveEnd_edge {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st1 : certcheck_mach.MState} {e : opt_verify.seg.SegEnd} {gb : Std.U32}
    {ws : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.resolve_end ar st e = ok (some (.Edge gb ws), ar1, st1)) :
    ∃ args, e = .Edge gb args := by
  cases e
  case Edge b args =>
    unfold certcheck_mach.resolve_end at h
    try simp only at h
    peel_bind h as ⟨a, ar2, st2⟩
    peel_bind h as bb
    split at h
    · ok_inj h <;> simp_all
    · ok_inj h
      simp only [Option.some.injEq, opt_verify.seg.SegEnd.Edge.injEq] at h
      obtain ⟨⟨rfl, -⟩, -⟩ := h
      exact ⟨args, rfl⟩
  all_goals
    refine (avoid_elim (bad := fun y : Option opt_verify.seg.SegEnd × BeamcCore.Opt.ssa_sym.sym.Arena ×
        certcheck_mach.MState => isEdge y.1 = true) ?_ h rfl).elim
    unfold certcheck_mach.resolve_end
    avoid_tac

set_option maxHeartbeats 3000000 in
/-- **The walk's `End` event**: it is raised at the cursor's step, from that step's segment end
(`end_of`) resolved by `resolve_end`. -/
theorem body_end {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {cur cur' : certcheck_mach.Cursor} {ev : certcheck_mach.Ev} {stp : Std.U32}
    {r : opt_verify.seg.SegEnd} {run' : Bool}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (cont (ar', st', cur', .End stp r, run'))) (hrun : run' = false) :
    stp = cur.step ∧ ∃ e0, certcheck_mach.end_of s cur.step = ok (some e0) ∧
      ∃ ar1 st1, certcheck_mach.resolve_end ar st e0 = ok (some r, ar1, st1) := by
  subst hrun
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte] at h
  split at h
  · (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
  peel_bind h
  split at h
  · (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
  peel_bind h
  peel_bind h as stp0
  split at h
  · -- Float
    split at h
    · peel_bind h
      split at h
      · (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
      peel_bind h
      peel_bind h
      split at h
      · (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
      peel_bind h
      peel_bind h
      peel_bind h
      peel_bind h as ⟨p, ar1, st1⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      split at h
      · (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
      split at h
      · (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
      · peel_bind h as ⟨b, ar2, st2⟩
        try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
        split at h <;> (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
    · peel_bind h as ⟨b, ar1, st1⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      split at h <;> (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
  · -- Stutter
    peel_bind h as ⟨b, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h <;> (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
  · -- Barrier
    peel_bind h as ⟨a, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    peel_bind h
    split at h
    · (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
    peel_bind h
    (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
  · -- Gc
    peel_bind h as ⟨b, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h <;> (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
  · -- Branch
    peel_bind h
    split at h
    · (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
    peel_bind h
    peel_bind h
    split at h
    · (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h as ⟨c, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h
    · (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
    peel_bind h as ⟨ar2, st2⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h <;> (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
  · -- Join
    peel_bind h as ⟨b, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h <;> (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
  · -- End
    peel_bind h as o with he
    cases o with
    | none => (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
    | some e0 =>
      try simp only at h
      peel_bind h as ⟨o1, ar1, st1⟩ with hr
      rcases o1 with _ | r'
      · change ok _ = _ at h; (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
      change ok _ = _ at h
      ok_inj h
      simp only [certcheck_mach.Ev.End.injEq] at h
      obtain ⟨rfl, rfl, rfl, ⟨h1, rfl⟩, -⟩ := h
      exact ⟨h1.symm, e0, he, ar1, st1, hr⟩

end BeamcProofs.CertCheck.CutEndLabel
