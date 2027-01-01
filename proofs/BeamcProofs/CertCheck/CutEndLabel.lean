import BeamcProofs.CertCheck.CutTrace
import BeamcProofs.CertCheck.CutWalk
import BeamcProofs.CertCheck.BarrierRow

/-! # The tgt walk's cursor at events (LV, `cut_sound` rank: the end cut from `find_cut`)

Pieces for tying `path_loop1`'s end label to the path's arm trace:

* `finishBarrier_cur`: an accepted barrier moves the cursor to the barrier step's `next`;
* `tgtEvent_cur`: `tgt_event` with `VALID` and no end moves the cursor only at a barrier (to the
  step's `next`); every other event keeps it.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutEndLabel

open BeamcCore.CertCheck

/-- **An accepted barrier moves the cursor to the step's `next`.** -/
theorem finishBarrier_cur {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {s : opt_verify.seg.Segment}
    {st st' : certcheck_mach.MState} {step : Std.U32} {results terms : Slice Std.U32}
    {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur')) :
    ∃ stp, s.steps.val[step.val]? = some stp ∧ cur' = { cur with step := stp.next } := by
  unfold certcheck_mach.finish_barrier at h
  peel_bind h as i with hi
  peel_bind h as stp with hstp
  obtain ⟨hl, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hstp
  have hi' := Result.ok_injective hi
  have hcv : i.val = step.val := by
    rw [← hi']; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  refine ⟨_, by rw [← hcv]; exact List.getElem?_eq_getElem hl, ?_⟩
  peel_bind h as bw
  change (if bw = true then _ else _) = _ at h
  split at h
  · peel_bind h as ⟨ws, k, ok1⟩ with h0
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
          peel_bind h
          peel_bind h
          peel_bind h
          peel_bind h as ⟨ar2, st4⟩
          peel_bind h
          ok_inj h
          obtain ⟨-, -, -, rfl⟩ := h
          rfl
      · ok_inj h <;> simp_all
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
    peel_bind h as ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, v6, v7', v8', v9', v10', vals⟩
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨ar1, res⟩
    change (Std.bind _ _) = _ at h
    peel_bind h
    change (Std.bind _ _) = _ at h
    peel_bind h as terms
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨b, ar3, st1, cur1⟩ with hf
    change (if b = true then _ else _) = _ at h
    split at h
    · rename_i hb
      subst hb
      peel_bind h as st1'
      peel_bind h
      peel_bind h
      peel_bind h
      peel_bind h
      change (ite _ _ _) = _ at h
      rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · peel_bind h; peel_bind h; peel_bind h; peel_bind h
        ok_inj h
        obtain ⟨-, -, -, -, rfl⟩ := h
        exact finishBarrier_cur hf
      · peel_bind h; peel_bind h; peel_bind h; peel_bind h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, -, -, -, rfl⟩ := e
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
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h; peel_bind h; peel_bind h; peel_bind h; peel_bind h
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
    · peel_bind h as bb1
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
/-- **The walk's `End` event**: it is raised at the cursor's step (an `End` step), the cursor kept,
from that step's segment end (`end_of`) resolved by `resolve_end`, which leaves the arena and state the event is
raised in. -/
theorem body_end {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {cur cur' : certcheck_mach.Cursor} {ev : certcheck_mach.Ev} {stp : Std.U32}
    {r : opt_verify.seg.SegEnd} {run' : Bool}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (cont (ar', st', cur', .End stp r, run'))) (hrun : run' = false) :
    stp = cur.step ∧ cur' = cur ∧
      (∃ stp0, s.steps.val[cur.step.val]? = some stp0 ∧ stp0.kind = .End) ∧
      ∃ e0, certcheck_mach.end_of s cur.step = ok (some e0) ∧
        certcheck_mach.resolve_end ar st e0 = ok (some r, ar', st') := by
  subst hrun
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte] at h
  split at h
  · (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
  peel_bind h as i2a with hi2a
  split at h
  · (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
  peel_bind h as i2 with hi2
  peel_bind h as stp0 with hstp
  have hs := BeamcProofs.CertCheck.CutWalk.step_at hi2 hstp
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
    rename_i op imm args hk
    -- BIFCMP-ROW-TRUSTED (a): the boundary is read from the runtime row (`BarrierRow`)
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · -- `B_BIFCMP` (main): every outcome is `Ev.Bad CM_ALIAS` or `Ev.Gc`
      peel_bind h as ⟨a0, ar0, st0⟩
      peel_bind h
      split at h
      · (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
      -- CMP-OPERANDS: both operands are terms
      peel_bind h
      split at h
      swap
      · (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
      peel_bind h as ⟨b0, ar0b, st0b⟩
      change (if b0 = true then _ else _) = _ at h
      split at h
      · peel_bind h
        peel_bind h
        peel_bind h
        (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
      · (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
    peel_bind h as ⟨a, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    peel_bind h
    split at h
    · (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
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
    rename_i hk
    peel_bind h as o with he
    cases o with
    | none => (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
    | some e0 =>
      try simp only at h
      peel_bind h as ⟨o1, ar1, st1⟩ with hr
      rcases o1 with _ | r'
      · change ok _ = _ at h; (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
      try simp only at h
      peel_bind h
      split at h
      · (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
      ok_inj h
      simp only [certcheck_mach.Ev.End.injEq] at h
      obtain ⟨rfl, rfl, rfl, ⟨h1, rfl⟩, -⟩ := h
      exact ⟨h1.symm, rfl, ⟨_, hs, hk⟩, e0, he, hr⟩

set_option maxHeartbeats 3000000 in
/-- The walk's `Bad` events carry a rejection constant, never `VALID`. -/
theorem body_bad {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {cur cur' : certcheck_mach.Cursor} {ev : certcheck_mach.Ev} {k : Std.U8} {run' : Bool}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (cont (ar', st', cur', .Bad k, run'))) (hrun : run' = false) :
    k ≠ opt_verify.VALID := by
  subst hrun
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte] at h
  split at h
  · (ok_inj h <;> (try simp only [reduceCtorEq, and_false, false_and, Bool.true_eq_false, certcheck_mach.Ev.Bad.injEq] at h) <;> (obtain ⟨-, -, -, rfl, -⟩ := h; first | (unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide) | (unfold certcheck_mach.CM_CHOICE opt_verify.VALID; decide) | (unfold certcheck_mach.CM_ALIAS opt_verify.VALID; decide)))
  peel_bind h as i2a with hi2a
  split at h
  · (ok_inj h <;> (try simp only [reduceCtorEq, and_false, false_and, Bool.true_eq_false, certcheck_mach.Ev.Bad.injEq] at h) <;> (obtain ⟨-, -, -, rfl, -⟩ := h; first | (unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide) | (unfold certcheck_mach.CM_CHOICE opt_verify.VALID; decide) | (unfold certcheck_mach.CM_ALIAS opt_verify.VALID; decide)))
  peel_bind h as i2 with hi2
  peel_bind h as stp0 with hstp
  have hs := BeamcProofs.CertCheck.CutWalk.step_at hi2 hstp
  split at h
  · -- Float
    split at h
    · peel_bind h
      split at h
      · (ok_inj h <;> (try simp only [reduceCtorEq, and_false, false_and, Bool.true_eq_false, certcheck_mach.Ev.Bad.injEq] at h) <;> (obtain ⟨-, -, -, rfl, -⟩ := h; first | (unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide) | (unfold certcheck_mach.CM_CHOICE opt_verify.VALID; decide) | (unfold certcheck_mach.CM_ALIAS opt_verify.VALID; decide)))
      peel_bind h
      peel_bind h
      split at h
      · (ok_inj h <;> (try simp only [reduceCtorEq, and_false, false_and, Bool.true_eq_false, certcheck_mach.Ev.Bad.injEq] at h) <;> (obtain ⟨-, -, -, rfl, -⟩ := h; first | (unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide) | (unfold certcheck_mach.CM_CHOICE opt_verify.VALID; decide) | (unfold certcheck_mach.CM_ALIAS opt_verify.VALID; decide)))
      peel_bind h
      peel_bind h
      peel_bind h
      peel_bind h as ⟨p, ar1, st1⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      split at h
      · (ok_inj h <;> (try simp only [reduceCtorEq, and_false, false_and, Bool.true_eq_false, certcheck_mach.Ev.Bad.injEq] at h) <;> (obtain ⟨-, -, -, rfl, -⟩ := h; first | (unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide) | (unfold certcheck_mach.CM_CHOICE opt_verify.VALID; decide) | (unfold certcheck_mach.CM_ALIAS opt_verify.VALID; decide)))
      split at h
      · (ok_inj h <;> (try simp only [reduceCtorEq, and_false, false_and, Bool.true_eq_false, certcheck_mach.Ev.Bad.injEq] at h) <;> (obtain ⟨-, -, -, rfl, -⟩ := h; first | (unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide) | (unfold certcheck_mach.CM_CHOICE opt_verify.VALID; decide) | (unfold certcheck_mach.CM_ALIAS opt_verify.VALID; decide)))
      · peel_bind h as ⟨b, ar2, st2⟩
        try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
        split at h <;> (ok_inj h <;> (try simp only [reduceCtorEq, and_false, false_and, Bool.true_eq_false, certcheck_mach.Ev.Bad.injEq] at h) <;> (obtain ⟨-, -, -, rfl, -⟩ := h; first | (unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide) | (unfold certcheck_mach.CM_CHOICE opt_verify.VALID; decide) | (unfold certcheck_mach.CM_ALIAS opt_verify.VALID; decide)))
    · peel_bind h as ⟨b, ar1, st1⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      split at h <;> (ok_inj h <;> (try simp only [reduceCtorEq, and_false, false_and, Bool.true_eq_false, certcheck_mach.Ev.Bad.injEq] at h) <;> (obtain ⟨-, -, -, rfl, -⟩ := h; first | (unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide) | (unfold certcheck_mach.CM_CHOICE opt_verify.VALID; decide) | (unfold certcheck_mach.CM_ALIAS opt_verify.VALID; decide)))
  · -- Stutter
    peel_bind h as ⟨b, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h <;> (ok_inj h <;> (try simp only [reduceCtorEq, and_false, false_and, Bool.true_eq_false, certcheck_mach.Ev.Bad.injEq] at h) <;> (obtain ⟨-, -, -, rfl, -⟩ := h; first | (unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide) | (unfold certcheck_mach.CM_CHOICE opt_verify.VALID; decide) | (unfold certcheck_mach.CM_ALIAS opt_verify.VALID; decide)))
  · -- Barrier
    rename_i op imm args hk
    -- BIFCMP-ROW-TRUSTED (a): the boundary is read from the runtime row (`BarrierRow`)
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · -- `B_BIFCMP` (main): every outcome is `Ev.Bad CM_ALIAS` or `Ev.Gc`
      peel_bind h as ⟨a0, ar0, st0⟩
      peel_bind h
      split at h
      · (ok_inj h <;> (try simp only [reduceCtorEq, and_false, false_and, Bool.true_eq_false, certcheck_mach.Ev.Bad.injEq] at h) <;> (obtain ⟨-, -, -, rfl, -⟩ := h; first | (unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide) | (unfold certcheck_mach.CM_CHOICE opt_verify.VALID; decide) | (unfold certcheck_mach.CM_ALIAS opt_verify.VALID; decide)))
      -- CMP-OPERANDS: both operands are terms
      peel_bind h
      split at h
      swap
      · (ok_inj h <;> (try simp only [reduceCtorEq, and_false, false_and, Bool.true_eq_false, certcheck_mach.Ev.Bad.injEq] at h) <;> (obtain ⟨-, -, -, rfl, -⟩ := h; first | (unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide) | (unfold certcheck_mach.CM_CHOICE opt_verify.VALID; decide) | (unfold certcheck_mach.CM_ALIAS opt_verify.VALID; decide)))
      peel_bind h as ⟨b0, ar0b, st0b⟩
      change (if b0 = true then _ else _) = _ at h
      split at h
      · peel_bind h
        peel_bind h
        peel_bind h
        (ok_inj h <;> (try simp only [reduceCtorEq, and_false, false_and, Bool.true_eq_false, certcheck_mach.Ev.Bad.injEq] at h) <;> (obtain ⟨-, -, -, rfl, -⟩ := h; first | (unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide) | (unfold certcheck_mach.CM_CHOICE opt_verify.VALID; decide) | (unfold certcheck_mach.CM_ALIAS opt_verify.VALID; decide)))
      · (ok_inj h <;> (try simp only [reduceCtorEq, and_false, false_and, Bool.true_eq_false, certcheck_mach.Ev.Bad.injEq] at h) <;> (obtain ⟨-, -, -, rfl, -⟩ := h; first | (unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide) | (unfold certcheck_mach.CM_CHOICE opt_verify.VALID; decide) | (unfold certcheck_mach.CM_ALIAS opt_verify.VALID; decide)))
    peel_bind h as ⟨a, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    peel_bind h
    split at h
    · (ok_inj h <;> (try simp only [reduceCtorEq, and_false, false_and, Bool.true_eq_false, certcheck_mach.Ev.Bad.injEq] at h) <;> (obtain ⟨-, -, -, rfl, -⟩ := h; first | (unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide) | (unfold certcheck_mach.CM_CHOICE opt_verify.VALID; decide) | (unfold certcheck_mach.CM_ALIAS opt_verify.VALID; decide)))
    peel_bind h
    split at h
    · (ok_inj h <;> (try simp only [reduceCtorEq, and_false, false_and, Bool.true_eq_false, certcheck_mach.Ev.Bad.injEq] at h) <;> (obtain ⟨-, -, -, rfl, -⟩ := h; first | (unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide) | (unfold certcheck_mach.CM_CHOICE opt_verify.VALID; decide) | (unfold certcheck_mach.CM_ALIAS opt_verify.VALID; decide)))
    peel_bind h
    (ok_inj h <;> (try simp only [reduceCtorEq, and_false, false_and, Bool.true_eq_false, certcheck_mach.Ev.Bad.injEq] at h) <;> (obtain ⟨-, -, -, rfl, -⟩ := h; first | (unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide) | (unfold certcheck_mach.CM_CHOICE opt_verify.VALID; decide) | (unfold certcheck_mach.CM_ALIAS opt_verify.VALID; decide)))
  · -- Gc
    peel_bind h as ⟨b, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h <;> (ok_inj h <;> (try simp only [reduceCtorEq, and_false, false_and, Bool.true_eq_false, certcheck_mach.Ev.Bad.injEq] at h) <;> (obtain ⟨-, -, -, rfl, -⟩ := h; first | (unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide) | (unfold certcheck_mach.CM_CHOICE opt_verify.VALID; decide) | (unfold certcheck_mach.CM_ALIAS opt_verify.VALID; decide)))
  · -- Branch
    peel_bind h
    split at h
    · (ok_inj h <;> (try simp only [reduceCtorEq, and_false, false_and, Bool.true_eq_false, certcheck_mach.Ev.Bad.injEq] at h) <;> (obtain ⟨-, -, -, rfl, -⟩ := h; first | (unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide) | (unfold certcheck_mach.CM_CHOICE opt_verify.VALID; decide) | (unfold certcheck_mach.CM_ALIAS opt_verify.VALID; decide)))
    peel_bind h
    peel_bind h
    split at h
    · (ok_inj h <;> (try simp only [reduceCtorEq, and_false, false_and, Bool.true_eq_false, certcheck_mach.Ev.Bad.injEq] at h) <;> (obtain ⟨-, -, -, rfl, -⟩ := h; first | (unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide) | (unfold certcheck_mach.CM_CHOICE opt_verify.VALID; decide) | (unfold certcheck_mach.CM_ALIAS opt_verify.VALID; decide)))
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h as ⟨c, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h
    · (ok_inj h <;> (try simp only [reduceCtorEq, and_false, false_and, Bool.true_eq_false, certcheck_mach.Ev.Bad.injEq] at h) <;> (obtain ⟨-, -, -, rfl, -⟩ := h; first | (unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide) | (unfold certcheck_mach.CM_CHOICE opt_verify.VALID; decide) | (unfold certcheck_mach.CM_ALIAS opt_verify.VALID; decide)))
    peel_bind h as ⟨ar2, st2⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h <;> (ok_inj h <;> (try simp only [reduceCtorEq, and_false, false_and, Bool.true_eq_false, certcheck_mach.Ev.Bad.injEq] at h) <;> (obtain ⟨-, -, -, rfl, -⟩ := h; first | (unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide) | (unfold certcheck_mach.CM_CHOICE opt_verify.VALID; decide) | (unfold certcheck_mach.CM_ALIAS opt_verify.VALID; decide)))
  · -- Join
    peel_bind h as ⟨b, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h <;> (ok_inj h <;> (try simp only [reduceCtorEq, and_false, false_and, Bool.true_eq_false, certcheck_mach.Ev.Bad.injEq] at h) <;> (obtain ⟨-, -, -, rfl, -⟩ := h; first | (unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide) | (unfold certcheck_mach.CM_CHOICE opt_verify.VALID; decide) | (unfold certcheck_mach.CM_ALIAS opt_verify.VALID; decide)))
  · -- End
    rename_i hk
    peel_bind h as o with he
    cases o with
    | none => (ok_inj h <;> (try simp only [reduceCtorEq, and_false, false_and, Bool.true_eq_false, certcheck_mach.Ev.Bad.injEq] at h) <;> (obtain ⟨-, -, -, rfl, -⟩ := h; first | (unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide) | (unfold certcheck_mach.CM_CHOICE opt_verify.VALID; decide) | (unfold certcheck_mach.CM_ALIAS opt_verify.VALID; decide)))
    | some e0 =>
      try simp only at h
      peel_bind h as ⟨o1, ar1, st1⟩ with hr
      rcases o1 with _ | r'
      · change ok _ = _ at h; (ok_inj h <;> (try simp only [reduceCtorEq, and_false, false_and, Bool.true_eq_false, certcheck_mach.Ev.Bad.injEq] at h) <;> (obtain ⟨-, -, -, rfl, -⟩ := h; first | (unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide) | (unfold certcheck_mach.CM_CHOICE opt_verify.VALID; decide) | (unfold certcheck_mach.CM_ALIAS opt_verify.VALID; decide)))
      try simp only at h
      peel_bind h
      split at h
      · (ok_inj h <;> (try simp only [reduceCtorEq, and_false, false_and, Bool.true_eq_false, certcheck_mach.Ev.Bad.injEq] at h) <;> (obtain ⟨-, -, -, rfl, -⟩ := h; first | (unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide) | (unfold certcheck_mach.CM_CHOICE opt_verify.VALID; decide) | (unfold certcheck_mach.CM_ALIAS opt_verify.VALID; decide)))
      (ok_inj h <;> (try simp only [reduceCtorEq, and_false, false_and, Bool.true_eq_false, certcheck_mach.Ev.Bad.injEq] at h) <;> (obtain ⟨-, -, -, rfl, -⟩ := h; first | (unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide) | (unfold certcheck_mach.CM_CHOICE opt_verify.VALID; decide) | (unfold certcheck_mach.CM_ALIAS opt_verify.VALID; decide)))

set_option maxHeartbeats 3000000 in
/-- **The walk's barrier event** is raised at the cursor's step, a plain step, the cursor kept, and
that step is no `B_BIFCMP` barrier (`next_event` handles `B_BIFCMP` in place, as a `Gc` event) and has the
event's `op`. -/
theorem body_barrier' {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {cur cur' : certcheck_mach.Cursor} {ev : certcheck_mach.Ev} {step op : Std.U32}
    {imm : alloc.vec.Vec Std.U64} {a : alloc.vec.Vec Std.U32} {run' : Bool}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (cont (ar', st', cur', .Barrier step op imm a, run'))) (hrun : run' = false) :
    (step = cur.step ∧ cur' = cur ∧
      ∃ stp0, s.steps.val[cur.step.val]? = some stp0 ∧
        BeamcProofs.CertCheck.ArmsReach.Plain stp0.kind) ∧
    (∃ stp imm' args' roots', s.steps.val[step.val]? = some stp ∧ stp.kind = .Barrier op imm' args' roots') ∧
    ∀ stp, s.steps.val[step.val]? = some stp → ∀ op' imm' args' roots',
      stp.kind = .Barrier op' imm' args' roots' → op' ≠ mach_verify.segprod.B_BIFCMP ∧ op' = op := by
  subst hrun
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte] at h
  split at h
  · (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
  peel_bind h as i2a with hi2a
  split at h
  · (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
  peel_bind h as i2 with hi2
  peel_bind h as stp0 with hstp
  have hs := BeamcProofs.CertCheck.CutWalk.step_at hi2 hstp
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
    rename_i op imm args hk
    -- BIFCMP-ROW-TRUSTED (a): the boundary is read from the runtime row (`BarrierRow`)
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · -- `B_BIFCMP` (main): every outcome is `Ev.Bad CM_ALIAS` or `Ev.Gc`
      peel_bind h as ⟨a0, ar0, st0⟩
      peel_bind h
      split at h
      · (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
      -- CMP-OPERANDS: both operands are terms
      peel_bind h
      split at h
      swap
      · (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
      peel_bind h as ⟨b0, ar0b, st0b⟩
      change (if b0 = true then _ else _) = _ at h
      split at h
      · peel_bind h
        peel_bind h
        peel_bind h
        (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
      · (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
    rename_i hne
    peel_bind h as ⟨a, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    peel_bind h
    split at h
    · (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
    peel_bind h
    split at h
    · (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
    peel_bind h
    ok_inj h
    simp only [certcheck_mach.Ev.Barrier.injEq] at h
    obtain ⟨-, -, rfl, ⟨h1, h2, -⟩, -⟩ := h
    have hk2 := hk
    rw [h2] at hk2
    refine ⟨⟨h1.symm, rfl, _, hs, by rw [hk]; trivial⟩, ⟨_, _, _, _, by rw [← h1]; exact hs, hk2⟩, fun stp hstp' op' imm' args' roots' hk' => ?_⟩
    rw [← h1, hs] at hstp'
    cases hstp'
    rw [hk] at hk'
    cases hk'
    exact ⟨hne, h2⟩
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
    rename_i hk
    peel_bind h as o with he
    cases o with
    | none => (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
    | some e0 =>
      try simp only at h
      peel_bind h as ⟨o1, ar1, st1⟩ with hr
      rcases o1 with _ | r'
      · change ok _ = _ at h; (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
      try simp only at h
      peel_bind h
      split at h
      · (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)
      (ok_inj h <;> simp only [reduceCtorEq, and_false, false_and, and_self, Bool.true_eq_false] at h)


/-! ## The walk ends at the trace's last step -/

open BeamcProofs.CertCheck.CutWalk (CurRun Moved WalkRun iter_cursor inv_end inv_plain)
open BeamcProofs.CertCheck.ArmsReach (ArmRun)

theorem getLast_of_drop {α : Type} {l : List α} {n : Nat} {x : α} (h : l.drop n = [x]) :
    l.getLast? = some x := by
  induction l generalizing n with
  | nil => simp at h
  | cons a t ih =>
    cases n with
    | zero =>
      simp only [List.drop_zero, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | succ n =>
      simp only [List.drop_succ_cons] at h
      have := ih h
      cases t with
      | nil => simp at h
      | cons b t' => rw [List.getLast?_cons_cons]; exact this

theorem drop_succ_of {α : Type} {l : List α} {n : Nat} {x : α} {t : List α}
    (h : l.drop n = x :: t) : l.drop (n + 1) = t := by
  rw [← List.drop_drop, h]; rfl

theorem body_none {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {cur : certcheck_mach.Cursor} {ev : certcheck_mach.Ev} {z}
    (hn : cur.step = ssa_sym.sym.NONE)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true = ok (cont z)) :
    z = (ar, st, cur, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, false) := by
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, hn] at h
  ok_inj h
  exact h.symm

/-- What the walk ends with: the trace's last step is the cursor's, and the end `r` is that step's
segment end resolved. -/
def EndFacts (s : opt_verify.seg.Segment) (tr : List (Nat × Nat)) (cur : certcheck_mach.Cursor)
    (r : opt_verify.seg.SegEnd) : Prop :=
  tr.getLast? = some (cur.step.val, 0) ∧ ∃ e0, certcheck_mach.end_of s cur.step = ok (some e0) ∧
    ∃ a0 s0 ar1 st1, certcheck_mach.resolve_end a0 s0 e0 = ok (some r, ar1, st1)

/-- **The walk invariant over the trace**: after `n` iterations a running state's cursor starts the
trace's rest (or is past the segment); a stopped state's event is a rejection, a moved event with
the cursor at the rest, a barrier at the cursor's (plain) step whose successor starts the rest, or
the end at the trace's last step. -/
def RunInv (s : opt_verify.seg.Segment) (ch : Slice Std.U32) (tr : List (Nat × Nat)) (n : Nat)
    (y : BeamcProofs.RouteB.Checker.Walk.WState) : Prop :=
  (y.2.2.2.2 = true → CurRun s ch y.2.2.1 (tr.drop n) ∨ y.2.2.1.step = ssa_sym.sym.NONE) ∧
  (y.2.2.2.2 = false →
    (∃ k, y.2.2.2.1 = .Bad k ∧ k ≠ opt_verify.VALID) ∨
    (Moved y.2.2.2.1 ∧ (CurRun s ch y.2.2.1 (tr.drop n) ∨ y.2.2.1.step = ssa_sym.sym.NONE)) ∨
    (∃ op imm a stp, y.2.2.2.1 = .Barrier y.2.2.1.step op imm a ∧
      s.steps.val[y.2.2.1.step.val]? = some stp ∧
      ArmRun s stp.next.val (ch.val.drop y.2.2.1.choice.val) (tr.drop n)) ∨
    (∃ r, y.2.2.2.1 = .End y.2.2.1.step r ∧ EndFacts s tr y.2.2.1 r))

/-- `body_barrier'`'s first half. -/
theorem body_barrier {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {cur cur' : certcheck_mach.Cursor} {ev : certcheck_mach.Ev} {step op : Std.U32}
    {imm : alloc.vec.Vec Std.U64} {a : alloc.vec.Vec Std.U32} {run' : Bool}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (cont (ar', st', cur', .Barrier step op imm a, run'))) (hrun : run' = false) :
    step = cur.step ∧ cur' = cur ∧
      ∃ stp0, s.steps.val[cur.step.val]? = some stp0 ∧
        BeamcProofs.CertCheck.ArmsReach.Plain stp0.kind :=
  (body_barrier' h hrun).1

/-- **A `Barrier` event is of its step's operation**, and that is not `B_BIFCMP`: the walk raises a `Barrier` event for
no `B_BIFCMP` step (it reads the call's meaning itself). -/
theorem barrierEv_op {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st' : certcheck_mach.MState}
    {cur' : certcheck_mach.Cursor} {step op : Std.U32}
    {imm : alloc.vec.Vec Std.U64} {a : alloc.vec.Vec Std.U32}
    (h : BeamcProofs.RouteB.Checker.Walk.Iter s choices y
      (ar', st', cur', .Barrier step op imm a, false))
    {stp : opt_verify.seg.SymStep} (hs : s.steps.val[step.val]? = some stp) {op' imm' args' roots'}
    (hk : stp.kind = .Barrier op' imm' args' roots') : op' = op := by
  obtain ⟨ar, st, cur, ev, run⟩ := y
  have hr : run = true := BeamcProofs.RouteB.Checker.Walk.iter_running h
  subst hr
  exact ((body_barrier' h rfl).2.2 stp hs op' imm' args' roots' hk).2

/-- **A `Barrier` event's step** is a barrier of the event's operation. -/
theorem barrierEv_step {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st' : certcheck_mach.MState}
    {cur' : certcheck_mach.Cursor} {step op : Std.U32}
    {imm : alloc.vec.Vec Std.U64} {a : alloc.vec.Vec Std.U32}
    (h : BeamcProofs.RouteB.Checker.Walk.Iter s choices y
      (ar', st', cur', .Barrier step op imm a, false)) :
    ∃ stp imm' args' roots', s.steps.val[step.val]? = some stp ∧ stp.kind = .Barrier op imm' args' roots' := by
  obtain ⟨ar, st, cur, ev, run⟩ := y
  have hr : run = true := BeamcProofs.RouteB.Checker.Walk.iter_running h
  subst hr
  exact (body_barrier' h rfl).2.1

set_option maxHeartbeats 1000000 in
theorem runInv_iter {s : opt_verify.seg.Segment} {ch : Slice Std.U32} {tr : List (Nat × Nat)}
    {n : Nat} {y z : BeamcProofs.RouteB.Checker.Walk.WState}
    (I : RunInv s ch tr n y) (hit : BeamcProofs.RouteB.Checker.Walk.Iter s ch y z) :
    RunInv s ch tr (n + 1) z := by
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hit
  obtain ⟨ar, st, cur, ev, run⟩ := y
  obtain ⟨ar', st', cur', ev', run'⟩ := z
  simp only at hr
  subst hr
  unfold BeamcProofs.RouteB.Checker.Walk.Iter at hit
  simp only at hit
  rcases I.1 rfl with run0 | hn
  swap
  · have e := body_none hn hit
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
    refine ⟨(fun h => by cases h), fun _ => .inl ⟨_, rfl, ?_⟩⟩
    unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide
  cases run'
  · -- stopped
    refine ⟨(fun h => by cases h), fun _ => ?_⟩
    simp only
    cases ev' with
    | Bad k => exact .inl ⟨k, rfl, body_bad hit rfl⟩
    | End stp r =>
      obtain ⟨rfl, rfl, ⟨stp0, hs, hk⟩, e0, he, hres⟩ := body_end hit rfl
      obtain ⟨-, hd⟩ := inv_end run0 hs hk
      exact .inr (.inr (.inr ⟨r, rfl, getLast_of_drop hd, e0, he, ar, st, _, _, hres⟩))
    | Barrier step op imm a =>
      obtain ⟨rfl, rfl, stp0, hs, hpl⟩ := body_barrier hit rfl
      obtain ⟨tr', hd, r⟩ := inv_plain run0 hs hpl
      exact .inr (.inr (.inl ⟨op, imm, a, stp0, rfl, hs, by rw [drop_succ_of hd]; exact r⟩))
    | Branch a b c =>
      obtain ⟨c0, tr', hd, hcase⟩ := iter_cursor hit (fun _ k he => by cases he) run0
      rcases hcase with ⟨h1, -⟩ | ⟨-, hmv, hc⟩ | ⟨-, -, hat, -⟩
      · cases h1
      · refine .inr (.inl ⟨hmv, ?_⟩)
        rw [drop_succ_of hd]
        rcases hc with hc | ⟨-, hn⟩
        · exact .inl hc
        · exact .inr hn
      · rcases hat with ⟨_, _, _, he⟩ | ⟨_, he⟩ <;> cases he
    | Fails a b c =>
      obtain ⟨c0, tr', hd, hcase⟩ := iter_cursor hit (fun _ k he => by cases he) run0
      rcases hcase with ⟨h1, -⟩ | ⟨-, hmv, hc⟩ | ⟨-, -, hat, -⟩
      · cases h1
      · refine .inr (.inl ⟨hmv, ?_⟩)
        rw [drop_succ_of hd]
        rcases hc with hc | ⟨-, hn⟩
        · exact .inl hc
        · exact .inr hn
      · rcases hat with ⟨_, _, _, he⟩ | ⟨_, he⟩ <;> cases he
    | Gc a =>
      obtain ⟨c0, tr', hd, hcase⟩ := iter_cursor hit (fun _ k he => by cases he) run0
      rcases hcase with ⟨h1, -⟩ | ⟨-, hmv, hc⟩ | ⟨-, -, hat, -⟩
      · cases h1
      · refine .inr (.inl ⟨hmv, ?_⟩)
        rw [drop_succ_of hd]
        rcases hc with hc | ⟨-, hn⟩
        · exact .inl hc
        · exact .inr hn
      · rcases hat with ⟨_, _, _, he⟩ | ⟨_, he⟩ <;> cases he
  · -- running
    refine ⟨fun _ => ?_, (fun h => by cases h)⟩
    obtain ⟨c0, tr', hd, hcase⟩ := iter_cursor hit (fun h => by cases h) run0
    rcases hcase with ⟨-, hc⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · simp only
      rw [drop_succ_of hd]; exact .inl hc
    · cases h1
    · cases h1

theorem runInv_event {s : opt_verify.seg.Segment} {ch : Slice Std.U32} {tr : List (Nat × Nat)}
    {n : Nat} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    {ps ps1 : certcheck_mach.path_check.P}
    (I : RunInv s ch tr n (ar, st, cur, ev, false))
    (ht : certcheck_mach.path_check.tgt_event ar s st ps cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    RunInv s ch tr n (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) := by
  refine ⟨fun _ => ?_, (fun h => by cases h)⟩
  simp only
  obtain ⟨hbar, hkeep⟩ := tgtEvent_cur ht
  rcases I.2 rfl with ⟨k, hev, hk⟩ | ⟨hmv, hc⟩ | ⟨op, imm, a, stp, hev, hs, r⟩ | ⟨r, hev, -⟩
  · simp only at hev
    subst hev
    unfold certcheck_mach.path_check.tgt_event at ht
    simp only at ht
    ok_inj ht
    exact absurd ht.1.1 hk
  · simp only at hmv hc
    have : cur2 = cur := hkeep (by
      intro a b c d he
      rcases hmv with ⟨_, _, _, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, h'⟩ <;> rw [he] at h' <;> cases h')
    rw [this]; exact hc
  · simp only at hev hs r
    obtain ⟨stp', hs', rfl⟩ := hbar _ _ _ _ hev
    rw [hs] at hs'
    cases hs'
    exact .inl r
  · simp only at hev
    subst hev
    unfold certcheck_mach.path_check.tgt_event at ht
    simp only at ht
    ok_inj ht
    simp at ht

/-- **The walk invariant along a `WalkRun`** from a running start whose cursor starts the trace. -/
theorem runInv_walk {s : opt_verify.seg.Segment} {ch : Slice Std.U32} {cfg : CutWalk.SmfCtx}
    {tr : List (Nat × Nat)}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    {q0 : CutWalk.SmfState}
    {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState} {ps : certcheck_mach.path_check.P}
    {q : CutWalk.SmfState}
    (w : WalkRun s ch cfg x0 ps0 q0 n y ps q) (h0 : x0.2.2.2.2 = true) (c0 : CurRun s ch x0.2.2.1 tr) :
    RunInv s ch tr n y := by
  induction w with
  | refl => exact ⟨fun _ => .inl (by simpa using c0), fun h => by rw [h0] at h; cases h⟩
  | iter _ hit ih => exact runInv_iter ih hit
  | event _ ht hsmf ih =>
    have h1 := runInv_event ih ht
    have hf := hsmf.frame
    unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hf
    exact h1

/-- **The walk's end is the trace's last step's segment end.** -/
theorem walk_end {s : opt_verify.seg.Segment} {ch : Slice Std.U32} {cfg : CutWalk.SmfCtx}
    {tr : List (Nat × Nat)}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    {q0 : CutWalk.SmfState} {n : Nat}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {cur : certcheck_mach.Cursor} {stp : Std.U32} {e : opt_verify.seg.SegEnd}
    {ps : certcheck_mach.path_check.P} {q : CutWalk.SmfState}
    (w : WalkRun s ch cfg x0 ps0 q0 n (ar, st, cur, .End stp e, false) ps q) (h0 : x0.2.2.2.2 = true)
    (c0 : CurRun s ch x0.2.2.1 tr) : EndFacts s tr cur e := by
  rcases (runInv_walk w h0 c0).2 rfl with ⟨k, hev, -⟩ | ⟨hmv, -⟩ | ⟨_, _, _, _, hev, -⟩ | ⟨r, hev, hf⟩
  · cases hev
  · rcases hmv with ⟨_, _, _, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, h'⟩ <;> cases h'
  · cases hev
  · simp only [certcheck_mach.Ev.End.injEq] at hev
    obtain ⟨-, rfl⟩ := hev
    exact hf


/-- `resolve_end` keeps an `Edge` end an edge to the same block. -/
theorem resolveEnd_of_edge {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st1 : certcheck_mach.MState} {b : Std.U32}
    {args : alloc.vec.Vec Std.U32} {r : opt_verify.seg.SegEnd}
    (h : certcheck_mach.resolve_end ar st (.Edge b args) = ok (some r, ar1, st1)) : ∃ ws, r = .Edge b ws := by
  unfold certcheck_mach.resolve_end at h
  try simp only at h
  peel_bind h as ⟨a, ar2, st2⟩
  peel_bind h as bb
  split at h
  · ok_inj h <;> simp_all
  · peel_bind h as bb1
    split at h
    · ok_inj h <;> simp_all
    · ok_inj h
      simp only [Option.some.injEq] at h
      exact ⟨_, h.1.symm⟩

/-- **The trace ends at an edge**: its last step's segment end is an `Edge`. -/
def EndsEdge (s : opt_verify.seg.Segment) (tr : List (Nat × Nat)) : Prop :=
  ∃ (stU gb : Std.U32) (args : alloc.vec.Vec Std.U32), tr.getLast? = some (stU.val, 0) ∧
    certcheck_mach.end_of s stU = ok (some (.Edge gb args))

/-- The walk of a trace that ends at an edge ends with one. -/
theorem EndsEdge.edge {s : opt_verify.seg.Segment} {tr : List (Nat × Nat)} (h : EndsEdge s tr)
    {cur : certcheck_mach.Cursor} {r : opt_verify.seg.SegEnd} (hf : EndFacts s tr cur r) :
    ∃ gb ws, r = .Edge gb ws := by
  obtain ⟨stU, gb, args, hl, he⟩ := h
  obtain ⟨hl2, e0, he0, a0, s0, ar1, st1, hres⟩ := hf
  rw [hl] at hl2
  simp only [Option.some.injEq, Prod.mk.injEq, and_true] at hl2
  obtain rfl : stU = cur.step := UScalar.eq_of_val_eq hl2
  rw [he] at he0
  obtain rfl := Option.some.inj (Result.ok_injective he0)
  obtain ⟨ws, rfl⟩ := resolveEnd_of_edge hres
  exact ⟨gb, ws, rfl⟩

/-- **A run's trace is determined by its arms.** -/
theorem armRun_func {s : opt_verify.seg.Segment} {st : Nat} {a1 : List Std.U32}
    {t1 : List (Nat × Nat)} (r1 : ArmRun s st a1 t1) :
    ∀ {a2 t2}, ArmRun s st a2 t2 → a1 = a2 → t1 = t2 := by
  induction r1 with
  | stop hs hk =>
    intro a2 t2 r2 he
    cases r2 with
    | stop => rfl
    | fail hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | pass hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | float hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | branch hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | plain hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; exact hk'.elim
  | fail hs hk hf =>
    intro a2 t2 r2 he
    cases r2 with
    | stop hs' hk' => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | fail => rfl
    | pass => (first | (simp at he; done) | (have h' := congrArg (fun l : List Std.U32 => l.head?.map (·.val)) he; simp at h'))
    | float hs' _ hf' _ => rw [hs] at hs'; cases hs'; exact absurd hf' hf
    | branch hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | plain hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; exact hk'.elim
  | pass hs hk hf r ih =>
    intro a2 t2 r2 he
    cases r2 with
    | stop hs' hk' => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | fail => (first | (simp at he; done) | (have h' := congrArg (fun l : List Std.U32 => l.head?.map (·.val)) he; simp at h'))
    | pass hs' _ _ r' =>
      rw [hs] at hs'; cases hs'
      simp only [List.cons.injEq, true_and] at he
      rw [ih r' he]
    | float hs' _ hf' _ => rw [hs] at hs'; cases hs'; exact absurd hf' hf
    | branch hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | plain hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; exact hk'.elim
  | float hs hk hf r ih =>
    intro a2 t2 r2 he
    cases r2 with
    | stop hs' hk' => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | fail hs' _ hf' => rw [hs] at hs'; cases hs'; exact absurd hf hf'
    | pass hs' _ hf' _ => rw [hs] at hs'; cases hs'; exact absurd hf hf'
    | float hs' _ _ r' =>
      rw [hs] at hs'; cases hs'
      rw [ih r' he]
    | branch hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | plain hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; exact hk'.elim
  | branch hs hk ha r ih =>
    intro a2 t2 r2 he
    cases r2 with
    | stop hs' hk' => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | fail hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | pass hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | float hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | branch hs' hk' ha' r' =>
      rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
      simp only [List.cons.injEq] at he
      obtain ⟨rfl, ht⟩ := he
      rw [ih r' ht]
    | plain hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; exact hk'.elim
  | plain hs hk r ih =>
    intro a2 t2 r2 he
    cases r2 with
    | stop hs' hk' => rw [hs] at hs'; cases hs'; rw [hk'] at hk; exact hk.elim
    | fail hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk'] at hk; exact hk.elim
    | pass hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk'] at hk; exact hk.elim
    | float hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk'] at hk; exact hk.elim
    | branch hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk'] at hk; exact hk.elim
    | plain hs' _ r' =>
      rw [hs] at hs'; cases hs'
      rw [ih r' he]

/-- **The end cut of a path's trace** (`find_cut` of the tgt end label, as the checker computes it):
the trace's last step is an `End` step whose segment end is an edge to `gb`, and `find_cut` of
`gb` is `ec`. -/
def EndCutIs (cut : BeamcCore.Opt.opt_verify.cut.CutCert) (s : opt_verify.seg.Segment) (tr : List (Nat × Nat))
    (ec : Nat) : Prop :=
  ∃ (stU gb ecU : Std.U32) (args : alloc.vec.Vec Std.U32),
    tr.getLast? = some (stU.val, 0) ∧
    certcheck_mach.end_of s stU = ok (some (.Edge gb args)) ∧
    opt_verify.cut.find_cut (alloc.vec.Vec.deref cut.cuts) gb = ok ecU ∧
    ec = (UScalar.cast .Usize ecU).val

theorem endCutIs_unique {cut : BeamcCore.Opt.opt_verify.cut.CutCert} {s : opt_verify.seg.Segment}
    {tr : List (Nat × Nat)} {a b : Nat} (ha : EndCutIs cut s tr a) (hb : EndCutIs cut s tr b) :
    a = b := by
  obtain ⟨st1, gb1, e1, ar1, hl1, he1, hf1, rfl⟩ := ha
  obtain ⟨st2, gb2, e2, ar2, hl2, he2, hf2, rfl⟩ := hb
  rw [hl1] at hl2
  simp only [Option.some.injEq, Prod.mk.injEq, and_true] at hl2
  have hst : st1 = st2 := UScalar.eq_of_val_eq hl2
  subst hst
  rw [he1] at he2
  simp only [Result.ok.injEq, Option.some.injEq, opt_verify.seg.SegEnd.Edge.injEq] at he2
  obtain ⟨rfl, -⟩ := he2
  rw [hf1] at hf2
  cases Result.ok_injective hf2
  rfl

open Classical in
/-- The end cut of trace `tr` (`0` when it has none: a path ending in an exit, not at a cut). -/
noncomputable def endCutOfTrace (cut : BeamcCore.Opt.opt_verify.cut.CutCert) (s : opt_verify.seg.Segment)
    (tr : List (Nat × Nat)) : Nat :=
  if h : ∃ ec, EndCutIs cut s tr ec then h.choose else 0

theorem endCutOfTrace_eq {cut : BeamcCore.Opt.opt_verify.cut.CutCert} {s : opt_verify.seg.Segment}
    {tr : List (Nat × Nat)} {ec : Nat} (h : EndCutIs cut s tr ec) : endCutOfTrace cut s tr = ec := by
  unfold endCutOfTrace
  rw [dif_pos ⟨ec, h⟩]
  exact endCutIs_unique (Classical.choose_spec ⟨ec, h⟩) h

end BeamcProofs.CertCheck.CutEndLabel
