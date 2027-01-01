import BeamcProofs.RouteB.Checker.WalkStateAt
import BeamcProofs.CertCheck.CutShape
import BeamcProofs.CertCheck.BarrierRow

/-!
# A path's source moves at a barrier event only (SRC-MOVE; LV)

`CutShape.srcAt` says where a listed path's source moves: at a paired barrier step (`barrierAt`: any `Barrier` but
the target-only `B_BIFCMP`) and at the path's last step. Here: the walk stops at a `Barrier` event exactly at such a
step (`iter_barrier_iff`), and the step the walk is at after `i` iterations is the trace's `i`-th (`cursor_at`). So
before the last step a path's source moves exactly when the walk's event is a barrier (`srcAt_iff`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.ArmsReach
open BeamcProofs.CertCheck.CutShape (barrierAt srcAt)
open BeamcProofs.CertCheck.CutEndLabel
open BeamcProofs.RouteB.Checker.Walk (WState Iter)

variable {World : Type}

/-- `barrierAt` at a step of known kind. -/
theorem barrierAt_of {s : opt_verify.seg.Segment} {n : Nat} {stp : opt_verify.seg.SymStep}
    (hs : s.steps.val[n]? = some stp) :
    barrierAt s n = (match stp.kind with
      | .Barrier op _ _ _ => op != mach_verify.segprod.B_BIFCMP
      | _ => false) := by
  unfold barrierAt
  simp only [hs]
  cases stp.kind <;> rfl

set_option maxHeartbeats 3000000 in
/-- **The walk stops at a `Barrier` event exactly at a paired barrier step.** -/
theorem iter_barrier_iff {s : opt_verify.seg.Segment} {choices : Slice Std.U32} {y : WState}
    {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st' : certcheck_mach.MState} {cur' : certcheck_mach.Cursor}
    {ev' : certcheck_mach.Ev} {run' : Bool} (h : Iter s choices y (ar', st', cur', ev', run'))
    (nb : run' = false → ∀ k, ev' ≠ .Bad k) :
    barrierAt s y.2.2.1.step.val = true ↔ run' = false ∧ ∃ a b c d, ev' = .Barrier a b c d := by
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running h
  obtain ⟨ar, st, cur, ev, run⟩ := y
  simp only at hr
  subst hr
  unfold Iter at h
  simp only at h ⊢
  -- an iteration that goes on, one that stops with another event, and one that rejects
  have go : ∀ {z : WState}, barrierAt s cur.step.val = false → z.2.2.2.2 = true →
      (ok (cont z) : Result (ControlFlow WState (certcheck_mach.Ev × BeamcCore.Opt.ssa_sym.sym.Arena ×
        certcheck_mach.MState × certcheck_mach.Cursor))) = ok (cont (ar', st', cur', ev', run')) →
      (barrierAt s cur.step.val = true ↔ run' = false ∧ ∃ a b c d, ev' = .Barrier a b c d) := by
    intro z hb hz e
    cases Result.ok_injective e
    simp only at hz
    simp [hb, hz]
  have other : ∀ {z : WState}, barrierAt s cur.step.val = false → (∀ a b c d, z.2.2.2.1 ≠ .Barrier a b c d) →
      (ok (cont z) : Result (ControlFlow WState (certcheck_mach.Ev × BeamcCore.Opt.ssa_sym.sym.Arena ×
        certcheck_mach.MState × certcheck_mach.Cursor))) = ok (cont (ar', st', cur', ev', run')) →
      (barrierAt s cur.step.val = true ↔ run' = false ∧ ∃ a b c d, ev' = .Barrier a b c d) := by
    intro z hb hz e
    cases Result.ok_injective e
    simp only at hz
    simp [hb, hz]
  have bad : ∀ {z : WState} {k}, z.2.2.2.1 = .Bad k → z.2.2.2.2 = false →
      (ok (cont z) : Result (ControlFlow WState (certcheck_mach.Ev × BeamcCore.Opt.ssa_sym.sym.Arena ×
        certcheck_mach.MState × certcheck_mach.Cursor))) = ok (cont (ar', st', cur', ev', run')) →
      (barrierAt s cur.step.val = true ↔ run' = false ∧ ∃ a b c d, ev' = .Barrier a b c d) := by
    intro z k hz hz' e
    cases Result.ok_injective e
    exact absurd hz (nb hz' k)
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte] at h
  split at h
  · exact bad rfl rfl h
  peel_bind h as i with hi
  split at h
  · exact bad rfl rfl h
  peel_bind h as i2 with hi2
  peel_bind h as stp with hstp
  have hba := barrierAt_of (step_at hi2 hstp)
  split at h
  · -- `Float`
    rename_i hk
    rw [hk] at hba
    split at h
    · peel_bind h
      split at h
      · exact bad rfl rfl h
      peel_bind h
      peel_bind h
      split at h
      · exact bad rfl rfl h
      peel_bind h
      peel_bind h
      peel_bind h
      peel_bind h as ⟨p, ar1, st1⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      split at h
      · exact bad rfl rfl h
      split at h
      · exact other hba (fun _ _ _ _ e => by cases e) h
      peel_bind h as ⟨b, ar2, st2⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      split at h
      · exact other hba (fun _ _ _ _ e => by cases e) h
      · exact bad rfl rfl h
    · peel_bind h as ⟨b, ar1, st1⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      split at h
      · exact go hba rfl h
      · exact bad rfl rfl h
  · -- `Stutter`
    rename_i hk
    rw [hk] at hba
    peel_bind h as ⟨b, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h
    · exact go hba rfl h
    · exact bad rfl rfl h
  · -- `Barrier`
    rename_i op imm args roots hk
    rw [hk] at hba
    simp only at hba
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · rename_i hop
      have hba' : barrierAt s cur.step.val = false := by rw [hba, hop]; simp
      peel_bind h as ⟨a, ar1, st1⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      peel_bind h
      split at h
      · exact bad rfl rfl h
      -- CMP-OPERANDS: both operands are terms
      peel_bind h
      split at h
      swap
      · exact bad rfl rfl h
      peel_bind h as ⟨b2, ar2, st2⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      split at h
      · peel_bind h
        peel_bind h
        peel_bind h
        exact other hba' (fun _ _ _ _ e => by cases e) h
      · exact bad rfl rfl h
    · rename_i hop
      have hba' : barrierAt s cur.step.val = true := by rw [hba]; simpa [bne_iff_ne] using hop
      peel_bind h as ⟨a, ar1, st1⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      peel_bind h
      split at h
      · exact bad rfl rfl h
      peel_bind h
      split at h
      · exact bad rfl rfl h
      peel_bind h
      cases Result.ok_injective h
      simp [hba']
  · -- `Gc`
    rename_i hk
    rw [hk] at hba
    peel_bind h as ⟨b, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h
    · exact other hba (fun _ _ _ _ e => by cases e) h
    · exact bad rfl rfl h
  · -- `Branch`
    rename_i hk
    rw [hk] at hba
    peel_bind h
    split at h
    · exact bad rfl rfl h
    peel_bind h
    peel_bind h
    split at h
    · exact bad rfl rfl h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h as ⟨c, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h
    · exact bad rfl rfl h
    peel_bind h as ⟨ar2, st2⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h <;> exact other hba (fun _ _ _ _ e => by cases e) h
  · -- `Join`
    rename_i hk
    rw [hk] at hba
    peel_bind h as ⟨b, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h
    · exact go hba rfl h
    · exact bad rfl rfl h
  · -- `End`
    rename_i hk
    rw [hk] at hba
    peel_bind h as o
    split at h
    · exact bad rfl rfl h
    peel_bind h as ⟨o1, ar1, st1⟩
    change (match o1 with | none => _ | some r => _) = _ at h
    split at h
    · exact bad rfl rfl h
    peel_bind h
    split at h
    · exact bad rfl rfl h
    · exact other hba (fun _ _ _ _ e => by cases e) h

/-- **The walk's step after `i` iterations is the trace's `i`-th**, when the walk goes on from it. -/
theorem cursor_at {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {tr : List (Nat × Nat)} (ct : PathTrace X pi ci tr) {i : Nat} {y : WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hy : y.2.2.2.2 = true) {ch : Slice Std.U32} {z : WState} (hs : ci.val < X.segs.val.length)
    (hi : Iter X.segs.val[ci.val] ch y z) (nb : z.2.2.2.2 = false → ∀ k, z.2.2.2.1 ≠ .Bad k) :
    (tr[i]?).map (·.1) = some y.2.2.1.step.val := by
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, smf0, q0, -, -, -, -, -, -, -, -, -, w⟩ := ht
  obtain ⟨hpc', hs', r⟩ := ct
  have c0 : CurRun X.segs.val[ci.val]
      (alloc.vec.Vec.deref (X.cert.cut.paths.val[pi.val]).g_arms)
      { step := 0#u32, choice := 0#u32 } tr := by
    unfold CurRun
    simpa using r
  rcases (runInv_walk w rfl c0).1 hy with run | hn
  · obtain ⟨c, t, e⟩ := ArmRun.head run
    have h0 : (tr.drop i)[0]? = some (y.2.2.1.step.val, c) := by rw [e]; rfl
    rw [List.getElem?_drop, Nat.add_zero] at h0
    rw [h0]; rfl
  · exfalso
    obtain ⟨ar, st, cur, ev, run⟩ := y
    simp only at hy
    subst hy
    unfold Iter at hi
    have e := body_none hn hi
    subst e
    exact nb rfl _ rfl

/-- **An event the target side accepts is no `Bad`**: a walk that stopped on one stopped with a reject code. -/
theorem nobad_of_event {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {tr : List (Nat × Nat)} (ct : PathTrace X pi ci tr) {i : Nat} {y : WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev} {ps' : certcheck_mach.path_check.P}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref (X.cert.cut.paths.val[pi.val]).g_arms) y
      (ar, st, cur, ev, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) : ∀ k, ev ≠ .Bad k := by
  obtain ⟨_, _, _, w1, ar3, st0, stM0, env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, smf0, q0, -, -, -, -, -, -, -, -, -, w⟩ := ht
  obtain ⟨_, _, r⟩ := ct
  have c0 : CurRun X.segs.val[ci.val]
      (alloc.vec.Vec.deref (X.cert.cut.paths.val[pi.val]).g_arms)
      { step := 0#u32, choice := 0#u32 } tr := by
    unfold CurRun
    simpa using r
  intro k he
  rcases (runInv_iter (runInv_walk w rfl c0) hi).2 rfl with
    ⟨k', hev, hk⟩ | ⟨hmv, -⟩ | ⟨_, _, _, _, hev, -⟩ | ⟨_, hev, -⟩
  · exact hk (BeamcProofs.RouteB.Checker.WalkStateAt.good_of_event hte rfl k' hev)
  · simp only at hmv
    rcases hmv with ⟨_, _, _, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, h'⟩ <;> rw [he] at h' <;> cases h'
  · simp only at hev
    rw [he] at hev; cases hev
  · simp only at hev
    rw [he] at hev; cases hev

/-- **Before its last step a path's source moves exactly at a barrier event.** -/
theorem srcAt_iff {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {tr : List (Nat × Nat)} (ct : PathTrace X pi ci tr) {i : Nat} {y : WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    {ch : Slice Std.U32} (hs : ci.val < X.segs.val.length) {ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st' : certcheck_mach.MState} {cur' : certcheck_mach.Cursor} {ev' : certcheck_mach.Ev} {run' : Bool}
    (hi : Iter X.segs.val[ci.val] ch y (ar', st', cur', ev', run'))
    (nb : run' = false → ∀ k, ev' ≠ .Bad k) (hlt : i + 1 ≠ tr.length) (moves : Bool) :
    srcAt X.segs.val[ci.val] tr moves i = true ↔ run' = false ∧ ∃ a b c d, ev' = .Barrier a b c d := by
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have hc := cursor_at ct ht hy hs hi nb
  rw [← iter_barrier_iff hi nb]
  obtain ⟨p, hp, he⟩ : ∃ p, tr[i]? = some p ∧ p.1 = y.2.2.1.step.val := by
    rcases h : tr[i]? with _ | p
    · rw [h] at hc; cases hc
    · rw [h] at hc; exact ⟨p, rfl, Option.some.inj hc⟩
  unfold srcAt
  rw [hp, decide_eq_false hlt, ← he]
  simp

end BeamcProofs.CertCheck.CutWalk
