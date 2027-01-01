import BeamcProofs.RouteB.Checker.CutStepGlue
import BeamcProofs.CertCheck.CutEndLabel

/-!
# An accepted path has a walk state at every step (WALK-WITNESS; LV)

`CutWalk.Inv` says something of a machine state for every walk state `TgtAt … i y`. That there is
one is its content's other half: along an accepted path's target walk (`path_loop1_walk`, a
`WalkRun` to the `End` event) every step index below the trace's length has a running walk state,
and the arena only grows from it to the walk's end (`tgtAt_exists`), so the walk's `Facts` at the
end hold there too.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.WalkStateAt

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutEndLabel
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.ArmsReach (ArmRun)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.SsaSym.W (Reads)

/-- Some machine reads (the arena's growth does not depend on them). -/
private def reads0 : Reads := ⟨fun _ => 0, fun _ => 0, none, none, none⟩

/-- A walk state that did not stop at a rejection. -/
def Good (z : WState) : Prop :=
  z.2.2.2.2 = false → ∀ k, z.2.2.2.1 = certcheck_mach.Ev.Bad k → k = opt_verify.VALID

theorem iter_grow {s : opt_verify.seg.Segment} {ch : Slice Std.U32} {y z : WState}
    (hi : Iter s ch y z) (good : Good z) : Grow (y.1, y.2.1) (z.1, z.2.1) := by
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  rcases y with ⟨ar, st, cur, ev, run⟩
  rcases z with ⟨ar', st', cur', ev', run'⟩
  simp only at hy
  subst hy
  unfold Iter at hi
  rcases hs : s.steps.val[cur.step.val]? with _ | stp
  · obtain ⟨rfl, rfl⟩ := iter_nostep hi hs
    exact ⟨List.prefix_refl _, id⟩
  · exact iter_grows_v reads0 _ _ stp hi hs good
      (fun roots kept room en arF stF hg => CutStepGlue.gcGrows.1 _ _ _ _ roots kept room en hg)

/-- An event the walk goes on from is no rejection. -/
theorem good_of_event {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {s : opt_verify.seg.Segment}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    {ps ps1 : certcheck_mach.path_check.P}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) : Good (ar, st, cur, ev, false) := by
  intro _ k hk
  simp only at hk
  subst hk
  unfold certcheck_mach.path_check.tgt_event at h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  exact e.1.1

/-- **Every earlier index of a walk has a running state**, and the arena only grows from it. -/
theorem walk_at {s : opt_verify.seg.Segment} {ch : Slice Std.U32}
    {f : BeamcCore.Opt.ssa.SsaFunction} {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)}
    {smf_allow : Slice Bool}
    {x0 : WState}
    {ps0 : certcheck_mach.path_check.P} {N : Nat} {z : WState} {ps : certcheck_mach.path_check.P}
    (w : WalkRun s ch f bar_cont smf_allow x0 ps0 N z ps) (good : Good z) :
    ∀ i, i < N → ∃ y psi, WalkRun s ch f bar_cont smf_allow x0 ps0 i y psi ∧ y.2.2.2.2 = true ∧
      Grow (y.1, y.2.1) (z.1, z.2.1) := by
  induction w with
  | refl => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | @iter n y z ps hw hi ih =>
    intro i hin
    have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
    have g := iter_grow hi good
    rcases Nat.lt_or_ge i n with h | h
    · obtain ⟨y1, psi, w1, r1, g1⟩ := ih (fun hf => by rw [hy] at hf; cases hf) i h
      exact ⟨y1, psi, w1, r1, grow_trans g1 g⟩
    · obtain rfl : i = n := by omega
      exact ⟨y, ps, hw, hy, g⟩
  | event hw ht hp ih =>
    intro i hin
    obtain ⟨y1, psi, w1, r1, g1⟩ := ih (good_of_event ht) i hin
    have gEv := tgt_event_grow (barGrows CutStepGlue.gcGrows) ht
    exact ⟨y1, psi, w1, r1, grow_trans g1 (grow_trans gEv ⟨List.prefix_refl _, id⟩)⟩

/-- **The walk makes one iteration per step of the trace.** -/
theorem walk_length {s : opt_verify.seg.Segment} {ch : Slice Std.U32} {tr : List (Nat × Nat)}
    {x0 : WState} {ps0 : certcheck_mach.path_check.P} {N : Nat}
    {f : BeamcCore.Opt.ssa.SsaFunction} {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)}
    {smf_allow : Slice Bool}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {cur : certcheck_mach.Cursor} {stp : Std.U32} {e : opt_verify.seg.SegEnd}
    {ps : certcheck_mach.path_check.P}
    (w : WalkRun s ch f bar_cont smf_allow x0 ps0 N (ar, st, cur, .End stp e, false) ps) (h0 : x0.2.2.2.2 = true)
    (c0 : CurRun s ch x0.2.2.1 tr) : N = tr.length := by
  obtain ⟨n, y, rfl, hw, hi⟩ := WalkRun.stopped_inv h0 w rfl
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have I := runInv_walk hw h0 c0
  obtain ⟨ar1, st1, cur1, ev1, run1⟩ := y
  simp only at hr
  subst hr
  unfold Iter at hi
  simp only at hi
  rcases I.1 rfl with run0 | hn
  · obtain ⟨-, -, ⟨stp0, hs, hk⟩, -⟩ := body_end hi rfl
    obtain ⟨-, hd⟩ := inv_end run0 hs hk
    have := congrArg List.length hd
    simp only [List.length_drop, List.length_cons, List.length_nil] at this
    omega
  · have e := body_none hn hi
    simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at e

variable {World : Type}

/-- **An accepted path has a running walk state at every step of its trace**, whose arena grows to
the walk's last one `e`. -/
theorem tgtAt_exists {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {tr : List (Nat × Nat)}
    (hA : Accepted X pi ci ar0 w0) (ht : PathTrace X pi ci tr) :
    ∃ e : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState,
      ∀ i, i < tr.length → ∃ y psT lits, TgtAt X pi ci ar0 w0 i y psT lits ∧ y.2.2.2.2 = true ∧
        Grow (y.1, y.2.1) e := by
  obtain ⟨a, w, h, -⟩ := hA
  obtain ⟨hpc, hpx, hseg, hk, ar4, w1, st, stM, env, rd, lits, bf, ar3, br, ar5, w2, st3, ps, cur,
    tend, mem, heap, heap0, room, ar7, fo, ar8, ps1, w3, trs, al, bar_cont, smf_allow, hsr, hal, hsm, hbc, hsmf, hloop, -, -, -, hbf, hpr, htr, -⟩ :=
    path_valid_start h
  obtain ⟨hpc', hs', r⟩ := ht
  obtain ⟨n, stp, e, -, hw⟩ := path_loop1_walk hloop
  have c0 : CurRun X.segs.val[ci.val]
      (alloc.vec.Vec.deref (X.cert.cut.paths.val[pi.val]).g_arms)
      { step := 0#u32, choice := 0#u32 } tr := by
    unfold CurRun
    simpa using r
  have hlen := walk_length hw rfl c0
  refine ⟨(ar5, st3), fun i hi => ?_⟩
  obtain ⟨y, psi, w1', hr, g⟩ := walk_at hw (fun _ k hk => by cases hk) i (by omega)
  exact ⟨y, psi, lits, ⟨hpc, hpx, hseg, w1, ar3, st, stM, env, rd, ar4, br, bf, trs, al, bar_cont, smf_allow, hsr, hal, hpr, htr, hsm, hbf, hbc, hsmf,
    w1'⟩, hr, g⟩

end BeamcProofs.RouteB.Checker.WalkStateAt
