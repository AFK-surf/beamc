import BeamcProofs.CertCheck.SrcMoveOf

/-!
# Where the source waits at a tail BIF, along the path's steps (TAIL-BIF-LAST; LV)

`LeftAll X c π i`: at index `i` every accepted path of the choices `π` has just passed a tail BIF's barrier or gone on
silently from it (`LeftAt` at its barriers so far), so its source waits at that row (`srcPart_left`). `LeftNone`: none
has (`LeftAt.lean`). Neither looks at the source, and the whole program's walk positions carry them:

* `leftAll_stay`, `leftNone_stay`: a step with no paired barrier keeps each;
* `left_call`: after a paired barrier one of them holds, `LeftAll` exactly when the source stopped at a
  `TailCallBif` (`AtTail`; every path agrees, `call_move`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CallMove

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutShape (choiceAt)
open BeamcProofs.CertCheck.Walk (Facts ValUniq)
open BeamcProofs.RouteB.Checker.CutPathsOf (PathsOf)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- **An accepted event that is no barrier passes none.** -/
theorem tgtEvent_bars_same {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {seg : opt_verify.seg.Segment}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev} (nb : ∀ a b d e, ev ≠ .Barrier a b d e)
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) : ps1.bars = ps.bars := by
  cases ev with
  | Barrier step op imm args => exact absurd rfl (nb _ _ _ _)
  | Branch step cond taken =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h
    peel_bind h as l
    peel_bind h as v
    ok_inj h; obtain ⟨-, -, -, rfl, -⟩ := h; rfl
  | Fails step fails failed =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h
    peel_bind h as l
    peel_bind h as v
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> (ok_inj h; obtain ⟨-, -, -, rfl, -⟩ := h; rfl)
  | Gc k =>
    obtain ⟨-, -, -, -, -, -, -, hb, -⟩ := BeamcProofs.CertCheck.AliveStep.gc_alive h
    exact hb
  | End _ e =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h; ok_inj h; obtain ⟨-, -, -, rfl, -⟩ := h; rfl
  | Bad x =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h; ok_inj h; obtain ⟨-, -, -, rfl, -⟩ := h; rfl

/-- **The walk state before a running one**, with the step between them: an iteration, or an event and the restart. -/
theorem tgtAt_prev {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {tr : List (Nat × Nat)} (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr) {i : Nat}
    (hlt : i + 1 < tr.length) (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {y' : WState} {psT' : certcheck_mach.path_check.P} {lits' : certcheck_word.Lits}
    (ht' : TgtAt X pi ci ar0 w0 (i + 1) y' psT' lits') (hr' : y'.2.2.2.2 = true) :
    ∃ y psT lits, TgtAt X pi ci ar0 w0 i y psT lits ∧ y.2.2.2.2 = true ∧ Facts y.1 ∧ ValUniq y.1 ∧
      ((Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y' ∧ psT' = psT) ∨
        ∃ ar st cur ev ar2 st2 cur2, Iter X.segs.val[ci.val]
            (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, ev, false) ∧
          certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev =
            ok ((opt_verify.VALID, none), ar2, st2, psT', cur2) ∧ Facts ar2) := by
  obtain ⟨y, psT, lits, ht, hr, fa, vu⟩ := BeamcProofs.RouteB.Checker.WalkPos.tgtAt_facts hA ct i (by omega)
  obtain ⟨y1, ps1, lits1, ht1, hr1, fa1, -⟩ := BeamcProofs.RouteB.Checker.WalkPos.tgtAt_facts hA ct (i + 1) hlt
  have hpx : pi.val < X.cert.paths.val.length := by obtain ⟨_, hpx, _⟩ := ht; exact hpx
  obtain ⟨x1, p1, q1, q1y, q1y', h1, w1, w1'⟩ := BeamcProofs.CertCheck.RetWord.tgtAt_same hpc hpx hsg ht1 ht'
  obtain ⟨rfl, rfl, _⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h1 (i + 1) _ _ _ _ _ _ w1 w1' hr1 hr'
  obtain ⟨x0, ps0, q0, qy, qy', h0, w, w'⟩ := BeamcProofs.CertCheck.RetWord.tgtAt_same hpc hpx hsg ht ht'
  refine ⟨y, psT, lits, ht, hr, fa, vu, ?_⟩
  rcases WalkRun.succ_inv h0 w' with ⟨z, hz, hit⟩ |
      ⟨z, ar, st, cur, ev, q, qu, hz, hit, ar2, st2, st3, cur2, hte, hs, rfl⟩ <;>
    obtain ⟨rfl, rfl, rfl⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 i _ _ _ _ _ _ w hz hr
      (BeamcProofs.RouteB.Checker.Walk.iter_running hit)
  · exact .inl ⟨hit, rfl⟩
  · exact .inr ⟨ar, st, cur, ev, ar2, st2, cur2, hit, hte, fa1⟩

section Stay

variable {X : CutCtx World} {paths : List CPath} {p : CPath} {c : Nat} {π : Nat → Nat} {i : Nat}

/-- **At a step where the source stays no path passes a barrier.** -/
theorem bars_stay (hP : PathsOf X paths) (hp : p ∈ paths) (hext : Extends p c π i) (hsrc : p.shape.src i = false)
    {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {tr : List (Nat × Nat)}
    (hr : RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr) {y' : WState} {psT' : certcheck_mach.path_check.P}
    {lits' : certcheck_word.Lits} (ht' : TgtAt X pi ci ar0 w0 (i + 1) y' psT' lits') (hr' : y'.2.2.2.2 = true) :
    ∃ y psT lits, TgtAt X pi ci ar0 w0 i y psT lits ∧ y.2.2.2.2 = true ∧ psT'.bars = psT.bars := by
  obtain ⟨hpc, hsg, -⟩ := id hr.2.2.1
  obtain ⟨y, psT, lits, ht, hy, -, -, ⟨-, rfl⟩ | ⟨ar, st, cur, ev, ar2, st2, cur2, hi, hte, -⟩⟩ :=
    tgtAt_prev hr.2.1 hr.2.2.1 hr.2.2.2.1 hpc hsg ht' hr'
  · exact ⟨y, _, lits, ht, hy, rfl⟩
  · exact ⟨y, psT, lits, ht, hy,
      tgtEvent_bars_same (noBarrier_of_stay hP hp hext hsrc hr hpc hsg ht hi hte) hte⟩

theorem leftAll_stay (hP : PathsOf X paths) (hp : p ∈ paths) (hext : Extends p c π i)
    (hsrc : p.shape.src i = false) (h : LeftAll X c π i) : LeftAll X c (push π i (p.choice i)) (i + 1) := by
  intro pi ci ar0 w0 tr hc hA ct hlt hpre y' psT' lits' ht' hr'
  obtain ⟨y, psT, lits, ht, hy, e⟩ := bars_stay hP hp hext hsrc ⟨hc, hA, ct, hlt, hpre⟩ ht' hr'
  rw [e]
  exact h pi ci ar0 w0 tr hc hA ct (by omega)
    (fun j hj => (hpre j (by omega)).trans (by unfold push; rw [if_neg (by omega)])) y psT lits ht hy

theorem leftNone_stay (hP : PathsOf X paths) (hp : p ∈ paths) (hext : Extends p c π i)
    (hsrc : p.shape.src i = false) (h : LeftNone X c π i) : LeftNone X c (push π i (p.choice i)) (i + 1) := by
  intro pi ci ar0 w0 tr hc hA ct hlt hpre y' psT' lits' ht' hr'
  obtain ⟨y, psT, lits, ht, hy, e⟩ := bars_stay hP hp hext hsrc ⟨hc, hA, ct, hlt, hpre⟩ ht' hr'
  rw [e]
  exact h pi ci ar0 w0 tr hc hA ct (by omega)
    (fun j hj => (hpre j (by omega)).trans (by unfold push; rw [if_neg (by omega)])) y psT lits ht hy

/-- **After a paired barrier**: `LeftAll` where the source stopped at a `TailCallBif`, `LeftNone` elsewhere. `side`:
every accepted run of the step agrees with the source (`call_at`). -/
theorem left_call (hP : PathsOf X paths) (hp : p ∈ paths) (hext : Extends p c π i) (hsrc : p.shape.src i = true)
    {σ1 : State World}
    (side : ∀ pi ci ar0 w0 tr, RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr →
      ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits ar st cur ev' ps'
        ar2 st2 cur2, TgtAt X pi ci ar0 w0 i y psT lits → y.2.2.2.2 = true → Facts y.1 → ValUniq y.1 →
      Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
        (ar, st, cur, ev', false) →
      certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev' =
        ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) → Facts ar2 →
      (AtTail X σ1 ↔ LeftAt X c pi ci ar0 w0 ps'.bars.val.length)) :
    (AtTail X σ1 → LeftAll X c (push π i (p.choice i)) (i + 1)) ∧
      (¬ AtTail X σ1 → LeftNone X c (push π i (p.choice i)) (i + 1)) := by
  have key : ∀ pi ci ar0 w0 tr, ci.val = c → Accepted X pi ci ar0 w0 → PathTrace X pi ci tr → i + 1 < tr.length →
      (∀ j < i + 1, choiceAt tr j = push π i (p.choice i) j) → ∀ y psT lits,
      TgtAt X pi ci ar0 w0 (i + 1) y psT lits → y.2.2.2.2 = true →
      (AtTail X σ1 ↔ LeftAt X c pi ci ar0 w0 psT.bars.val.length) := by
    intro pi ci ar0 w0 tr hc hA ct hlt hpre y' psT' lits' ht' hr'
    have hr : RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr := ⟨hc, hA, ct, hlt, hpre⟩
    obtain ⟨hpc, hsg, -⟩ := id ct
    obtain ⟨y, psT, lits, ht, hy, fa, vu, ⟨hi, rfl⟩ | ⟨ar, st, cur, ev, ar2, st2, cur2, hi, hte, fa2⟩⟩ :=
      tgtAt_prev hA ct hlt hpc hsg ht' hr'
    · exfalso
      obtain ⟨ar', st', cur', ev', run'⟩ := y'
      simp only at hr'
      subst hr'
      cases (barrier_of_move hP hp hext hsrc hr hsg ht hi (fun h => by cases h)).1
    · exact side pi ci ar0 w0 tr hr hpc hsg y psT lits ar st cur ev psT' ar2 st2 cur2 ht hy fa vu hi hte fa2
  exact ⟨fun a pi ci ar0 w0 tr hc hA ct hlt hpre y psT lits ht hr =>
      (key pi ci ar0 w0 tr hc hA ct hlt hpre y psT lits ht hr).mp a,
    fun a pi ci ar0 w0 tr hc hA ct hlt hpre y psT lits ht hr l =>
      a ((key pi ci ar0 w0 tr hc hA ct hlt hpre y psT lits ht hr).mpr l)⟩

end Stay

end BeamcProofs.CertCheck.CallMove
