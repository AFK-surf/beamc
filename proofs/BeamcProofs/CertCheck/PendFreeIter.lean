import BeamcProofs.CertCheck.CovIter
import BeamcProofs.CertCheck.PendFree
import BeamcProofs.CertCheck.CutInvStep

/-! # A silent walk step keeps `PendFree` (LV, BAR-RES-REPR, `CutWalk.PendFreeIter`)

`PendPin.PendFree ps lits a` is `LiveWalk.Cov` / `LitsRL` at the predicate `¬ Pend ps`. A running
iteration is a write step (`CovIter.iter_run_kind`), whose cover lemmas hold for any predicate
(`CovIter.cov_step_run`); the literals' reach only moves to a longer arena (`iter_grows`). The
record `ps` is the same before and after (a silent step passes no barrier), so `Pend ps` is too.
-/

namespace BeamcProofs.CertCheck.PendFreeIter

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.LiveWalk
open BeamcProofs.CertCheck.CovIter

/-- **A running iteration keeps `PendFree`**, from the step's `check_segment` facts (`swf`, `bmt`,
as `StepPrem` has them) and `Below` before it. -/
theorem pendFree_iterRun (R : Reads) {s : opt_verify.seg.Segment} {choices : Slice U32}
    {y y' : BeamcProofs.RouteB.Checker.Walk.WState} {stp : opt_verify.seg.SymStep}
    {ps : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (h : BeamcProofs.RouteB.Checker.Walk.Iter s choices y y') (hr' : y'.2.2.2.2 = true)
    (hstp : s.steps.val[y.2.2.1.step.val]? = some stp)
    (swf : SegWF (wArena y.1) (alloc.vec.Vec.deref stp.writes))
    (bmt : ∀ cond th el, stp.kind = .Branch cond th el → MachTree (wArena y.1) cond.val)
    (ba : Below (y.1, y.2.1))
    (pf : BeamcProofs.CertCheck.PendPin.PendFree ps lits (y.1, y.2.1)) :
    BeamcProofs.CertCheck.PendPin.PendFree ps lits (y'.1, y'.2.1) := by
  obtain ⟨ar, st, cur, ev, run⟩ := y
  obtain ⟨ar', st', cur', ev', run'⟩ := y'
  have hr : run = true := BeamcProofs.RouteB.Checker.Walk.iter_running h
  dsimp only at hr' hstp swf bmt ba pf ⊢
  subst hr hr'
  have h' : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', true)) := h
  have rk := iter_run_kind s choices stp h' hstp
  have g := iter_grows R s choices stp h' hstp ba (fun hf => absurd hf (by simp))
    (fun k ro ke rm hk => by rw [hk] at rk; simp at rk)
  refine ⟨cov_step_run R s choices stp h' hstp (fun _ => ba) pf.1 swf bmt,
    fun p hp => (pf.2.1 p hp).mono ⟨g.1, g.2⟩,
    fun q hq => (pf.2.2 q hq).mono ⟨g.1, g.2⟩⟩

/-- Any `Reads` will do here: `R` occurs in no statement of `cov_step_run` / `iter_grows` /
`sstep_resolveAll`; they only pass it down to `substS`, whose second conjunct (`Good R`, unused
here) is the one that speaks about read values. So this dummy is not a missing real read. -/
private def reads0 : Reads := ⟨fun _ => 0, fun _ => 0, none, none, none⟩

/-- **`CutWalk.PendFreeIter` holds** (LV, PEND-FREE under CUT-P-STEP-HOP): the hop's `prem`
gives the step's `check_segment` facts, `pendFree_iterRun` the rest. -/
theorem pendFree_iter {World : Type} (X : BeamcProofs.CertCheck.CutWalk.CutCtx World) :
    BeamcProofs.CertCheck.CutWalk.PendFreeIter X := by
  intro pi ci ar0 w0 i hpc hs y psT lits y' _ _ hi σt σt' W Zn cm ma hop hr' ba pf
  obtain ⟨stp, hstp, swf, bmt, -⟩ := hop.prem hr'
  exact pendFree_iterRun reads0 hi hr' hstp swf bmt ba pf

end BeamcProofs.CertCheck.PendFreeIter
