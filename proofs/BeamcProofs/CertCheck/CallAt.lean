import BeamcProofs.CertCheck.PendFreeIter
import BeamcProofs.CertCheck.LeftStep

/-!
# The invariant after a paired call that returned (SRC-MOVE; LV)

`inv_call` is `inv_step` at one position of a run where the source moves before the path's last step, for the whole
program's `StepW` (its `.rtcall` clause where the call returned): the source runs silently to the call's row, makes the
call (`Q := Moved`) or, at a tail BIF, waits there (`Q σ1 σ'` with `σ' = σ1`), and `Inv` holds at the next index, with
`LeftNone` or `LeftAll`, the same side for every path. Its premise is per accepted run of the step
(`CallRuns`: the target half and the call's row); `opens`, the prophecy `cm` at the slot the call opens, is a fact of
the run alone (`RunProph.slotOpens_run`). No silent step is asked about: every accepted run sees the `Barrier`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CallMove

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.TgtCover (PathOfCut)
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.RouteB.Checker.CutPathsOf (PathsOf)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.SsaSym.Ext (ResVia Quiet AtBarrier ProcKeep)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- **`Inv` after a paired call that returned**, before the listed path's last step, with the source's move to it. -/
theorem inv_call (R0 : Reads) (gcG : GcGrows) (bgc : BarrierGcGrowsP) {X : CutCtx World} (S : CallStat X)
    (lk : X.LinkOk) (lf : X.LitFacts) {paths : List CPath} (hP : PathsOf X paths)
    (acc : ∀ x ci, ci < X.segs.val.length → PathOfCut X.cert.cut x ci →
      ∃ (pi ci' : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64),
        pi.val = x ∧ ci'.val = ci ∧ Accepted X pi ci' ar0 w0)
    {p : CPath} (hp : p ∈ paths) {c : Nat} {π : Nat → Nat} {i : Nat} (hext : Extends p c π i)
    (hlt : i + 1 < p.shape.len) (hsrc : p.shape.src i = true) {entryCsr entryCsr' : Nat → BitVec 64} {pin : EntryPin}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls} {σs : State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {Q : State World → State World → Prop}
    (hI : Inv X entryCsr pin cm ma pw W c π i σs σt)
    (runs : CallRuns X entryCsr entryCsr' pin c cm ma pw W (push π i (p.choice i)) i σs σt σt' Q)
    (opens : SlotOpens X c cm (push π i (p.choice i)) i σt') :
    ∃ σ1 tr1 σ', ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1 ∧ eraseInternalEvents tr1 = [] ∧
      ProcKeep σs σ1 ∧ Q σ1 σ' ∧ (AtTail X σ1 → LeftAll X c (push π i (p.choice i)) (i + 1)) ∧
      (¬ AtTail X σ1 → LeftNone X c (push π i (p.choice i)) (i + 1)) ∧
      Inv X entryCsr' pin cm ma pw W c (push π i (p.choice i)) (i + 1) σ' σt' := by
  obtain ⟨σ1, tr1, σ', run, er1, pk, hQ, evt⟩ := call_at R0 gcG S hP acc hp hext hlt hsrc hI runs
  have no : ∀ pi ci ar0 w0 tr, RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr →
      ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits y',
      TgtAt X pi ci ar0 w0 i y psT lits → Iter X.segs.val[ci.val]
        (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y' → y'.2.2.2.2 ≠ true := by
    intro pi ci ar0 w0 tr hr hpc hs y psT lits y' ht hi hy'
    obtain ⟨ar', st', cur', ev', run'⟩ := y'
    simp only at hy'
    subst hy'
    cases (barrier_of_move hP hp hext hsrc hr hs ht hi (fun h => by cases h)).1
  obtain ⟨la, ln⟩ := left_call (σ1 := σ1) hP hp hext hsrc
    fun pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur ev ps' ar2 st2 cur2 ht hy fa vu hi hte fa2 =>
      (evt pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur ev ps' ar2 st2 cur2 ht
        (hI pi ci ar0 w0 tr hr.1 hr.2.1 hr.2.2.1 (by have := hr.2.2.2.1; omega)
          (fun j hj => (hr.2.2.2.2 j (by omega)).trans (by unfold push; rw [if_neg (by omega)])) y psT lits ht fa vu hy).1
        hi hte fa2).1
  refine ⟨σ1, tr1, σ', run, er1, pk, hQ, la, ln, ?_⟩
  refine inv_step (inv_congr hI fun j hj => by unfold push; rw [if_neg (by omega)]) gcG
    (BeamcProofs.CertCheck.PendFreeIter.pendFree_iter X)
    (fun pi ci ar0 w0 tr hr hpc hs y psT lits y' ht hi _ hy' =>
      absurd hy' (no pi ci ar0 w0 tr hr hpc hs y psT lits y' ht hi))
    (fun pi ci ar0 w0 tr hr hpc hs y psT lits y' ht hi hy' =>
      absurd hy' (no pi ci ar0 w0 tr hr hpc hs y psT lits y' ht hi)) opens ?_ ?_
  · intro pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur ev ps' ar2 st2 cur2 ht hb hi hte fa sm
    have e := (evt pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur ev ps' ar2 st2 cur2 ht hb hi hte fa).2
    exact invBody_event gcG bgc hr.2.1 ht hpc hs hb hi hte fa e.nobad e.nofail lk lf
      BeamcProofs.CertCheck.BootShape.termLane sm e.smfEs e.br e.op e.mv e.gc e.bar
  · intro pi ci ar0 w0 tr hr hpc _ hs y psT lits ar st cur ev ps' ar2 st2 st3 cur2 q q' Zn vn npin ht hi hte _ hsmf _ _ _ _ hnf _ hsmfDen _
    have hnb : ∀ a b c, ev ≠ .Branch a b c := by
      intro a b c heq; subst heq
      obtain ⟨-, _, _, _, _, hbar⟩ := barrier_of_move hP hp hext hsrc hr hs ht hi
        (fun _ => nobad_of_event hr.2.2.1 ht hpc hs hi hte)
      cases hbar
    obtain ⟨hq1, hst3⟩ := hsmf.nonbranch hnb
    rw [hq1, hst3]
    exact ⟨hnf, fun _ h => h, fun _ _ _ _ _ _ _ _ hr => hr, hsmfDen⟩

end BeamcProofs.CertCheck.CallMove
