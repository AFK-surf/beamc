import BeamcProofs.CertCheck.PendFreeIter
import BeamcProofs.CertCheck.SrcMoveOf

/-!
# The invariant after a step at which the source stays (SRC-MOVE; LV)

`inv_stay` is `inv_step` at one position of a run, for the whole program's `StepW` (its `.plain` clause), which has no
`StepSrc` / `SrcMove` to go by: those are asked of every `MTrace.ATrav`. Its premises are per accepted run of the
step (`StayRuns`): `hop`, the machine realizes the walk's step (CUT-P-STEP-HOP), and `event`, what the machine owes at
an event (`StayTgt`); and `opens`, the prophecy `cm` at a slot the step opens, a fact of the run alone
(`RunProph.slotOpens_run`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CallMove

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.RouteB.Checker.CutPathsOf (PathsOf)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- **What the machine owes at a step where the source stays**, over the step's accepted runs: each one's silent step is
realized (`hop`) and keeps the entry words (`csr`), and each one's event has its target half (`event`). -/
structure StayRuns (X : CutCtx World) (entryCsr entryCsr' : Nat → BitVec 64) (pin : EntryPin) (c : Nat)
    (cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) (W : SegCalls) (π' : Nat → Nat) (i : Nat)
    (σs : State World) (σt σt' : BeamcProofs.Sim.MachEv.State World) : Prop where
  hop : ∀ pi ci ar0 w0 tr, RunAt X c π' i pi ci ar0 w0 tr →
    ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits y',
    TgtAt X pi ci ar0 w0 i y psT lits →
    Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y' → Facts y'.1 →
    y'.2.2.2.2 = true → ∀ Zn, Hop X W ci σt σt' Zn psT.lits psT (cm pi ar0 w0) (ma pi ar0 w0)
      X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y'
  csr : ∀ pi ci ar0 w0 tr, RunAt X c π' i pi ci ar0 w0 tr →
    ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits y',
    TgtAt X pi ci ar0 w0 i y psT lits →
    Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y' → y'.2.2.2.2 = true →
      entryCsr' = entryCsr
  event : ∀ pi ci ar0 w0 tr, RunAt X c π' i pi ci ar0 w0 tr →
    ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length)
      y psT lits ar st cur ev ps' ar2 st2 cur2,
    TgtAt X pi ci ar0 w0 i y psT lits → InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT →
    Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, ev, false) →
    certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) → Facts ar2 → (∀ a b d e, ev ≠ .Barrier a b d e) →
    StayTgt X entryCsr entryCsr' pin c cm ma pw W σs σt σt' pi ci ar0 w0 X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y psT ps' ev ar2 st2 cur2

/-- **`Inv` after a step at which the source stays**, before the listed path's last step. -/
theorem inv_stay (R0 : Reads) (gcG : GcGrows) (bgc : BarrierGcGrowsP) {X : CutCtx World} (lk : X.LinkOk)
    (lf : X.LitFacts) {paths : List CPath} (hP : PathsOf X paths) {p : CPath} (hp : p ∈ paths) {c : Nat}
    {π : Nat → Nat} {i : Nat} (hext : Extends p c π i) (hsrc : p.shape.src i = false)
      {entryCsr entryCsr' : Nat → BitVec 64}
    {pin : EntryPin} {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls} {σs : State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} (hI : Inv X entryCsr pin cm ma pw W c π i σs σt)
    (runs : StayRuns X entryCsr entryCsr' pin c cm ma pw W (push π i (p.choice i)) i σs σt σt')
    (opens : SlotOpens X c cm (push π i (p.choice i)) i σt') :
    Inv X entryCsr' pin cm ma pw W c (push π i (p.choice i)) (i + 1) σs σt' := by
  refine inv_step (inv_congr hI fun j hj => by unfold push; rw [ite_eq_right (by omega)]) gcG
    (BeamcProofs.CertCheck.PendFreeIter.pendFree_iter X) runs.hop
    (fun pi ci ar0 w0 tr hr hpc hs y psT lits y' ht hi hy' =>
      ⟨rfl, runs.csr pi ci ar0 w0 tr hr hpc hs y psT lits y' ht hi hy'⟩) opens ?_ ?_
  · intro pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur ev ps' ar2 st2 cur2 ht hb hi hte fa sm
    have e := eventPrem_stay R0 gcG hP hp hext hsrc hr hpc hs ht hb hi hte fa
      (runs.event pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur ev ps' ar2 st2 cur2 ht hb hi hte fa)
    exact invBody_event gcG bgc hr.2.1 ht hpc hs hb hi hte fa e.nobad e.nofail lk lf
      BeamcProofs.CertCheck.BootShape.termLane sm e.br e.op e.mv e.gc e.bar
  · intro pi ci ar0 w0 tr hr hpc _ hs y psT lits ar st cur ev ps' ar2 st2 st3 cur2 bar_cont rd smf_allow ht hi hte _ _ hpost _ hb2
    have hnb := noBarrier_of_stay hP hp hext hsrc hr hpc hs ht hi hte
    have hnone : certcheck_mach.path_check.ev_barrier_step ev = ok ssa_sym.sym.NONE := by
      cases ev with
      | Barrier a b d e => exact absurd rfl (hnb a b d e)
      | _ => rfl
    have heq := BeamcProofs.CertCheck.SrcMustFacts.postEv_eq_of_none hnone hpost
    subst heq
    exact hb2

end BeamcProofs.CertCheck.CallMove
