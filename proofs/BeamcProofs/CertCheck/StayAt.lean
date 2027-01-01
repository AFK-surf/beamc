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
  smfFacts : ∀ pi ci ar0 w0 tr, RunAt X c π' i pi ci ar0 w0 tr →
    ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
      (hs : ci.val < X.segs.val.length)
      y psT lits ar st cur ev ps' ar2 st2 st3 cur2 q q' Zn vn npin,
    TgtAt X pi ci ar0 w0 i y psT lits →
    Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, ev, false) →
    certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) →
    Facts ar2 →
    smfStep { f := X.f, pc := X.cert.cut.paths.val[pi.val], px := X.cert.paths.val[pi.val] }
      ar2 ps' st2 ev q st3 q' →
    (∃ w1 ar3 st0 stM env rd ar4 br bf trs sp ar4s st2s ps0 al smf0,
      StartRun X.f X.cert X.abi X.bifs ci.val ar0 w0 w1 ar3 st0 env rd lits ∧
      AliveRun X.f X.cert X.abi ci.val ar0 al ∧
      certcheck_mach.path_check.paired_results ar3 X.f X.cert.cut.paths.val[pi.val]
        X.cert.paths.val[pi.val] (alloc.vec.Vec.deref rd) = ok (some br, ar4) ∧
      certcheck_mach.path_check.term_results ar4 X.f (alloc.vec.Vec.deref br) = ok trs ∧
      BeamcProofs.CertCheck.SrcMustFacts.srcMustStep ar4 X.f X.cert ci st0 = ok stM ∧
      alloc.slice.Slice.to_vec (BuiltinClone (Std.U32 × Std.U32 × Std.Usize)) X.bifs = ok bf ∧
      certcheck_mach.path_check.src_projs X.f X.cert.cut.paths.val[pi.val] X.cert.paths.val[pi.val] = ok sp ∧
      certcheck_mach.path_check.apply_src_projs ar4 stM
        { startP env rd lits bf br trs al X.abi.stack_lo X.abi.stack_hi X.abi.lit_tuples with src_projs := sp }
        ssa_sym.sym.NONE = ok (ar4s, st2s, ps0) ∧
      certcheck_mach.path_check.smf_cur_init ar4s X.f st2s (startBlkOf X.cert ci)
        X.cert.cut.paths.val[pi.val] = ok smf0 ∧
      WalkRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
        { f := X.f, pc := X.cert.cut.paths.val[pi.val], px := X.cert.paths.val[pi.val] }
        (ar4s, st2s, { step := 0#u32, choice := 0#u32 },
          certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)
        ps0 (smf0, w1) i y psT q) →
    BeamcProofs.CertCheck.Walk.CohAtP
      (CutEnvV X entryCsr' pin (ma pi ar0 w0) Zn npin
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')
      Zn (Reads.ofState (seen X W ci σt'
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (cm pi ar0 w0) (ma pi ar0 w0)
      vn npin ps'.lits (ar2, st2) →
    BeamcProofs.CertCheck.Walk.AliveIn ar2 ps' st2.epoch →
    (∀ a b cc, ev = .Branch a b cc →
      SrcPart X c σs pi ci ar0 w0 psT vn (pw pi ar0 w0) st2.epoch.val
        (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') npin)) →
    BeamcProofs.CertCheck.FactDefs.NodeFacts ar2 st2 vn →
    BeamcProofs.CertCheck.VnLane.VnLane vn →
    (∃ Es, SmfDenoteAt X.runtime X.code X.m X.f X.base X.entry
      X.cert.cut.paths.val[pi.val] Es ar2 q.1 ∧ Es.literal = X.link.literal ∧
      BeamcProofs.SsaSym.EnvTyped X.f Es ∧ X.SrcNames Es) →
    (∀ Es, SmfForEs X pi ci ar0 w0 psT Es →
      SmfDenoteAt X.runtime X.code X.m X.f X.base X.entry
        X.cert.cut.paths.val[pi.val] Es ar2 q.1) →
    BeamcProofs.CertCheck.FactDefs.NodeFacts ar2 st3 vn ∧
      (∀ v, ViewFacts X.f Zn npin ar2 st2 v → ViewFacts X.f Zn npin ar2 st3 v) ∧
      (∀ E ρ,
        BeamcProofs.RouteB.Checker.MachInv.PathVal (BeamcProofs.RouteB.Checker.MachInv.wArena ar2) E ρ →
        E.valNode = vn →
        BeamcProofs.CertCheck.Walk.Pinned npin ar2.nodes.val.length ρ →
        BeamcProofs.CertCheck.LiveWalk.Cov E.live ar2 st2 →
        ViewFacts X.f Zn npin ar2 st2 E.view →
        (∀ a x, E.view.stable a = some x → a + 8 ≤ 2 ^ 64) →
        BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st2 →
        BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st3) ∧
      (∃ Es, SmfDenoteAt X.runtime X.code X.m X.f X.base X.entry
        X.cert.cut.paths.val[pi.val] Es ar2 q'.1 ∧ Es.literal = X.link.literal ∧
        BeamcProofs.SsaSym.EnvTyped X.f Es ∧ X.SrcNames Es)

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
  refine inv_step (inv_congr hI fun j hj => by unfold push; rw [if_neg (by omega)]) gcG
    (BeamcProofs.CertCheck.PendFreeIter.pendFree_iter X) runs.hop
    (fun pi ci ar0 w0 tr hr hpc hs y psT lits y' ht hi hy' =>
      ⟨rfl, runs.csr pi ci ar0 w0 tr hr hpc hs y psT lits y' ht hi hy'⟩) opens ?_ runs.smfFacts
  intro pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur ev ps' ar2 st2 cur2 ht hb hi hte fa sm
  have e := eventPrem_stay R0 gcG hP hp hext hsrc hr hpc hs ht hb hi hte fa
    (runs.event pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur ev ps' ar2 st2 cur2 ht hb hi hte fa)
  exact invBody_event gcG bgc hr.2.1 ht hpc hs hb hi hte fa e.nobad e.nofail lk lf
    BeamcProofs.CertCheck.BootShape.termLane sm e.smfEs e.br e.op e.mv e.gc e.bar

end BeamcProofs.CertCheck.CallMove
