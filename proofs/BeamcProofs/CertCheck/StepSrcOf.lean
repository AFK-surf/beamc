import BeamcProofs.CertCheck.BootShape
import BeamcProofs.CertCheck.EventStep

/-!
# `StepSrc` from the events (EVENT-STEP; LV)

`stepSrc_of`: `CutChecked.StepSrc` from one source move per target step (`SrcMove`): the state `σs'` the
source goes to, the same for every accepted path of the step, with the premises of the event each path sees
(`EventPrem`, `invBody_event`'s). At a paired barrier `σs'` is where the call returns; that one state serves
every path is `CallReturned.srcPart_barrier_back` (`sil_det`, P2). At any other step the source stays.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutChecked

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutShape
open BeamcProofs.CertCheck.Walk (Facts CohAtP AliveIn)
open BeamcProofs.RouteB.Checker.MachInv (wArena)
open BeamcProofs.RouteB.Cut.Word (ArOK)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.SsaSym (valLane)
open BeamcProofs.SsaSym.Ext (absArena)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- **What one accepted path's event is given** (`invBody_event`'s premises): the static facts of the path's
walks, and the premises of the event that happened. -/
structure EventPrem (X : CutCtx World) (entryCsr entryCsr' : Nat → BitVec 64) (pin : EntryPin) (c : Nat)
    (cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) (W : SegCalls)
    (σs σs' : State World) (σt σt' : BeamcProofs.Sim.MachEv.State World) (pi ci : Std.Usize)
    (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64) (s : opt_verify.seg.Segment)
    (choices : Slice Std.U32) (y : BeamcProofs.RouteB.Checker.Walk.WState)
    (psT ps' : certcheck_mach.path_check.P) (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
    (st : certcheck_mach.MState) (cur : certcheck_mach.Cursor) (ev : certcheck_mach.Ev)
    (ar2 : BeamcCore.Opt.ssa_sym.sym.Arena) (st2 : certcheck_mach.MState)
    (cur2 : certcheck_mach.Cursor) : Prop where
  nobad : ∀ k, ev ≠ .Bad k
  nofail : ∀ a b d, ev ≠ .Fails a b d
  smfEs : (∀ a o im xs, ev ≠ .Barrier a o im xs) →
    ∀ (arS : BeamcCore.Opt.ssa_sym.sym.Arena) (psS : certcheck_mach.path_check.P)
      (Es : BeamcProofs.SsaSym.Env) (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)),
      BeamcProofs.SsaSym.EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es →
      ValLinkV arS arS vn Es → DeadIsMapGet arS psS psT vn Es →
      BeamcProofs.RouteB.Cut.Word.EpsOk X.linked X.f Es arS psS y.2.1.epoch.val →
      ∀ (arS0 : BeamcCore.Opt.ssa_sym.sym.Arena) (psS0 : certcheck_mach.path_check.P) (wS0 : Std.U64),
        SrcStart X pi ci ar0 w0 arS0 psS0 wS0 →
        ((∃ b k, SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS) ∨
          (BeamcProofs.RouteB.Cut.Word.ArOK X.linked arS ∧ arS0.nodes.val <+: arS.nodes.val ∧
            BeamcProofs.SsaSym.Ext.Log psS = BeamcProofs.SsaSym.Ext.Log psS0)) →
      (∀ w ∈ st2.terms.val, w.val < ar2.nodes.val.length) →
      (∃ Zn' npin',
        BeamcProofs.CertCheck.Walk.CohAtP
          (CutEnvV X entryCsr' pin (ma pi ar0 w0) Zn' npin'
            (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')
          Zn' (Reads.ofState (seen X W ci σt'
            (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
          (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (cm pi ar0 w0) (ma pi ar0 w0)
          vn npin' ps'.lits (ar2, st2) ∧
        BeamcProofs.CertCheck.Walk.AliveIn ar2 ps' st2.epoch) →
      SmfForEs X pi ci ar0 w0 psT Es → SmfForEs X pi ci ar0 w0 ps' Es
  br : ∀ a cc t, ev = .Branch a cc t → entryCsr' = entryCsr ∧ BranchPrem X entryCsr pin c (cm pi ar0 w0)
      (ma pi ar0 w0) (pw pi ar0 w0) W pi
      ci ar0 w0
    σs σs' σt σt' s choices y (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT cc t
  op : (∀ a cc t, ev ≠ .Branch a cc t) → OpenPrem X W pin ci σt σt'
    (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps'
  mv : (∀ a cc t, ev ≠ .Branch a cc t) → MovedCross X entryCsr entryCsr' pin c cm ma pw W σs σt σt' pi ci ar0 w0 y
    (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT ps'
  gc : ∀ k, ev = .Gc k → σs' = σs ∧ GcTgt (ValOf X c σs (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) pi ci ar0 w0 (pw pi ar0 w0) y psT)
    X entryCsr entryCsr' pin W ci (cm pi ar0 w0) (ma pi ar0 w0) σt σt' y
    (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT ps'
  bar : ∀ step o imm args, ev = .Barrier step o imm args →
    BeamcProofs.CertCheck.Walk.InArena (ar2, st2) ∧
    BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar) ∧
    BeamcProofs.CertCheck.Extend.NoNewVal (wArena ar) (wArena ar2) ∧
    BarTgt (ValOf X c σs (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) pi ci ar0 w0 (pw pi ar0 w0) y psT)
      X entryCsr entryCsr' pin W ci (cm pi ar0 w0) (ma pi ar0 w0) σt σt' s y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ar st cur step psT ps' ∧
    ∀ Zn vn npin fz mv, CohAtP (CutEnvV X entryCsr pin (ma pi ar0 w0) Zn npin y psT) Zn
        (Reads.ofState (seen X W ci σt y).m)
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (cm pi ar0 w0) (ma pi ar0 w0) vn npin psT.lits (y.1, y.2.1) →
      BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn →
      MovedInv X pi ci ar0 w0 vn y.1 y.2.1.moved.val y.2.1.epoch npin
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (ma pi ar0 w0) →
      AliveIn y.1 psT y.2.1.epoch → BeamcProofs.CertCheck.PendPin.PendPinned (pw pi ar0 w0).word y.1 psT npin →
      SrcPart X c σs pi ci ar0 w0 psT vn (pw pi ar0 w0) y.2.1.epoch.val
        (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) npin) →
      SrcPart X c σs' pi ci ar0 w0 ps' (excVn psT ps' npin vn) (pw pi ar0 w0) st2.epoch.val
          (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')
            (barPin ps' npin fz st2 (Reads.ofState (seen X W ci σt'
              (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) mv)) ∨
        SrcOff X pi ci ar0 w0 ps' st2.epoch.val
          (barPin ps' npin fz st2 (Reads.ofState (seen X W ci σt'
            (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) mv)

/-- **One source move for a target step** (named premise, SRC-MOVE): `StepSrc` with its `event` clause asked
as `EventPrem`, each accepted path's own event premises. At a call step, one step with its return, `AheadX` after
it is the callee's to give back (CUT-WORLD-AHEAD). -/
def SrcMove (X : CutCtx World) (mabi : BeamcProofs.Sim.MachEv.Abi) (T : MTrace X mabi)
    (B : Nat → Prop) (Cut : Nat × Nat → Prop) (E : Nat → Nat) (W : SegCalls)
    (cm : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) (paths : List CPath)
    (Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop) : Prop :=
  ∀ k0 entryCsr pin c π i σs k ev k' (p : CPath), T.ATrav B Cut E k0 i k → EmptyPos X W Cut c π i k →
    Inv X entryCsr pin (cm k0) (ma k0) (pw k0) W c π i σs (T.st k.1) → p ∈ paths →
    Extends p c π i → OnArm X entryCsr pin c π i p (T.st k.1) → AheadX X σs (T.st k.1) →
    (semOfTrace X mabi T B E).tgtStep k ev k' →
    ∃ σs' evs, (semOfTrace X mabi T B E).erase evs = (semOfTrace X mabi T B E).erase ev ∧
      (if p.shape.src i then (semOfTrace X mabi T B E).SrcPlus σs evs σs'
       else σs' = σs ∧ evs = []) ∧
      (i + 1 < p.shape.len → AheadX X σs' (T.st k'.1) ∧
        (∀ pi ci ar0 w0 tr, RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr →
          ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length)
            y psT lits y',
          TgtAt X pi ci ar0 w0 i y psT lits → BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
            (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y' →
          y'.2.2.2.2 = true → σs' = σs) ∧
        (∀ pi ci ar0 w0 tr, RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr →
          ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length)
            y psT lits ar st cur ev' ps' ar2 st2 cur2,
          TgtAt X pi ci ar0 w0 i y psT lits →
          InvBody X entryCsr pin c (cm k0) (ma k0) (pw k0) W σs (T.st k.1) pi ci ar0 w0 y psT →
          BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
            (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, ev', false) →
          certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev' =
            ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) →
          Facts ar2 →
          EventPrem X entryCsr entryCsr pin c (cm k0) (ma k0) (pw k0) W σs σs' (T.st k.1) (T.st k'.1) pi ci ar0 w0
            X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y psT ps' ar st cur
            ev' ar2 st2 cur2) ∧
        (∀ pi ci ar0 w0 tr, RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr →
          ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
            (hs : ci.val < X.segs.val.length)
            y psT lits ar st cur ev' ps' ar2 st2 st3 cur2 q q' Zn vn npin,
          TgtAt X pi ci ar0 w0 i y psT lits →
          BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
            (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, ev', false) →
          certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev' =
            ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) →
          BeamcProofs.CertCheck.Walk.Facts ar2 →
          smfStep { f := X.f, pc := X.cert.cut.paths.val[pi.val], px := X.cert.paths.val[pi.val] }
            ar2 ps' st2 ev' q st3 q' →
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
            (CutEnvV X entryCsr pin (ma k0 pi ar0 w0) Zn npin
              (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')
            Zn (Reads.ofState (seen X W ci (T.st k'.1)
              (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
            (BeamcProofs.Sim.MachEv.heapView X.arch X.prog (T.st k'.1)) (cm k0 pi ar0 w0) (ma k0 pi ar0 w0)
            vn npin ps'.lits (ar2, st2) →
          BeamcProofs.CertCheck.Walk.AliveIn ar2 ps' st2.epoch →
          (∀ a b cc, ev' = .Branch a b cc →
            SrcPart X c σs' pi ci ar0 w0 psT vn (pw k0 pi ar0 w0) st2.epoch.val
              (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog (T.st k'.1)) npin)) →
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
              BeamcProofs.RouteB.Checker.MachInv.PathVal (wArena ar2) E ρ →
              E.valNode = vn →
              BeamcProofs.CertCheck.Walk.Pinned npin ar2.nodes.val.length ρ →
              BeamcProofs.CertCheck.LiveWalk.Cov E.live ar2 st2 →
              ViewFacts X.f Zn npin ar2 st2 E.view →
              (∀ a x, E.view.stable a = some x → a + 8 ≤ 2 ^ 64) →
              BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st2 →
              BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st3) ∧
            (∃ Es, SmfDenoteAt X.runtime X.code X.m X.f X.base X.entry
              X.cert.cut.paths.val[pi.val] Es ar2 q'.1 ∧ Es.literal = X.link.literal ∧
              BeamcProofs.SsaSym.EnvTyped X.f Es ∧ X.SrcNames Es))) ∧
      (¬ i + 1 < p.shape.len →
        (Cut k' ∧ ∃ entryCsr' pin', CutContract X entryCsr' pin' p.shape.endCut σs' (T.st k'.1) ∧
            AheadX X σs' (T.st k'.1)) ∨
        Exit σs' (T.st k'.1))

/-- **`StepSrc` from `SrcMove`**: `StepSrc`'s `event` clause is proved, whatever the event. -/
theorem stepSrc_of (gcG : GcGrows) (bgc : BarrierGcGrowsP) {X : CutCtx World} (lk : X.LinkOk) (lf : X.LitFacts)
    {mabi : BeamcProofs.Sim.MachEv.Abi} {T : MTrace X mabi} {B : Nat → Prop} {Cut : Nat × Nat → Prop} {E : Nat → Nat} {W : SegCalls}
    {cm : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {paths : List CPath}
    {Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop}
    (mv : SrcMove X mabi T B Cut E W cm ma pw paths Exit) : StepSrc X mabi T B Cut E W cm ma pw paths Exit := by
  intro k0 entryCsr pin c π i σs k ev k' p htv hat hI hp hext harm hA hstep
  obtain ⟨σs', evs, her, hsrc, hnext, hend⟩ := mv k0 entryCsr pin c π i σs k ev k' p htv hat hI hp hext harm hA hstep
  refine ⟨σs', evs, her, hsrc, fun hlt => ⟨(hnext hlt).1, (hnext hlt).2.1, ?_, (hnext hlt).2.2.2⟩, hend⟩
  intro pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur ev' ps' ar2 st2 cur2 ht hb hi hte fa sm
  have e := (hnext hlt).2.2.1 pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur ev' ps' ar2 st2 cur2 ht hb hi hte fa
  exact invBody_event gcG bgc hr.2.1 ht hpc hs hb hi hte fa e.nobad e.nofail lk lf
      BeamcProofs.CertCheck.BootShape.termLane sm e.smfEs e.br
    e.op e.mv e.gc e.bar

end BeamcProofs.CertCheck.CutChecked
