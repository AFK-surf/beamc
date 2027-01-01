import BeamcProofs.CertCheck.BarrierStop
import BeamcProofs.CertCheck.ExcVn
import BeamcProofs.CertCheck.PairedStep
import BeamcProofs.CertCheck.SameArgs
import BeamcProofs.CertCheck.StepSrcOf
import BeamcProofs.RouteB.Checker.WalkPos

/-!
# The source's move at a paired call (SRC-MOVE; LV)

At a paired barrier every accepted path of one machine step sees a `Barrier` event, and its source runs silently to
one state `σ1`, the call's row (`BarrierStop.barrier_stop`; one state for every path: `sil_det`). So one step of the
source from `σ1`, the call's, serves them all:

* `ExcVn.lean`'s `pendFree_stop` and `valUniq_next`: what `CallReturned.srcPart_barrier_back` asks of the walk at
  the event;
* `eventPrem_call`: one path's `EventPrem`, from how the call ended (`CallEnd`);
* `call_move`: the source's move of the step, the silent run and the call's step, and every path's `EventPrem` after it.

Named premises: `CallStat` (the function's static facts), `CallPrem` (one path's facts of the event besides its
source side) and `ret` (the call's row: the source's step from `σ1`, its events and its answer).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CallMove

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutShape (choiceAt barrierAt srcAt)
open BeamcProofs.CertCheck.Walk (Facts CohAtP AliveIn ValUniq Grow)
open BeamcProofs.CertCheck.PendPin (Pend PendFree)
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.RetWord (pwOf)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.SsaSym (Env EnvTyped valLane valType valTypeCode)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.SsaSym.Ext (ResVia Quiet AtBarrier ProcKeep)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim (HeapView)

variable {World : Type}

/-- The walk's state after an event restarted it. -/
abbrev restart (ar2 : BeamcCore.Opt.ssa_sym.sym.Arena) (st2 : certcheck_mach.MState) (cur2 : certcheck_mach.Cursor) :
    WState :=
  (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)

/-- **One leaf per value in the arena an event leaves**, before the path's last step. -/
theorem valUniq_next {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {tr : List (Nat × Nat)} (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr) {i : Nat}
    (hlt : i + 1 < tr.length) {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev} {ps' : certcheck_mach.path_check.P}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, ev, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) : ValUniq ar2 := by
  obtain ⟨y', ps1, lits1, ht', hr', -, vu'⟩ := BeamcProofs.RouteB.Checker.WalkPos.tgtAt_facts hA ct (i + 1) hlt
  obtain ⟨x0, ps0, bar_cont, smf_allow, h0, w, w'⟩ := BeamcProofs.CertCheck.RetWord.tgtAt_same hpc hsg ht ht'
  rcases WalkRun.succ_inv h0 w' with ⟨z, hz, hi1⟩ |
      ⟨z, ar1, st1, cur1, ev1, q1, hz, hi1, ar2', st2', st3', cur2', ht1, hp1, rfl⟩
  · obtain ⟨rfl, rfl⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 i _ _ _ _ w hz
      (BeamcProofs.RouteB.Checker.Walk.iter_running hi) (BeamcProofs.RouteB.Checker.Walk.iter_running hi1)
    rw [BeamcProofs.CertCheck.RetWord.iter_det hi hi1] at hr'; cases hr'
  · obtain ⟨rfl, rfl⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 i _ _ _ _ w hz
      (BeamcProofs.RouteB.Checker.Walk.iter_running hi) (BeamcProofs.RouteB.Checker.Walk.iter_running hi1)
    have e := BeamcProofs.CertCheck.RetWord.iter_det hi hi1
    simp only [Prod.mk.injEq, and_true] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    rw [hte] at ht1
    simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at ht1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ht1
    exact vu'

/-- **The function's static facts** the source's move at a call reads. `raised`: SRC-OFF, a fact of
the checker. -/
structure CallStat (X : CutCtx World) : Prop where
  lk : X.LinkOk
  lf : X.LitFacts
  fwd : ∀ (ci : Nat) (h : ci < X.segs.val.length), SegFwd X.segs.val[ci]
  stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es
  /-- The function's block ids are below `NONE`. -/
  small : X.f.blocks.val.length < 2 ^ 32
  raised : RaisedOff X

/-- **What one accepted path gives at a paired barrier, besides the source's side** (`EventPrem`'s target half). -/
structure CallPrem (X : CutCtx World) (entryCsr entryCsr' : Nat → BitVec 64) (pin : EntryPin) (c : Nat)
    (cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) (W : SegCalls)
    (σs : State World) (σt σt' : BeamcProofs.Sim.MachEv.State World) (pi ci : Std.Usize)
    (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64) (s : opt_verify.seg.Segment)
    (y : WState) (psT ps' : certcheck_mach.path_check.P) (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
    (st : certcheck_mach.MState) (cur : certcheck_mach.Cursor) (step : Std.U32)
    (ar2 : BeamcCore.Opt.ssa_sym.sym.Arena) (st2 : certcheck_mach.MState) (cur2 : certcheck_mach.Cursor) : Prop where
  op : OpenPrem X W pin ci σt σt' (restart ar2 st2 cur2) ps'
  mv : MovedCross X entryCsr entryCsr' pin c cm ma pw W σs σt σt' pi ci ar0 w0 y (restart ar2 st2 cur2) psT ps'
  sia : BeamcProofs.CertCheck.Walk.InArena (ar2, st2)
  nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar)
  nnv2 : BeamcProofs.CertCheck.Extend.NoNewVal (wArena ar) (wArena ar2)
  tgt : BarTgt (ValOf X c σs (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) pi ci ar0 w0 (pw pi ar0 w0) y psT)
    X entryCsr entryCsr' pin W ci (cm pi ar0 w0) (ma pi ar0 w0) σt σt' s y (restart ar2 st2 cur2) ar st cur step psT ps'

/-- **No accepted run of the step stops at an arithmetic barrier.** There the paths of one machine step pair with the
same row of the source, the row it stands at (`sil_det`); an arithmetic call has its own rule (`ArithRuns`). -/
def NoArithAt (X : CutCtx World) (c : Nat) (π' : Nat → Nat) (i : Nat) : Prop :=
  ∀ pi ci ar0 w0 tr, RunAt X c π' i pi ci ar0 w0 tr →
    ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits ar st cur step op imm
      args, TgtAt X pi ci ar0 w0 i y psT lits →
    Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false) →
      ¬ BeamcProofs.CertCheck.BarrierRow.IsArith op ∧ op ≠ mach_verify.segprod.B_MUL

/-- **What `CallReturned.srcPart_barrier_post_back` gives for a matched non-exception barrier
continuation `(step, b0, k0 + 1)`** — passed to `CallAt.invBody_event_post` and `PostBar`. -/
def CallPostBack (X : CutCtx World) (entryCsr : Nat → BitVec 64) (pin : EntryPin) (c : Nat)
    (cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) (W : SegCalls)
    (σs σ' : State World) (σt σt' : BeamcProofs.Sim.MachEv.State World)
    (pi ci : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64)
    (y : WState) (psT ps' : certcheck_mach.path_check.P) (st2 : certcheck_mach.MState)
    (cur2 : certcheck_mach.Cursor) (ar2 : BeamcCore.Opt.ssa_sym.sym.Arena)
    (ev : certcheck_mach.Ev) : Prop :=
  ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
    step op imm args, ev = .Barrier step op imm args →
    ∀ Zn vn npin fz, CohAtP (CutEnvV X entryCsr pin (ma pi ar0 w0) Zn npin y psT) Zn
        (Reads.ofState (seen X W ci σt y).m)
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (cm pi ar0 w0) (ma pi ar0 w0) vn npin psT.lits
        (y.1, y.2.1) →
      BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn →
      MovedInv X pi ci ar0 w0 vn y.1 y.2.1.moved.val y.2.1.epoch npin
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (ma pi ar0 w0) →
      BeamcProofs.CertCheck.Walk.AliveIn y.1 psT y.2.1.epoch →
      BeamcProofs.CertCheck.PendPin.PendPinned (pw pi ar0 w0).word y.1 psT npin →
      SrcPart X c σs pi ci ar0 w0 psT vn (pw pi ar0 w0) y.2.1.epoch.val
        (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) npin) →
      ∀ (ss : Std.U32) (b0 k0 k_cont : Std.Usize) (sb0 : BeamcCore.Opt.ssa.SsaBlock)
        (si0 : BeamcCore.Opt.ssa.SsaInstr)
        (ok_k : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId),
        (step, ss) ∈ X.cert.paths.val[pi.val].pairs.val →
        certcheck_mach.path_check.src_row_at X.f X.cert.cut.paths.val[pi.val] ss =
          ok (some (b0, k0, false)) →
        X.f.blocks.val[b0.val]? = some sb0 →
        sb0.instrs.val[k0.val]? = some si0 →
        certcheck_mach.path_check.barrier_no_exc si0 = ok true →
        certcheck_mach.path_check.barrier_key si0 = ok (some ok_k) →
        k_cont.val = k0.val + 1 →
        SrcPart X c σ' pi ci ar0 w0 ps' (excVn psT ps' npin vn) (pw pi ar0 w0) st2.epoch.val
            (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')
              (barPin ps' npin fz st2 (Reads.ofState (seen X W ci σt' (restart ar2 st2 cur2)).m))) ∧
        ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 →
          ∃ arS psS, ∃ (Es : Env) (σp : State World),
            SrcRows X pi (cutBlock X c) arS0 psS0 wS0 b0.val k_cont.val arS psS ∧
            psS.next_pair.val = ps'.bars.val.length ∧
            σp.currentModule = X.m ∧
            σp.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b0.val + k_cont.val ∧
            BeamcProofs.SsaSym.Ext.EnvDenote (BeamcProofs.SsaSym.Ext.absArena arS) Es X.f X.entry psS σp.frame.regs (b0.val, k_cont.val) ∧
            EnvTyped X.f Es ∧ Es.literal = X.link.literal ∧ X.SrcNames Es ∧
            (ValLinkV arS arS (excVn psT ps' npin vn) Es ∧ VnIn arS (excVn psT ps' npin vn)) ∧
            DeadIsMapGet arS psS ps' (excVn psT ps' npin vn) Es ∧
            BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σp

/-- **`CallPostBack` when a paired call returned** (`srcPart_barrier_post_back`). -/
theorem callPostBack_call (R0 : Reads) (gcG : GcGrows) {X : CutCtx World} (S : CallStat X)
    {entryCsr entryCsr' : Nat → BitVec 64}
    {pin : EntryPin} {c : Nat} {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls} {σs σ1 σ' : State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {w0 : Std.U64} {tr : List (Nat × Nat)} (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr) {i : Nat}
    (hlt : i + 1 < tr.length) {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (na : ¬ BeamcProofs.CertCheck.BarrierRow.IsArith op)
    (nm : op ≠ mach_verify.segprod.B_MUL) (fa2 : Facts ar2)
    (P : CallPrem X entryCsr entryCsr' pin c cm ma pw W σs σt σt' pi ci ar0 w0 X.segs.val[ci.val] y psT ps' ar st cur
      step ar2 st2 cur2)
    {RR : BeamcCore.Opt.ssa_sym.sym.Arena → Std.U64 → Nat → Reads} {H : Nat → HeapView}
    (pwE : pw pi = pwOf X RR H ci pi) (hH : H (i + 1) = BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')
    (hR : RR ar0 w0 (i + 1) = Reads.ofState (seen X W ci σt' (restart ar2 st2 cur2)).m)
    {trs : BeamcProofs.Spec.Trace} (run : ResVia (Quiet X.f X.base X.m) X.runtime X.code σs trs σ1)
    (stop : AtBarrier X.f X.base σ1)
    (back : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
      CallEnd X (BeamcProofs.RouteB.Checker.MachInv.wArena ar2) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')
        (Reads.ofState (seen X W ci σt' (restart ar2 st2 cur2)).m) st2 bar.results.val σ1 σ') :
    CallPostBack X entryCsr pin c cm ma pw W σs σ' σt σt' pi ci ar0 w0 y psT ps' st2 cur2 ar2
      (.Barrier step op imm args) := by
  intro _ hpx step' o' imm' args' e
  simp only [certcheck_mach.Ev.Barrier.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  intro Zn vn npin fz coh _ _ al pp src ss b0 k0 k_cont sb0 si0 ok_k hpair hrow hblk hinstr hno_exc hbk hkval
  have gEv : Grow (ar, st) (ar2, st2) := tgt_event_grow (barGrows gcG) hte
  have fa : Facts ar := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2)) gEv fa2
  have coh' := stop_coh (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) hi fa P.nnv coh
  have pf : PendFree psT psT.lits (y.1, y.2.1) := by
    obtain ⟨_, _, _, -, -, -, -, ⟨h, -⟩, -⟩ := hb
    exact h
  rw [← hH] at back
  rw [← hR] at back
  rw [pwE] at src pp
  have key := srcPart_barrier_post_back R0 gcG hA ht hpc hpx hsg (S.fwd _ hsg) ct hi hte na nm fa2
    (valUniq_next hA ct hlt ht hpc hsg hi hte) coh'.1 (pendFree_stop R0 hi coh.1 pf) P.op.pf src coh fa S.lk S.lf
    al P.nnv (BeamcProofs.CertCheck.BootShape.termLane) S.stat
    (fz := fz) run stop back hpair hrow hblk hinstr hno_exc hbk hkval
  rw [hH, hR] at key
  rw [pwE]
  exact key

/-- **One path's `EventPrem` when the paired call has returned** (`back`): `srcPart_barrier_back` gives the source's
half, whatever the valuation. `pwE`: the run's prophecy is the one read off the target's run. -/
theorem eventPrem_call (R0 : Reads) (gcG : GcGrows) {X : CutCtx World} (S : CallStat X)
    {entryCsr entryCsr' : Nat → BitVec 64}
    {pin : EntryPin} {c : Nat} {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls} {σs σ1 σ' : State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {w0 : Std.U64} {tr : List (Nat × Nat)} (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr) {i : Nat}
    (hlt : i + 1 < tr.length) {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (na : ¬ BeamcProofs.CertCheck.BarrierRow.IsArith op)
    (nm : op ≠ mach_verify.segprod.B_MUL) (fa2 : Facts ar2)
    (P : CallPrem X entryCsr entryCsr' pin c cm ma pw W σs σt σt' pi ci ar0 w0 X.segs.val[ci.val] y psT ps' ar st cur
      step
      ar2 st2 cur2)
    {RR : BeamcCore.Opt.ssa_sym.sym.Arena → Std.U64 → Nat → Reads} {H : Nat → HeapView}
    (pwE : pw pi = pwOf X RR H ci pi) (hH : H (i + 1) = BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')
    (hR : RR ar0 w0 (i + 1) = Reads.ofState (seen X W ci σt' (restart ar2 st2 cur2)).m)
    {trs : BeamcProofs.Spec.Trace} (run : ResVia (Quiet X.f X.base X.m) X.runtime X.code σs trs σ1)
    (stop : AtBarrier X.f X.base σ1)
    (back : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
      CallEnd X (BeamcProofs.RouteB.Checker.MachInv.wArena ar2) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')
        (Reads.ofState (seen X W ci σt' (restart ar2 st2 cur2)).m) st2 bar.results.val σ1 σ') :
    EventPrem X entryCsr entryCsr' pin c cm ma pw W σs σ' σt σt' pi ci ar0 w0 X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y psT ps' ar st cur (.Barrier step op imm args)
      ar2 st2 cur2 where
  nobad := fun _ h => by cases h
  nofail := fun _ _ _ h => by cases h
  br := fun _ _ _ h => by cases h
  op := fun _ => P.op
  mv := fun _ => P.mv
  gc := fun _ h => by cases h
  bar := by
    intro step' o' imm' args' e
    simp only [certcheck_mach.Ev.Barrier.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    refine ⟨P.sia, P.nnv, P.nnv2, P.tgt, ?_⟩
    intro Zn vn npin fz coh _ _ al pp src
    have gEv : Grow (ar, st) (ar2, st2) := tgt_event_grow (barGrows gcG) hte
    have fa : Facts ar := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2)) gEv fa2
    have coh' := stop_coh (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) hi fa P.nnv coh
    have pf : PendFree psT psT.lits (y.1, y.2.1) := by
      obtain ⟨_, _, _, -, -, -, -, ⟨h, -⟩, -⟩ := hb
      exact h
    rw [← hH] at back
    rw [← hR] at back
    rw [pwE] at src pp
    have pre : y.1.nodes.val <+: ar.nodes.val :=
      rtg_grow R0 gcG (f := X.f) (bar_cont := alloc.vec.Vec.deref (alloc.vec.Vec.new _)) (smf_allow := alloc.vec.Vec.deref (alloc.vec.Vec.new _))
        (b := ((ar, st, cur, certcheck_mach.Ev.Barrier step op imm args, false), psT))
        (Relation.ReflTransGen.single (.iter (ps := psT) hi)) (.inr fun _ h => by cases h)
    have key := srcPart_barrier_back R0 gcG hA ht hpc hsg (S.fwd _ hsg) ct hi hte na nm fa2
      (valUniq_next hA ct hlt ht hpc hsg hi hte) coh'.1 (pendFree_stop R0 hi coh.1 pf) P.op.pf src coh fa S.lk S.lf
      al P.nnv (BeamcProofs.CertCheck.BootShape.termLane) S.stat
      (fz := fz) run stop back S.raised S.small
    rw [hH, hR] at key
    rw [pwE]
    exact key

/-- **The path at `i` is at a paired call when its source moves there**: the walk's step is a barrier event. -/
theorem barrier_of_src {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {tr : List (Nat × Nat)} (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr) {i : Nat}
    (hlt : i + 1 < tr.length) (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {moves : Bool} (hsrc : srcAt X.segs.val[ci.val] tr moves i = true) :
    ∃ y psT lits ar st cur step op imm args ar2 st2 cur2 ps', TgtAt X pi ci ar0 w0 i y psT lits ∧
      y.2.2.2.2 = true ∧ Facts y.1 ∧ ValUniq y.1 ∧
      Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
        (ar, st, cur, .Barrier step op imm args, false) ∧
      certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
        ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) ∧ Facts ar2 := by
  obtain ⟨y, psT, lits, ht, hr, fa, vu⟩ := BeamcProofs.RouteB.Checker.WalkPos.tgtAt_facts hA ct i (by omega)
  obtain ⟨y', ps1, lits1, ht', hr', fa', -⟩ := BeamcProofs.RouteB.Checker.WalkPos.tgtAt_facts hA ct (i + 1) hlt
  obtain ⟨x0, ps0, bar_cont, smf_allow, h0, w, w'⟩ := BeamcProofs.CertCheck.RetWord.tgtAt_same hpc hsg ht ht'
  rcases WalkRun.succ_inv h0 w' with ⟨z, hz, hit⟩ | ⟨z, ar, st, cur, ev, q, hz, hit, ar2, st2, st3, cur2, hte, hp, rfl⟩ <;>
    obtain ⟨rfl, rfl⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 i _ _ _ _ w hz hr
      (BeamcProofs.RouteB.Checker.Walk.iter_running hit)
  · obtain ⟨ar', st', cur', ev', run'⟩ := y'
    simp only at hr'
    subst hr'
    have := (srcAt_iff ct ht hsg hit (fun h => by cases h) (by omega) moves).mp hsrc
    cases this.1
  · have nb := nobad_of_event ct ht hpc hsg hit hte
    obtain ⟨-, a, b, d, e, rfl⟩ := (srcAt_iff ct ht hsg hit (fun _ => nb) (by omega) moves).mp hsrc
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ht, hr, fa, vu, hit, hte, fa'⟩

/-- **The source has made the call's step** (a call with a next row): one step past the row `σ1`, its events the
machine step's up to internal ones, the target's world some fetches ahead of it after the call. -/
def Moved (X : CutCtx World) (σt' : BeamcProofs.Sim.MachEv.State World) (ev : BeamcProofs.Spec.Trace)
    (σ1 σ' : State World) : Prop :=
  ∃ e, BeamcProofs.Top.resumeStep (FullSsa.step X.runtime X.code) σ1 = .next e σ' ∧
    eraseInternalEvents e = eraseInternalEvents ev ∧ AheadX X σ' σt'

/-- **The source's move at a paired call.** One accepted path at the call (`hsrc`) gives the source's silent run to
the call's row `σ1`. `ret` says where the source is when the call has returned: `Q σ1 σ'`, a step past the row
(`Moved`), or still at a tail BIF's, its step owed (`σ' = σ1`). Every path's event premises hold there, and every path
agrees with the source on whether the barrier is a tail BIF's. -/
theorem call_move (R0 : Reads) (gcG : GcGrows) {X : CutCtx World} (S : CallStat X)
    {entryCsr entryCsr' : Nat → BitVec 64}
    {pin : EntryPin} {c : Nat} {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls} {σs : State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {π π' : Nat → Nat} {i : Nat}
    {Q : State World → State World → Prop}
    (hI : Inv X entryCsr pin cm ma pw W c π i σs σt) (same : ∀ j < i, π' j = π j) (na : NoArithAt X c π' i)
    -- one accepted path that is at the call
    {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {tr : List (Nat × Nat)}
    (hr : RunAt X c π' i pi ci ar0 w0 tr) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) {moves : Bool} (hsrc : srcAt X.segs.val[ci.val] tr moves i = true)
    -- the target's half, at every path
    (prem : ∀ pi ci ar0 w0 tr, RunAt X c π' i pi ci ar0 w0 tr →
      ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits ar st cur
        step op imm args ps' ar2 st2 cur2, TgtAt X pi ci ar0 w0 i y psT lits →
      InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT →
      Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
        (ar, st, cur, .Barrier step op imm args, false) →
      certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
        ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) → Facts ar2 →
      CallPrem X entryCsr entryCsr' pin c cm ma pw W σs σt σt' pi ci ar0 w0 X.segs.val[ci.val] y psT ps' ar st cur step
        ar2 st2 cur2 ∧
      ∃ RR H, pw pi = pwOf X RR H ci pi ∧ H (i + 1) = BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt' ∧
        RR ar0 w0 (i + 1) = Reads.ofState (seen X W ci σt' (restart ar2 st2 cur2)).m)
    -- the call's row
    (ret : ∀ (σ1 : State World) (tr1 : BeamcProofs.Spec.Trace),
      ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1 → AtBarrier X.f X.base σ1 → ProcKeep σs σ1 →
      ∃ σ', Q σ1 σ' ∧
        ∀ pi ci ar0 w0 tr, RunAt X c π' i pi ci ar0 w0 tr →
          ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits ar st cur
            step op imm args ps' ar2 st2 cur2, TgtAt X pi ci ar0 w0 i y psT lits →
          Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
            (ar, st, cur, .Barrier step op imm args, false) →
          certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
            ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) →
          ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
            CallEnd X (BeamcProofs.RouteB.Checker.MachInv.wArena ar2) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')
              (Reads.ofState (seen X W ci σt' (restart ar2 st2 cur2)).m) st2 bar.results.val σ1 σ') :
    ∃ σ1 tr1 σ', ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1 ∧ eraseInternalEvents tr1 = [] ∧
      ProcKeep σs σ1 ∧ Q σ1 σ' ∧
      ∀ pi ci ar0 w0 tr, RunAt X c π' i pi ci ar0 w0 tr →
        ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits ar st cur
          step op imm args ps' ar2 st2 cur2, TgtAt X pi ci ar0 w0 i y psT lits →
        InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT →
        Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
          (ar, st, cur, .Barrier step op imm args, false) →
        certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
          ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) → Facts ar2 →
        (AtTail X σ1 ↔ LeftAt X c pi ci ar0 w0 ps'.bars.val.length) ∧
        EventPrem X entryCsr entryCsr' pin c cm ma pw W σs σ' σt σt' pi ci ar0 w0 X.segs.val[ci.val]
          (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y psT ps' ar st cur (.Barrier step op imm args)
          ar2 st2 cur2 ∧
        CallPostBack X entryCsr pin c cm ma pw W σs σ' σt σt' pi ci ar0 w0 y psT ps' st2 cur2 ar2
          (.Barrier step op imm args) := by
  -- every path stops at its barrier's row
  have stops : ∀ pi ci ar0 w0 tr, RunAt X c π' i pi ci ar0 w0 tr →
      ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits ar st cur
        step op imm args ps' ar2 st2 cur2, TgtAt X pi ci ar0 w0 i y psT lits →
      InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT →
      Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
        (ar, st, cur, .Barrier step op imm args, false) →
      certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
        ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) → Facts ar2 →
      ∃ σ1 tr1, ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1 ∧ eraseInternalEvents tr1 = [] ∧
        AtBarrier X.f X.base σ1 ∧ ProcKeep σs σ1 ∧ (AtTail X σ1 ↔ LeftAt X c pi ci ar0 w0 ps'.bars.val.length) := by
    intro pi ci ar0 w0 tr hr hpc hsg y psT lits ar st cur step op imm args ps' ar2 st2 cur2 ht hb hi hte fa2
    obtain ⟨Zn, vn, npin, coh, -, -, -, ⟨-, al⟩, src, -⟩ := id hb
    replace src := srcPart_of_stop R0 ht hpc hsg hi (.inr (.inr ⟨_, _, _, _, rfl⟩)) src
    have P := (prem pi ci ar0 w0 tr hr hpc hsg y psT lits ar st cur step op imm args ps' ar2 st2 cur2 ht hb hi
      hte fa2).1
    have gEv : Grow (ar, st) (ar2, st2) := tgt_event_grow (barGrows gcG) hte
    have faR : Facts ar := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2)) gEv fa2
    obtain ⟨_, _, _, _, -, -, -, hbars⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish hte
    rw [hbars, List.length_append, List.length_singleton]
    exact barrier_stop R0 gcG hr.2.1 ht hpc hsg hi hte
      (na pi ci ar0 w0 tr hr hpc hsg y psT lits ar st cur step op imm args ht hi).1
      (na pi ci ar0 w0 tr hr hpc hsg y psT lits ar st cur step op imm args ht hi).2 src coh faR S.lk S.lf al
      P.nnv (BeamcProofs.CertCheck.BootShape.termLane) S.stat
  obtain ⟨hci, hA, ct, hlt, hpre⟩ := id hr
  obtain ⟨y, psT, lits, ar, st, cur, step, op, imm, args, ar2, st2, cur2, ps', ht, hrun, fa, vu, hi, hte, fa2⟩ :=
    barrier_of_src hA ct hlt hpc hsg hsrc
  have hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT :=
    hI pi ci ar0 w0 tr hci hA ct (by omega) (fun j hj => (hpre j (by omega)).trans (same j hj)) y psT lits ht fa vu
      hrun
  obtain ⟨σ1, tr1, run, er1, stop, pk, -⟩ := stops pi ci ar0 w0 tr hr hpc hsg y psT lits ar st cur step op imm args
    ps' ar2 st2 cur2 ht hb hi hte fa2
  obtain ⟨σ', hQ, back⟩ := ret σ1 tr1 run stop pk
  refine ⟨σ1, tr1, σ', run, er1, pk, hQ, ?_⟩
  intro pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur step op imm args ps' ar2 st2 cur2 ht hb hi hte fa2
  obtain ⟨P, RR, H, pwE, hH, hR⟩ := prem pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur step op imm args ps'
    ar2 st2 cur2 ht hb hi hte fa2
  obtain ⟨σ2, tr2, run2, -, stop2, -, side⟩ := stops pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur step op imm args
    ps' ar2 st2 cur2 ht hb hi hte fa2
  obtain ⟨rfl, -⟩ := BeamcProofs.RouteB.Cut.Word.sil_det run2 run stop2 stop
  exact ⟨side, eventPrem_call R0 gcG S hr.2.1 hr.2.2.1 hr.2.2.2.1 ht hpc hs hb hi hte
    (na pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur step op imm args ht hi).1
    (na pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur step op imm args ht hi).2 fa2 P pwE hH hR run stop
    (back pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur step op imm args ps' ar2 st2 cur2 ht hi hte),
    callPostBack_call R0 gcG S hr.2.1 hr.2.2.1 hr.2.2.2.1 ht hpc hs hb hi hte
      (na pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur step op imm args ht hi).1
      (na pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur step op imm args ht hi).2 fa2 P pwE hH hR run stop
      (back pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur step op imm args ps' ar2 st2 cur2 ht hi hte)⟩

/-- **A silent run and one more step is a move of the source** (`SrcPlus`). -/
theorem srcPlus_of {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi} {T : MTrace X mabi} {B : Nat → Prop}
    {E : Nat → Nat} {Q : State World → Prop} {s s1 s' : State World} {tr e : BeamcProofs.Spec.Trace}
    (run : ResVia Q X.runtime X.code s tr s1)
    (h : BeamcProofs.Top.resumeStep (FullSsa.step X.runtime X.code) s1 = .next e s') :
    (semOfTrace X mabi T B E).SrcPlus s (List.append tr e) s' := by
  induction run with
  | refl s => exact ⟨s', e, [], h, .refl _, (List.append_nil e).symm⟩
  | step _ h1 _ ih => exact ⟨_, _, _, h1, (ih h).steps, List.append_assoc _ _ _⟩

end BeamcProofs.CertCheck.CallMove
