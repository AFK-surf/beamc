import BeamcProofs.CertCheck.BranchEvent
import BeamcProofs.CertCheck.SrcBarRow
import BeamcProofs.CertCheck.CutEventBarrier

/-!
# The events of the cut walk, put together (EVENT-STEP; LV)

* `invBody_event_gc`: a `Gc` event (a collection step or `B_BIFCMP`), from the target's valuation in the new
  epoch (`GcTgt`) and `srcPart_gc`.
* `gcTgt_step`: `GcTgt` at a collection step, from the machine's half (`GcPremPin`, `PendOK`).
* `event_cases`: an accepted event that restarts the walk is a barrier, a collection or a branch: a path's
  end does not restart it, and a produced segment has no failure test.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk (Facts CohAtP AliveIn)
open BeamcProofs.CertCheck.WalkRecord
open BeamcProofs.CertCheck.PendPin (Pend PendFree)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym (valLane)
open BeamcProofs.SsaSym.Ext (absArena)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- **The target's half of a `Gc` event**: every valuation of the walk before it gives one of the epoch it
opens, with the same value meanings and the pending results' pins. -/
def GcTgt (X : CutCtx World) (entryCsr : Nat → BitVec 64) (pin : EntryPin)
    (cm : Nat → Nat → Option BeamcProofs.Sim.Memory) (ma : Nat → Option BeamcProofs.Sim.Memory)
    (σt σt' : BeamcProofs.Sim.MachEv.State World) (y y' : BeamcProofs.RouteB.Checker.Walk.WState)
    (psT ps' : certcheck_mach.path_check.P) : Prop :=
  ∀ Zn vn npin, CohAtP (CutEnv X entryCsr pin ma y psT) Zn (Reads.ofState σt.m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) cm ma vn npin psT.lits (y.1, y.2.1) →
    BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn →
    ∃ Zn' npin', CohAtP (CutEnv X entryCsr pin ma y' ps') Zn' (Reads.ofState σt'.m)
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') cm ma vn npin' ps'.lits (y'.1, y'.2.1) ∧
      BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt' Zn' ∧ ∀ x, Pend ps' x → npin' x = npin x

/-- **`StepSrc.event` at a `Gc` event**: the source stays, the epoch closes on both sides. -/
theorem invBody_event_gc (gcG : GcGrows) {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {c : Nat} {cm : Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Std.Usize → Nat → Option BeamcProofs.Sim.Memory}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.Rets} {W : SegCalls}
    {σs : State World} {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P} {k}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Gc k, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (fa : Facts y.1) (lk : X.LinkOk) (lf : X.LitFacts)
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) .Term w v →
      valLane v = .Term)
    (fin : ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 →
      ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
      fo arE psE wE, certcheck_mach.path_check.src_walk arS0 X.f X.cert ci X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val] psS0 wS0 = ok (fo, arE, psE, wE) → ArOK arE)
    (typed : ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 → ∀ b k arS psS,
      SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS →
      BeamcProofs.SsaSym.TypedOps X.f (absArena arS))
    (tgt : GcTgt X entryCsr pin (cm pi) (ma pi) σt σt' y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT ps')
    (pf : PendFree ps' ps'.lits (ar2, st2)) (al : AliveIn ar2 ps' st2.epoch)
    (hctx : σt'.proc.ctxAddr = σt.proc.ctxAddr)
    (tpc : TgtPc X W pin ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)) :
    InvBody X entryCsr pin c cm ma pw W σs σt' pi ci ar0 w0
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps' := by
  obtain ⟨Zn, vn, npin, hco, hzi, hpx, hpp, ⟨-, hal⟩, hsrc, -⟩ := hb
  obtain ⟨Zn', npin', hco', hzi', keep⟩ := tgt Zn vn npin hco hzi
  have pre : y.1.nodes.val <+: ar2.nodes.val :=
    rtg_grow (Reads.ofState σt.m) gcG
      (b := ((ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true), ps'))
      ((Relation.ReflTransGen.single (.iter (ps := psT) hi)).tail (.event hte)) (.inl rfl)
  have hbars : ps'.bars = psT.bars := by
    cases tgt_event_rec (Reads.ofState σt.m) hte with
    | same ng _ _ _ => exact absurd rfl (ng _)
    | lit _ _ _ ng _ _ _ _ _ _ _ => exact absurd rfl (ng _)
    | gc _ _ _ _ _ _ _ _ h _ _ => exact h
  exact ⟨Zn', vn, npin', hco', hzi', hpx.trans hctx.symm,
    hpp.of_push pre (BeamcProofs.CertCheck.ResVal.tgtEvent_barRes hte)
      (fun b hb => by rw [hbars]; exact hb) keep, ⟨pf, al⟩,
    srcPart_gc (Reads.ofState σt.m) gcG hA ht (BeamcProofs.RouteB.Checker.Walk.iter_running hi) hpc hsg hi hte
      hsrc lk lf hco fa hal termL fin typed, tpc⟩

/-- **An accepted event that restarts the walk** is a barrier, a `Gc` event or a branch. -/
theorem event_cases {s : opt_verify.seg.Segment} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2))
    (nobad : ∀ k, ev ≠ .Bad k) (nofail : ∀ a b d, ev ≠ .Fails a b d) :
    (∃ a b d e, ev = .Barrier a b d e) ∨ (∃ k, ev = .Gc k) ∨ ∃ a b d, ev = .Branch a b d := by
  cases ev with
  | Barrier a b d e => exact .inl ⟨a, b, d, e, rfl⟩
  | Gc k => exact .inr (.inl ⟨k, rfl⟩)
  | Branch a b d => exact .inr (.inr ⟨a, b, d, rfl⟩)
  | Fails a b d => exact absurd rfl (nofail a b d)
  | Bad k => exact absurd rfl (nobad k)
  | End a e =>
    unfold certcheck_mach.path_check.tgt_event at h
    have e := Result.ok_injective h
    simp at e

end BeamcProofs.CertCheck.CutWalk
