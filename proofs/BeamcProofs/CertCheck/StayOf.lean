import BeamcProofs.CertCheck.OpenSide
import BeamcProofs.CertCheck.SlotRun

/-!
# `StayPrem` from what the machine owes (LV, for SRC-MOVE's `SrcStay`)

An accepted path's event that is no `Barrier` is a `Branch` or a `Gc` (`event_nofail`: the producer pushes no step with a
failure test; `event_cases`). `stayPrem_of` gives `StayPrem` from `StayTgt`: `BranchPrem` at a branch
(`BranchHopOf.branchPrem_of`), and at a `Gc` event the machine's `ctxAddr`, `TgtPc`, `GcTgt` and `swf`
(`BifCmpSwf.segWF_bifcmp`). The walk's side of `OpenPrem` is `openPrem_gc`'s.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CallMove

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- **An accepted event is no `Fails`**: the producer's steps have no failure test (`step_fails_none`). -/
theorem event_nofail (R : Reads) {X : CutCtx World} {W : SegCalls} {pin : EntryPin} {ci : Std.Usize}
    {σt : BeamcProofs.Sim.MachEv.State World} (hs : ci.val < X.segs.val.length) {choices : Slice Std.U32} {y : WState}
    (htp : TgtPc X W pin ci σt y) {psT ps' : certcheck_mach.path_check.P}
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev} (hi : Iter X.segs.val[ci.val] choices y (ar, st, cur, ev, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) : ∀ a b d, ev ≠ .Fails a b d := by
  obtain ⟨-, stop⟩ := BeamcProofs.CertCheck.SlotRun.iter_slot_of R hi fun _ =>
    BeamcProofs.CertCheck.SlotRun.event_nobad hi hte
  obtain ⟨stp, hstp, nofl, -⟩ := stop rfl
  intro a b d he
  obtain ⟨-, hs', -, -, -, I, -⟩ := htp
  have e : opt_verify.seg.NONE = ssa_sym.sym.NONE := by
    simp only [opt_verify.seg.NONE, ssa_sym.sym.NONE]
  exact nofl rfl a b d he ((BeamcProofs.CertCheck.SegprodTrace.step_fails_none I hstp).trans e)

/-- **`EventPrem` at a step where the source stays**, less what the walk itself excludes (`nobad`, `bar`). -/
structure StayPrem (X : CutCtx World) (entryCsr entryCsr' : Nat → BitVec 64) (pin : EntryPin) (c : Nat)
    (cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) (W : SegCalls)
    (σs : State World) (σt σt' : BeamcProofs.Sim.MachEv.State World) (pi ci : Std.Usize)
    (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64) (s : opt_verify.seg.Segment)
    (choices : Slice Std.U32) (y : WState) (psT ps' : certcheck_mach.path_check.P) (ev : certcheck_mach.Ev)
    (ar2 : BeamcCore.Opt.ssa_sym.sym.Arena) (st2 : certcheck_mach.MState)
    (cur2 : certcheck_mach.Cursor) : Prop where
  nofail : ∀ a b d, ev ≠ .Fails a b d
  br : ∀ a cc t, ev = .Branch a cc t → entryCsr' = entryCsr ∧ BranchPrem X entryCsr pin c (cm pi ar0 w0)
      (ma pi ar0 w0) (pw pi ar0 w0) W pi
      ci ar0 w0
    σs σs σt σt' s choices y (restart ar2 st2 cur2) psT cc t
  smfBr : ∀ a cc t, ev = .Branch a cc t →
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
  op : (∀ a cc t, ev ≠ .Branch a cc t) → OpenPrem X W pin ci σt σt' (restart ar2 st2 cur2) ps'
  mv : (∀ a cc t, ev ≠ .Branch a cc t) →
    MovedCross X entryCsr entryCsr' pin c cm ma pw W σs σt σt' pi ci ar0 w0 y (restart ar2 st2 cur2) psT ps'
  gc : ∀ k, ev = .Gc k →
    GcTgt (ValOf X c σs (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) pi ci ar0 w0 (pw pi ar0 w0) y psT)
      X entryCsr entryCsr' pin W ci (cm pi ar0 w0) (ma pi ar0 w0) σt σt' y (restart ar2 st2 cur2) psT ps'

/-- **What the machine owes one path at a step where the source stays** (`StayPrem` less the walk's own part). -/
structure StayTgt (X : CutCtx World) (entryCsr entryCsr' : Nat → BitVec 64) (pin : EntryPin) (c : Nat)
    (cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) (W : SegCalls)
    (σs : State World) (σt σt' : BeamcProofs.Sim.MachEv.State World) (pi ci : Std.Usize)
    (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64) (s : opt_verify.seg.Segment)
    (choices : Slice Std.U32) (y : WState) (psT ps' : certcheck_mach.path_check.P) (ev : certcheck_mach.Ev)
    (ar2 : BeamcCore.Opt.ssa_sym.sym.Arena) (st2 : certcheck_mach.MState)
    (cur2 : certcheck_mach.Cursor) : Prop where
  br : ∀ a cc t, ev = .Branch a cc t → entryCsr' = entryCsr ∧ BranchPrem X entryCsr pin c (cm pi ar0 w0)
      (ma pi ar0 w0) (pw pi ar0 w0) W pi
      ci ar0 w0
    σs σs σt σt' s choices y (restart ar2 st2 cur2) psT cc t
  smfBr : ∀ a cc t, ev = .Branch a cc t →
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
  ctxAddr : ∀ k, ev = .Gc k → σt'.proc.ctxAddr = σt.proc.ctxAddr
  pc : ∀ k, ev = .Gc k → TgtPc X W pin ci σt' (restart ar2 st2 cur2)
  mv : ∀ k, ev = .Gc k →
    MovedCross X entryCsr entryCsr' pin c cm ma pw W σs σt σt' pi ci ar0 w0 y (restart ar2 st2 cur2) psT ps'
  gc : ∀ k, ev = .Gc k →
    GcTgt (ValOf X c σs (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) pi ci ar0 w0 (pw pi ar0 w0) y psT)
      X entryCsr entryCsr' pin W ci (cm pi ar0 w0) (ma pi ar0 w0) σt σt' y (restart ar2 st2 cur2) psT ps'
  swf : ∀ k, ev = .Gc k → ∀ stp imm args ro, s.steps.val[y.2.2.1.step.val]? = some stp →
    stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro →
    BeamcProofs.CertCheck.Walk.SegWF (wArena y.1) (alloc.vec.Vec.deref stp.writes)

/-- **`StayPrem` at an accepted event that is no `Barrier`.** -/
theorem stayPrem_of (R : Reads) (gcG : GcGrows) {X : CutCtx World} {entryCsr entryCsr' : Nat → BitVec 64}
    {pin : EntryPin}
    {c : Nat} {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls} {σs : State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {w0 : Std.U64} {i : Nat} {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hs : ci.val < X.segs.val.length)
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT) {choices : Slice Std.U32}
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P} {ev : certcheck_mach.Ev}
    (hi : Iter X.segs.val[ci.val] choices y (ar, st, cur, ev, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa2 : Facts ar2)
    (nbar : ∀ a b d e, ev ≠ .Barrier a b d e)
    (P : StayTgt X entryCsr entryCsr' pin c cm ma pw W σs σt σt' pi ci ar0 w0 X.segs.val[ci.val] choices y psT ps' ev
      ar2 st2 cur2) :
    StayPrem X entryCsr entryCsr' pin c cm ma pw W σs σt σt' pi ci ar0 w0 X.segs.val[ci.val] choices y psT ps' ev
      ar2 st2 cur2 := by
  have htp : TgtPc X W pin ci σt y := by
    obtain ⟨_, _, _, -, -, -, -, -, -, h⟩ := id hb
    exact h
  have nofail := event_nofail R hs htp hi hte
  refine ⟨nofail, P.br, P.smfBr, fun nbr => ?_, fun nbr => ?_, P.gc⟩
  on_goal 2 =>
    rcases event_cases hte (BeamcProofs.CertCheck.SlotRun.event_nobad hi hte) nofail with
      ⟨a, b, d, e, he⟩ | ⟨k, he⟩ | ⟨a, cc, t, he⟩
    · exact absurd he (nbar a b d e)
    · exact P.mv k he
    · exact absurd he (nbr a cc t)
  rcases event_cases hte (BeamcProofs.CertCheck.SlotRun.event_nobad hi hte) nofail with
    ⟨a, b, d, e, he⟩ | ⟨k, he⟩ | ⟨a, cc, t, he⟩
  · exact absurd he (nbar a b d e)
  · subst he
    exact openPrem_gc R gcG ht hb hi hte fa2 (P.swf k rfl) (P.ctxAddr k rfl) (P.pc k rfl)
  · exact absurd he (nbr a cc t)

end BeamcProofs.CertCheck.CallMove
