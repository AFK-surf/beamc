import BeamcProofs.CertCheck.CallAt
import BeamcProofs.CertCheck.SrcOff

/-!
# The source at a call that has not returned (CUT-P-CALLEE; LV)

`inv_call` moves the source over a paired call once the call has returned. At a call of a compiled function the
callee runs in between, so what the caller keeps for its resume is read off the call itself:

* `listed_barrier`: an accepted run of the listed path's step, with its `Barrier` event;
* `call_stops`: the source's silent run to the call's row, and `LeftNone` (or `LeftAll` at a tail BIF) after the step,
  with no premise on the call's return (`barrier_stop` at every accepted run, one row for all: `sil_det`).

The consumer is `StepW`'s `.call` clause (`CallArm`): `ResumeOk`'s `LeftNone`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CallMove

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.TgtCover (PathOfCut)
open BeamcProofs.CertCheck.Walk (Facts Grow)
open BeamcProofs.RouteB.Checker.CutPathsOf (PathsOf)
open BeamcProofs.RouteB.Checker.MachInv (wArena)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.SsaSym.Ext (ResVia Quiet AtBarrier ProcKeep)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.Spec FullMachine

variable {World : Type} {X : CutCtx World} {paths : List CPath} {p : CPath} {c : Nat} {π : Nat → Nat} {i : Nat}
  {entryCsr : Nat → BitVec 64} {pin : EntryPin} {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
  {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa} {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets}
  {W : SegCalls} {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}

/-- **An accepted run of the step the source moves at**, stopped at its paired call. -/
theorem listed_barrier (hP : PathsOf X paths)
    (acc : ∀ x ci, ci < X.segs.val.length → PathOfCut X.cert.cut x ci →
      ∃ (pi ci' : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64),
        pi.val = x ∧ ci'.val = ci ∧ Accepted X pi ci' ar0 w0)
    (hp : p ∈ paths) (hext : Extends p c π i) (hlt : i + 1 < p.shape.len) (hsrc : p.shape.src i = true)
    (hI : Inv X entryCsr pin cm ma pw W c π i σs σt) :
    ∃ pi ci ar0 w0 tr, RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr ∧
      ∃ (_ : pi.val < X.cert.cut.paths.val.length) (_ : ci.val < X.segs.val.length) (y : WState)
        (psT : certcheck_mach.path_check.P) (lits : certcheck_word.Lits) (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
        (st : certcheck_mach.MState) (cur : certcheck_mach.Cursor) (step op : Std.U32)
        (imm : alloc.vec.Vec Std.U64) (args : alloc.vec.Vec Std.U32) (ar2 : BeamcCore.Opt.ssa_sym.sym.Arena)
        (st2 : certcheck_mach.MState) (cur2 : certcheck_mach.Cursor) (ps' : certcheck_mach.path_check.P),
        TgtAt X pi ci ar0 w0 i y psT lits ∧ InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT ∧
        Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
          (ar, st, cur, .Barrier step op imm args, false) ∧
        certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
          ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) ∧ Facts ar2 := by
  obtain ⟨pi, ci, ar0, w0, tr, hr⟩ := run_of_listed hP acc hp hext hlt
  obtain ⟨hpc, hsg, -⟩ := id hr.2.2.1
  obtain ⟨moves, hm⟩ := src_of_run hP hp hext hr hsg
  obtain ⟨hci, hA, ct, hl, hpre⟩ := id hr
  obtain ⟨y, psT, lits, ar, st, cur, step, op, imm, args, ar2, st2, cur2, ps', ht, hrun, fa, vu, hi, hte, fa2⟩ :=
    barrier_of_src hA ct hl hpc hsg (hm.symm.trans hsrc)
  exact ⟨pi, ci, ar0, w0, tr, hr, hpc, hsg, y, psT, lits, ar, st, cur, step, op, imm, args, ar2, st2, cur2, ps', ht,
    (hI pi ci ar0 w0 tr hci hA ct (by omega)
      (fun j hj => (hpre j (by omega)).trans (by unfold push; rw [if_neg (by omega)])) y psT lits ht fa vu hrun).1,
    hi, hte, fa2⟩

/-- **Every accepted run at the call stops its source at the barrier's row** (`barrier_stop` from the invariant). -/
theorem run_stops (R0 : Reads) (gcG : GcGrows) (S : CallStat X) {π' : Nat → Nat} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {tr : List (Nat × Nat)}
    (hr : RunAt X c π' i pi ci ar0 w0 tr) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) {y : WState} {psT ps' : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {step op imm args} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (na : ¬ BeamcProofs.CertCheck.BarrierRow.IsArith op)
    (nm : op ≠ mach_verify.segprod.B_MUL)
    (nf : ¬ BeamcProofs.CertCheck.CutWalk.IsFunArity op imm) (fa2 : Facts ar2) :
    ∃ σ1 tr1, ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1 ∧ eraseInternalEvents tr1 = [] ∧
      AtBarrier X.f X.base σ1 ∧ ProcKeep σs σ1 ∧ (AtTail X σ1 ↔ LeftAt X c pi ci ar0 w0 ps'.bars.val.length) := by
  obtain ⟨Zn, vn, npin, coh, -, -, -, ⟨-, al⟩, src, -⟩ := id hb
  replace src := BeamcProofs.CertCheck.CutWalk.srcPart_of_stop R0 ht hpc hsg hi (.inr (.inr ⟨_, _, _, _, rfl⟩)) src
  have gEv : Grow (ar, st) (ar2, st2) := tgt_event_grow (barGrows gcG) hte
  have faR : Facts ar := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2)) gEv fa2
  obtain ⟨_, _, _, _, -, -, -, hbars⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish hte
  rw [hbars, List.length_append, List.length_singleton]
  exact barrier_stop R0 gcG hr.2.1 ht hpc hsg hi hte na nm nf src coh faR S.lk S.lf al
    (BeamcProofs.CertCheck.NoNewValue.event_noNew R0 hr.2.1 hr.2.2.1 hr.2.2.2.1 ht hpc hsg hi hte).1
    (BeamcProofs.CertCheck.BootShape.termLane) S.stat

/-- **The source at a call, before the call returns**: it runs silently to the call's row `σ1`, and after the step
every path is past a tail BIF or none is, as `σ1` is at one or not. -/
theorem call_stops (R0 : Reads) (gcG : GcGrows) (S : CallStat X) (hP : PathsOf X paths)
    (acc : ∀ x ci, ci < X.segs.val.length → PathOfCut X.cert.cut x ci →
      ∃ (pi ci' : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64),
        pi.val = x ∧ ci'.val = ci ∧ Accepted X pi ci' ar0 w0)
    (hp : p ∈ paths) (hext : Extends p c π i) (hlt : i + 1 < p.shape.len) (hsrc : p.shape.src i = true)
    (hI : Inv X entryCsr pin cm ma pw W c π i σs σt) (na : NoArithAt X c (push π i (p.choice i)) i) :
    ∃ σ1 tr1, ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1 ∧ eraseInternalEvents tr1 = [] ∧
      AtBarrier X.f X.base σ1 ∧ ProcKeep σs σ1 ∧ (AtTail X σ1 → LeftAll X c (push π i (p.choice i)) (i + 1)) ∧
      (¬ AtTail X σ1 → LeftNone X c (push π i (p.choice i)) (i + 1)) := by
  obtain ⟨pi, ci, ar0, w0, tr, hr, hpc, hsg, y, psT, lits, ar, st, cur, step, op, imm, args, ar2, st2, cur2, ps', ht,
    hb, hi, hte, fa2⟩ := listed_barrier hP acc hp hext hlt hsrc hI
  obtain ⟨σ1, tr1, run, er1, stop, pk, -⟩ := run_stops R0 gcG S hr hpc hsg ht hb hi hte
    (na _ _ _ _ _ hr hpc hsg _ _ _ _ _ _ _ _ _ _ ht hi).1
    (na _ _ _ _ _ hr hpc hsg _ _ _ _ _ _ _ _ _ _ ht hi).2.1
    (na _ _ _ _ _ hr hpc hsg _ _ _ _ _ _ _ _ _ _ ht hi).2.2 fa2
  refine ⟨σ1, tr1, run, er1, stop, pk, left_call hP hp hext hsrc ?_⟩
  intro pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur ev ps' ar2 st2 cur2 ht hy fa vu hi hte fa2
  obtain ⟨-, _, _, _, _, rfl⟩ := barrier_of_move hP hp hext hsrc hr hs ht hi
    (fun _ => nobad_of_event hr.2.2.1 ht hpc hs hi hte)
  have hb := (hI pi ci ar0 w0 tr hr.1 hr.2.1 hr.2.2.1 (by have := hr.2.2.2.1; omega)
    (fun j hj => (hr.2.2.2.2 j (by omega)).trans (by unfold push; rw [if_neg (by omega)])) y psT lits ht fa vu hy).1
  obtain ⟨σ2, tr2, run2, -, stop2, -, side⟩ := run_stops R0 gcG S hr hpc hs ht hb hi hte
    (na _ _ _ _ _ hr hpc hs _ _ _ _ _ _ _ _ _ _ ht hi).1
    (na _ _ _ _ _ hr hpc hs _ _ _ _ _ _ _ _ _ _ ht hi).2.1
    (na _ _ _ _ _ hr hpc hs _ _ _ _ _ _ _ _ _ _ ht hi).2.2 fa2
  obtain ⟨rfl, -⟩ := BeamcProofs.RouteB.Cut.Word.sil_det run2 run stop2 stop
  exact side

end BeamcProofs.CertCheck.CallMove
