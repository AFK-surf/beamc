import BeamcProofs.CertCheck.CutInv
import BeamcProofs.CertCheck.FrameCoh

/-! # The `Float` of a tail resolver call is its `FrameExit` (TAIL-COH, SEGPROD, P4)

A tail resolver call pushes a `Float` for its `FrameExit` (`segprod.rs` `TailMfa`), and the walk reads
the machine there with the resolver's result, still in `x_regs[0]`, in the return register
(`CutInv.seen`). The `FrameExit` writes neither the return register nor the memory or the process, so
the word `seen` puts there is the same before and after it, and the machine step has the producer's
frame-exit writes as its effect on those reads (`tail_eff`): what the walk asks of a silent step's
machine half, with SP / `ctx` left out (`FrameCoh`). -/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.TailCoh

open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.FrameCoh
open BeamcProofs.CertCheck.SegprodSound (StepEffectPin XA CS)
open BeamcProofs.Sim.MachEv (Arch ctxWord)
open BeamcProofs.Sim (MachEvStep)
open BeamcProofs.RouteB.Checker.MachInv (wArena)

variable {World : Type}

/-- At a tail resolver's later step the walk reads the machine with the result in the return
register. -/
theorem seen_tail {X : CutCtx World} {W : SegCalls} {ci : Std.Usize}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} (t : TailStep W ci y)
    (σ : BeamcProofs.Sim.MachEv.State World) : seen X W ci σ y = resultIn X σ := by
  unfold seen
  exact ite_eq_left t

/-- **TAIL-COH**: the machine's `FrameExit`, read as the walk reads it before (`y`) and after (`y'`)
the `Float` of a tail resolver call, has that step's writes `ws` as its effect.

* `hw`: `ws` are the producer's frame-exit writes at the call's offset `d` (`-frame_size`), interned in
  an arena the walk's extends (the tail `one_op` inversion, #2108);
* `hpc`, `hsp`: the machine is at the call's `FrameExit`, SP at the entry's plus `d` (`TgtPc`'s
  `TailAt`), and `hE` the valuation's entry SP is the activation's (`WalkEnv`);
* `hsv`, `saved`, `room`, `hret`: the function's saved CSRs, the program's list of them the producer's,
  in the frame, the return register not among them. -/
theorem tail_eff {X : CutCtx World} {W : SegCalls} {ci : Std.Usize} {pin : EntryPin}
    (harch : X.arch = Arch.x86) {σt σt' : BeamcProofs.Sim.MachEv.State World}
    {tr : BeamcProofs.Spec.Trace}
    (h : MachEvStep X.arch X.mabi X.prog X.tbl X.runtime σt tr σt')
    {y y' : BeamcProofs.RouteB.Checker.Walk.WState} (ty : TailStep W ci y) (ty' : TailStep W ci y')
    {d : I64} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (hw : ∃ ar ar', mach_verify.segprod.frame_exit_writes W.mf ar d
        (UScalar.hcast .I64 W.mf.frame_size) = ok (ws, ar') ∧
      ar'.nodes.val <+: y.1.nodes.val ∧ ar'.overflow = false)
    (hpc : X.prog.opAt σt.func σt.m.pc = some (.FrameExit W.mf.frame_size))
    (hsp : σt.m.regs X.arch.spReg = pin.sp + d.bv)
    {sv : alloc.vec.Vec U32} (hsv : mach_verify.segprod.saved_csrs W.mf = ok sv)
    (saved : X.prog.saved X.arch σt.func = sv.val.map (·.val))
    (room : 8 * sv.val.length ≤ W.mf.frame_size.val) (hret : X.arch.retReg ∉ sv.val.map (·.val))
    {E : WEnv} {ρ : Nat → BitVec 64} (cs : CS E ρ y.1) (hE : E.spEntry = pin.sp) (ctxR : Nat) :
    StepEffectPin (wArena y.1) E (Reads.ofState (seen X W ci σt y).m)
        (Reads.ofState (seen X W ci σt' y').m) ws.val X.arch.spReg ctxR ∧
      ∀ r : U32, r.val ∉ sv.val.map (·.val) →
        BeamcProofs.RouteB.Checker.MachInv.NoWrite ws.val (.Reg r) := by
  obtain ⟨ar, ar', hfw, pre, no⟩ := hw
  rw [seen_tail ty, seen_tail ty']
  rw [harch] at h hsp saved hret
  have hne : (Arch.x86).retReg ≠ (Arch.x86).spReg := by decide
  -- the word `seen` puts in the return register is the same before and after
  obtain ⟨-, hmem, hproc⟩ := frameExit_set h hpc saved room hne hret 0
  have hv : ctxWord X.mabi σt' (.xReg 0) = ctxWord X.mabi σt (.xReg 0) := by
    unfold ctxWord
    rw [hmem, hproc]
  obtain ⟨x, -, -⟩ := frameExit_set h hpc saved room hne hret (ctxWord X.mabi σt (.xReg 0))
  have e1 : (resultIn X σt).m = σt.m.set (Arch.x86).retReg (ctxWord X.mabi σt (.xReg 0)) := by
    unfold resultIn
    rw [harch]
  have e2 : (resultIn X σt').m = σt'.m.set (Arch.x86).retReg (ctxWord X.mabi σt (.xReg 0)) := by
    unfold resultIn
    rw [harch, hv]
  rw [e1, e2, harch]
  rw [hsp, ← hE] at x
  exact exitWrites_effect hfw cs pre no ctxR hsv x

end BeamcProofs.CertCheck.TailCoh
