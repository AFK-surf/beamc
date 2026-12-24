import BeamcProofs.CertCheck.BifCmpStep
import BeamcProofs.CertCheck.FrameKeptBridge

/-!
# A `B_BIFCMP` step keeps the walk's coherence, from the segment's own facts (P4, FRAME-KEPT)

`cohAtP_bifcmp_at_step`: `FrameKeptBridge.cohAtP_bifcmp_producer_row` (P1) at the machine state the
absorbed prefix leaves at the call, its producer-side premises (`hone`, `g`, `hreg`, `hsp`, `hctx`,
`ent`) given by `BifCmpStep.bifcmp_step_prem`.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.BifCmpStepRow

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.BifCmpWalk
open BeamcProofs.CertCheck.AddSound (Grows)
open BeamcProofs.CertCheck.ZonesOf (stackZ)
open BeamcProofs.Sim (MachEvStep)
open BeamcProofs.Sim.MachEv (Arch Abi Prog AbiTable)

/-- **The walk's coherence across a `B_BIFCMP` step**, the producer's side and the machine's
position at the call discharged (`bifcmp_step_prem`). -/
theorem cohAtP_bifcmp_at_step {World : Type} {W : CutWalk.SegCalls} {ci : Usize}
    {abi : Abi} {prog : Prog} {tbl : AbiTable World} {runtime : BeamcProofs.Spec.Runtime World}
    {Zn : BeamcProofs.CertCheck.Region.Zones}
    {thunkOf : Nat → Option BeamcProofs.Sim.MachEv.ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    {signals : BeamcProofs.Spec.Runtime World → World → BeamcProofs.Spec.EntityId →
      List (Bool × BeamcProofs.Spec.FullVal) → Option BeamcProofs.Spec.FullVal → World → Prop}
    {hv : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : Nat → Option BeamcProofs.Sim.Memory}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {npin : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits}
    {entryCsr : Nat → BitVec 64} {pin : CutWalk.EntryPin} {Y : Syms}
    -- the iteration
    (s : opt_verify.seg.Segment) (choices : Slice U32)
    {ar ar' : Arena} {ms ms' : MState} {cur cur' : certcheck_mach.Cursor}
    {e e' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (h : certcheck_mach.next_event_loop.body s choices ar ms cur e true =
      ok (ControlFlow.cont (ar', ms', cur', e', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (hk : stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro)
    -- the producer's table, and the walk position before the absorbed prefix
    (I : SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci))
    (hsp0 : W.p0.ri.sp.val = Arch.x86.spReg) (gw : Grows W.arF ar)
    {c : SegprodTrace.Call W.mf W.sigs W.atoms} (hc : W.C ci cur.step.val = some c)
    (hop : SegprodBifCmp.RtOp c.op) {d : I64}
    (st : Nat → BeamcProofs.Sim.MachEv.State World) (ev : Nat → BeamcProofs.Spec.Trace) (k n : Nat)
    (run : ∀ j, j < n →
      MachEvStep Arch.x86 abi prog tbl runtime (st (k + j)) (ev (k + j)) (st (k + j + 1)))
    (hfun : prog.funcs[(st k).func]? = some W.mf.ops.val)
    (hfs : prog.frameSize (st k).func = W.mf.frame_size.val)
    (a : SegprodTrace.AbsorbS Arch.x86 abi prog tbl runtime W.mf W.sigs W.atoms
      ((st k).m.pc, d) c.entry n)
    (hctx : (st k).m.regs c.pB.ri.ctx.val = pin.ctx)
    (hsp : (st k).m.regs c.pB.ri.sp.val = pin.sp + d.bv)
    (inv : BeamcProofs.RouteB.E2.EnterInv W.mf.frame_size.val (st k) d.val)
    -- the walk's coherence at the call
    (co : CohAtP (WalkEnv entryCsr pin.sp pin.ctx Y) Zn (Reads.ofState (st (k + n)).m) hv cm ma vn
      npin lits (ar, ms))
    (fa : Facts ar') (sia : InArena (ar', ms'))
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena ar) (wArena ar'))
    (nobad : run' = false → ∀ k, e' ≠ certcheck_mach.Ev.Bad k)
    -- the runtime's comparison
    {m' : BeamcProofs.Sim.MachEv.State World} {tr : BeamcProofs.Spec.Trace}
    (hrow : BeamcProofs.Sim.MachEv.RowSat Arch.x86 abi prog runtime signals
      ((BeamcProofs.Sim.MachEv.abiTable (W := World) Arch.x86 thunkOf unpack exportOf).row
        (.rt .BifCmp)) (st (k + n)) tr m')
    (hz : ∀ a w, Zn.stack a w → stackZ (st (k + n)) a w) (fits : prog.FrameFits Arch.x86)
    (low : 2 ^ 31 ≤ pin.sp.toNat) (al : pin.sp.toNat % 8 = 0)
    {names : List String}
    (hY : Y.termCmpWord = BeamcProofs.RouteB.E2.TermCmp.viewCmp names runtime.termCmpWord)
    (hnm : BeamcProofs.RouteB.E2.TermCmp.AtomNames names prog)
    (vle : hv.Le (BeamcProofs.Sim.MachEv.heapView Arch.x86 prog (st (k + n))))
    (hret : c.pB.ri.cret.val = Arch.x86.retReg)
    (hargs : ∀ i r, c.pB.ri.args.val[i]? = some r →
      Arch.x86.arg (st (k + n)).m i = (st (k + n)).m.regs r.val)
    (h3 : ∀ r ex, c.pB.ri.args.val[3]? = some r →
      mach_verify.segprod.const_before W.mf c.pos r = ok (some ex) →
      (st (k + n)).m.regs r.val = BitVec.ofNat 64 ex.val)
    -- the registers the walk may name
    {Q : Nat → Prop} (hin : BeamcProofs.CertCheck.RegsIn.SIn Q ms)
    (hW : BeamcProofs.CertCheck.RegsIn.WritesIn Q (alloc.vec.Vec.deref stp.writes))
    (hL : BeamcProofs.CertCheck.RegsIn.LeavesIn Q ar')
    (keep : ∀ r, Q r → ¬ WritesReg (alloc.vec.Vec.deref stp.writes).val r →
      m'.m.regs r = (st (k + n)).m.regs r)
    -- the other rows
    (swf : SegWF (wArena ar) (alloc.vec.Vec.deref stp.writes))
    (cmp : BeamcProofs.CertCheck.TermCmpSubst.CmpAt cm (Reads.ofState (st (k + n)).m) ms)
    (memOpen : ma ms'.epoch.val = some (Reads.ofState m'.m).mem)
    (siaW : ∀ a A0 S0 A S,
      certcheck_mach.resolve_all ar ms (alloc.vec.Vec.deref args) = ok (a, A0, S0) →
      certcheck_mach.apply_writes A0 S0 (alloc.vec.Vec.deref stp.writes) = ok (true, A, S) →
      InArena (A, S)) :
    CohAtP (WalkEnv entryCsr pin.sp pin.ctx Y) Zn (Reads.ofState m'.m) hv cm ma vn npin lits
      (ar', ms') := by
  obtain ⟨⟨kc, hone, -⟩, g, hreg, hsp', hctx', ent⟩ :=
    BifCmpStep.bifcmp_step_prem I hsp0 gw hstp hk hc hop st ev k n run hfun hfs a hctx hsp inv
  exact FrameKeptBridge.cohAtP_bifcmp_producer_row s choices stp h hstp hk co fa sia nnv nobad hone g
    hrow hz hreg fits ent low al hY hnm vle hctx' hsp' hret hargs h3 hin hW hL keep swf cmp memOpen siaW

end BeamcProofs.CertCheck.BifCmpStepRow
