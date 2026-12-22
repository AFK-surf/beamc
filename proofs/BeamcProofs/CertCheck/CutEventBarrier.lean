import BeamcProofs.CertCheck.CutInvStep
import BeamcProofs.CertCheck.EventBarrier

/-! # `InvBody` across an accepted `Barrier` event (LV, CUT-P-BARRIER at the cut walk's layer)

`CutInvStep.inv_step`'s premise `event`, for an event that is a `Barrier`: the tgt half is
`EventBarrier.cohAtF_event_barrier_nc` / `_c` (`CohAtF`, the frame kept), from `CohAtF` at the
stopped walk state under the reads of the machine **before** the call (from `InvBody` before the
event, over the iteration that stopped at it, which only resolves the barrier's operands; not
`Hop.coh`, which is a silent step's) to the state `tgt_event` restarts the walk in.

Named premises: the barrier's own (`EventBarrier.NcPrem` / `CPrem`, rows of `RULES.md`), the round's
`NoNewVal` (NO-NEW-VALUE), and the two halves the barrier composition does not own:
* `src` (**EVENT-STEP**, owners P1 / P2): the src walk moved to the next pairing, with the same
  value meanings `vn` (`SrcPart … ps' vn`);
* `tpc` (P4, SEGPROD): the machine after the call sits at the restarted walk state's produced
  call (`TgtPc`, for the producer's call table `W`);
* `pf` (PEND-FREE at an event, the event's side): `PendFree` at the restarted walk state.
-/

namespace BeamcProofs.CertCheck.CutWalk

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.EventBarrier
open BeamcProofs.Spec FullMachine
open BeamcProofs.RouteB.Checker.MachInv

variable {World : Type}

/-- **A non-collecting `Barrier` event keeps `InvBody`.** `c` is `CohAtF` at the stopped walk
state `(ar, st)` under the reads `R` and view `hv` of the machine just before the call; the machine
after the call is `σt'`. -/
theorem invBody_event_barrier_nc (bgc : BarrierGcGrowsP) {X : CutCtx World}
    {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Std.Usize → Nat → Option BeamcProofs.Sim.Memory}
    {pw : Std.Usize → Nat → Option (BitVec 64)}
    {W : SegCalls}
    {σs' : State World} {σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {lits : certcheck_word.Lits}
    {ar ar2 : Arena} {st st2 : MState} {psT ps' : certcheck_mach.path_check.P}
    {seg : opt_verify.seg.Segment} {cur cur2 : certcheck_mach.Cursor} {step : U32} {op : _} {imm : _} {args : _}
    (h : certcheck_mach.path_check.tgt_event ar seg st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads} {hv : BeamcProofs.Sim.HeapView}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {npin : Nat → Option (BitVec 64)}
    (coh : CohAtF Zn R hv (cm pi) (ma pi) vn npin lits entryCsr pin.sp pin.ctx (ar, st))
    (fa : Facts ar2) (sia : InArena (ar2, st2)) {Zn' : BeamcProofs.CertCheck.Region.Zones}
    (vle : hv.Le (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt'))
    (fz : Nat → Option (BitVec 64))
    (prem : NcPrem (Zn := Zn) R (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) Zn'
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (ma pi) vn npin fz ar seg
      st psT cur step ar2 st2 cur2)
    (pp : BeamcProofs.CertCheck.PendPin.PendPinned (pw pi) psT npin)
    (src : SrcPart X c σs' pi ci ar0 w0 ps' vn)
    (pf : BeamcProofs.CertCheck.PendPin.PendFree ps' lits (ar2, st2))
    (tpc : TgtPc X W pin ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)) :
    InvBody X entryCsr pin c cm ma pw W σs' σt' pi ci ar0 w0
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps' lits :=
  have hps := tgtEvent_barrier_ps h
  ⟨Zn', vn, fun x => (npin x).or (fz x),
    cohAtF_event_barrier_nc entryCsr pin.sp pin.ctx bgc R _ h coh fa sia vle fz prem,
    pp.of_push hps.1 hps.2 (fun y hy => by
      obtain ⟨w, -, hw⟩ := pp y (BeamcProofs.CertCheck.PendPin.Pend.of_push hps.1 hps.2 hy)
      simp [hw]), pf, src, tpc⟩

/-- **A collecting `Barrier` event keeps `InvBody`**: the node pins dropped except on the still
pending paired results (`PendPinned`, P1's `keepPend`). -/
theorem invBody_event_barrier_c (bgc : BarrierGcGrowsP) {X : CutCtx World}
    {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Std.Usize → Nat → Option BeamcProofs.Sim.Memory}
    {pw : Std.Usize → Nat → Option (BitVec 64)}
    {W : SegCalls}
    {σs' : State World} {σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {lits : certcheck_word.Lits}
    {ar ar2 : Arena} {st st2 : MState} {psT ps' : certcheck_mach.path_check.P}
    {seg : opt_verify.seg.Segment} {cur cur2 : certcheck_mach.Cursor} {step : U32} {op : _} {imm : _} {args : _}
    (h : certcheck_mach.path_check.tgt_event ar seg st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads} {hv : BeamcProofs.Sim.HeapView}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {npin : Nat → Option (BitVec 64)}
    (coh : CohAtF Zn R hv (cm pi) (ma pi) vn npin lits entryCsr pin.sp pin.ctx (ar, st))
    (fa : Facts ar2) (sia : InArena (ar2, st2)) {Zn' : BeamcProofs.CertCheck.Region.Zones}
    (nnvR : BeamcProofs.CertCheck.Extend.NoNewVal (wArena ar) (wArena ar2))
    (fz : Nat → Option (BitVec 64))
    (prem : CPrem (Zn := Zn) (hv := hv) (BeamcProofs.CertCheck.PendPin.Pend ps') R (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) Zn'
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (ma pi) vn npin fz lits ar
      seg st psT cur step ar2 st2 cur2)
    (pp : BeamcProofs.CertCheck.PendPin.PendPinned (pw pi) psT npin)
    (src : SrcPart X c σs' pi ci ar0 w0 ps' vn)
    (pf : BeamcProofs.CertCheck.PendPin.PendFree ps' lits (ar2, st2))
    (tpc : TgtPc X W pin ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)) :
    InvBody X entryCsr pin c cm ma pw W σs' σt' pi ci ar0 w0
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps' lits :=
  open Classical in
  have hps := tgtEvent_barrier_ps h
  ⟨Zn', vn, fun x => if BeamcProofs.CertCheck.PendPin.Pend ps' x then (npin x).or (fz x) else none,
    cohAtF_event_barrier_c entryCsr pin.sp pin.ctx bgc R _ h coh fa sia nnvR fz _ prem,
    pp.of_push hps.1 hps.2 (fun y hy => by
      obtain ⟨w, -, hw⟩ := pp y (BeamcProofs.CertCheck.PendPin.Pend.of_push hps.1 hps.2 hy)
      simp [hy, hw]), pf, src, tpc⟩

end BeamcProofs.CertCheck.CutWalk
