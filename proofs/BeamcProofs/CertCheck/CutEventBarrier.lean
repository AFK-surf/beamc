import BeamcProofs.CertCheck.CutInvStep
import BeamcProofs.CertCheck.EventBarrier
import BeamcProofs.CertCheck.WalkRecord

/-! # `InvBody` across an accepted `Barrier` event (LV, CUT-P-BARRIER at the cut walk's layer)

`CutInvStep.inv_step`'s premise `event`, for an event that is a `Barrier`: the tgt half is
`EventBarrier.cohAtP_event_barrier_c` (of a barrier whose row collects), from
`CohAtP P` at the
stopped walk state under the reads of the machine **before** the call (from `InvBody` before the
event, over the iteration that stopped at it, which only resolves the barrier's operands; not
`Hop.coh`, which is a silent step's) to `CohAtP` at the `CutEnv` of the state `tgt_event` restarts the walk
in: a new epoch, whose facts the collection gives (`CPrem`'s `P'`).

Named premises: the barrier's own (`EventBarrier.CPrem`, rows of `RULES.md`), the round's
`NoNewVal` (NO-NEW-VALUE), and the two halves the barrier composition does not own:
* `src` (**EVENT-STEP**, owners P1 / P2): the src walk moved to the next pairing, with the same
  value meanings `vn` (`SrcPart … ps' vn`), or the path claims the other outcome of the call (`SrcOff`);
* `tpc` (P4, SEGPROD): the machine after the call sits at the restarted walk state's produced
  call (`TgtPc`, for the producer's call table `W`);
* `zi` (ZONES-IN, V2 `ZonesIn.zonesIn_collect_row`): the new zones are the machine's after the call,
  and `hpc`: the call keeps the process's `ctx` address;
* `pf` (PEND-FREE at an event, the event's side): `PendFree` at the restarted walk state;
* `mvi` (MOVED-OK): the names of moved values, from the new valuation;
* `al`: the nodes alive in the new epoch are in the arena, none a pending result.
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

open Classical in
/-- **A `Barrier` event keeps `InvBody`**. At a collecting one (`CPrem`) the node pins are dropped except on the still
pending paired results (`PendPinned`, P1's `keepPend`) and what the state after forces; at one that moves nothing the
valuation after it is given. -/
theorem invBody_event_barrier_c (bgc : BarrierGcGrowsP) {X : CutCtx World}
    {entryCsr' : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets}
    {W : SegCalls}
    {σs' : State World} {σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {ar ar2 : Arena} {st st2 : MState} {psT ps' : certcheck_mach.path_check.P}
    {seg : opt_verify.seg.Segment} {cur cur2 : certcheck_mach.Cursor} {step : U32} {op : _} {imm : _} {args : _}
    (h : certcheck_mach.path_check.tgt_event ar seg st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads} {hv : BeamcProofs.Sim.HeapView}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {npin : Nat → Option (BitVec 64)}
    {P : WEnv → Prop} (hP : FrameStable P)
    (coh : CohAtP P Zn R hv (cm pi ar0 w0) (ma pi ar0 w0) vn npin psT.lits (ar, st))
    (fa : Facts ar2) (sia : InArena (ar2, st2)) {Zn' : BeamcProofs.CertCheck.Region.Zones}
    (nnvR : BeamcProofs.CertCheck.Extend.NoNewVal (wArena ar) (wArena ar2))
    (fz : Nat → Option (BitVec 64))
    (hfz : ∀ y, fz y = none)
    -- the pins of the new valuation: the pending results', any moved node's, and any word the new state forces
    {npin' : Nat → Option (BitVec 64)}
    {mv : Nat → Option (BitVec 64)}
    (prem : CPrem (Zn := Zn) (hv := hv) (BeamcProofs.CertCheck.PendPin.Pend ps') R (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) Zn'
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (ma pi ar0 w0) vn npin fz ps'.lits ar
      seg st psT cur step ar2 st2 cur2 P
      (CutEnvV X entryCsr' pin (ma pi ar0 w0) Zn' npin'
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps') mv)
    (pp : BeamcProofs.CertCheck.PendPin.PendPinned (pw pi ar0 w0).word ar psT npin)
    (keepP : ∀ x, BeamcProofs.CertCheck.PendPin.Pend ps' x →
      (∀ w, (fz x).or (npin x) = some w → npin' x = some w) ∧
      (∀ w, npin' x = some w → (fz x).or (npin x) = some w ∨
        Forced Zn' (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) (ar2, st2) x w))
    (keepMv : ∀ x w, ¬ BeamcProofs.CertCheck.PendPin.Pend ps' x → (¬ ∃ r, RegHolds st2 r x) → npin' x = some w → mv x = some w)
    (forced : ∀ x w, ¬ BeamcProofs.CertCheck.PendPin.Pend ps' x → (∃ r, RegHolds st2 r x) → npin' x = some w →
      Forced Zn' (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) (ar2, st2) x w)
    (src : SrcPart X c σs' pi ci ar0 w0 ps' vn (pw pi ar0 w0) st2.epoch.val
        (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') npin') ∨
      SrcOff X pi ci ar0 w0 ps' st2.epoch.val npin')
    (mvi : CohAtP (CutEnvV X entryCsr' pin (ma pi ar0 w0) Zn' npin'
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps') Zn'
        (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (cm pi ar0 w0) (ma pi ar0 w0) vn npin' ps'.lits (ar2, st2) →
      MovedInv X pi ci ar0 w0 vn ar2 st2.moved.val st2.epoch npin'
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (ma pi ar0 w0))
    (pf : BeamcProofs.CertCheck.PendPin.PendFree ps' ps'.lits (ar2, st2))
    (al : AliveIn ar2 ps' st2.epoch)
    (zi : BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt' Zn') (hpc : pin.ctx = σt'.proc.ctxAddr)
    (vnl : BeamcProofs.CertCheck.VnLane.VnLane vn) (sm : SlotMem (cm pi ar0 w0) st2 σt')
    (nf : BeamcProofs.CertCheck.FactDefs.NodeFacts ar2 st2 vn)
    (hcp : CurPinned ps' st2 npin')
    (tpc : TgtPc X W pin ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true))
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val)
    (liftAsp : ∀ arB stB psMid psAsp,
      psMid.src_proj_words.val = [] →
      certcheck_mach.path_check.apply_src_projs arB stB psMid step = ok (ar2, st2, psAsp) →
      CohAtP (CutEnvV X entryCsr' pin (ma pi ar0 w0) Zn'
          (fun x => if BeamcProofs.CertCheck.PendPin.Pend ps' x then (fz x).or (npin x) else mv x)
          (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')
        Zn' (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (cm pi ar0 w0) (ma pi ar0 w0) vn
        (fun x => if BeamcProofs.CertCheck.PendPin.Pend ps' x then (fz x).or (npin x) else mv x) ps'.lits (arB, stB) →
      CohAtP (CutEnvV X entryCsr' pin (ma pi ar0 w0) Zn'
          (fun x => if BeamcProofs.CertCheck.PendPin.Pend ps' x then (fz x).or (npin x) else mv x)
          (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')
        Zn' (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (cm pi ar0 w0) (ma pi ar0 w0) vn
        (fun x => if BeamcProofs.CertCheck.PendPin.Pend ps' x then (fz x).or (npin x) else mv x) ps'.lits (ar2, st2)) :
    InvBody X entryCsr' pin c cm ma pw W σs' σt' pi ci ar0 w0
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps' :=
  have hps := tgtEvent_barrier_ps h
  have hcoB := cohAtP_event_barrier_c hP (frameStable_walkEnvS _ _ _ _ _ _ _ _ _) bgc R _ h
      (CohAtP.lits_sub coh (BeamcProofs.CertCheck.WalkRecord.barrier_lits_sub R h)) fa sia nnvR fz _
      (pendStable_walkEnvS fun _ h => h.2.2) prem hMv
  let ⟨arB, stB, psMid, psAsp, hpw0, hasp, hco0⟩ := hcoB
  have hco' := CohAtP.repin (liftAsp arB stB psMid psAsp hpw0 hasp hco0) (fun x w hx => by
        by_cases hp : BeamcProofs.CertCheck.PendPin.Pend ps' x
        · rcases (keepP x hp).2 w hx with h' | h'
          · exact .inl (by simp only [hp, ↓reduceIte]; exact h')
          · exact .inr h'
        · by_cases hr : ∃ r, RegHolds st2 r x
          · exact .inr (forced x w hp hr hx)
          · exact .inl (by simp only [hp, ↓reduceIte]; exact keepMv x w hp hr hx))
  ⟨Zn', vn, npin', hco', zi, ⟨hpc, vnl, sm, nf, mvi hco', hcp⟩,
    pp.of_push (tgt_event_grow (fun _ _ _ _ _ _ _ _ _ _ h => finishBarrier_grow bgc h) h).1
      hps.1 hps.2 (fun y hy nF => by
      rcases pp y (BeamcProofs.CertCheck.PendPin.Pend.of_push hps.1 hps.2 hy) with ⟨j, hj⟩ | ⟨_, w, -, -, hw⟩
      · exact absurd hj (nF j)
      · rw [(keepP y hy).1 w (by
          have hfy : fz y = none := by
            cases h0 : fz y with
            | none => rfl
            | some w' =>
              obtain ⟨vals, ar1, res, terms, arB, stB, psMid, psAsp, bp, hpw0, hasp⟩ := barParts_of h
              rcases (prem vals ar1 res terms arB stB psMid psAsp bp hpw0 hasp).2.1 y w' h0 with hge | ⟨k, hk, -⟩
              · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pn0, -⟩ := coh
                exact absurd (pn0 y w hw).1 (Nat.not_lt.mpr hge.1)
              · cases ha : ar.nodes.val[y]? with
                | none => rw [wArena, List.getElem?_map, ha] at hk; cases hk
                | some a =>
                  rw [wArena, List.getElem?_map, ha] at hk
                  cases a with
                  | Fresh j => exact absurd ha (nF j)
                  | Opaque op a1 a2 =>
                    simp only [Option.map_some,
                      BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf,
                      BeamcProofs.RouteB.Checker.MachInv.decodeLeaf,
                      BeamcProofs.SsaSym.W.ofExtracted, Option.some.injEq] at hk
                    split at hk
                    · simp at hk
                    · split at hk
                      · simp at hk
                      · split at hk <;> simp at hk
                  | _ =>
                    simp [BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf,
                      BeamcProofs.RouteB.Checker.MachInv.decodeLeaf,
                      BeamcProofs.SsaSym.W.ofExtracted] at hk
          rw [hfy, hw]; rfl), hw]), ⟨pf, al⟩, src, tpc⟩

end BeamcProofs.CertCheck.CutWalk
