import BeamcProofs.CertCheck.FinishBarrierWalk
import BeamcProofs.CertCheck.MemAtProphecy

/-!
# `MEMAT-PROPHECY` at a non-collecting `finish_barrier` opening (P3, 12-21)

`FinishBarrierWalk.cohAtP_finishBarrier_nc`'s named premise
`memOpen : ma (st.epoch + 1) = some R'.mem`. An accepted non-collecting `finish_barrier` keeps the
state through `barrier_gc_step` (`barrierGc_nc`), raises the epoch by one (`new_epoch`), and its
writes keep the epoch (`WritesInv`), so the point after it opens its epoch
(`MemAtProphecy.Opening`) and the path's prophecy `memAtOf` is that point's memory there
(`memAtOf_open`, given `SLOT-MONO` along the run). Same method as `BifCmpOpen` (P1).

* `finishBarrier_nc_epoch`: the epoch after an accepted non-collecting `finish_barrier` is the one
  before plus one.
* `memOpen_finishBarrier_nc`: `memOpen` for the prophecy `memAtOf Rs sts i`, at a run point `j`
  whose predecessor is the state before the barrier and which is the state after it.
* `cohAtP_finishBarrier_nc_run`: `cohAtP_finishBarrier_nc` with `memOpen` discharged that way
  (`SlotMono` remaining, LV's `SLOT-MONO`).
-/

namespace BeamcProofs.CertCheck.FinishBarrierOpen

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.Extend
open BeamcProofs.CertCheck.FinishBarrierWalk
open BeamcProofs.CertCheck.CmpProphecyRun (SlotMono)
open BeamcProofs.CertCheck.MemAtProphecy (memAtOf memAtOf_open Opening)

variable {Zn : BeamcProofs.CertCheck.Region.Zones}
variable {hv : BeamcProofs.Sim.HeapView}
variable {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
variable {ma : Nat → Option BeamcProofs.Sim.Memory}
variable {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
variable {pin : Nat → Option (BitVec 64)}
variable {lits : certcheck_word.Lits}

set_option maxHeartbeats 3000000 in
/-- **A non-collecting `finish_barrier` raises the epoch by one.** -/
theorem finishBarrier_nc_epoch {P : WEnv → Prop} {R : Reads} {s : opt_verify.seg.Segment}
    {ar ar' : Arena} {st st' : MState} {step : U32} {results terms : Slice U32}
    {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur'))
    (c : CohAtP P Zn R hv cm ma vn pin lits (ar, st))
    (nc : ∀ stp, s.steps.val[step.val]? = some stp → ∀ op imm args roots,
      stp.kind = .Barrier op imm args roots → certcheck_mach.barrier_collects op = ok false) :
    st'.epoch.val = st.epoch.val + 1 := by
  obtain ⟨ba, -⟩ := c
  have out := FinishBarrier.finish_barrier_spec h (fun stp c1 ar1 st1 ws hs hg => by
    obtain ⟨-, -, rfl⟩ := barrierGc_nc hg (nc stp hs)
    exact ba.1)
  obtain ⟨stp, ws, c1, ar1, st1, st2, v, st3, hstp, hg, hst2, hv, wi, ⟨v1, hv1, est'⟩, -, -⟩ := out
  obtain ⟨-, -, e2⟩ := barrierGc_nc hg (nc stp hstp)
  subst st1
  obtain ⟨ie, ve, hie, -, est2⟩ := FinishBarrier.new_epoch_eq hst2
  obtain ⟨-, est3, -, -, -, -⟩ := wi
  have hep : ie.val = st.epoch.val + 1 := by
    have := UScalar.add_equiv st.epoch 1#u32
    rw [hie] at this; simp at this; omega
  rw [est', est3, est2]; exact hep

/-- **`memOpen` at a non-collecting `finish_barrier` opening**: on a run with `SLOT-MONO`, the
point `j` after a barrier that raised the epoch by one opens it, so the prophecy is that point's
memory. -/
theorem memOpen_finishBarrier_nc {Rs : Nat → Reads} {sts : Nat → MState} {i j : Nat}
    (mono : SlotMono sts i) (hj : j ≤ i) (hpos : 0 < j) {st st' : MState}
    (hprev : sts (j - 1) = st) (hcur : sts j = st') (ep : st'.epoch.val = st.epoch.val + 1) :
    memAtOf Rs sts i (st.epoch.val + 1) = some (Rs j).mem := by
  have op : Opening sts j := .inr ⟨hpos, by rw [hprev, hcur, ep]; omega⟩
  have := memAtOf_open (R := Rs) mono hj op
  rwa [hcur, ep] at this

/-- **The non-collecting barrier walk on a run** (`cohAtP_finishBarrier_ncW` with
`memOpen` discharged): the walk's prophecy is the run's (`ma = memAtOf Rs sts i`), the reads after the
barrier are the run's at `j` (`R' = Rs j`), the states before and after it are the run's at
`j - 1` and `j`, and the run has `SLOT-MONO`. -/
theorem cohAtP_finishBarrier_nc_run {P : WEnv → Prop} (hP : FrameStable P) (R : Reads)
    {Rs : Nat → Reads} {sts : Nat → MState} {i j : Nat} {s : opt_verify.seg.Segment}
    {ar ar' : Arena} {st st' : MState} {step : U32} {results terms : Slice U32}
    {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur'))
    (c : CohAtP P Zn R hv cm (memAtOf Rs sts i) vn pin lits (ar, st)) (fa : Facts ar')
    (sia : InArena (ar', st'))
    (nc : ∀ stp, s.steps.val[step.val]? = some stp → ∀ op imm args roots,
      stp.kind = .Barrier op imm args roots → certcheck_mach.barrier_collects op = ok false)
    (regsOld : ∀ r y, RegHolds st' r y → y < ar.nodes.val.length →
      (RegHolds st r y ∧ (Rs j).reg r = R.reg r) ∨
      (pin y = some ((Rs j).reg r) ∧ ((∃ k, ar.nodes.val[y]? = some (.Fresh k)) ∨
        ∃ k, ar.nodes.val[y]? = some (.Val k))))
    (freshOne : ∀ r r' y, RegHolds st' r y → RegHolds st' r' y → ar.nodes.val.length ≤ y → r = r')
    (termsRes : ∀ t ∈ terms.val, (∃ k, ar.nodes.val[t.val]? = some (.Fresh k)) ∨
      ∃ k, ar.nodes.val[t.val]? = some (.Val k))
    {Zn' : BeamcProofs.CertCheck.Region.Zones} {hv' : BeamcProofs.Sim.HeapView}
    (region : ∀ E ρ φ, Coh Zn R ar st E ρ φ → Pinned pin ar.nodes.val.length ρ → E.valNode = vn →
      E.memAt = memAtOf Rs sts i → BeamcProofs.CertCheck.LiveWalk.Cov E.live ar st → E.view.Le hv → P E →
      BeamcProofs.CertCheck.Region.RegionFacts Zn'
        (Ex (wArena ar') ar.nodes.val.length E ρ φ (moveWord (Rs j) ar.nodes.val.length st')
          (fun _ => (none, none)))
        (ρx (wArena ar') ar.nodes.val.length E ρ φ (moveWord (Rs j) ar.nodes.val.length st')
          (fun _ => (none, none))) st')
    (vle : hv.Le hv')
    (pairRepr : ∀ (y : Nat) k, ar.nodes.val[y]? = some (.Val k) →
      ((∃ r, RegHolds st' r y) ∨ ∃ t ∈ terms.val, t.val = y) →
      ∃ t v w, vn y = some (t, v) ∧ pin y = some w ∧ BeamcProofs.Sim.LaneRepr hv' t w v)
    (mono : SlotMono sts i) (hj : j ≤ i) (hpos : 0 < j)
    (hprev : sts (j - 1) = st) (hcur : sts j = st') :
    CohAtP P Zn' (Rs j) hv' cm (memAtOf Rs sts i) vn pin lits (ar', st') :=
  cohAtP_finishBarrier_ncW hP R (Rs j) h c fa sia nc
    (memOpen_finishBarrier_nc mono hj hpos hprev hcur (finishBarrier_nc_epoch h c nc))
    regsOld freshOne termsRes region vle pairRepr

end BeamcProofs.CertCheck.FinishBarrierOpen
