import BeamcProofs.CertCheck.BarrierSorted
import BeamcProofs.CertCheck.MemAtProphecy

/-!
# `MEMAT-PROPHECY` at a `finish_barrier` opening (P3, 12-21; both kinds of barrier 12-22)

The named premise `memOpen` of the walk across a barrier: `GcMachBarrier.gcMach_of_barrier` takes
`ma st'.epoch = some R'.mem`. An accepted `finish_barrier` keeps the epoch through
`barrier_gc_step` (non-collecting: the state is unchanged; collecting: `gc_boundary` keeps it,
`BoundaryOut`), raises it by one (`new_epoch`), and its writes keep it (`WritesInv`), so the point
after it opens its epoch (`MemAtProphecy.Opening`) and the path's prophecy `memAtOf` is that point's
memory there (`memAtOf_open`, given `SLOT-MONO` along the run). Same method as `BifCmpOpen` (P1).

* `barrierGc_epoch`, `finishRun_epoch`, `finishBarrier_epoch`: the epoch after an accepted
  `finish_barrier`, collecting or not, is the one before plus one.
* `memOpen_finishBarrier`: `memOpen` for the prophecy `memAtOf Rs sts i`, at a run point `j`
  whose predecessor is the state before the barrier and which is the state after it.
* `memOpen_finishRun`: the same over a `FinishRun`, in `gcMach_of_barrier`'s form.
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
open BeamcProofs.CertCheck.FinishBarrierRun (FinishRun finish_barrier_spec1)
open BeamcProofs.CertCheck.FinishBarrierCollect (gcBoundary_some)
open BeamcProofs.CertCheck.CmpProphecyRun (SlotMono)
open BeamcProofs.CertCheck.MemAtProphecy (memAtOf memAtOf_open Opening)

variable {Zn : BeamcProofs.CertCheck.Region.Zones}
variable {hv : BeamcProofs.Sim.HeapView}
variable {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
variable {ma : Nat → Option BeamcProofs.Sim.Memory}
variable {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
variable {pin : Nat → Option (BitVec 64)}
variable {lits : certcheck_word.Lits}

/-- **An accepted `barrier_gc_step` keeps the epoch**, whether the barrier collects or not. -/
theorem barrierGc_epoch (R : Reads) (lits : certcheck_word.Lits) {ar ar1 : Arena} {st st1 : MState}
    {kind : opt_verify.seg.StepKind} {ws : Slice SegWrite} {c : alloc.vec.Vec (U32 × U8 × U32)}
    (h : certcheck_mach.barrier_gc_step ar st kind ws = ok (some c, ar1, st1)) :
    st1.epoch = st.epoch := by
  unfold certcheck_mach.barrier_gc_step at h
  cases kind with
  | Barrier op imm args roots =>
    dsimp only at h
    obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      swap
      · have e := Result.ok_injective h
        simp at e
      obtain ⟨sv, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨arB, stB, out⟩ := gcBoundary_some (lits := lits) R h
      obtain ⟨v, T, G, Z, Mv, Pa, est, -, -, hep, -⟩ := out
      rw [est]; exact hep
    · obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        rw [e.2.2]
      · have e := Result.ok_injective h
        simp at e
  | _ =>
    have e := Result.ok_injective h
    simp at e

/-- **A `finish_barrier` run raises the epoch by one.** -/
theorem finishRun_epoch (R : Reads) (lits : certcheck_word.Lits) {s : opt_verify.seg.Segment}
    {ar ar' arA : Arena} {st st' stA st2 st3 : MState} {step : U32} {results terms : Slice U32}
    {stp : opt_verify.seg.SymStep} {ws : alloc.vec.Vec SegWrite}
    {c : alloc.vec.Vec (U32 × U8 × U32)} {v : alloc.vec.Vec U32}
    (run : FinishRun s ar st step results terms ar' st' stp ws c arA stA st2 v st3) :
    st'.epoch.val = st.epoch.val + 1 := by
  obtain ⟨-, hg, ⟨Tnk, -, -, hst2⟩, -, ⟨-, est3, -, -, -, -⟩, ⟨v1, -, est'⟩, -⟩ := run
  have hA := barrierGc_epoch R lits hg
  obtain ⟨ie, ve, hie, -, est2⟩ := FinishBarrier.new_epoch_eq hst2
  have hep : ie.val = st.epoch.val + 1 := by
    have := UScalar.add_equiv stA.epoch 1#u32
    rw [hie] at this; simp at this; rw [← hA]; omega
  rw [est', est3, est2]; exact hep

/-- **An accepted `finish_barrier` raises the epoch by one**, collecting or not. -/
theorem finishBarrier_epoch {P : WEnv → Prop} {R : Reads} {s : opt_verify.seg.Segment}
    {ar ar' : Arena} {st st' : MState} {step : U32} {results terms : Slice U32}
    {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur'))
    (c : CohAtP P Zn R hv cm ma vn pin lits (ar, st)) :
    st'.epoch.val = st.epoch.val + 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, run⟩ := finish_barrier_spec1 h
    (fun _ _ _ _ _ _ hg => BarrierSorted.barrierGc_sorted R hg c.1.1)
  exact finishRun_epoch R lits run

/-- **`memOpen` at a `finish_barrier` opening**: on a run with `SLOT-MONO`, the point `j` after a
barrier (collecting or not) that raised the epoch by one opens it, so the prophecy is that point's
memory. -/
theorem memOpen_finishBarrier {Rs : Nat → Reads} {sts : Nat → MState} {i j : Nat}
    (mono : SlotMono sts i) (hj : j ≤ i) (hpos : 0 < j) {st st' : MState}
    (hprev : sts (j - 1) = st) (hcur : sts j = st') (ep : st'.epoch.val = st.epoch.val + 1) :
    memAtOf Rs sts i (st.epoch.val + 1) = some (Rs j).mem := by
  have op : Opening sts j := .inr ⟨hpos, by rw [hprev, hcur, ep]; omega⟩
  have := memAtOf_open (R := Rs) mono hj op
  rwa [hcur, ep] at this

/-- **`memOpen` over a `finish_barrier` run**, in the form of `GcMachBarrier.gcMach_of_barrier`'s
premise (`ma := memAtOf Rs sts i`, `R' := Rs j`): a collecting barrier's opening, with only
`SLOT-MONO` remaining. -/
theorem memOpen_finishRun (R : Reads) (lits : certcheck_word.Lits) {Rs : Nat → Reads}
    {sts : Nat → MState} {i j : Nat} (mono : SlotMono sts i) (hj : j ≤ i) (hpos : 0 < j)
    {s : opt_verify.seg.Segment} {ar ar' arA : Arena} {st st' stA st2 st3 : MState} {step : U32}
    {results terms : Slice U32} {stp : opt_verify.seg.SymStep} {ws : alloc.vec.Vec SegWrite}
    {c : alloc.vec.Vec (U32 × U8 × U32)} {v : alloc.vec.Vec U32}
    (run : FinishRun s ar st step results terms ar' st' stp ws c arA stA st2 v st3)
    (hprev : sts (j - 1) = st) (hcur : sts j = st') :
    memAtOf Rs sts i st'.epoch.val = some (Rs j).mem := by
  have ep := finishRun_epoch R lits run
  rw [ep]; exact memOpen_finishBarrier mono hj hpos hprev hcur ep

end BeamcProofs.CertCheck.FinishBarrierOpen
