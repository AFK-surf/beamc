import BeamcProofs.CertCheck.BarrierSorted
import BeamcProofs.CertCheck.TgtBarrier
import BeamcProofs.CertCheck.CutTrace

/-! # The tgt walk across an accepted `Barrier` event (LV, CUT-P-BARRIER composition)

`tgt_event` on a `Barrier` makes the barrier's results (the paired source values' `Val` nodes, or
new `Fresh` nodes), picks the term facts among them and runs `finish_barrier` on the grown arena
(`TgtBarrier.tgtEvent_barrier`). This file chains P1's barrier walk onto it:

* the growth with the state fixed pins the new `Fresh` results to the words `fz` the composer
  takes from the run (`FinishBarrierWalk.cohAt_grow_pin`);
* a non-collecting barrier keeps `CohAt` (`FinishBarrierWalk.cohAt_finishBarrier_nc`);
* a collecting barrier keeps `CohAt` with the pins dropped (`FinishBarrierCollect.cohAt_finishBarrier_c`).

The premises the barrier lemmas take on the arena `finish_barrier` runs on (`ar1`, which only
`tgt_event` sees) are asked over the event's own parts (`BarParts`), as `BarGcPrem` asks over the
run's: a premise over every arena would not be provable.

Named premises (rows of `RULES.md`, owners unchanged): `regsOld` / `freshOne` (BAR-NC-REGS),
`pairRepr` and `valsVal` (BAR-TERMS-FRESH: the paired source values are `Val` nodes, the pairing
fact), `memOpen` (MEMAT-PROPHECY at the barrier's epoch opening), `region` (BAR-REGION), `nnvR` (NO-NEW-VALUE, `RULES.md` NO-NEW-VALUE: R3's `no_value_since` scans the whole round `next_event` + `tgt_event`, `certcheck_mach.rs:4735-4742`, so the event's part of it holds by prefix monotonicity), `gcPrem` (BAR-GC-MACH with BAR-RES-REPR / BAR-RES-NEW /
BAR-RES-HELD). Facts the event gives are proved here: the results' growth adds only `Fresh`
nodes (`NoNewVal`), `Facts` of the grown arena, the term facts are results (`termsRes`), and the
pinned words sit on new `Fresh` nodes.
-/

namespace BeamcProofs.CertCheck.EventBarrier

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Extend
open BeamcProofs.CertCheck.Walk

variable {Zn : BeamcProofs.CertCheck.Region.Zones}
variable {hv : BeamcProofs.Sim.HeapView}
variable {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
variable {ma : Nat → Option BeamcProofs.Sim.Memory}
variable {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
variable {pin : Nat → Option (BitVec 64)}
variable {lits : certcheck_word.Lits}

/-- **The parts of one accepted `Barrier` event** (`TgtBarrier.tgtEvent_barrier`): the paired
source values `vals` (none, or the barrier's `bar_res` entry), the results `res` on the grown arena
`ar1` (a paired value or a new `Fresh` node), the term facts among the results, and the accepted
`finish_barrier` on `ar1`. -/
def BarParts (ar : Arena) (seg : opt_verify.seg.Segment) (st : MState)
    (ps : certcheck_mach.path_check.P) (cur : certcheck_mach.Cursor) (step : U32)
    (vals : alloc.vec.Vec U32) (ar1 : Arena) (res terms : alloc.vec.Vec U32) (ar2 : Arena)
    (st2 : MState) (cur2 : certcheck_mach.Cursor) : Prop :=
  (vals.val = [] ∨ ∃ e ∈ ps.bar_res.val, e.1 = step ∧ e.2 = vals) ∧
  TgtBarrier.L1Inv ar vals.val ar1 res.val ∧
  (∀ t ∈ (alloc.vec.Vec.deref terms).val, t ∈ (alloc.vec.Vec.deref res).val) ∧
  certcheck_mach.finish_barrier ar1 seg st step (alloc.vec.Vec.deref res)
    (alloc.vec.Vec.deref terms) cur = ok (true, ar2, st2, cur2)

theorem barParts_of {ar ar2 : Arena} {seg : opt_verify.seg.Segment} {st st2 : MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {step : U32}
    {op : _} {imm : _} {args : _}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    ∃ vals ar1 res terms, BarParts ar seg st ps cur step vals ar1 res terms ar2 st2 cur2 := by
  obtain ⟨vals, ar1, res, terms, hv0, l1, tsub, hf⟩ := TgtBarrier.tgtEvent_barrier h
  exact ⟨vals, ar1, res, terms, hv0, l1, fun t ht => tsub t (by
    first | exact ht | simpa [alloc.vec.Vec.deref] using ht), hf⟩

/-- What the event's parts give on the grown arena `ar1`, for the barrier lemmas: the growth only
adds `Fresh` nodes, `Facts ar1`, the term facts are results, and the composer's words `fz` (on
nodes the growth made) sit on `Fresh` nodes. -/
theorem barParts_grow (bgc : CutWalk.BarrierGcGrowsP) {ar ar1 ar2 : Arena}
    {seg : opt_verify.seg.Segment} {st st2 : MState} {ps : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {step : U32} {vals res terms : alloc.vec.Vec U32}
    (bp : BarParts ar seg st ps cur step vals ar1 res terms ar2 st2 cur2) (fa : Facts ar2)
    (valsVal : ∀ t ∈ vals.val, ∃ k, ar.nodes.val[t.val]? = some (.Val k))
    (fz : Nat → Option (BitVec 64))
    (fzNew : ∀ x w, fz x = some w → ar.nodes.val.length ≤ x ∧ x < ar1.nodes.val.length) :
    Grow (ar, st) (ar1, st) ∧ Facts ar1 ∧ NoNewVal (wArena ar) (wArena ar1) ∧
    (∀ t ∈ (alloc.vec.Vec.deref terms).val, (∃ k, ar1.nodes.val[t.val]? = some (.Fresh k)) ∨
      ∃ k, ar1.nodes.val[t.val]? = some (.Val k)) ∧
    (∀ x w, fz x = some w → ar.nodes.val.length ≤ x ∧
      ∃ k, ar1.nodes.val[x]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Fresh k)) := by
  obtain ⟨-, ⟨pre, ovf, fr, mem⟩, tsub, hf⟩ := bp
  have g12 := CutWalk.finishBarrier_grow bgc hf
  have fa1 : Facts ar1 := facts_back' (a := (ar1, st)) (b := (ar2, st2)) g12 fa
  have no1 : ar1.overflow = false := fa1.2.2.1
  have newFresh : ∀ x, ar.nodes.val.length ≤ x → ∀ nd, ar1.nodes.val[x]? = some nd →
      ∃ k, nd = .Fresh k := fun x hx nd hnd => fr no1 x nd hx hnd
  refine ⟨⟨pre, ovf⟩, fa1, FinishBarrierWalk.nnvOfFresh pre newFresh, fun t ht => ?_,
    fun x w hx => ?_⟩
  · have hres : t ∈ res.val := by
      have := tsub t ht
      first | exact this | simpa [alloc.vec.Vec.deref] using this
    rcases mem t hres with hv | hn
    · obtain ⟨k, hk⟩ := valsVal t hv
      exact .inr ⟨k, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hk⟩
    · obtain ⟨h1, h2⟩ := hn no1
      obtain ⟨k, hk⟩ := newFresh t.val h1 _ (List.getElem?_eq_getElem h2)
      exact .inl ⟨k, by rw [List.getElem?_eq_getElem h2, hk]⟩
  · obtain ⟨h1, h2⟩ := fzNew x w hx
    obtain ⟨k, hk⟩ := newFresh x h1 _ (List.getElem?_eq_getElem h2)
    exact ⟨h1, k, by rw [List.getElem?_eq_getElem h2, hk]⟩

/-- **The premises of a non-collecting barrier** on the event's parts (`cohAt_finishBarrier_nc`'s,
with the pins `cohAt_grow_pin` adds: `pin x` or the composer's word `fz x`). -/
def NcPrem (R R' : Reads) (Zn' : BeamcProofs.CertCheck.Region.Zones) (hv' : BeamcProofs.Sim.HeapView)
    (ma : Nat → Option BeamcProofs.Sim.Memory)
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal))
    (pin : Nat → Option (BitVec 64)) (fz : Nat → Option (BitVec 64))
    (ar : Arena) (seg : opt_verify.seg.Segment) (st : MState) (ps : certcheck_mach.path_check.P)
    (cur : certcheck_mach.Cursor) (step : U32) (ar2 : Arena) (st2 : MState)
    (cur2 : certcheck_mach.Cursor) : Prop :=
  ∀ vals ar1 res terms, BarParts ar seg st ps cur step vals ar1 res terms ar2 st2 cur2 →
    (∀ t ∈ vals.val, ∃ k, ar.nodes.val[t.val]? = some (.Val k)) ∧
    (∀ x w, fz x = some w → ar.nodes.val.length ≤ x ∧ x < ar1.nodes.val.length) ∧
    (∀ stp, seg.steps.val[step.val]? = some stp → ∀ op imm args roots,
      stp.kind = .Barrier op imm args roots → certcheck_mach.barrier_collects op = ok false) ∧
    ma (st.epoch.val + 1) = some R'.mem ∧
    (∀ r y, RegHolds st2 r y → y < ar1.nodes.val.length →
      (RegHolds st r y ∧ R'.reg r = R.reg r) ∨
      (((pin y).or (fz y)) = some (R'.reg r) ∧ ((∃ k, ar1.nodes.val[y]? = some (.Fresh k)) ∨
        ∃ k, ar1.nodes.val[y]? = some (.Val k)))) ∧
    (∀ r r' y, RegHolds st2 r y → RegHolds st2 r' y → ar1.nodes.val.length ≤ y → r = r') ∧
    (∀ E ρ φ, Coh Zn R ar1 st E ρ φ → E.memAt = ma →
      BeamcProofs.CertCheck.Region.RegionFacts Zn'
        (Ex (wArena ar2) ar1.nodes.val.length E ρ φ
          (moveWord R' ar1.nodes.val.length st2) (fun _ => (none, none)))
        (BeamcProofs.CertCheck.Extend.ρx (wArena ar2) ar1.nodes.val.length E ρ φ
          (moveWord R' ar1.nodes.val.length st2) (fun _ => (none, none))) st2) ∧
    (∀ (y : Nat) k, ar1.nodes.val[y]? = some (.Val k) →
      ((∃ r, RegHolds st2 r y) ∨ ∃ t ∈ (alloc.vec.Vec.deref terms).val, t.val = y) →
      ∃ t v w, vn y = some (t, v) ∧ ((pin y).or (fz y)) = some w ∧
        BeamcProofs.Sim.LaneRepr hv' t w v)

/-- **The tgt walk across a non-collecting `Barrier` event keeps `CohAt`**, with the new `Fresh`
results pinned to the composer's words `fz` (the words the call returns, from the run). -/
theorem cohAtP_event_barrier_nc {P : WEnv → Prop} (hP : FrameStable P)
    (bgc : CutWalk.BarrierGcGrowsP) (R R' : Reads)
    {ar ar2 : Arena} {seg : opt_verify.seg.Segment} {st st2 : MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {step : U32}
    {op : _} {imm : _} {args : _}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2))
    (c : CohAtP P Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts ar2) (sia : InArena (ar2, st2))
    {Zn' : BeamcProofs.CertCheck.Region.Zones} {hv' : BeamcProofs.Sim.HeapView}
    (vle : hv.Le hv') (fz : Nat → Option (BitVec 64))
    (prem : NcPrem (Zn := Zn) R R' Zn' hv' ma vn pin fz ar seg st ps cur step ar2 st2 cur2) :
    CohAtP P Zn' R' hv' cm ma vn (fun x => (pin x).or (fz x)) lits (ar2, st2) := by
  obtain ⟨vals, ar1, res, terms, bp⟩ := barParts_of h
  obtain ⟨valsVal, fzNew, nc, memOpen, regsOld, freshOne, region, pairRepr⟩ :=
    prem vals ar1 res terms bp
  obtain ⟨g01, fa1, nnv, termsRes, hfz⟩ := barParts_grow bgc bp fa valsVal fz fzNew
  have c1 := FinishBarrierWalk.cohAtP_grow_pin hP R c g01 fa1 nnv fz hfz
  exact FinishBarrierWalk.cohAtP_finishBarrier_nc hP R R' bp.2.2.2 c1 fa sia nc memOpen regsOld
    freshOne termsRes region vle pairRepr

/-- **The premises of a collecting barrier** on the event's parts (`cohAt_finishBarrier_c`'s). -/
def CPrem (R R' : Reads) (Zn' : BeamcProofs.CertCheck.Region.Zones) (hv' : BeamcProofs.Sim.HeapView)
    (ma : Nat → Option BeamcProofs.Sim.Memory)
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal))
    (pin : Nat → Option (BitVec 64)) (fz : Nat → Option (BitVec 64)) (lits : certcheck_word.Lits)
    (ar : Arena) (seg : opt_verify.seg.Segment) (st : MState) (ps : certcheck_mach.path_check.P)
    (cur : certcheck_mach.Cursor) (step : U32) (ar2 : Arena) (st2 : MState)
    (cur2 : certcheck_mach.Cursor) : Prop :=
  ∀ vals ar1 res terms, BarParts ar seg st ps cur step vals ar1 res terms ar2 st2 cur2 →
    (∀ t ∈ vals.val, ∃ k, ar.nodes.val[t.val]? = some (.Val k)) ∧
    (∀ x w, fz x = some w → ar.nodes.val.length ≤ x ∧ x < ar1.nodes.val.length) ∧
    (∀ stp, seg.steps.val[step.val]? = some stp → ∀ op imm args roots,
      stp.kind = .Barrier op imm args roots → certcheck_mach.barrier_collects op = ok true) ∧
    (∀ y ∈ (alloc.vec.Vec.deref res).val, (∃ k, ar1.nodes.val[y.val]? = some (.Fresh k)) ∨
      ∃ k, ar1.nodes.val[y.val]? = some (.Val k)) ∧
    FinishBarrierCollect.BarGcPrem Zn Zn' R R' hv hv' ma (fun x => (pin x).or (fz x)) vn lits seg
      step ar1 st (alloc.vec.Vec.deref res) (alloc.vec.Vec.deref terms) ar2 st2

/-- **The tgt walk across a collecting `Barrier` event keeps `CohAt`**, the pins dropped (as at
every collection). -/
theorem cohAtP_event_barrier_c {P : WEnv → Prop} (hP : FrameStable P)
    (bgc : CutWalk.BarrierGcGrowsP) (R R' : Reads)
    {ar ar2 : Arena} {seg : opt_verify.seg.Segment} {st st2 : MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {step : U32}
    {op : _} {imm : _} {args : _}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2))
    (c : CohAtP P Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts ar2) (sia : InArena (ar2, st2))
    {Zn' : BeamcProofs.CertCheck.Region.Zones} {hv' : BeamcProofs.Sim.HeapView}
    (nnvR : NoNewVal (wArena ar) (wArena ar2)) (fz : Nat → Option (BitVec 64))
    (prem : CPrem (Zn := Zn) (hv := hv) R R' Zn' hv' ma vn pin fz lits ar seg st ps cur step ar2 st2 cur2) :
    CohAtP P Zn' R' hv' cm ma vn (fun _ => none) lits (ar2, st2) := by
  obtain ⟨vals, ar1, res, terms, bp⟩ := barParts_of h
  obtain ⟨valsVal, fzNew, col, resNodes, gcPrem⟩ := prem vals ar1 res terms bp
  obtain ⟨g01, fa1, nnv, termsRes, hfz⟩ := barParts_grow bgc bp fa valsVal fz fzNew
  have c1 := FinishBarrierWalk.cohAtP_grow_pin hP R c g01 fa1 nnv fz hfz
  have nnv2 : NoNewVal (wArena ar1) (wArena ar2) :=
    nnvR.right (by simpa [wArena] using g01.1.length_le)
  exact BarrierSorted.cohAtP_finishBarrier_c' hP R R' bp.2.2.2 c1 fa nnv2 sia col resNodes
    termsRes gcPrem

/-- `cohAtP_event_barrier_nc` for the cut walk's `CohAtF` (the frame kept). -/
theorem cohAtF_event_barrier_nc (entryCsr : Nat → BitVec 64) (sp ctx : BitVec 64)
    (bgc : CutWalk.BarrierGcGrowsP) (R R' : Reads)
    {ar ar2 : Arena} {seg : opt_verify.seg.Segment} {st st2 : MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {step : U32}
    {op : _} {imm : _} {args : _}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2))
    (c : CohAtF Zn R hv cm ma vn pin lits entryCsr sp ctx (ar, st)) (fa : Facts ar2)
    (sia : InArena (ar2, st2))
    {Zn' : BeamcProofs.CertCheck.Region.Zones} {hv' : BeamcProofs.Sim.HeapView}
    (vle : hv.Le hv') (fz : Nat → Option (BitVec 64))
    (prem : NcPrem (Zn := Zn) R R' Zn' hv' ma vn pin fz ar seg st ps cur step ar2 st2 cur2) :
    CohAtF Zn' R' hv' cm ma vn (fun x => (pin x).or (fz x)) lits entryCsr sp ctx (ar2, st2) :=
  cohAtP_event_barrier_nc (frameStable_frame entryCsr sp ctx) bgc R R' h c fa sia vle fz prem

/-- `cohAtP_event_barrier_c` for the cut walk's `CohAtF` (the frame kept: `GcMach`'s `EnvAgree`). -/
theorem cohAtF_event_barrier_c (entryCsr : Nat → BitVec 64) (sp ctx : BitVec 64)
    (bgc : CutWalk.BarrierGcGrowsP) (R R' : Reads)
    {ar ar2 : Arena} {seg : opt_verify.seg.Segment} {st st2 : MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {step : U32}
    {op : _} {imm : _} {args : _}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2))
    (c : CohAtF Zn R hv cm ma vn pin lits entryCsr sp ctx (ar, st)) (fa : Facts ar2)
    (sia : InArena (ar2, st2))
    {Zn' : BeamcProofs.CertCheck.Region.Zones} {hv' : BeamcProofs.Sim.HeapView}
    (nnvR : NoNewVal (wArena ar) (wArena ar2)) (fz : Nat → Option (BitVec 64))
    (prem : CPrem (Zn := Zn) (hv := hv) R R' Zn' hv' ma vn pin fz lits ar seg st ps cur step ar2 st2 cur2) :
    CohAtF Zn' R' hv' cm ma vn (fun _ => none) lits entryCsr sp ctx (ar2, st2) :=
  cohAtP_event_barrier_c (frameStable_frame entryCsr sp ctx) bgc R R' h c fa sia nnvR fz prem

end BeamcProofs.CertCheck.EventBarrier
