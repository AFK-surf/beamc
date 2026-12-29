import BeamcProofs.CertCheck.BarrierSorted
import BeamcProofs.CertCheck.TgtBarrier
import BeamcProofs.CertCheck.CutTrace
import BeamcProofs.CertCheck.PendPin

/-! # The tgt walk across an accepted `Barrier` event (LV, CUT-P-BARRIER composition)

`tgt_event` on a `Barrier` makes the barrier's results (the paired source values' `Val` nodes, or
new `Fresh` nodes), picks the term facts among them and runs `finish_barrier` on the grown arena.
This file chains P1's barrier walk onto it, for `CohAtP P` with any `FrameStable P` (so `CohAt`
and the cut walk's `CohAtW`):

* the growth with the state fixed pins the new `Fresh` results to the words `fz` the composer
  takes from the run (`FinishBarrierWalk.cohAtP_grow_pin`);
* a barrier whose row collects (`CPrem`'s third conjunct) keeps `CohAtP` with the pins dropped (`BarrierSorted.cohAtP_finishBarrier_c'`,
  FINISH-BARRIER-SORTED discharged).

The premises on the arena `finish_barrier` runs on (`ar1`, which only `tgt_event` sees) are asked
over the event's parts `BarParts`, which carry `tgt_event`'s own equations: the decomposition is
unique, so a premise over it is a premise over the event's actual parts.

Named premises (rows of `RULES.md`; the scoreboard's CUT-P-BARRIER sub-item lists them):
* `fz` / `fzNew`: the words the call returns, on the result nodes the event made: a prophecy of the
  run like `cm` / `ma` (the composer takes them from the trajectory), part of BAR-RES-REPR;
* `valsVal`: BAR-TERMS-FRESH (LV): the paired source values are `Val` nodes;
* `BarGcPrem`'s results half: BAR-RES-REPR (LV), with `pwRet`, the returned word is the prophecy's. A paired `Val`
  result is an old node, so its pin is `npin y`; after an earlier collection on the path the pins
  are dropped (`StepPrem.pins`), so **the caller re-pins the paired results first** (BAR-RES-REPR's
  re-pin lemma: `y` is not live, so `ρ y` is free) and then applies these theorems;
* `memOpen`: MEMAT-PROPHECY at the barrier's epoch opening (P1 / LV);
* `gcPrem`: BAR-GC-MACH (P3) with BAR-RES-REPR / BAR-RES-NEW (LV) and BAR-RES-HELD (proved);
* `nnvR`: NO-NEW-VALUE (R3's `no_value_since` scans the whole round `next_event` + `tgt_event`,
  `certcheck_mach.rs:4735-4742`; the event's part by prefix monotonicity).

Proved here: the results' growth adds only `Fresh` nodes (`NoNewVal`), `Facts` of the grown arena,
the results and the term facts are `Fresh` or `Val` nodes (`resNodes`, `termsRes`), the pinned
words sit on new `Fresh` nodes, and the collecting branch's `NoNewVal`.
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
`finish_barrier` on `ar1`; and the equations that compute them (`tgt_event`'s own: the step's result
count, `tgt_event_loop0`'s pairing lookup, `tgt_event_loop1`, `barrier_terms`), so the parts are the
event's only decomposition and a premise over `BarParts` is a premise over those parts alone
(review B P2-1 on `57aa7451`). -/
def BarParts (ar : Arena) (seg : opt_verify.seg.Segment) (st : MState)
    (ps : certcheck_mach.path_check.P) (cur : certcheck_mach.Cursor) (step : U32)
    (vals : alloc.vec.Vec U32) (ar1 : Arena) (res terms : alloc.vec.Vec U32) (ar2 : Arena)
    (st2 : MState) (cur2 : certcheck_mach.Cursor) : Prop :=
  (vals.val = [] ∨ ∃ e ∈ ps.bar_res.val, e.1 = step ∧ e.2 = vals) ∧
  TgtBarrier.L1Inv ar vals.val ar1 res.val ∧
  (∀ t ∈ (alloc.vec.Vec.deref terms).val, t ∈ (alloc.vec.Vec.deref res).val) ∧
  certcheck_mach.finish_barrier ar1 seg st step (alloc.vec.Vec.deref res)
    (alloc.vec.Vec.deref terms) cur = ok (true, ar2, st2, cur2) ∧
  ∃ (i : Std.Usize) (ss : opt_verify.seg.SymStep) (nres : Std.Usize) (t0 : _),
    lift (UScalar.cast .Usize step) = ok i ∧
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice opt_verify.seg.SymStep)
      seg.steps i = ok ss ∧
    certcheck_mach.path_check.result_count (alloc.vec.Vec.deref ss.writes) = ok nres ∧
    certcheck_mach.path_check.tgt_event_loop0 ps step (alloc.vec.Vec.new Std.U32) 0#usize =
      ok t0 ∧
    t0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = vals ∧
    certcheck_mach.path_check.tgt_event_loop1 ar nres (alloc.vec.Vec.new Std.U32) vals 0#usize =
      ok (ar1, res) ∧
    certcheck_mach.path_check.barrier_terms ar1 (alloc.vec.Vec.deref t0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) step
      (alloc.vec.Vec.deref res) (alloc.vec.Vec.deref t0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) = ok terms

theorem remap_src_projs_eq {st : MState} {ps ps' : certcheck_mach.path_check.P}
    (h : certcheck_mach.path_check.remap_src_projs st ps = ok ps') :
    ∃ out, ps' = { ps with src_proj_words := out } := by
  unfold certcheck_mach.path_check.remap_src_projs at h
  obtain ⟨⟨_, gc⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases gc
  · simp [Bool.false_eq_true] at h
    exact ⟨ps.src_proj_words, h.symm⟩
  · simp at h
    obtain ⟨out, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    exact ⟨out, (Result.ok_injective h).symm⟩

/-- Every entry produced by `remap_src_projs` either stays from `ps.src_proj_words` (when `gc = false`)
or comes from a `(st.epoch, w, q.2)` entry of `st.moved.val` (when `gc = true`). -/
theorem remap_src_projs_mem {st : MState} {ps ps' : certcheck_mach.path_check.P}
    (h : certcheck_mach.path_check.remap_src_projs st ps = ok ps') :
    ps' = ps ∨
      ∃ out, ps' = { ps with src_proj_words := out } ∧
        ∀ q ∈ out.val, ∃ w, (st.epoch, w, q.2) ∈ st.moved.val := by
  unfold certcheck_mach.path_check.remap_src_projs at h
  obtain ⟨⟨st1, gc⟩, hgc, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hst1 : st1 = st := by
    split at hgc
    · obtain ⟨_, -, hgc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hgc
      obtain ⟨_, -, hgc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hgc
      have e := Result.ok_injective hgc
      simp only [Prod.mk.injEq] at e
      exact e.1.symm
    · have e := Result.ok_injective hgc
      simp only [Prod.mk.injEq] at e
      exact e.1.symm
  rw [hst1] at h
  cases gc
  · simp [Bool.false_eq_true] at h
    exact .inl h.symm
  · simp at h
    obtain ⟨out, hloop, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    refine .inr ⟨out, (Result.ok_injective h).symm, ?_⟩
    have hinner : ∀ {out0 : alloc.vec.Vec (U32 × U32)} {v w : U32} {m : Std.Usize} {found : Bool} {res},
        certcheck_mach.path_check.remap_src_projs_loop0_loop0 st out0 v w m found = ok res →
        (∀ q ∈ out0.val, ∃ w', (st.epoch, w', q.2) ∈ st.moved.val) →
        res.1 = st.regs ∧ res.2.1 = st.flags ∧ res.2.2.1 = st.mem ∧ res.2.2.2.1 = st.epoch ∧
        res.2.2.2.2.1 = st.epoch_regs ∧ res.2.2.2.2.2.1 = st.stack_lo ∧
        res.2.2.2.2.2.2.1 = st.stack_hi ∧ res.2.2.2.2.2.2.2.1 = st.terms ∧
        res.2.2.2.2.2.2.2.2.1 = st.unboxed ∧ res.2.2.2.2.2.2.2.2.2.1 = st.raw ∧
        res.2.2.2.2.2.2.2.2.2.2.1 = st.tags ∧
        res.2.2.2.2.2.2.2.2.2.2.2.1 = st.sizes ∧ res.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.heap_reg ∧
        res.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.heap0 ∧ res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.room ∧
        res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.csr_homes ∧
        res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.mem_facts ∧
        res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.moved ∧
        res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.past ∧
        ∀ q ∈ res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val, ∃ w', (st.epoch, w', q.2) ∈ st.moved.val := by
      intro out0 v w m found res hl0 hinv0
      unfold certcheck_mach.path_check.remap_src_projs_loop0_loop0 at hl0
      refine BeamcProofs.Opt.Escape.loop_success _
        (fun x => ∀ q ∈ x.1.val, ∃ w', (st.epoch, w', q.2) ∈ st.moved.val)
        (fun res => res.1 = st.regs ∧ res.2.1 = st.flags ∧ res.2.2.1 = st.mem ∧ res.2.2.2.1 = st.epoch ∧
          res.2.2.2.2.1 = st.epoch_regs ∧ res.2.2.2.2.2.1 = st.stack_lo ∧
          res.2.2.2.2.2.2.1 = st.stack_hi ∧ res.2.2.2.2.2.2.2.1 = st.terms ∧
          res.2.2.2.2.2.2.2.2.1 = st.unboxed ∧ res.2.2.2.2.2.2.2.2.2.1 = st.raw ∧
          res.2.2.2.2.2.2.2.2.2.2.1 = st.tags ∧
          res.2.2.2.2.2.2.2.2.2.2.2.1 = st.sizes ∧ res.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.heap_reg ∧
          res.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.heap0 ∧ res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.room ∧
          res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.csr_homes ∧
          res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.mem_facts ∧
          res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.moved ∧
          res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.past ∧
          ∀ q ∈ res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val, ∃ w', (st.epoch, w', q.2) ∈ st.moved.val)
        ?_ ?_ _ _ hinv0 hl0
      · rintro ⟨o1, m1, f1⟩ ⟨o2, m2, f2⟩ hi step
        unfold certcheck_mach.path_check.remap_src_projs_loop0_loop0.body at step; dsimp only at step
        split at step
        · split at step
          · simp at step
          · obtain ⟨⟨i1, i2, i3⟩, hidx, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨hlt, hme⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
            obtain ⟨⟨o3, f3⟩, hif, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            have e := Result.ok_injective step
            simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl, rfl⟩ := e
            split at hif
            · rename_i heq1
              split at hif
              · rename_i heq2
                obtain ⟨o4, hp, hif⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hif
                have e2 := Result.ok_injective hif
                simp only [Prod.mk.injEq] at e2
                obtain ⟨rfl, rfl⟩ := e2
                intro q hq
                have hpush : o4.val = o1.val ++ [(v, i3)] := by
                  unfold alloc.vec.Vec.push at hp
                  dsimp only at hp
                  split at hp
                  · rw [← Result.ok_injective hp]; simp
                  · simp at hp
                rw [hpush] at hq
                rcases List.mem_append.mp hq with hq | hq
                · exact hi q hq
                · have hq' := List.mem_singleton.mp hq
                  subst hq'
                  exact ⟨i2, by rw [← heq1, hme]; exact List.getElem_mem hlt⟩
              · have e2 := Result.ok_injective hif
                simp only [Prod.mk.injEq] at e2
                obtain ⟨rfl, rfl⟩ := e2
                exact hi
            · have e2 := Result.ok_injective hif
              simp only [Prod.mk.injEq] at e2
              obtain ⟨rfl, rfl⟩ := e2
              exact hi
        · simp at step
      · rintro ⟨o1, m1, f1⟩ res hi step
        unfold certcheck_mach.path_check.remap_src_projs_loop0_loop0.body at step; dsimp only at step
        split at step
        · split at step
          · have e := Result.ok_injective step
            simp only [ControlFlow.done.injEq] at e
            subst e
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hi⟩
          · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            simp at step
        · have e := Result.ok_injective step
          simp only [ControlFlow.done.injEq] at e
          subst e
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hi⟩
    unfold certcheck_mach.path_check.remap_src_projs_loop0 at hloop
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun x => x.1 = st ∧ ∀ q ∈ x.2.1.val, ∃ w', (st.epoch, w', q.2) ∈ st.moved.val)
      (fun res => ∀ q ∈ res.val, ∃ w', (st.epoch, w', q.2) ∈ st.moved.val)
      ?_ ?_ _ _ ⟨rfl, fun _ hq => by cases hq⟩ hloop
    · rintro ⟨st2, o1, i1⟩ ⟨st3, o2, i2⟩ ⟨rfl, hi⟩ step
      unfold certcheck_mach.path_check.remap_src_projs_loop0.body at step; dsimp only at step
      split at step
      · obtain ⟨⟨v1, w⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨res, hres, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, ho⟩ :=
          hinner hres hi
        refine ⟨?_, ho⟩
        rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]
      · simp at step
    · rintro ⟨st2, o1, i1⟩ res ⟨_, hi⟩ step
      unfold certcheck_mach.path_check.remap_src_projs_loop0.body at step; dsimp only at step
      split at step
      · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        simp at step
      · have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at e
        subst e
        exact hi

theorem barParts_of_remap {ar ar2 : Arena} {seg : opt_verify.seg.Segment} {st st2 : MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {step : U32}
    {op : _} {imm : _} {args : _}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    ∃ vals ar1 res terms arB stB psB,
      BarParts ar seg st ps cur step vals ar1 res terms arB stB cur2 ∧
      certcheck_mach.path_check.apply_src_projs arB stB psB step = ok (ar2, st2, ps1) ∧
      (psB.src_proj_words = ps.src_proj_words ∨
        ∀ q ∈ psB.src_proj_words.val, ∃ w, (stB.epoch, w, q.2) ∈ stB.moved.val) := by
  unfold certcheck_mach.path_check.tgt_event at h
  simp only at h
  peel_bind h as i with hi
  peel_bind h as ss with hss
  peel_bind h as nres with hn
  peel_bind h as ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, i8r, v6, v7', v8', v9g, v10a, vmv, vps, vsd, vals⟩ with h0
  have hspw : vals.2.1 = ps.src_proj_words := by
    unfold certcheck_mach.path_check.tgt_event_loop0 at h0
    refine BeamcProofs.Opt.Escape.loop_success _ (fun _ => True)
      (fun out => out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = ps.src_proj_words)
      (fun _ _ _ _ => trivial) ?_ _ _ trivial h0
    intro x y _ step0
    unfold certcheck_mach.path_check.tgt_event_loop0.body at step0
    dsimp only at step0
    split at step0
    · obtain ⟨_, -, step0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step0
      obtain ⟨_, -, step0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step0
      obtain ⟨_, -, step0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step0
      simp at step0
    · have e := Result.ok_injective step0
      simp only [ControlFlow.done.injEq] at e
      rw [← e]
  change (Std.bind _ _) = _ at h
  peel_bind h as ⟨ar1, res⟩ with h1
  change (Std.bind _ _) = _ at h
  peel_bind h as prev
  change (Std.bind _ _) = _ at h
  peel_bind h as terms with ht
  change (Std.bind _ _) = _ at h
  peel_bind h as ⟨b, ar3, st1, cur1⟩ with hf
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨hb, h⟩ | ⟨-, h⟩
  · subst hb
    peel_bind h
    peel_bind h
    peel_bind h as b1
    obtain ⟨psB, hap, hrm, hcur⟩ : ∃ psB,
        certcheck_mach.path_check.apply_src_projs ar3 st1 psB step = ok (ar2, st2, ps1) ∧
        (psB.src_proj_words = ps.src_proj_words ∨
          ∀ q ∈ psB.src_proj_words.val, ∃ w, (st1.epoch, w, q.2) ∈ st1.moved.val) ∧
        cur1 = cur2 := by
      change (ite _ _ _) = _ at h
      rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · peel_bind h
        peel_bind h
        peel_bind h
        peel_bind h
        peel_bind h
        peel_bind h as psB with hrm
        peel_bind h as ⟨ar4, st3, ps2⟩ with hap
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl, rfl, rfl⟩ := e
        refine ⟨psB, hap, ?_, rfl⟩
        rcases remap_src_projs_mem hrm with heq | ⟨out, heq, hm⟩
        · exact .inl (by rw [heq]; exact hspw)
        · exact .inr (by rw [heq]; exact hm)
      · peel_bind h
        peel_bind h
        peel_bind h
        peel_bind h
        peel_bind h as psB with hrm
        peel_bind h as ⟨ar4, st3, ps2⟩ with hap
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl, rfl, rfl⟩ := e
        refine ⟨psB, hap, ?_, rfl⟩
        rcases remap_src_projs_mem hrm with heq | ⟨out, heq, hm⟩
        · exact .inl (by rw [heq]; exact hspw)
        · exact .inr (by rw [heq]; exact hm)
    subst hcur
    have tsub := TgtBarrier.barrierTerms_sub ht
    exact ⟨vals.2.2, ar1, res, terms, ar3, st1, psB,
      ⟨by simpa using TgtBarrier.loop0_vals h0 (.inl rfl),
        TgtBarrier.loop1_spec h1 rfl, fun t ht' => tsub t (by
          first | exact ht' | simpa [alloc.vec.Vec.deref] using ht'), hf,
        i, ss, nres, _, hi, hss, hn, h0, rfl, h1, ht⟩, hap, hrm⟩
  · ok_inj h
    exact absurd h.1.1 (by unfold certcheck.CC_SYNC opt_verify.VALID; decide)

theorem barParts_of {ar ar2 : Arena} {seg : opt_verify.seg.Segment} {st st2 : MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {step : U32}
    {op : _} {imm : _} {args : _}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    ∃ vals ar1 res terms arB stB psB,
      BarParts ar seg st ps cur step vals ar1 res terms arB stB cur2 ∧
      certcheck_mach.path_check.apply_src_projs arB stB psB step = ok (ar2, st2, ps1) := by
  obtain ⟨vals, ar1, res, terms, arB, stB, psB, bp, hap, -⟩ := barParts_of_remap h
  exact ⟨vals, ar1, res, terms, arB, stB, psB, bp, hap⟩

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
      ∃ k, ar1.nodes.val[x]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Fresh k)) ∧
    (∀ y ∈ (alloc.vec.Vec.deref res).val, (∃ k, ar1.nodes.val[y.val]? = some (.Fresh k)) ∨
      ∃ k, ar1.nodes.val[y.val]? = some (.Val k)) := by
  obtain ⟨-, ⟨pre, ovf, fr, mem⟩, tsub, hf, -⟩ := bp
  have g12 := CutWalk.finishBarrier_grow bgc hf
  have fa1 : Facts ar1 := facts_back' (a := (ar1, st)) (b := (ar2, st2)) g12 fa
  have no1 : ar1.overflow = false := fa1.2.2.1
  have newFresh : ∀ x, ar.nodes.val.length ≤ x → ∀ nd, ar1.nodes.val[x]? = some nd →
      ∃ k, nd = .Fresh k := fun x hx nd hnd => fr no1 x nd hx hnd
  have ofRes : ∀ t ∈ res.val, (∃ k, ar1.nodes.val[t.val]? = some (.Fresh k)) ∨
      ∃ k, ar1.nodes.val[t.val]? = some (.Val k) := fun t hres => by
    rcases mem t hres with hv | hn
    · obtain ⟨k, hk⟩ := valsVal t hv
      exact .inr ⟨k, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hk⟩
    · obtain ⟨h1, h2⟩ := hn no1
      obtain ⟨k, hk⟩ := newFresh t.val h1 _ (List.getElem?_eq_getElem h2)
      exact .inl ⟨k, by rw [List.getElem?_eq_getElem h2, hk]⟩
  refine ⟨⟨pre, ovf⟩, fa1, FinishBarrierWalk.nnvOfFresh pre newFresh, fun t ht => ?_,
    fun x w hx => ?_, fun y hy => ofRes y (by
      first | exact hy | simpa [alloc.vec.Vec.deref] using hy)⟩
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

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; injection h' with e; subst e)
    | (simp at $h:ident))

/-- `tgt_event_loop0` returns the record's own `bars` and `bar_res`. -/
theorem loop0_ps {ps : certcheck_mach.path_check.P} {step : Std.U32} {j : Std.Usize}
    {v0 : alloc.vec.Vec Std.U32} {out : _}
    (h : certcheck_mach.path_check.tgt_event_loop0 ps step v0 j = ok out) :
    out.2.2.2.2.2.1 = ps.bars ∧ out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = ps.bar_res := by
  unfold certcheck_mach.path_check.tgt_event_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.tgt_event_loop0.body ps step y.1 y.2)
    (fun _ => True)
    (fun out => out.2.2.2.2.2.1 = ps.bars ∧ out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = ps.bar_res)
    ?_ ?_ _ _ trivial h
  · rintro ⟨vs, jj⟩ y - step0
    unfold certcheck_mach.path_check.tgt_event_loop0.body at step0
    try dsimp only at step0
    split at step0
    · obtain ⟨⟨i1, v⟩, -, step0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step0
      obtain ⟨vs1, -, step0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step0
      obtain ⟨j1, -, step0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step0
      okc step0
      all_goals trivial
    · okc step0
  · rintro ⟨vs, jj⟩ y - step0
    unfold certcheck_mach.path_check.tgt_event_loop0.body at step0
    try dsimp only at step0
    split at step0
    · obtain ⟨⟨i1, v⟩, -, step0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step0
      obtain ⟨vs1, -, step0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step0
      obtain ⟨j1, -, step0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step0
      okc step0
    · okc step0
      all_goals exact ⟨rfl, rfl⟩

/-- **An accepted `Barrier` event keeps the pairing table and only adds a passed barrier**:
`bar_res` is the record's, and every `Bar` already passed stays (`Pend` only shrinks). -/
theorem tgtEvent_barrier_ps {ar ar2 : Arena} {seg : opt_verify.seg.Segment} {st st2 : MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {step : U32}
    {op : _} {imm : _} {args : _}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    ps1.bar_res = ps.bar_res ∧ ∀ b ∈ ps.bars.val, b ∈ ps1.bars.val := by
  unfold certcheck_mach.path_check.tgt_event at h
  simp only at h
  peel_bind h
  peel_bind h
  peel_bind h
  peel_bind h as ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, i8r, v6, v7', v8', v9g, v10a, vmv, vps, vsd, vals⟩ with h0
  change (Std.bind _ _) = _ at h
  peel_bind h as ⟨ar1, res⟩
  change (Std.bind _ _) = _ at h
  peel_bind h as prev
  change (Std.bind _ _) = _ at h
  peel_bind h as terms
  change (Std.bind _ _) = _ at h
  peel_bind h as ⟨b, ar3, st1, cur1⟩
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · obtain ⟨hb3, hr6⟩ := loop0_ps h0
    dsimp only at hb3 hr6
    peel_bind h
    peel_bind h
    peel_bind h as b1
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · peel_bind h
      peel_bind h
      peel_bind h
      peel_bind h
      peel_bind h as v11 with hpush
      peel_bind h as ps1' with hrm
      peel_bind h as ⟨ar4, st3, ps2'⟩ with hap
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, -, rfl, -⟩ := e
      have hbars_eq : ps2'.bars = v11 := by
        have h1 : ps2'.bars = ps1'.bars := by
          unfold certcheck_mach.path_check.apply_src_projs at hap
          obtain ⟨⟨_, _, _⟩, -, hap⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hap
          have e' := Result.ok_injective hap
          simp only [Prod.mk.injEq] at e'; obtain ⟨-, -, rfl⟩ := e'; rfl
        have h2 : ps1'.bars = v11 := by
          obtain ⟨out, hout⟩ := remap_src_projs_eq hrm
          rw [hout]
        exact h1.trans h2
      refine ⟨?_, fun b hb => ?_⟩
      · show ps2'.bar_res = ps.bar_res
        have h1 : ps2'.bar_res = ps1'.bar_res := by
          unfold certcheck_mach.path_check.apply_src_projs at hap
          obtain ⟨⟨_, _, _⟩, -, hap⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hap
          have e' := Result.ok_injective hap
          simp only [Prod.mk.injEq] at e'; obtain ⟨-, -, rfl⟩ := e'; rfl
        have h2 : ps1'.bar_res = v6 := by
          obtain ⟨out, hout⟩ := remap_src_projs_eq hrm
          rw [hout]
        exact (h1.trans h2).trans hr6
      show b ∈ ps2'.bars.val
      rw [hbars_eq, BeamcProofs.Ssa.push_ok _ _ _ hpush, hb3]
      exact List.mem_append_left _ hb
    · peel_bind h
      peel_bind h
      peel_bind h
      peel_bind h as v11 with hpush
      peel_bind h as ps1' with hrm
      peel_bind h as ⟨ar4, st3, ps2'⟩ with hap
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, -, rfl, -⟩ := e
      have hbars_eq : ps2'.bars = v11 := by
        have h1 : ps2'.bars = ps1'.bars := by
          unfold certcheck_mach.path_check.apply_src_projs at hap
          obtain ⟨⟨_, _, _⟩, -, hap⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hap
          have e' := Result.ok_injective hap
          simp only [Prod.mk.injEq] at e'; obtain ⟨-, -, rfl⟩ := e'; rfl
        have h2 : ps1'.bars = v11 := by
          obtain ⟨out, hout⟩ := remap_src_projs_eq hrm
          rw [hout]
        exact h1.trans h2
      refine ⟨?_, fun b hb => ?_⟩
      · show ps2'.bar_res = ps.bar_res
        have h1 : ps2'.bar_res = ps1'.bar_res := by
          unfold certcheck_mach.path_check.apply_src_projs at hap
          obtain ⟨⟨_, _, _⟩, -, hap⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hap
          have e' := Result.ok_injective hap
          simp only [Prod.mk.injEq] at e'; obtain ⟨-, -, rfl⟩ := e'; rfl
        have h2 : ps1'.bar_res = v6 := by
          obtain ⟨out, hout⟩ := remap_src_projs_eq hrm
          rw [hout]
        exact (h1.trans h2).trans hr6
      show b ∈ ps2'.bars.val
      rw [hbars_eq, BeamcProofs.Ssa.push_ok _ _ _ hpush, hb3]
      exact List.mem_append_left _ hb
  · ok_inj h
    exact absurd h.1.1 (by unfold certcheck.CC_SYNC opt_verify.VALID; decide)

/-- **The premises of a collecting barrier** on the event's parts (`cohAt_finishBarrier_c`'s). -/
def CPrem (K : Nat → Prop) [DecidablePred K] (R R' : Reads) (Zn' : BeamcProofs.CertCheck.Region.Zones) (hv' : BeamcProofs.Sim.HeapView)
    (ma : Nat → Option BeamcProofs.Sim.Memory)
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal))
    (pin : Nat → Option (BitVec 64)) (fz : Nat → Option (BitVec 64)) (lits : certcheck_word.Lits)
    (ar : Arena) (seg : opt_verify.seg.Segment) (st : MState) (ps : certcheck_mach.path_check.P)
    (cur : certcheck_mach.Cursor) (step : U32) (ar2 : Arena) (st2 : MState)
    (cur2 : certcheck_mach.Cursor)
    (P P' : WEnv → Prop) (mv : Nat → Option (BitVec 64) := fun _ => none) : Prop :=
  ∀ vals ar1 res terms arB stB psB ps1',
    BarParts ar seg st ps cur step vals ar1 res terms arB stB cur2 →
    certcheck_mach.path_check.apply_src_projs arB stB psB step = ok (ar2, st2, ps1') →
    (∀ t ∈ vals.val, ∃ k, ar.nodes.val[t.val]? = some (.Val k)) ∧
    (∀ x w, fz x = some w → ar.nodes.val.length ≤ x ∧ x < ar1.nodes.val.length) ∧
    (∀ stp, seg.steps.val[step.val]? = some stp → ∀ op imm args roots,
      stp.kind = .Barrier op imm args roots → certcheck_mach.barrier_collects op = ok true) ∧
    Facts arB ∧ InArena (arB, stB) ∧
    (ar1.nodes.val.length ≤ arB.nodes.val.length → NoNewVal (wArena ar1) (wArena arB)) ∧
    FinishBarrierCollect.BarGcPrem Zn Zn' R R' hv hv' ma (fun x => (pin x).or (fz x)) vn lits seg
      step ar1 st (alloc.vec.Vec.deref res) (alloc.vec.Vec.deref terms) arB stB P P' mv ∧
    FinishBarrierCollect.BarPendOK K R lits seg step ar1 st (alloc.vec.Vec.deref res)
      (alloc.vec.Vec.deref terms) arB stB ∧
    (CohAtP P' Zn' R' hv' cm ma vn (fun x => if K x then (pin x).or (fz x) else mv x) lits (arB, stB) →
      CohAtP P' Zn' R' hv' cm ma vn (fun x => if K x then (pin x).or (fz x) else mv x) lits (ar2, st2))

/-- **The tgt walk across a collecting `Barrier` event keeps `CohAtP`**, the pins dropped (as at
every collection) except on the kept nodes `K` (the pending paired results, P1's `keepPend`, #1988). The caller re-pins the paired results first (BAR-RES-REPR). -/
theorem cohAtP_event_barrier_c {P P' : WEnv → Prop} (hP : FrameStable P)
    (hP' : FrameStable P')
    (bgc : CutWalk.BarrierGcGrowsP) (R R' : Reads)
    {ar ar2 : Arena} {seg : opt_verify.seg.Segment} {st st2 : MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {step : U32}
    {op : _} {imm : _} {args : _}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2))
    (c : CohAtP P Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts ar2) (sia : InArena (ar2, st2))
    {Zn' : BeamcProofs.CertCheck.Region.Zones} {hv' : BeamcProofs.Sim.HeapView}
    (nnvR : NoNewVal (wArena ar) (wArena ar2)) (fz : Nat → Option (BitVec 64))
    (K : Nat → Prop) [DecidablePred K] (pst : WalkGcStep.PendStable P' K)
    {mv : Nat → Option (BitVec 64)}
    (prem : CPrem (Zn := Zn) (hv := hv) (cm := cm) K R R' Zn' hv' ma vn pin fz lits ar seg st ps cur step ar2 st2 cur2 P P' mv)
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val) :
    CohAtP P' Zn' R' hv' cm ma vn (fun x => if K x then (pin x).or (fz x) else mv x) lits (ar2, st2) := by
  obtain ⟨vals, ar1, res, terms, arB, stB, psB, bp, hap⟩ := barParts_of h
  obtain ⟨valsVal, fzNew, col, faB, siaB, nnvB, gcPrem, pok, liftAsp⟩ := prem vals ar1 res terms arB stB psB ps1 bp hap
  obtain ⟨g01, fa1, nnv, termsRes, hfz, resNodes⟩ := barParts_grow bgc bp faB valsVal fz fzNew
  have c1 := FinishBarrierWalk.cohAtP_grow_pin hP R c g01 fa1 nnv fz hfz
  have nnv2 : NoNewVal (wArena ar1) (wArena arB) :=
    nnvB (by simpa [wArena] using (CutWalk.finishBarrier_grow bgc bp.2.2.2.1).1.length_le)
  exact liftAsp (BarrierSorted.cohAtP_finishBarrier_c'_keepPend hP hP' R R' bp.2.2.2.1 c1 faB nnv2 siaB col
    resNodes termsRes K gcPrem pok pst hMv)

/-- `cohAtP_event_barrier_c` for the cut walk's `CohAtW` (the frame and the run's constants kept: `GcMachPin`'s `EnvAgree`). -/
theorem cohAtW_event_barrier_c (entryCsr entryCsr' : Nat → BitVec 64) (sp ctx : BitVec 64) {Y : Syms}
    (bgc : CutWalk.BarrierGcGrowsP) (R R' : Reads)
    {ar ar2 : Arena} {seg : opt_verify.seg.Segment} {st st2 : MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {step : U32}
    {op : _} {imm : _} {args : _}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2))
    (c : CohAtW Zn R hv cm ma vn pin lits entryCsr sp ctx Y (ar, st)) (fa : Facts ar2)
    (sia : InArena (ar2, st2))
    {Zn' : BeamcProofs.CertCheck.Region.Zones} {hv' : BeamcProofs.Sim.HeapView}
    (nnvR : NoNewVal (wArena ar) (wArena ar2)) (fz : Nat → Option (BitVec 64))
    (K : Nat → Prop) [DecidablePred K]
    (pst : WalkGcStep.PendStable (WalkEnv entryCsr' sp ctx Y) K)
    (prem : CPrem (Zn := Zn) (hv := hv) (cm := cm) K R R' Zn' hv' ma vn pin fz lits ar seg st ps cur step ar2 st2 cur2
      (WalkEnv entryCsr sp ctx Y) (WalkEnv entryCsr' sp ctx Y))
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val) :
    CohAtW Zn' R' hv' cm ma vn (fun x => if K x then (pin x).or (fz x) else none) lits entryCsr' sp ctx Y
      (ar2, st2) :=
  cohAtP_event_barrier_c (frameStable_walkEnv entryCsr sp ctx Y)
    (frameStable_walkEnv entryCsr' sp ctx Y) bgc R R' h c fa sia nnvR fz K pst prem hMv

/-! ### BAR-RES-REPR at the barrier: the paired results' pins

A paired result the barrier names is pending before it (its `bar_res` entry's step is the one being
passed), so `PendPinned` gives its pin: the prophecy word `pw k` of its value `k`, the word the call returns. The two
other parts of `pairRepr` (lead 12-19 15:43): `vn y` is the src call's returned value (EVENT-STEP,
P1 / P2) and that word represents it in the view after the call (CALLPOST, LV); here they are
`retRepr`. -/

/-- **`pairRepr` from the pending pins.** -/
theorem pairRepr_of_pend {pw npin fz : Nat → Option (BitVec 64)} {psT : certcheck_mach.path_check.P}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {hv' : BeamcProofs.Sim.HeapView} {ar ar1 : Arena} {st2 : MState} {terms : alloc.vec.Vec U32}
    (pp : BeamcProofs.CertCheck.PendPin.PendPinned pw ar psT npin)
    (pend : ∀ (y : Nat) k, ar1.nodes.val[y]? = some (.Val k) →
      ((∃ r, RegHolds st2 r y) ∨ ∃ t ∈ (alloc.vec.Vec.deref terms).val, t.val = y) →
      BeamcProofs.CertCheck.PendPin.Pend psT y)
    (retRepr : ∀ (y : Nat) k j w, ar1.nodes.val[y]? = some (.Val k) →
      ((∃ r, RegHolds st2 r y) ∨ ∃ t ∈ (alloc.vec.Vec.deref terms).val, t.val = y) →
      BeamcProofs.CertCheck.PendPin.ValAt ar y j → pw j = some w → ∃ t v, vn y = some (t, v) ∧ BeamcProofs.Sim.LaneRepr hv' t w v) :
    ∀ (y : Nat) k, ar1.nodes.val[y]? = some (.Val k) →
      ((∃ r, RegHolds st2 r y) ∨ ∃ t ∈ (alloc.vec.Vec.deref terms).val, t.val = y) →
      ∃ t v w, vn y = some (t, v) ∧ ((npin y).or (fz y)) = some w ∧
        BeamcProofs.Sim.LaneRepr hv' t w v := by
  intro y k hk hn
  obtain ⟨j, w, hj, hpw, hnp⟩ := pp y (pend y k hk hn)
  obtain ⟨t, v, hvn, hr⟩ := retRepr y k j w hk hn hj hpw
  exact ⟨t, v, w, hvn, by simp [hnp], hr⟩

/-- **`resPin` from the pending pins** (BAR-RES-REPR): a pending result is pinned to the word `W` a place holds, when
the prophecy's word for it is that one (`pwRet`: what the call left there). -/
theorem resPin_pend {pw npin fz : Nat → Option (BitVec 64)} {psT : certcheck_mach.path_check.P}
    {ar : Arena} (pp : BeamcProofs.CertCheck.PendPin.PendPinned pw ar psT npin) {y : Nat} {W : BitVec 64}
    (hp : BeamcProofs.CertCheck.PendPin.Pend psT y)
    (pwRet : ∀ k w, BeamcProofs.CertCheck.PendPin.ValAt ar y k → pw k = some w → W = w) :
    ((npin y).or (fz y)) = some W := by
  obtain ⟨k, w, hk, hpw, hnp⟩ := pp y hp
  rw [pwRet k w hk hpw]
  simp [hnp]

end BeamcProofs.CertCheck.EventBarrier
