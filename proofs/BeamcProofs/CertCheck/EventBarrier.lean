import BeamcProofs.CertCheck.BarrierSorted
import BeamcProofs.CertCheck.TgtBarrier
import BeamcProofs.CertCheck.CutTrace
import BeamcProofs.CertCheck.PendPin
import BeamcProofs.CertCheck.CutInv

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
variable {ma : BeamcProofs.SsaSym.W.Openings}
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
  (∃ st1, certcheck_mach.finish_barrier ar1 seg st step (alloc.vec.Vec.deref res)
    (alloc.vec.Vec.deref terms) cur = ok (true, ar2, st1, cur2) ∧
    ∃ cs, st2 = { st1 with ctx_slots := cs }) ∧
  ∃ (i : Std.Usize) (ss : opt_verify.seg.SymStep) (nres : Std.Usize) (t0 : _),
    lift (UScalar.cast .Usize step) = ok i ∧
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice opt_verify.seg.SymStep)
      seg.steps i = ok ss ∧
    certcheck_mach.path_check.result_count (alloc.vec.Vec.deref ss.writes) = ok nres ∧
    certcheck_mach.path_check.tgt_event_loop0 ps step (alloc.vec.Vec.new Std.U32) 0#usize =
      ok t0 ∧
    t0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = vals ∧
    certcheck_mach.path_check.tgt_event_loop1 ar nres (alloc.vec.Vec.new Std.U32) vals 0#usize =
      ok (ar1, res) ∧
    certcheck_mach.path_check.barrier_terms ar1 (alloc.vec.Vec.deref t0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) step
      (alloc.vec.Vec.deref res) (alloc.vec.Vec.deref t0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) = ok terms

theorem barParts_of_remap {ar ar2 : Arena} {seg : opt_verify.seg.Segment} {st st2 : MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {step : U32}
    {op : _} {imm : _} {args : _}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    ∃ vals ar1 res terms arB stB psMid psAsp,
      BarParts ar seg st ps cur step vals ar1 res terms arB stB cur2 ∧
      psMid.src_proj_words.val = [] ∧
      certcheck_mach.path_check.apply_src_projs arB stB psMid step = ok (ar2, st2, psAsp) ∧
      ps1.src_proj_words = psAsp.src_proj_words ∧
      psMid.src_projs = ps.src_projs := by
  unfold certcheck_mach.path_check.tgt_event at h
  simp only at h
  peel_bind h as i with hi
  peel_bind h as ss with hss
  peel_bind h as nres with hn
  peel_bind h as ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, i8r, v6, v7', v8', v9g, isLo, isHi, v10a, vmv, vps, vsd, vlt, vsp, vspw, vals⟩ with h0
  have hsp : vsp = ps.src_projs := by
    unfold certcheck_mach.path_check.tgt_event_loop0 at h0
    refine BeamcProofs.Opt.Escape.loop_success _ (fun _ => True)
      (fun out => out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = ps.src_projs)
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
  have hspw : vspw = ps.src_proj_words := by
    unfold certcheck_mach.path_check.tgt_event_loop0 at h0
    refine BeamcProofs.Opt.Escape.loop_success _ (fun _ => True)
      (fun out => out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = ps.src_proj_words)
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
    peel_bind h as st1' with hrec
    peel_bind h as ⟨ar4, st4, ps4⟩ with hasp
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h as b1
    have ⟨har, hst, hcur, hpw⟩ : ar4 = ar2 ∧ st4 = st2 ∧ cur1 = cur2 ∧ ps1.src_proj_words = ps4.src_proj_words := by
      change (ite _ _ _) = _ at h
      rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · peel_bind h
        peel_bind h
        peel_bind h
        peel_bind h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl, rfl, rfl⟩ := e
        exact ⟨rfl, rfl, rfl, rfl⟩
      · peel_bind h
        peel_bind h
        peel_bind h
        peel_bind h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl, rfl, rfl⟩ := e
        exact ⟨rfl, rfl, rfl, rfl⟩
    subst har hst hcur
    have tsub := TgtBarrier.barrierTerms_sub ht
    exact ⟨vals, ar1, res, terms, ar3, st1', _, ps4,
      ⟨by simpa using TgtBarrier.loop0_vals h0 (.inl rfl),
        TgtBarrier.loop1_spec h1 rfl, fun t ht' => tsub t (by
          first | exact ht' | simpa [alloc.vec.Vec.deref] using ht'),
        ⟨st1, hf, TgtBarrier.record_ctx_slots_eq hrec⟩,
        i, ss, nres, _, hi, hss, hn, h0, rfl, h1, ht⟩, rfl, hasp, hpw, hsp⟩
  · ok_inj h
    exact absurd h.1.1 (by unfold certcheck.CC_SYNC opt_verify.VALID; decide)

theorem barParts_of {ar ar2 : Arena} {seg : opt_verify.seg.Segment} {st st2 : MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {step : U32}
    {op : _} {imm : _} {args : _}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    ∃ vals ar1 res terms arB stB psMid psAsp,
      BarParts ar seg st ps cur step vals ar1 res terms arB stB cur2 ∧
      psMid.src_proj_words.val = [] ∧
      certcheck_mach.path_check.apply_src_projs arB stB psMid step = ok (ar2, st2, psAsp) := by
  obtain ⟨vals, ar1, res, terms, arB, stB, psMid, psAsp, bp, h0, hasp, -, -⟩ := barParts_of_remap h
  exact ⟨vals, ar1, res, terms, arB, stB, psMid, psAsp, bp, h0, hasp⟩

/-- What the event's parts give on the grown arena `ar1`, for the barrier lemmas: the growth only
adds `Fresh` nodes, `Facts ar1`, the term facts are results, and the composer's words `fz` (on
nodes the growth made) sit on `Fresh` nodes. -/
theorem barParts_grow (bgc : CutWalk.BarrierGcGrowsP) {ar ar1 ar2 : Arena}
    {seg : opt_verify.seg.Segment} {st st2 : MState} {ps : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {step : U32} {vals res terms : alloc.vec.Vec U32}
    (bp : BarParts ar seg st ps cur step vals ar1 res terms ar2 st2 cur2) (fa : Facts ar2)
    (valsVal : ∀ t ∈ vals.val, (∃ k, ar.nodes.val[t.val]? = some (.Val k)) ∨
      ∃ k, ar.nodes.val[t.val]? = some (.Fresh k))
    (fz : Nat → Option (BitVec 64))
    (fzNew : ∀ x w, fz x = some w → ar.nodes.val.length ≤ x ∧ x < ar1.nodes.val.length) :
    Grow (ar, st) (ar1, st) ∧ Facts ar1 ∧ NoNewVal (wArena ar) (wArena ar1) ∧
    (∀ t ∈ (alloc.vec.Vec.deref terms).val, (∃ k, ar1.nodes.val[t.val]? = some (.Fresh k)) ∨
      ∃ k, ar1.nodes.val[t.val]? = some (.Val k)) ∧
    (∀ x w, fz x = some w → ar.nodes.val.length ≤ x ∧
      ∃ k, ar1.nodes.val[x]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Fresh k)) ∧
    (∀ y ∈ (alloc.vec.Vec.deref res).val, (∃ k, ar1.nodes.val[y.val]? = some (.Fresh k)) ∨
      ∃ k, ar1.nodes.val[y.val]? = some (.Val k)) := by
  obtain ⟨-, ⟨pre, ovf, fr, mem⟩, tsub, ⟨st1, hf, cs, rfl⟩, -⟩ := bp
  have g12 := CutWalk.finishBarrier_grow bgc hf
  have fa1 : Facts ar1 := facts_back' (a := (ar1, st)) (b := (ar2, st1)) g12 fa
  have no1 : ar1.overflow = false := fa1.2.2.1
  have newFresh : ∀ x, ar.nodes.val.length ≤ x → ∀ nd, ar1.nodes.val[x]? = some nd →
      ∃ k, nd = .Fresh k := fun x hx nd hnd => fr no1 x nd hx hnd
  have ofRes : ∀ t ∈ res.val, (∃ k, ar1.nodes.val[t.val]? = some (.Fresh k)) ∨
      ∃ k, ar1.nodes.val[t.val]? = some (.Val k) := fun t hres => by
    rcases mem t hres with hv | hn
    · rcases valsVal t hv with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact .inr ⟨k, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hk⟩
      · exact .inl ⟨k, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hk⟩
    · obtain ⟨h1, h2⟩ := hn no1
      obtain ⟨k, hk⟩ := newFresh t.val h1 _ (List.getElem?_eq_getElem h2)
      exact .inl ⟨k, by rw [List.getElem?_eq_getElem h2, hk]⟩
  refine ⟨⟨pre, ovf⟩, fa1, FinishBarrierWalk.nnvOfFresh pre newFresh, fun t ht => ?_,
    fun x w hx => ?_, fun y hy => ofRes y (by
      first | exact hy | simpa [alloc.vec.Vec.deref] using hy)⟩
  · have hres : t ∈ res.val := by
      have := tsub t ht
      first | exact this | simpa [alloc.vec.Vec.deref] using this
    exact ofRes t hres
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
  peel_bind h as ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, i8r, v6, v7', v8', v9g, isLo, isHi, v10a, vmv, vps, vsd, vlt, vals⟩ with h0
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
    peel_bind h as st1'
    peel_bind h as ⟨ar4, st4, ps4⟩ with hasp
    have hasp_ps : ps4.bar_res = ps.bar_res ∧ ps4.bars = ps.bars := by
      unfold certcheck_mach.path_check.apply_src_projs at hasp
      obtain ⟨⟨a2, s2, v5⟩, -, hasp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hasp
      have e2 := Result.ok_injective hasp
      simp only [Prod.mk.injEq] at e2; obtain ⟨-, -, rfl⟩ := e2
      exact ⟨hr6, hb3⟩
    rcases hasp_ps with ⟨hr6', hb3'⟩
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h as b1
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · peel_bind h
      peel_bind h
      peel_bind h
      peel_bind h as v11 with hpush
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, -, rfl, -⟩ := e
      refine ⟨hr6', fun b hb => ?_⟩
      show b ∈ v11.val
      rw [BeamcProofs.Ssa.push_ok _ _ _ hpush, hb3']
      exact List.mem_append_left _ hb
    · peel_bind h
      peel_bind h
      peel_bind h
      peel_bind h as v11 with hpush
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, -, rfl, -⟩ := e
      refine ⟨hr6', fun b hb => ?_⟩
      show b ∈ v11.val
      rw [BeamcProofs.Ssa.push_ok _ _ _ hpush, hb3']
      exact List.mem_append_left _ hb
  · ok_inj h
    exact absurd h.1.1 (by unfold certcheck.CC_SYNC opt_verify.VALID; decide)

/-- **The premises of a collecting barrier** on the event's parts (`cohAt_finishBarrier_c`'s). -/
def CPrem (K : Nat → Prop) [DecidablePred K] (R R' : Reads) (Zn' : BeamcProofs.CertCheck.Region.Zones) (hv' : BeamcProofs.Sim.HeapView)
    (ma : BeamcProofs.SsaSym.W.Openings)
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal))
    (pin : Nat → Option (BitVec 64)) (fz : Nat → Option (BitVec 64)) (lits : certcheck_word.Lits)
    (ar : Arena) (seg : opt_verify.seg.Segment) (st : MState) (ps : certcheck_mach.path_check.P)
    (cur : certcheck_mach.Cursor) (step : U32) (ar2 : Arena) (st2 : MState)
    (cur2 : certcheck_mach.Cursor)
    (P P' : WEnv → Prop) (mv : Nat → Option (BitVec 64) := fun _ => none) : Prop :=
  ∀ vals ar1 res terms arB stB psMid psAsp,
    BarParts ar seg st ps cur step vals ar1 res terms arB stB cur2 →
    psMid.src_proj_words.val = [] →
    certcheck_mach.path_check.apply_src_projs arB stB psMid step = ok (ar2, st2, psAsp) →
    (∀ t ∈ vals.val, (∃ k, ar.nodes.val[t.val]? = some (.Val k)) ∨
      ∃ k, ar.nodes.val[t.val]? = some (.Fresh k)) ∧
    (∀ x w, fz x = some w →
      (ar.nodes.val.length ≤ x ∧ x < ar1.nodes.val.length) ∨
      (∃ k, (wArena ar)[x]? = some (.Fresh k) ∧ ¬ BeamcProofs.CertCheck.Live.StateNode st x ∧
        (pin x = none ∨ ∃ r, RegHolds st2 r x) ∧
        (∀ (i : Nat) (nd : WNode), (wArena ar)[i]? = some nd → ∀ ch ∈ BeamcProofs.CertCheck.EvalStable.kidsW nd, ch.val ≠ x) ∧
        (∀ p ∈ lits.v.val, p.1.val ≠ x) ∧
        (∀ b o sz, 0 < sz.val → BeamcProofs.CertCheck.Region.HeapWord b o sz st → b.val ≠ x) ∧
        (∀ b o sz, 0 < sz.val → BeamcProofs.CertCheck.Region.TermWord b o sz st → b.val ≠ x) ∧
        (∀ b ∈ st.ctx_slots.val, b.val ≠ x) ∧
        ∀ y w', fz y = some w' → y < ar.nodes.val.length → y = x)) ∧
    (∀ stp, seg.steps.val[step.val]? = some stp → ∀ op imm args roots,
      stp.kind = .Barrier op imm args roots → certcheck_mach.barrier_collects op = ok true) ∧
    (∀ st1, certcheck_mach.finish_barrier ar1 seg st step (alloc.vec.Vec.deref res)
      (alloc.vec.Vec.deref terms) cur = ok (true, arB, st1, cur2) →
      (∃ cs, stB = { st1 with ctx_slots := cs }) →
      FinishBarrierCollect.BarGcPrem Zn Zn' R R' hv hv' ma (fun x => (fz x).or (pin x)) vn lits seg
        step ar1 st (alloc.vec.Vec.deref res) (alloc.vec.Vec.deref terms) arB st1 P P' mv ∧
      FinishBarrierCollect.BarPendOK K R lits seg step ar1 st (alloc.vec.Vec.deref res)
        (alloc.vec.Vec.deref terms) arB st1 ∧
      InArena (arB, stB) ∧
      (∀ cs, stB = { st1 with ctx_slots := cs } →
        ∀ E ρ φ, BeamcProofs.CertCheck.Coh.Coh Zn' R' arB st1 E ρ φ →
        ∀ b k w, 0 < w.val →
          certcheck_mach.cursor_region_of { st1 with ctx_slots := cs } b k w = ok certcheck_mach.RG_CURSOR →
          (ρ b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧ Zn'.cursor (ρ b.val + k.bv).toNat w.val))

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
    (prem : CPrem (Zn := Zn) (hv := hv) K R R' Zn' hv' ma vn pin fz lits ar seg st ps cur step ar2 st2 cur2 P P' mv)
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val) :
    ∃ vals ar1 res terms arB stB psMid psAsp,
      BarParts ar seg st ps cur step vals ar1 res terms arB stB cur2 ∧
      psMid.src_proj_words.val = [] ∧
      psMid.src_projs = ps.src_projs ∧
      certcheck_mach.path_check.apply_src_projs arB stB psMid step = ok (ar2, st2, psAsp) ∧
      CohAtP P' Zn' R' hv' cm ma vn (fun x => if K x then (fz x).or (pin x) else mv x) lits (arB, stB) := by
  obtain ⟨vals, ar1, res, terms, arB, stB, psMid, psAsp, bp, hpw0, hasp, -, hspMid⟩ := barParts_of_remap h
  obtain ⟨valsVal, fzOk, col, barPrem⟩ := prem vals ar1 res terms arB stB psMid psAsp bp hpw0 hasp
  obtain ⟨hpreB2, hovB2, -, -⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
  have gB2 : Grow (arB, stB) (ar2, st2) := ⟨hpreB2, hovB2⟩
  have faB : Facts arB := facts_back' (a := (arB, stB)) (b := (ar2, st2)) gB2 fa
  let fzNew : Nat → Option (BitVec 64) := fun x => if ar.nodes.val.length ≤ x then fz x else none
  have fzNewOk : ∀ x w, fzNew x = some w → ar.nodes.val.length ≤ x ∧ x < ar1.nodes.val.length := by
    intro x w hx
    by_cases hge : ar.nodes.val.length ≤ x
    · simp only [fzNew, if_pos hge] at hx
      rcases fzOk x w hx with h1 | ⟨k, hk, -⟩
      · exact h1
      · have := (List.getElem?_eq_some_iff.mp hk).1
        simp only [wArena, List.length_map] at this; omega
    · simp only [fzNew, if_neg hge] at hx; cases hx
  obtain ⟨g01, fa1, nnv, termsRes, hfz, resNodes⟩ := barParts_grow bgc bp faB valsVal fzNew fzNewOk
  have fa0 : Facts ar := facts_back' (a := (ar, st)) (b := (ar1, st)) g01 fa1
  have c1 : CohAtP P Zn R hv cm ma vn (fun x => (fz x).or (pin x)) lits (ar1, st) := by
    by_cases hex : ∃ x w, fz x = some w ∧ x < ar.nodes.val.length
    · obtain ⟨x0, w0, hx0, hlt0⟩ := hex
      rcases fzOk x0 w0 hx0 with h1 | ⟨k0, hfr0, hns0, -, hnoc0, hnl0, hnhw0, hntw0, hncs0, huniq0⟩
      · omega
      have c0 := FinishBarrierWalk.cohAtP_repin_fresh (w := w0) hP R c hfr0 fa0.2.1 hns0 hnoc0 hnl0 hnhw0 hntw0 hncs0
      have cg := FinishBarrierWalk.cohAtP_grow_pin hP R c0 g01 fa1 nnv fzNew hfz
      have heq : (fun x => (Function.update pin x0 (some w0) x).or (fzNew x)) =
          (fun x => (fz x).or (pin x)) := by
        funext x
        by_cases hge : ar.nodes.val.length ≤ x
        · have hne : x ≠ x0 := by omega
          simp [fzNew, hge, hne]
          cases hp : pin x with
          | none => simp
          | some wp =>
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pn, -⟩ := c
            have hltp : x < ar.nodes.val.length := (pn x wp hp).1
            exact absurd hltp (Nat.not_lt.mpr hge)
        · by_cases hxx : x = x0
          · subst hxx; simp [fzNew, hge, hx0]
          · have hfx : fz x = none := by
              cases hfx' : fz x with
              | none => rfl
              | some wx => exact absurd (huniq0 x wx hfx' (Nat.lt_of_not_ge hge)) hxx
            simp [fzNew, hge, hxx, hfx]
      rwa [heq] at cg
    · have heq : (fun x => (pin x).or (fzNew x)) = (fun x => (fz x).or (pin x)) := by
        funext x
        by_cases hge : ar.nodes.val.length ≤ x
        · simp only [fzNew, ite_eq_left hge]
          cases hp : pin x with
          | none => simp
          | some wp =>
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pn, -⟩ := c
            have hltp : x < ar.nodes.val.length := (pn x wp hp).1
            exact absurd hltp (Nat.not_lt.mpr hge)
        · have hfx : fz x = none := by
            cases hfx' : fz x with
            | none => rfl
            | some wx => exact absurd ⟨x, wx, hfx', Nat.lt_of_not_ge hge⟩ hex
          simp [fzNew, hge, hfx]
      have cg := FinishBarrierWalk.cohAtP_grow_pin hP R c g01 fa1 nnv fzNew hfz
      rwa [heq] at cg
  have nnv2 : NoNewVal (wArena ar1) (wArena arB) :=
    (nnvR.right (by simpa [wArena] using g01.1.length_le)).left
      (BeamcProofs.CertCheck.Coh.wArena_prefix hpreB2)
  obtain ⟨st1, hf, cs, rfl⟩ := bp.2.2.2.1
  obtain ⟨gcPrem, pok, siaB, hcur⟩ := barPrem st1 hf ⟨cs, rfl⟩
  have sia1 : InArena (arB, st1) := by
    refine ⟨siaB.1, siaB.2.1, siaB.2.2.1, siaB.2.2.2.1, ?_⟩
    obtain ⟨stp, ws, cc, arA, stA, st2', vt, st3, run⟩ :=
      FinishBarrierRun.finish_barrier_spec1 hf
        (fun _ c _ _ _ _ hg => BarrierSorted.barrierGc_sorted R hg c1.1.1)
    obtain ⟨hstp, hg, hst2, -, wi, ⟨_, _, est'⟩, -⟩ := run
    obtain ⟨op, imm, args, roots, sv, hk, hsv, hgb⟩ :=
      FinishBarrierCollect.barrierGc_c hg (col stp hstp)
    obtain ⟨arM, stM, out⟩ := FinishBarrierCollect.gcBoundary_some (lits := lits) R hgb
    obtain ⟨vv, T, G, Z, Mv, Pa, C, hstA, -, ch, -, -, -, g12, -, -, -, -, -, hC, -⟩ := out
    obtain ⟨Tnk, -, -, hne⟩ := hst2
    rcases FinishBarrier.new_epoch_eq hne with ⟨_, _, _, _, est2⟩
    obtain ⟨fg2, est3, -⟩ := wi
    have hcs1 : st1.ctx_slots = C := by
      rw [est', est3, est2, hstA]
    have hrbB := BeamcProofs.CertCheck.Walk.regionBelow_mono ch.1 c1.2.2.1
    intro b hb
    rw [hcs1] at hb
    exact Nat.lt_of_lt_of_le (hrbB.2.2 b (hC b hb).1) (g12.1.trans fg2.1).length_le
  have c' := BarrierSorted.cohAtP_finishBarrier_c'_keepPend hP hP' R R' hf c1 faB nnv2 sia1 col
    resNodes termsRes K gcPrem pok pst hMv
  obtain ⟨ba, bm, _, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩ := c'
  have hc' : BeamcProofs.CertCheck.Coh.Coh Zn' R' arB { st1 with ctx_slots := cs } E ρ φ :=
    ⟨hc.pv, hc.fv,
      ⟨hc.hm.regs, hc.hm.flags, hc.hm.mem, hc.hm.facts, hc.hm.view⟩,
      hc.noOvf, hc.small, hc.mem8,
      ⟨hc.region.stack, hc.region.ctx, hc.region.alloc, hc.region.term, hcur cs rfl E ρ φ hc⟩,
      hc.memSpCtx⟩
  exact ⟨vals, ar1, res, terms, arB, { st1 with ctx_slots := cs }, psMid, psAsp, bp, hpw0, hspMid, hasp,
    ⟨ba, bm, siaB.2.2, lb, E, ρ, φ, hc', opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩⟩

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
    (prem : CPrem (Zn := Zn) (hv := hv) K R R' Zn' hv' ma vn pin fz lits ar seg st ps cur step ar2 st2 cur2
      (WalkEnv entryCsr sp ctx Y) (WalkEnv entryCsr' sp ctx Y))
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val) :
    ∃ arB stB psMid psAsp,
      psMid.src_proj_words.val = [] ∧
      certcheck_mach.path_check.apply_src_projs arB stB psMid step = ok (ar2, st2, psAsp) ∧
      CohAtW Zn' R' hv' cm ma vn (fun x => if K x then (fz x).or (pin x) else none) lits entryCsr' sp ctx Y
        (arB, stB) :=
  let ⟨_, _, _, _, arB, stB, psMid, psAsp, _, hpw0, _, hasp, hc⟩ :=
    cohAtP_event_barrier_c (frameStable_walkEnv entryCsr sp ctx Y)
      (frameStable_walkEnv entryCsr' sp ctx Y) bgc R R' h c fa sia nnvR fz K pst prem hMv
  ⟨arB, stB, psMid, psAsp, hpw0, hasp, hc⟩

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
    (pre : ar.nodes.val <+: ar1.nodes.val)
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
  rcases pp y (pend y k hk hn) with ⟨j', hj'⟩ | ⟨j, w, hj, hpw, hnp⟩
  · have := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hj'
    rw [hk] at this; cases this
  · obtain ⟨t, v, hvn, hr⟩ := retRepr y k j w hk hn hj hpw
    exact ⟨t, v, w, hvn, by simp [hnp], hr⟩

/-- **`resPin` from the pending pins** (BAR-RES-REPR): a pending result is pinned to the word `W` a place holds, when
the prophecy's word for it is that one (`pwRet`: what the call left there). -/
theorem resPin_pend {pw npin fz : Nat → Option (BitVec 64)} {psT : certcheck_mach.path_check.P}
    {ar : Arena} (pp : BeamcProofs.CertCheck.PendPin.PendPinned pw ar psT npin) {y : Nat} {W : BitVec 64}
    (hp : BeamcProofs.CertCheck.PendPin.Pend psT y)
    (nF : ∀ j, ar.nodes.val[y]? ≠ some (.Fresh j))
    (pwRet : ∀ k w, BeamcProofs.CertCheck.PendPin.ValAt ar y k → pw k = some w → W = w) :
    ((npin y).or (fz y)) = some W := by
  rcases pp y hp with ⟨j, hj⟩ | ⟨k, w, hk, hpw, hnp⟩
  · exact absurd hj (nF j)
  · rw [pwRet k w hk hpw]
    simp [hnp]

end BeamcProofs.CertCheck.EventBarrier
