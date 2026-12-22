import BeamcProofs.CertCheck.FinishBarrier

/-!
# The walk across a non-collecting barrier (P1, 12-17)

A barrier that does not collect moves no word: every old node keeps its value, so the valuation
after it is the extension `Ex` of the one before it over the arena `finish_barrier` grew (the
`Fresh` nodes its `NONE` writes made), with the reads after the barrier `R'`. What changes is the
machine side of the state:

* the new epoch's write list is empty and its entry memory is the path's prophecy
  (`MEMAT-PROPHECY`: `E.memAt = ma`, checked at the opening: `ma (ep + 1) = some R'.mem`);
* a register keeps its old node (the machine keeps its word, the barrier row's kept registers)
  or holds a result node (the composer pinned it to the word the call returns, `TERMCMP-OPERAND-
  WORDS`'s mechanism) or a `Fresh` the barrier made for a clobbered register (it gets the
  register's word after the barrier, `moveWord R'`);
* the flags are unknown.

`cohBar_ex` is the coherence step; `cohAt_finishBarrier_nc` wraps it into `CohAt`. The result
nodes' pins come from `cohAt_grow_pin`, applied where the results are made.
-/

namespace BeamcProofs.CertCheck.FinishBarrierWalk

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.Extend
open BeamcProofs.CertCheck.SegStep
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.LiveWalk (StateNodeF)

/-- A growth whose new nodes are all `Fresh` adds no value node (`NoNewVal`). -/
theorem nnvOfFresh {ar ar' : Arena} (_pre : ar.nodes.val <+: ar'.nodes.val)
    (newFresh : ∀ x, ar.nodes.val.length ≤ x → ∀ nd, ar'.nodes.val[x]? = some nd →
      ∃ k, nd = .Fresh k) :
    NoNewVal (wArena ar) (wArena ar') := fun i w hi hw => by
  have hi' : ar.nodes.val.length ≤ i := by simpa [wArena] using hi
  obtain ⟨nd, hnd⟩ : ∃ nd, ar'.nodes.val[i]? = some nd := by
    rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?] at hw
    cases h : ar'.nodes.val[i]? with
    | none => simp [h] at hw
    | some nd => exact ⟨nd, rfl⟩
  obtain ⟨k, rfl⟩ := newFresh i hi' nd hnd
  rw [wArena_plain hnd (by simp [decodeLeaf])] at hw
  cases hw
  first | rfl | simp [ofExtracted, isValueNode]

set_option maxHeartbeats 3000000 in
/-- **A non-collecting barrier keeps a coherent valuation**, with the extension `Ex` over the
grown arena as the new environment and the reads after the barrier. -/
theorem cohBar_ex (R R' : Reads) {ar ar' : Arena} {st st' : MState}
    {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    {Zn Zn' : BeamcProofs.CertCheck.Region.Zones}
    (hc : Coh Zn R ar st E ρ φ)
    (pre : ar.nodes.val <+: ar'.nodes.val)
    (newFresh : ∀ x, ar.nodes.val.length ≤ x → ∀ nd, ar'.nodes.val[x]? = some nd →
      ∃ k, nd = .Fresh k)
    (wf : Arena.WF (wArena ar')) (fu : FreshUnique (wArena ar')) (opq : OpqFree E)
    (noOvf : ar'.overflow = false) (small : ar'.nodes.val.length ≤ 4294967295)
    (bel : ∀ r x, RegHolds st' r x → x < ar'.nodes.val.length)
    (flags : st'.flags = ssa_sym.sym.NONE) (mem : st'.mem.val = [])
    (facts : st'.mem_facts.val = 0)
    (memOpen : E.memAt st'.epoch.val = some R'.mem)
    (regsOld : ∀ r y, RegHolds st' r y → y < ar.nodes.val.length → ρ y = R'.reg r)
    (freshOne : ∀ r r' y, RegHolds st' r y → RegHolds st' r' y → ar.nodes.val.length ≤ y → r = r')
    (region : BeamcProofs.CertCheck.Region.RegionFacts Zn'
      (Ex (wArena ar') ar.nodes.val.length E ρ φ (moveWord R' ar.nodes.val.length st')
        (fun _ => (none, none)))
      (ρx (wArena ar') ar.nodes.val.length E ρ φ (moveWord R' ar.nodes.val.length st')
        (fun _ => (none, none))) st') :
    Coh Zn' R' ar' st'
        (Ex (wArena ar') ar.nodes.val.length E ρ φ (moveWord R' ar.nodes.val.length st')
          (fun _ => (none, none)))
        (ρx (wArena ar') ar.nodes.val.length E ρ φ (moveWord R' ar.nodes.val.length st')
          (fun _ => (none, none)))
        (φx (wArena ar') ar.nodes.val.length E ρ φ (moveWord R' ar.nodes.val.length st')
          (fun _ => (none, none))) := by
  have preW : wArena ar <+: wArena ar' := wArena_prefix pre
  have hn0 : (wArena ar).length = ar.nodes.val.length := by simp [wArena]
  set n0 := ar.nodes.val.length with hn0def
  set fv := moveWord R' n0 st'
  set flv : Nat → FlagState := fun _ => (none, none)
  have pv' : PathVal (wArena ar') (Ex (wArena ar') n0 E ρ φ fv flv) (ρx (wArena ar') n0 E ρ φ fv flv) :=
    extend_pathVal wf fu opq preW hn0 hc.pv (nnvOfFresh pre newFresh |>.hnv hn0)
  have fv' : FlagsVal (wArena ar') (ρx (wArena ar') n0 E ρ φ fv flv) (φx (wArena ar') n0 E ρ φ fv flv) :=
    extend_flagsVal wf opq preW hn0 hc.fv
  have ρold : ∀ x, x < n0 → ρx (wArena ar') n0 E ρ φ fv flv x = ρ x := fun x hx => ρx_old hx
  have freshW : ∀ x k, n0 ≤ x → ar'.nodes.val[x]? = some (.Fresh k) →
      ρx (wArena ar') n0 E ρ φ fv flv x = fv x := by
    intro x k hx hk
    rw [ρx_new wf hx, wArena_plain hk (by simp [decodeLeaf])]
    rfl
  refine ⟨pv', fv', ⟨fun r x hx => ?_, fun hne => ?_, ?_, ?_⟩, noOvf, small, ?_, region⟩
  · by_cases hlt : x < n0
    · rw [ρold x hlt]; exact (regsOld r x hx hlt).symm
    · have hx0 : n0 ≤ x := by omega
      have hxl := bel r x hx
      obtain ⟨nd, hnd⟩ : ∃ nd, ar'.nodes.val[x]? = some nd :=
        ⟨_, List.getElem?_eq_getElem hxl⟩
      obtain ⟨k, rfl⟩ := newFresh x hx0 nd hnd
      rw [freshW x k hx0 hnd]
      have ex : ∃ r, RegHolds st' r x ∧ n0 ≤ x := ⟨r, hx, hx0⟩
      show _ = moveWord R' n0 st' x
      unfold moveWord
      rw [dif_pos ex]
      rw [freshOne r _ x hx (Classical.choose_spec ex).1 hx0]
  · exact absurd (by rw [flags, none_val]) hne
  · exact ⟨R'.mem, memOpen, by rw [mem]; rfl⟩
  · refine ⟨by rw [facts]; omega, fun M _ j _ hjf => ?_⟩
    rw [facts] at hjf; omega
  · intro x hx; rw [mem] at hx; cases hx

/-- **A non-collecting barrier's `barrier_gc_step`** carries nothing and moves nothing. -/
theorem barrierGc_nc {ar ar1 : Arena} {st st1 : MState} {kind : opt_verify.seg.StepKind}
    {ws : Slice SegWrite} {c : alloc.vec.Vec (U32 × U8 × U32)}
    (h : certcheck_mach.barrier_gc_step ar st kind ws = ok (some c, ar1, st1))
    (nc : ∀ op imm args roots, kind = .Barrier op imm args roots →
      certcheck_mach.barrier_collects op = ok false) :
    c.val = [] ∧ ar1 = ar ∧ st1 = st := by
  unfold certcheck_mach.barrier_gc_step at h
  cases kind with
  | Barrier op imm args roots =>
    obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    rw [nc op imm args roots rfl] at hb
    cases Result.ok_injective hb
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · have e := Result.ok_injective h
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨rfl, rfl, rfl⟩
    · have e := Result.ok_injective h
      simp at e
  | _ =>
    have e := Result.ok_injective h
    simp at e

variable {Zn : BeamcProofs.CertCheck.Region.Zones}
variable {hv : BeamcProofs.Sim.HeapView}
variable {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
variable {ma : Nat → Option BeamcProofs.Sim.Memory}
variable {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
variable {pin : Nat → Option (BitVec 64)}
variable {lits : certcheck_word.Lits}

set_option maxHeartbeats 3000000 in
/-- **Arena growth with the state fixed, the new nodes' words chosen**: the extension `Ex` with any
words `fv` for the new `Fresh` nodes (no state names them, so `HoldsM` reads only old nodes). -/
theorem cohGrow_fv (R : Reads) {ar ar' : Arena} {st : MState}
    {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (hc : Coh Zn R ar st E ρ φ) (ba : Below (ar, st)) (bm : BelowM (ar, st))
    (rb : BeamcProofs.CertCheck.Region.RegionBelow st ar.nodes.val.length)
    (pre : ar.nodes.val <+: ar'.nodes.val)
    (wf : Arena.WF (wArena ar')) (fu : FreshUnique (wArena ar')) (opq : OpqFree E)
    (noOvf : ar'.overflow = false) (small : ar'.nodes.val.length ≤ 4294967295)
    (nnv : NoNewVal (wArena ar) (wArena ar')) (fv : Nat → BitVec 64) :
    Coh Zn R ar' st
      (Ex (wArena ar') ar.nodes.val.length E ρ φ fv (fun _ => (none, none)))
      (ρx (wArena ar') ar.nodes.val.length E ρ φ fv (fun _ => (none, none)))
      (φx (wArena ar') ar.nodes.val.length E ρ φ fv (fun _ => (none, none))) := by
  have preW : wArena ar <+: wArena ar' := wArena_prefix pre
  have hn0 : (wArena ar).length = ar.nodes.val.length := by simp [wArena]
  set n0 := ar.nodes.val.length with hn0def
  set flv : Nat → FlagState := fun _ => (none, none)
  have pv' := extend_pathVal (φ := φ) (flv := flv) (fv := fv) wf fu opq preW hn0 hc.pv (nnv.hnv hn0)
  have fv' := extend_flagsVal (flv := flv) (fv := fv) wf opq preW hn0 hc.fv
  have ρold : ∀ x, x < n0 → ρx (wArena ar') n0 E ρ φ fv flv x = ρ x := fun x hx => ρx_old hx
  have φold : ∀ x, x < n0 → φx (wArena ar') n0 E ρ φ fv flv x = φ x := fun x hx => φx_old hx
  refine ⟨pv', fv', ⟨fun r x hx => ?_, fun hne => ?_, ?_, ?_⟩, noOvf, small, hc.mem8,
    hc.region.extend rfl rfl rb ρold (BeamcProofs.CertCheck.Region.RegionSame.refl st)⟩
  · rw [ρold x (ba.2.1 r x hx)]; exact hc.hm.regs r x hx
  · have hlt : st.flags.val < n0 := by
      rcases ba.2.2 with h0 | h0
      · exact absurd (by rw [h0, none_val]) hne
      · exact h0
    rw [φold _ hlt]; exact hc.hm.flags hne
  · obtain ⟨M, hM, hmem⟩ := hc.hm.mem
    exact ⟨M, hM, by
      rw [hmem]
      exact (applyWrites_congr _ M (fun e he => ⟨ρold _ (bm e he).1, ρold _ (bm e he).2⟩)).symm⟩
  · obtain ⟨hlen, hf⟩ := hc.hm.facts
    refine ⟨hlen, fun M hM j hj hjf => ?_⟩
    have bj := bm _ (List.getElem_mem hj)
    rw [ρold _ bj.1, ρold _ bj.2]
    exact hf M hM j hj hjf

set_option maxHeartbeats 3000000 in
/-- **Pinning new `Fresh` nodes at their creation** (the third source of pins, besides kept pins
and `Forced` words; Fable P1 on #1806 `82bb3418`). When the arena grows with the state fixed
(`tgt_event`'s result nodes, the src side's shared ones), the new `Fresh` nodes' words are free:
the composer gives them words `fz` (the words the barrier's call returns, taken from the run like
`cm` / `ma`) and pins them. -/
theorem cohAtP_grow_pin {P : WEnv → Prop} (hP : FrameStable P) (R : Reads) {ar ar' : Arena} {st : MState}
    (c : CohAtP P Zn R hv cm ma vn pin lits (ar, st)) (g : Grow (ar, st) (ar', st)) (fa : Facts ar')
    (nnv : NoNewVal (wArena ar) (wArena ar')) (fz : Nat → Option (BitVec 64))
    (hfz : ∀ x w, fz x = some w → ar.nodes.val.length ≤ x ∧
      ∃ k, ar'.nodes.val[x]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Fresh k)) :
    CohAtP P Zn R hv cm ma vn (fun x => (pin x).or (fz x)) lits (ar', st) := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩ := c
  obtain ⟨wf, fu, no, sm, -⟩ := fa
  have stp := BeamcProofs.CertCheck.Rebuild.step_of_grows (st := st) g
  have ss : SStep (ar, st) (ar', st) := sstep_same stp rfl
  obtain ⟨ba', -⟩ := ss.2 ba no
  set fv : Nat → BitVec 64 := fun x => (fz x).getD 0
  have hc' := cohGrow_fv R hc ba bm rb g.1 wf fu opq no sm nnv fv
  have ρold : ∀ x, x < ar.nodes.val.length →
      ρx (wArena ar') ar.nodes.val.length E ρ φ fv (fun _ => (none, none)) x = ρ x :=
    fun x hx => ρx_old hx
  have hl : ∀ i, E.live i →
      (Ex (wArena ar') ar.nodes.val.length E ρ φ fv (fun _ => (none, none))).live i :=
    fun i h => Or.inl h
  refine ⟨ba', belowM_mono stp bm, regionBelow_mono stp rb,
    fun p hp => lt_of_lt_of_le (lb p hp) g.1.length_le, _, _, _, hc', fun k a b hk => opq k a b hk,
    fun x hx => ((cv x hx).mono g).monoL hl, lt.extend lb ρold,
    fun p hp => ((ll p hp).mono g).monoL hl, vw,
    BeamcProofs.CertCheck.TermCmpCoh.cmpInv_extend wf (wArena_prefix g.1) (by simp [wArena]) ci,
    ecm, ema, evn, fun x w hx => ?_, hP _ _ FrameAgree.ex hp⟩
  change (pin x).or (fz x) = some w at hx
  cases hp : pin x with
  | some w0 =>
    rw [hp] at hx
    have hw : w0 = w := by simpa [Option.or] using hx
    subst hw
    obtain ⟨hl0, hw0⟩ := pn x w0 hp
    exact ⟨lt_of_lt_of_le hl0 g.1.length_le, (ρold x hl0).trans hw0⟩
  | none =>
    rw [hp] at hx
    obtain ⟨hx0, k, hk⟩ := hfz x w hx
    refine ⟨(List.getElem?_eq_some_iff.mp hk).1, ?_⟩
    rw [ρx_new wf hx0, wArena_plain hk (by simp [decodeLeaf])]
    show (fz x).getD 0 = w
    simp only [Option.or] at hx
    rw [hx]; rfl

/-- `cohAtP_grow_pin` at `True`. -/
theorem cohAt_grow_pin (R : Reads) {ar ar' : Arena} {st : MState}
    (c : CohAt Zn R hv cm ma vn pin lits (ar, st)) (g : Grow (ar, st) (ar', st)) (fa : Facts ar')
    (nnv : NoNewVal (wArena ar) (wArena ar')) (fz : Nat → Option (BitVec 64))
    (hfz : ∀ x w, fz x = some w → ar.nodes.val.length ≤ x ∧
      ∃ k, ar'.nodes.val[x]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Fresh k)) :
    CohAt Zn R hv cm ma vn (fun x => (pin x).or (fz x)) lits (ar', st) :=
  (cohAtP_grow_pin frameStable_true R c.toP g fa nnv fz hfz).toCohAt

/-- A lane representation survives a growing view. -/
theorem laneRepr_mono {h h' : BeamcProofs.Sim.HeapView} (le : h.Le h') {t : BeamcCore.Opt.ssa.ValType}
    {w : BitVec 64} {v : BeamcProofs.Spec.FullVal} (r : BeamcProofs.Sim.LaneRepr h t w v) :
    BeamcProofs.Sim.LaneRepr h' t w v := by
  cases t
  · exact BeamcProofs.Sim.FullRepr.mono le r
  all_goals exact r

/-- **Nodes made live, the view grown** (the paired results of a barrier, P1 12-18 on LV 04:30):
`Coh` stays true when the live set gains nodes `L` whose words represent their values in the new
view `h` (`live` is read only by `PathVal.value`), and the view grows. -/
theorem coh_relive {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads} {ar : Arena}
    {st : MState} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (c : Coh Zn R ar st E ρ φ) (L : Nat → Prop) {h : BeamcProofs.Sim.HeapView} (le : E.view.Le h)
    (hL : ∀ i, L i → ∃ t v, E.valNode i = some (t, v) ∧ BeamcProofs.Sim.LaneRepr h t (ρ i) v) :
    Coh Zn R ar st { E with live := fun i => E.live i ∨ L i, view := h } ρ φ := by
  obtain ⟨pv, fv, hm, no, sm, m8, rg⟩ := c
  have hv := pv.value
  refine ⟨?_, fv, ⟨hm.regs, hm.flags, hm.mem, hm.facts⟩, no, sm, m8, ?_⟩
  · cases pv
    constructor
    · rintro i (hl | hl) hn
      · obtain ⟨t, v, h1, h2⟩ := hv i hl hn
        exact ⟨t, v, h1, laneRepr_mono le h2⟩
      · exact hL i hl
    all_goals assumption
  · cases rg; constructor <;> assumption

/-- The paired results a barrier's new state names: old `Val` nodes held by a register or
appended as a term fact. -/
def PairedNamed (ar : Arena) (st' : MState) (terms : Slice U32) (y : Nat) : Prop :=
  y < ar.nodes.val.length ∧
    (∃ k, ar.nodes.val[y]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Val k)) ∧
    ((∃ r, RegHolds st' r y) ∨ ∃ t ∈ terms.val, t.val = y)

set_option maxHeartbeats 3000000 in
/-- **A non-collecting barrier keeps `CohAt`** (the checker's `finish_barrier`, accepted). Given:

* `nc`: the step is a barrier that does not collect;
* `memOpen` (`MEMAT-PROPHECY` at the opening): the prophecy's memory of the new epoch is the
  machine's after the barrier;
* `regsOld`: a register holding an old node either kept its node and its machine word (the row's
  kept registers) or holds a result node the composer pinned to the word the call returns: a
  `Fresh` (an unpaired result, `tgt_event`'s fresh shared node; `TERMCMP-OPERAND-WORDS`' pins) or,
  for a paired barrier, the `Val` node of the paired source value (`paired_results` /
  `pair_results`, `certcheck_mach.rs:4501-4521`, made at path start; the pin is the pairing fact,
  rule 6 / `ok_pair_exc`; LV 12-18 03:58);
* `freshOne`: a `Fresh` the barrier made is held by one register (`FINISH-BARRIER-FRESH-ONE`);
* `termsRes`: the term facts the barrier appends are its results, `Fresh` or (paired) `Val` nodes
  (`term_subset`, `:4580`);
* `pairRepr`: a paired `Val` result the new state names has, in the path's value layer `vn`
  (`CohAt`'s `E.valNode = vn`, lead 12-19 09:03: not any coherent environment's), a value its pin,
  the word the call returns, represents in the view after the barrier `hv'` (the pairing fact,
  rule 6 / `ok_pair_exc`; `BAR-TERMS-FRESH` / `BAR-RES-REPR`). Stated on `vn` and the pin, not on
  `E.valNode y` and `ρ y` for every coherent `E ρ`: a dead `Val` node's `valNode` and word are
  unconstrained there, which made the premise unsatisfiable. The barrier makes these nodes live: the paired `Val` was interned at path start,
  so after an earlier collection it is not live (`WEnv.live`), though its source value is defined
  from this barrier on (LV 04:30). The view after the barrier is `hv'`;
* `region` and `vle`: the new state's region facts and the view's growth (as at a write step).
  `region` is asked of the walk's own valuation only: it agrees with the pins and the value layer
  `vn`, covers the state, its view lies below the machine's, and `P` holds (EFF-ENV-FIXED (d)). -/
theorem cohAtP_finishBarrier_ncW {P : WEnv → Prop} (hP : FrameStable P) (R R' : Reads) {s : opt_verify.seg.Segment} {ar ar' : Arena}
    {st st' : MState} {step : U32} {results terms : Slice U32} {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur'))
    (c : CohAtP P Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts ar') (sia : InArena (ar', st'))
    (nc : ∀ stp, s.steps.val[step.val]? = some stp → ∀ op imm args roots,
      stp.kind = .Barrier op imm args roots → certcheck_mach.barrier_collects op = ok false)
    (memOpen : ma (st.epoch.val + 1) = some R'.mem)
    (regsOld : ∀ r y, RegHolds st' r y → y < ar.nodes.val.length →
      (RegHolds st r y ∧ R'.reg r = R.reg r) ∨
      (pin y = some (R'.reg r) ∧ ((∃ k, ar.nodes.val[y]? = some (.Fresh k)) ∨
        ∃ k, ar.nodes.val[y]? = some (.Val k))))
    (freshOne : ∀ r r' y, RegHolds st' r y → RegHolds st' r' y → ar.nodes.val.length ≤ y → r = r')
    (termsRes : ∀ t ∈ terms.val, (∃ k, ar.nodes.val[t.val]? = some (.Fresh k)) ∨
      ∃ k, ar.nodes.val[t.val]? = some (.Val k))
    {Zn' : BeamcProofs.CertCheck.Region.Zones} {hv' : BeamcProofs.Sim.HeapView}
    (region : ∀ E ρ φ, Coh Zn R ar st E ρ φ → Pinned pin ar.nodes.val.length ρ → E.valNode = vn →
      E.memAt = ma → BeamcProofs.CertCheck.LiveWalk.Cov E.live ar st → E.view.Le hv → P E →
      BeamcProofs.CertCheck.Region.RegionFacts Zn'
        (Ex (wArena ar') ar.nodes.val.length E ρ φ (moveWord R' ar.nodes.val.length st')
          (fun _ => (none, none)))
        (ρx (wArena ar') ar.nodes.val.length E ρ φ (moveWord R' ar.nodes.val.length st')
          (fun _ => (none, none))) st')
    (vle : hv.Le hv')
    (pairRepr : ∀ (y : Nat) k, ar.nodes.val[y]? = some (.Val k) →
      ((∃ r, RegHolds st' r y) ∨ ∃ t ∈ terms.val, t.val = y) →
      ∃ t v w, vn y = some (t, v) ∧ pin y = some w ∧ BeamcProofs.Sim.LaneRepr hv' t w v) :
    CohAtP P Zn' R' hv' cm ma vn pin lits (ar', st') := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩ := c
  obtain ⟨wf, fu, no, sm, -⟩ := fa
  have out := FinishBarrier.finish_barrier_spec h (fun stp c1 ar1 st1 ws hs hg => by
    obtain ⟨-, -, rfl⟩ := barrierGc_nc hg (nc stp hs)
    exact ba.1)
  obtain ⟨stp, ws, c1, ar1, st1, st2, v, st3, hstp, hg, hst2, hv, wi, ⟨v1, hv1, est'⟩, -, -⟩ := out
  obtain ⟨hc1, e1, e2⟩ := barrierGc_nc hg (nc stp hstp)
  subst ar1 st1
  obtain ⟨ie, ve, hie, -, est2⟩ := FinishBarrier.new_epoch_eq hst2
  obtain ⟨fg, est3, -, -, -, -⟩ := wi
  have pre : ar.nodes.val <+: ar'.nodes.val := fg.1
  have g : ar.nodes.val <+: ar'.nodes.val ∧ (ar.overflow = true → ar'.overflow = true) :=
    ⟨fg.1, fg.2.1⟩
  have newFresh := fg.2.2 no
  -- the new state's fields
  have hep : ie.val = st.epoch.val + 1 := by
    have := UScalar.add_equiv st.epoch 1#u32
    rw [hie] at this; simp at this; omega
  have rh : ∀ r y, RegHolds st' r y ↔ RegHolds st3 r y := by
    intro r y; rw [est']; rfl
  have fl' : st'.flags = ssa_sym.sym.NONE := by rw [est', est3]
  have mem' : st'.mem.val = [] := by rw [est', est3]; exact hc1
  have facts' : st'.mem_facts.val = 0 := by
    rw [est', est3]; show c1.val.length = 0; rw [hc1]; rfl
  have epoch' : st'.epoch.val = st.epoch.val + 1 := by rw [est', est3, est2]; exact hep
  have tags' : st'.tags = st.tags := by rw [est', est3, est2]
  have terms' : st'.terms.val = st.terms.val ++ terms.val := by
    rw [est', est3]; show v.val = _; rw [hv, est2]
  have er' : st'.epoch_regs.val = st'.regs.val := by rw [est']; exact hv1
  have regsO : ∀ r y, RegHolds st' r y → y < ar.nodes.val.length → ρ y = R'.reg r := by
    intro r y hy hl
    rcases regsOld r y hy hl with ⟨h0, hk⟩ | ⟨hp, -⟩
    · rw [hk]; exact (hc.hm.regs r y h0).symm
    · exact (pn y _ hp).2
  have hc' := cohBar_ex R R' hc pre newFresh wf fu opq no sm
    (fun r x hx => sia.1.2.1 r x hx) fl' mem' facts'
    (by rw [ema, epoch']; exact memOpen) regsO freshOne (region E ρ φ hc pn evn ema cv vw hp)
  have ρold : ∀ x, x < ar.nodes.val.length →
      ρx (wArena ar') ar.nodes.val.length E ρ φ (moveWord R' ar.nodes.val.length st')
        (fun _ => (none, none)) x = ρ x := fun x hx => ρx_old hx
  -- the paired results the new state names: made live here (`coh_relive`)
  have hl : ∀ i, E.live i → (fun i => (Ex (wArena ar') ar.nodes.val.length E ρ φ (moveWord R' ar.nodes.val.length st')
        (fun _ => (none, none))).live i ∨ PairedNamed ar st' terms i) i := fun i h => Or.inl (Or.inl h)
  have hc2 := coh_relive hc' (PairedNamed ar st' terms) (h := hv') (heapViewLe_trans vw vle)
    (fun y hy' => by
    obtain ⟨hy, ⟨k, hk⟩, hn⟩ := hy'
    obtain ⟨t, v, w, h1, hw, h2⟩ := pairRepr y k hk hn
    refine ⟨t, v, ?_, ?_⟩
    · show E.valNode y = _
      rw [evn]; exact h1
    · rw [ρold y hy, (pn y w hw).2]; exact h2)
  -- the cover: an old state node is covered as before; a `Fresh` covers itself; a paired `Val`
  -- is live now
  have liftAt : ∀ (x : Nat) (nd : BeamcCore.Opt.ssa_sym.sym.Node), ar.nodes.val[x]? = some nd →
      ar'.nodes.val[x]? = some nd := by
    intro x nd hk
    obtain ⟨t, ht⟩ := pre
    rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]; exact hk
  have freshAt : ∀ x : Nat, (∃ k, ar.nodes.val[x]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Fresh k)) →
      ∃ k, ar'.nodes.val[x]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Fresh k) := by
    rintro x ⟨k, hk⟩; exact ⟨k, liftAt x _ hk⟩
  have covOld : ∀ x, StateNodeF st x → BeamcProofs.CertCheck.LiveWalk.RL (fun i => (Ex (wArena ar') ar.nodes.val.length E ρ φ (moveWord R' ar.nodes.val.length st')
        (fun _ => (none, none))).live i ∨ PairedNamed ar st' terms i) ar' x :=
    fun x hx => ((cv x hx).mono g).monoL hl
  have covFresh : ∀ x : Nat, (∃ k, ar'.nodes.val[x]? = some (.Fresh k)) →
      BeamcProofs.CertCheck.LiveWalk.RL (fun i => (Ex (wArena ar') ar.nodes.val.length E ρ φ (moveWord R' ar.nodes.val.length st')
        (fun _ => (none, none))).live i ∨ PairedNamed ar st' terms i) ar' x := by
    rintro x ⟨k, hk⟩; exact BeamcProofs.CertCheck.LiveWalk.rl_fresh hk
  have covVal : ∀ (y : Nat) k, ar.nodes.val[y]? = some (.Val k) →
      ((∃ r, RegHolds st' r y) ∨ ∃ t ∈ terms.val, t.val = y) →
      BeamcProofs.CertCheck.LiveWalk.RL (fun i => (Ex (wArena ar') ar.nodes.val.length E ρ φ (moveWord R' ar.nodes.val.length st')
        (fun _ => (none, none))).live i ∨ PairedNamed ar st' terms i) ar' y :=
    fun y k hk hy => BeamcProofs.CertCheck.LiveWalk.rl_val (liftAt y _ hk)
      (Or.inr ⟨(List.getElem?_eq_some_iff.mp hk).1, ⟨k, hk⟩, hy⟩)
  have regCov : ∀ r x, RegHolds st' r x → BeamcProofs.CertCheck.LiveWalk.RL (fun i => (Ex (wArena ar') ar.nodes.val.length E ρ φ (moveWord R' ar.nodes.val.length st')
        (fun _ => (none, none))).live i ∨ PairedNamed ar st' terms i) ar' x := by
    intro r x hx
    by_cases hlt : x < ar.nodes.val.length
    · rcases regsOld r x hx hlt with ⟨h0, -⟩ | ⟨-, hf | ⟨k, hk⟩⟩
      · obtain ⟨e, he, -, rfl⟩ := h0
        exact covOld _ (.inl (.inl ⟨e, he, rfl⟩))
      · exact covFresh x (freshAt x hf)
      · exact covVal x k hk (.inl ⟨r, hx⟩)
    · have hxl := sia.1.2.1 r x hx
      obtain ⟨nd, hnd⟩ : ∃ nd, ar'.nodes.val[x]? = some nd := ⟨_, List.getElem?_eq_getElem hxl⟩
      obtain ⟨k, rfl⟩ := newFresh x (by omega) nd hnd
      exact covFresh x ⟨k, hnd⟩
  have cov' : BeamcProofs.CertCheck.LiveWalk.Cov (fun i => (Ex (wArena ar') ar.nodes.val.length E ρ φ (moveWord R' ar.nodes.val.length st')
        (fun _ => (none, none))).live i ∨ PairedNamed ar st' terms i) ar' st' := by
    intro x hx
    rcases hx with hx | ⟨hne, -⟩
    · rcases hx with ⟨e, he, rfl⟩ | ⟨e, he, -⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩
      · exact regCov e.1.val _ ⟨e, he, rfl, rfl⟩
      · rw [mem'] at he; cases he
      · rw [tags'] at he; exact covOld _ (.inl (.inr (.inr (.inl ⟨e, he, rfl⟩))))
      · have he' : e ∈ st'.regs.val := by rw [← er']; exact he
        exact regCov e.1.val _ ⟨e, he', rfl, rfl⟩
      · rw [terms'] at ht
        rcases List.mem_append.mp ht with ht | ht
        · exact covOld _ (.inl (.inr (.inr (.inr (.inr ⟨t, ht, rfl⟩)))))
        · rcases termsRes t ht with hf | ⟨k, hk⟩
          · exact covFresh _ (freshAt _ hf)
          · exact covVal _ k hk (.inr ⟨t, ht, rfl⟩)
    · exact absurd fl' hne
  exact ⟨sia.1, sia.2.1, sia.2.2, fun p hp => lt_of_lt_of_le (lb p hp) pre.length_le, _, _, _,
    hc2, fun k a b hk => opq k a b hk, cov', lt.extend lb ρold,
    fun p hp => ((ll p hp).mono g).monoL hl, ⟨fun _ _ h => h, fun _ bs h => ⟨bs, h, List.prefix_refl _⟩⟩,
    BeamcProofs.CertCheck.TermCmpCoh.cmpInv_extend wf (wArena_prefix pre) (by simp [wArena]) ci,
    ecm, ema, evn, pn.mono pre.length_le ρold,
    hP E _ ((FrameAgree.ex (A := wArena ar') (n0 := ar.nodes.val.length) (ρ := ρ) (φ := φ)
      (fv := moveWord R' ar.nodes.val.length st') (flv := fun _ => (none, none))).trans
      ⟨rfl, rfl, fun _ _ h => h, BeamcProofs.CertCheck.Extend.KeepsSyms.refl _⟩) hp⟩

/-- `cohAtP_finishBarrier_ncW` with `region` for every coherent environment (the older, stronger
premise; EFF-ENV-FIXED (d): `Coh` does not fix a paired result's word). No event of the walk uses it: every `Barrier` event
collects (`CutEndLabel.barrierEv_collects`). -/
theorem cohAtP_finishBarrier_nc {P : WEnv → Prop} (hP : FrameStable P) (R R' : Reads) {s : opt_verify.seg.Segment} {ar ar' : Arena}
    {st st' : MState} {step : U32} {results terms : Slice U32} {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur'))
    (c : CohAtP P Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts ar') (sia : InArena (ar', st'))
    (nc : ∀ stp, s.steps.val[step.val]? = some stp → ∀ op imm args roots,
      stp.kind = .Barrier op imm args roots → certcheck_mach.barrier_collects op = ok false)
    (memOpen : ma (st.epoch.val + 1) = some R'.mem)
    (regsOld : ∀ r y, RegHolds st' r y → y < ar.nodes.val.length →
      (RegHolds st r y ∧ R'.reg r = R.reg r) ∨
      (pin y = some (R'.reg r) ∧ ((∃ k, ar.nodes.val[y]? = some (.Fresh k)) ∨
        ∃ k, ar.nodes.val[y]? = some (.Val k))))
    (freshOne : ∀ r r' y, RegHolds st' r y → RegHolds st' r' y → ar.nodes.val.length ≤ y → r = r')
    (termsRes : ∀ t ∈ terms.val, (∃ k, ar.nodes.val[t.val]? = some (.Fresh k)) ∨
      ∃ k, ar.nodes.val[t.val]? = some (.Val k))
    {Zn' : BeamcProofs.CertCheck.Region.Zones} {hv' : BeamcProofs.Sim.HeapView}
    (region : ∀ E ρ φ, Coh Zn R ar st E ρ φ → E.memAt = ma →
      BeamcProofs.CertCheck.Region.RegionFacts Zn'
        (Ex (wArena ar') ar.nodes.val.length E ρ φ (moveWord R' ar.nodes.val.length st')
          (fun _ => (none, none)))
        (ρx (wArena ar') ar.nodes.val.length E ρ φ (moveWord R' ar.nodes.val.length st')
          (fun _ => (none, none))) st')
    (vle : hv.Le hv')
    (pairRepr : ∀ (y : Nat) k, ar.nodes.val[y]? = some (.Val k) →
      ((∃ r, RegHolds st' r y) ∨ ∃ t ∈ terms.val, t.val = y) →
      ∃ t v w, vn y = some (t, v) ∧ pin y = some w ∧ BeamcProofs.Sim.LaneRepr hv' t w v) :
    CohAtP P Zn' R' hv' cm ma vn pin lits (ar', st') :=
  cohAtP_finishBarrier_ncW hP R R' h c fa sia nc memOpen regsOld freshOne termsRes
    (fun E ρ φ hc _ _ hm _ _ _ => region E ρ φ hc hm) vle pairRepr

/-- `cohAtP_finishBarrier_nc` at `True`. -/
theorem cohAt_finishBarrier_nc (R R' : Reads) {s : opt_verify.seg.Segment} {ar ar' : Arena}
    {st st' : MState} {step : U32} {results terms : Slice U32} {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur'))
    (c : CohAt Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts ar') (sia : InArena (ar', st'))
    (nc : ∀ stp, s.steps.val[step.val]? = some stp → ∀ op imm args roots,
      stp.kind = .Barrier op imm args roots → certcheck_mach.barrier_collects op = ok false)
    (memOpen : ma (st.epoch.val + 1) = some R'.mem)
    (regsOld : ∀ r y, RegHolds st' r y → y < ar.nodes.val.length →
      (RegHolds st r y ∧ R'.reg r = R.reg r) ∨
      (pin y = some (R'.reg r) ∧ ((∃ k, ar.nodes.val[y]? = some (.Fresh k)) ∨
        ∃ k, ar.nodes.val[y]? = some (.Val k))))
    (freshOne : ∀ r r' y, RegHolds st' r y → RegHolds st' r' y → ar.nodes.val.length ≤ y → r = r')
    (termsRes : ∀ t ∈ terms.val, (∃ k, ar.nodes.val[t.val]? = some (.Fresh k)) ∨
      ∃ k, ar.nodes.val[t.val]? = some (.Val k))
    {Zn' : BeamcProofs.CertCheck.Region.Zones} {hv' : BeamcProofs.Sim.HeapView}
    (region : ∀ E ρ φ, Coh Zn R ar st E ρ φ → E.memAt = ma →
      BeamcProofs.CertCheck.Region.RegionFacts Zn'
        (Ex (wArena ar') ar.nodes.val.length E ρ φ (moveWord R' ar.nodes.val.length st')
          (fun _ => (none, none)))
        (ρx (wArena ar') ar.nodes.val.length E ρ φ (moveWord R' ar.nodes.val.length st')
          (fun _ => (none, none))) st')
    (vle : hv.Le hv')
    (pairRepr : ∀ (y : Nat) k, ar.nodes.val[y]? = some (.Val k) →
      ((∃ r, RegHolds st' r y) ∨ ∃ t ∈ terms.val, t.val = y) →
      ∃ t v w, vn y = some (t, v) ∧ pin y = some w ∧ BeamcProofs.Sim.LaneRepr hv' t w v) :
    CohAt Zn' R' hv' cm ma vn pin lits (ar', st') :=
  (cohAtP_finishBarrier_nc frameStable_true R R' h c.toP fa sia nc memOpen regsOld freshOne termsRes
    region vle pairRepr).toCohAt

end BeamcProofs.CertCheck.FinishBarrierWalk
