import BeamcProofs.CertCheck.FinishBarrier

/-!
# Arena growth and pins at a barrier's results (P1, 12-17)

What the walk across a barrier (`FinishBarrierCollect`, `BarrierSorted`, `EventBarrier`) takes from
the arena's growth: the results' new nodes add no value node (`nnvOfFresh`), and growing the arena
with the state fixed keeps `CohAtP`, each new `Fresh` node pinned to a word the composer chooses
(`cohAtP_grow_pin`: the word the call returns).

Every barrier event of the walk collects: `next_event` treats `B_BIFCMP`, the one non-collecting
operation, in place (`BifCmpWalk`), so there is no theorem here for a non-collecting
`finish_barrier`.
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
    hc.region.extend rfl rfl rb ρold (BeamcProofs.CertCheck.Region.RegionSame.refl st),
    hc.memSpCtx.extend pre wf (fun x hx => (bm x hx).1) ρold⟩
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
  obtain ⟨pv, fv, hm, no, sm, m8, rg, msc⟩ := c
  have hv := pv.value
  refine ⟨?_, fv, ⟨hm.regs, hm.flags, hm.mem, hm.facts⟩, no, sm, m8, ?_, msc⟩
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


end BeamcProofs.CertCheck.FinishBarrierWalk
