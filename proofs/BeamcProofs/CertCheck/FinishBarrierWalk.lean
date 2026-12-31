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
variable {ma : BeamcProofs.SsaSym.W.Openings}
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
  refine ⟨pv', fv', ⟨fun r x hx => ?_, fun hne => ?_, ?_, ?_, hc.hm.view⟩, noOvf, small, hc.mem8,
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
    (hview : h = E.memAt.view st.epoch.val)
    (hL : ∀ i, L i → ∃ t v, E.valNode i = some (t, v) ∧ BeamcProofs.Sim.LaneRepr h t (ρ i) v) :
    Coh Zn R ar st { E with live := fun i => E.live i ∨ L i, view := h } ρ φ := by
  obtain ⟨pv, fv, hm, no, sm, m8, rg, msc⟩ := c
  have hv := pv.value
  refine ⟨?_, fv, ⟨hm.regs, hm.flags, hm.mem, hm.facts, hview⟩, no, sm, m8, ?_, msc⟩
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

/-- **Re-pinning an unreferenced `.Fresh` node already in `ar`** (e.g. the paired `flag` of a
branch-only `MapGetElements { fail: Some(_) }`): updates `ρ` at `x` and `E.fresh` at its key `k`
to `w` without affecting any live, state, literal, or pinned node. -/
theorem cohAtP_repin_fresh {P : WEnv → Prop} (hP : FrameStable P) (R : Reads) {ar : Arena} {st : MState}
    (c : CohAtP P Zn R hv cm ma vn pin lits (ar, st))
    {x : Nat} {k : U32} {w : BitVec 64}
    (hfr : (wArena ar)[x]? = some (.Fresh k))
    (fu : FreshUnique (wArena ar))
    (hns : ¬ BeamcProofs.CertCheck.Live.StateNode st x)
    (hnoc : ∀ (i : Nat) (nd : WNode), (wArena ar)[i]? = some nd → ∀ ch ∈ BeamcProofs.CertCheck.EvalStable.kidsW nd, ch.val ≠ x)
    (hnl : ∀ p ∈ lits.v.val, p.1.val ≠ x)
    (hnhw : ∀ b o sz, 0 < sz.val → BeamcProofs.CertCheck.Region.HeapWord b o sz st → b.val ≠ x)
    (hntw : ∀ b o sz, 0 < sz.val → BeamcProofs.CertCheck.Region.TermWord b o sz st → b.val ≠ x)
    (hncs : ∀ b ∈ st.ctx_slots.val, b.val ≠ x) :
    CohAtP P Zn R hv cm ma vn (Function.update pin x (some w)) lits (ar, st) := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩ := c
  let E' : WEnv := { E with fresh := Function.update E.fresh k.val (some w) }
  let ρ' : Nat → BitVec 64 := Function.update ρ x w
  have hne_val : ∀ {i : Nat} {nd : WNode}, (wArena ar)[i]? = some nd →
      isValueNode nd = true → i ≠ x := by
    rintro i nd hnd hv rfl
    rw [hfr] at hnd; cases hnd; simp [isValueNode] at hv
  have hne_k : ∀ {i : Nat} {k' : U32}, (wArena ar)[i]? = some (.Fresh k') → i ≠ x → k'.val ≠ k.val := by
    intro i k' hi hne heq
    have hk' : k' = k := UScalar.eq_of_val_eq heq
    subst hk'
    exact hne (fu i x k' hi hfr)
  have hne_imm : ∀ {i : Nat} {c0 : U64}, (wArena ar)[i]? = some (.Imm c0) → i ≠ x := by
    rintro i c0 hi rfl; rw [hfr] at hi; cases hi
  have hne_eq : ∀ {i : Nat} {nd : WNode}, (wArena ar)[i]? = some nd →
      (∀ kk, nd ≠ .Fresh kk) → i ≠ x := by
    rintro i nd hi hne rfl; rw [hfr] at hi; cases hi; exact hne k rfl
  have hρ_ne : ∀ {j : Nat}, j ≠ x → ρ' j = ρ j := fun h => Function.update_of_ne h _ _
  have hch : ∀ {i : Nat} {nd : WNode}, (wArena ar)[i]? = some nd →
      ∀ ch ∈ BeamcProofs.CertCheck.EvalStable.kidsW nd, ρ' (u ch) = ρ (u ch) := fun {i} {_} hi ch hmem =>
    hρ_ne (hnoc i _ hi ch hmem)
  have hρ_reg : ∀ r y, RegHolds st r y → ρ' y = ρ y := fun r y hr =>
    hρ_ne (fun he => hns (.inl ⟨_, hr.choose_spec.1, hr.choose_spec.2.2.trans he⟩))
  have haw : ∀ M (l : List (U32 × U8 × U32)), (∀ e ∈ l, e.1.val ≠ x ∧ e.2.2.val ≠ x) →
      applyWrites ρ' M l = applyWrites ρ M l := by
    intro M l
    induction l generalizing M with
    | nil => intro _; rfl
    | cons hd tl ih =>
      intro hall
      have h1 := hall hd (by simp)
      unfold applyWrites
      simp only [List.foldl_cons, ρ', Function.update_of_ne h1.1, Function.update_of_ne h1.2]
      exact ih _ fun e he => hall e (by simp [he])
  have hc' : Coh Zn R ar st E' ρ' φ := by
    refine ⟨?_, ?_, ?_, hc.noOvf, hc.small, hc.mem8, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hl hv
        obtain ⟨nd, hnd⟩ : ∃ nd, (wArena ar)[i]? = some nd := by
          cases h : (wArena ar)[i]? <;> simp_all
        have hvn : isValueNode nd = true := by simpa [hnd] using hv
        rw [hρ_ne (hne_val hnd hvn)]
        exact hc.pv.value i hl hv
      · intro i c0 hi
        rw [hρ_ne (hne_imm hi)]; exact hc.pv.imm i c0 hi
      · intro i k' hi
        by_cases hix : i = x
        · subst hix; rw [hfr] at hi; cases hi
          show Function.update E.fresh k.val (some w) k.val = some (Function.update ρ i w i)
          simp
        · show Function.update E.fresh k.val (some w) k'.val = some (Function.update ρ x w i)
          rw [Function.update_of_ne (hne_k hi hix), Function.update_of_ne hix]
          exact hc.pv.fresh i k' hi
      · intro i hi; rw [hρ_ne (hne_eq hi (by simp))]; exact hc.pv.spEntry i hi
      · intro i hi; rw [hρ_ne (hne_eq hi (by simp))]; exact hc.pv.ctx i hi
      · intro i k' hi; rw [hρ_ne (hne_eq hi (by simp))]; exact hc.pv.csr i k' hi
      · intro i c0 k' hi; rw [hρ_ne (hne_eq hi (by simp))]; exact hc.pv.callRet i c0 k' hi
      · intro i c0 hi; rw [hρ_ne (hne_eq hi (by simp))]; exact hc.pv.callExc i c0 hi
      · intro i n hi; rw [hρ_ne (hne_eq hi (by simp))]; exact hc.pv.literal i n hi
      · intro i n hi; rw [hρ_ne (hne_eq hi (by simp))]; exact hc.pv.xentry i n hi
      · intro i hi; rw [hρ_ne (hne_eq hi (by simp))]; exact hc.pv.xret i hi
      · intro i n hi; rw [hρ_ne (hne_eq hi (by simp))]; exact hc.pv.primDesc i n hi
      · intro i a b hi
        rw [hρ_ne (hne_eq hi (by simp)), hch hi a (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]),
          hch hi b (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
        exact hc.pv.add i a b hi
      · intro i a b hi
        rw [hρ_ne (hne_eq hi (by simp)), hch hi a (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]),
          hch hi b (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
        exact hc.pv.sub i a b hi
      · intro i a b hi
        rw [hρ_ne (hne_eq hi (by simp)), hch hi a (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]),
          hch hi b (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
        exact hc.pv.band i a b hi
      · intro i a b hi
        rw [hρ_ne (hne_eq hi (by simp)), hch hi a (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]),
          hch hi b (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
        exact hc.pv.bor i a b hi
      · intro i a b hi
        rw [hρ_ne (hne_eq hi (by simp)), hch hi a (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]),
          hch hi b (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
        exact hc.pv.bxor i a b hi
      · intro i a b hi
        rw [hρ_ne (hne_eq hi (by simp)), hch hi a (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]),
          hch hi b (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
        exact hc.pv.mul i a b hi
      · intro i s a k' op hi hs
        rw [hρ_ne (hne_eq hi (by simp)), hch hi a (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
        exact hc.pv.shift i s a k' op hi hs
      · intro i a e m hi hm
        rw [hρ_ne (hne_eq hi (by simp)), hch hi a (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
        exact hc.pv.load i a e m hi hm
      · intro i c0 a b cond r hi hc0 hr
        rw [hρ_ne (hne_eq hi (by simp))]
        rw [hch hi a (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]),
          hch hi b (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])] at hr
        exact hc.pv.setCC i c0 a b cond r hi hc0 hr
      · intro i k' a b w0 hi ho
        rw [hρ_ne (hne_eq hi (by simp))]
        rw [hch hi a (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]),
          hch hi b (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])] at ho
        exact hc.pv.opaqueOp i k' a b w0 hi ho
      · intro i k' a ei c0 m hi h1 h2 hei hm
        rw [hρ_ne (hne_eq hi (by simp)), hch hi a (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
        exact hc.pv.loadNarrow i k' a ei c0 m hi h1 h2 hei hm
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro fl p q hi
        rw [hch hi p (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]),
          hch hi q (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
        exact hc.fv.sub fl p q hi
      · intro fl p q hi
        rw [hch hi p (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]),
          hch hi q (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
        exact hc.fv.add fl p q hi
      · intro fl p q hi
        rw [hch hi p (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]),
          hch hi q (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
        exact hc.fv.mul fl p q hi
      · intro i k' ci0 fl c0 cond hi hk hci hle hcond
        rw [hρ_ne (hne_eq hi (by simp))]
        exact hc.fv.cond i k' ci0 fl c0 cond hi hk hci hle hcond
    · refine ⟨?_, hc.hm.flags, ?_, ⟨hc.hm.facts.1, ?_⟩, hc.hm.view⟩
      · intro r y hr; rw [hρ_reg r y hr]; exact hc.hm.regs r y hr
      · obtain ⟨M, hM, hr⟩ := hc.hm.mem
        refine ⟨M, hM, hr.trans (haw M st.mem.val fun e he => ⟨?_, ?_⟩).symm⟩
        · exact fun heq => hns (.inr (.inl ⟨e, he, .inl heq⟩))
        · exact fun heq => hns (.inr (.inl ⟨e, he, .inr heq⟩))
      · intro M hM j hj hlt
        have he := List.getElem_mem hj
        rw [hρ_ne (fun heq => hns (.inr (.inl ⟨_, he, .inl heq⟩))),
          hρ_ne (fun heq => hns (.inr (.inl ⟨_, he, .inr heq⟩)))]
        exact hc.hm.facts.2 M hM j hj hlt
    · refine ⟨hc.region.stack, hc.region.ctx, ?_, ?_, ?_⟩
      · intro b o sz hpos hhw
        rw [hρ_ne (hnhw b o sz hpos hhw)]; exact hc.region.alloc b o sz hpos hhw
      · intro b o sz hpos htw
        rw [hρ_ne (hntw b o sz hpos htw)]; exact hc.region.term b o sz hpos htw
      · intro b k' w' hw' hcr
        have hmem : b ∈ st.ctx_slots.val := by
          unfold certcheck_mach.cursor_region_of at hcr
          split at hcr
          · obtain ⟨b1, hb1, hcr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcr
            split at hcr
            · rename_i ht
              have hb1t : certcheck_mach.contains (alloc.vec.Vec.deref st.ctx_slots) b = ok true := by
                simpa [ht] using hb1
              simpa [BeamcProofs.Ssa.deref_val] using
                BeamcProofs.CertCheck.Region.contains_mem hb1t
            · exact absurd (Result.ok_injective hcr) (by simp [certcheck_mach.RG_NONE, certcheck_mach.RG_CURSOR])
          · exact absurd (Result.ok_injective hcr) (by simp [certcheck_mach.RG_NONE, certcheck_mach.RG_CURSOR])
        rw [hρ_ne (hncs b hmem)]; exact hc.region.cursor b k' w' hw' hcr
    · intro e b off0 he hbo hbc
      rw [hρ_ne (fun heq => hns (.inr (.inl ⟨e, he, .inl heq⟩)))]
      exact hc.memSpCtx e b off0 he hbo hbc
  refine ⟨ba, bm, rb, lb, E', ρ', φ, hc', opq, cv, ?_, ll, vw, ?_, ecm, ema, evn, ?_, ?_⟩
  · intro p hp
    unfold LitTrue
    rw [hρ_ne (hnl p hp)]; exact lt p hp
  · refine ⟨?_, ci.2⟩
    intro i k' a b e n x0 hi hk hx0 he hn
    rw [hρ_ne (hne_eq hi (by simp)),
      hch hi a (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]),
      hch hi b (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
    exact ci.1 i k' a b e n x0 hi hk hx0 he hn
  · intro y wy hy
    by_cases hyx : y = x
    · subst hyx
      simp only [Function.update_self, Option.some.injEq] at hy
      subst hy
      have hlt_x : y < (wArena ar).length := (List.getElem?_eq_some_iff.mp hfr).1
      simp only [wArena, List.length_map] at hlt_x
      exact ⟨hlt_x, by simp [ρ']⟩
    · simp only [Function.update_of_ne hyx] at hy
      obtain ⟨hlt, hw⟩ := pn y wy hy
      exact ⟨hlt, by rw [hρ_ne hyx]; exact hw⟩
  · exact hP E E' ⟨⟨rfl, rfl, fun _ _ h => h, BeamcProofs.CertCheck.Extend.KeepsSyms.refl E⟩,
      rfl, rfl, rfl, fun _ h => h⟩ hp

end BeamcProofs.CertCheck.FinishBarrierWalk
