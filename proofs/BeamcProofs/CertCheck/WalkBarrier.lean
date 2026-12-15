import BeamcProofs.CertCheck.WalkGcStep

/-!
# A collecting barrier keeps `CohAt` (`cohAt_barrierState`, rule 6)

The state `finish_barrier` leaves after a collecting barrier (P1's `feat/p1-barrier-epoch`:
flags unknown after the call, the new epoch's `epoch_regs` taken after the results are bound,
every register — written or not — through `barrier_gc`'s keep-or-`Fresh` rule) has the shape of
`apply_gc`'s collected state `gcState`, with two differences:

* a register the barrier writes holds the barrier's result (a shared `Fresh` node), or a new
  `Fresh` (a clobber) — not a register of the base state; `reg_set` may add a register;
* the results are recorded as terms (`st.terms.push`), besides the held terms the filter kept.

`cohAt_gcState_gen` is `WalkGcStep.cohAt_gcState` with these two cases admitted: each final
register is a `RegOK` image of a base register or a new `Fresh`, each term a held base term or a
new `Fresh`. The proof is `cohAt_gcState`'s with the new `Fresh` cases (they are `Cls`, and the
register clause takes them through the machine's `fv`, as a freshened register).

What the call and its collection did on the machine is `GcMach` at the barrier's safepoint
(`roots`) with `kept` the registers the callee preserves (the ABI's callee-saved registers the
step does not write) — the machine premise of rule 6 (V2 / E2, `MachEv` at the call).

The unfolding of `finish_barrier`'s Aeneas code to `cohAt_gcState_gen`'s premises waits for the
integrated extraction (R3) that carries both `barrier_gc` and LV's Zones `Coh`.
-/

namespace BeamcProofs.CertCheck.WalkBarrier

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Extend (OpqFree NoNewVal)
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.Collect
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.ApplyGc (RegOK Keep Held Stable.down stable_leaf)
open BeamcProofs.CertCheck.ApplyGcMem
open BeamcProofs.CertCheck.ApplyGcSpec
open BeamcProofs.CertCheck.WalkGcStep
variable {Zn : BeamcProofs.CertCheck.Region.Zones}

variable {lits : certcheck_word.Lits}

/-- A new `Fresh` node of the collected arena. -/
def NewFreshNode (ar1 ar2 : Arena) (x : U32) : Prop :=
  ar1.nodes.val.length ≤ x.val ∧ ∃ k, ar2.nodes.val[x.val]? = some (.Fresh k)

theorem cls_newFresh {ar1 ar2 : Arena} {x : U32} (h : NewFreshNode ar1 ar2 x) : Cls ar1 ar2 x.val := by
  obtain ⟨-, k, hk⟩ := h
  exact .inr ⟨_, by rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hk]; rfl,
    .inr ⟨k, rfl⟩⟩

/-- A barrier result's node in the collected arena: a new `Fresh` (an unpaired barrier, a clobber)
or a value node (a paired barrier's `Val(dst)`, interned by `paired_results` before the walk). -/
def ResNode (ar1 ar2 : Arena) (x : U32) : Prop :=
  NewFreshNode ar1 ar2 x ∨ ∃ w, (wArena ar2)[x.val]? = some w ∧ isValueNode w = true

theorem cls_res {ar1 ar2 : Arena} {x : U32} (h : ResNode ar1 ar2 x) : Cls ar1 ar2 x.val := by
  rcases h with h | ⟨w, hw, hv⟩
  · exact cls_newFresh h
  · exact .inr ⟨w, hw, .inl hv⟩

set_option maxHeartbeats 3000000 in
/-- **`cohAt_gcState` with written registers and recorded results.** Each final register is the
`RegOK` image of a base register or a new `Fresh` (a barrier result or clobber); each term is a
held base term or a barrier result (`ResNode`: a new `Fresh`, or a paired barrier's value node,
whose word the machine premise `GcMach` gives through `rMoved` / `liveV`). -/
theorem cohAt_gcState_gen (R R' : Reads) {ar1 ar2 : Arena} {st1 : MState}
    {roots kept : Slice Loc} {carry : alloc.vec.Vec (U32 × U8 × U32)}
    {v : alloc.vec.Vec (U32 × U32)} {ep : U32} {er : alloc.vec.Vec (U32 × U32)}
    {T : alloc.vec.Vec U32} {G : alloc.vec.Vec (U32 × U64)} {Z : alloc.vec.Vec (U32 × I64)}
    (c : CohAt Zn R lits (ar1, st1)) (fa : Facts ar2) (w8 : Slots8 roots kept)
    (hcar : ∀ e ∈ carry.val, CarryOK R ar1 st1 roots kept e)
    (g12 : ar1.nodes.val <+: ar2.nodes.val ∧ (ar1.overflow = true → ar2.overflow = true) ∧
      (ar2.overflow = false → ∀ k, ar1.nodes.val.length ≤ k → ∀ nd, ar2.nodes.val[k]? = some nd →
        ∃ f, nd = .Fresh f))
    (hreg : ∀ e ∈ v.val, (∃ e0 ∈ st1.regs.val, RegOK ar1 ar2 roots kept true e0 e) ∨
      ResNode ar1 ar2 e.2)
    (hG : ∀ e ∈ G.val, e ∈ st1.tags.val ∧ Held ar2 v.val carry.val e.1)
    (hT : ∀ e ∈ T.val, (e ∈ st1.terms.val ∧ Held ar2 v.val carry.val e) ∨ ResNode ar1 ar2 e)
    (her : er.val = v.val)
    (sia : InArena (ar2, gcState st1 v carry ep er T G Z))
    {Zn' : BeamcProofs.CertCheck.Region.Zones}
    (mach : GcMach Zn Zn' R R' lits roots kept ar1 st1 ar2 (gcState st1 v carry ep er T G Z)) :
    CohAt Zn' R' lits (ar2, gcState st1 v carry ep er T G Z) := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll⟩ := c
  obtain ⟨wf, fu, no, sm⟩ := fa
  obtain ⟨pre, -, nf0⟩ := g12
  have nf := nf0 no
  obtain ⟨E0, fv, live', ag, opq0, hfv, hval, rKept, rImm, rMoved, liveV, memEnv, mem, region, kept',
    litsLive⟩ := mach E ρ φ hc opq
  set st' := gcState st1 v carry ep er T G Z
  have regCls : ∀ e ∈ v.val, Cls ar1 ar2 e.2.val := fun e he => by
    rcases hreg e he with ⟨e0, -, hok⟩ | hf
    · exact cls_reg pre wf nf hok no
    · exact cls_res hf
  have heldCls : ∀ x, Held ar2 v.val carry.val x → Cls ar1 ar2 x.val := by
    rintro x (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | hs)
    · exact regCls e he
    · exact (cls_carry pre (hcar e he)).2
    · exact cls_stable pre wf nf hs
  have nodeCls : ∀ x, StateNode st' x → Cls ar1 ar2 x := by
    rintro x (⟨e, he, rfl⟩ | ⟨e, he, rfl | rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact regCls e he
    · exact (cls_carry pre (hcar e he)).1
    · exact (cls_carry pre (hcar e he)).2
    · exact heldCls _ (hG e he).2
    · have he' : e ∈ v.val := by
        have : e ∈ er.val := he
        rwa [her] at this
      exact regCls e he'
    · rcases hT t ht with ⟨-, hh⟩ | hf
      · exact heldCls _ hh
      · exact cls_res hf
  -- the registers
  have regs : ∀ r x, RegHolds st' r x →
      (Stable (wArena ar1) x ∧ R'.reg r = R.reg r ∧ RegHolds st1 r x) ∨
      (R'.reg r = fv x ∧ ∃ w, (wArena ar2)[x]? = some w ∧
        (isValueNode w = true ∨ ∃ k, w = .Fresh k)) := by
    rintro r x ⟨e, he, rfl, rfl⟩
    rcases hreg e he with ⟨e0, he0, h1, ⟨h2, hk⟩ | hf⟩ | ⟨-, k, hk⟩ | ⟨w, hw, hv⟩
    · have hb : e0.2.val < ar1.nodes.val.length := ba.2.1 _ _ ⟨e0, he0, rfl, rfl⟩
      have hx : e.2.val < (wArena ar1).length := by rw [h2]; simpa [wArena] using hb
      have hold : RegHolds st1 e.1.val e.2.val := ⟨e0, he0, by rw [h1], by rw [h2]⟩
      rcases hk rfl with ⟨-, w, hw, hv⟩ | ⟨hr, cc, hcc, himm⟩ | ⟨hk, hs⟩
      · exact .inr ⟨rMoved e he ⟨w, hw, .inl hv⟩, w, hw, .inl hv⟩
      · have hcc1 : (wArena ar1)[e.2.val]? = some (.Imm cc) := by
          rw [← BeamcProofs.CertCheck.Extend.old_at (wArena_prefix pre) hx]; exact hcc
        exact .inl ⟨stable_leaf hcc1 rfl rfl rfl, rImm e he hr ⟨cc, hcc1, himm⟩, hold⟩
      · exact .inl ⟨Stable.down (wArena_prefix pre) wf hx hs, rKept e.1 hk, hold⟩
    · obtain ⟨-, k, hk⟩ := hf no
      have hw : (wArena ar2)[e.2.val]? = some (.Fresh k) := by
        rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hk]; rfl
      exact .inr ⟨rMoved e he ⟨_, hw, .inr ⟨k, rfl⟩⟩, _, hw, .inr ⟨k, rfl⟩⟩
    · have hw : (wArena ar2)[e.2.val]? = some (.Fresh k) := by
        rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hk]; rfl
      exact .inr ⟨rMoved e he ⟨_, hw, .inr ⟨k, rfl⟩⟩, _, hw, .inr ⟨k, rfl⟩⟩
    · exact .inr ⟨rMoved e he ⟨w, hw, .inl hv⟩, w, hw, .inl hv⟩
  -- the cover
  have live : ∀ x, BeamcProofs.CertCheck.LiveWalk.StateNodeF st' x → Stable (wArena ar1) x ∨
      ∃ w, (wArena ar2)[x]? = some w ∧ ((isValueNode w = true ∧ live' x) ∨ ∃ k, w = .Fresh k) := by
    rintro x (hx | ⟨hne, -⟩)
    · rcases nodeCls x hx with hs | ⟨w, hw, hv | hk⟩
      · exact .inl hs
      · exact .inr ⟨w, hw, .inl ⟨hv, liveV x hx w hw hv⟩⟩
      · exact .inr ⟨w, hw, .inr hk⟩
    · exact absurd rfl hne
  exact BeamcProofs.CertCheck.WalkGc.cohAt_collect hc pre wf fu no sm E0 ag opq0 fv live' hfv hval
    regs rfl memEnv (fun e he => ⟨carry8 w8 (hcar e he), mem e he⟩) region sia live lb lt kept'
    litsLive

/-- `cohAt_gcState` is the case with no written register and no recorded result. -/
example (R R' : Reads) {ar1 ar2 : Arena} {st1 : MState}
    {roots kept : Slice Loc} {carry : alloc.vec.Vec (U32 × U8 × U32)}
    {v : alloc.vec.Vec (U32 × U32)} {ep : U32} {er : alloc.vec.Vec (U32 × U32)}
    {T : alloc.vec.Vec U32} {G : alloc.vec.Vec (U32 × U64)} {Z : alloc.vec.Vec (U32 × I64)}
    (c : CohAt Zn R lits (ar1, st1)) (fa : Facts ar2) (w8 : Slots8 roots kept)
    (hcar : ∀ e ∈ carry.val, CarryOK R ar1 st1 roots kept e)
    (g12 : ar1.nodes.val <+: ar2.nodes.val ∧ (ar1.overflow = true → ar2.overflow = true) ∧
      (ar2.overflow = false → ∀ k, ar1.nodes.val.length ≤ k → ∀ nd, ar2.nodes.val[k]? = some nd →
        ∃ f, nd = .Fresh f))
    (hlen : v.val.length = st1.regs.val.length)
    (hreg : ∀ j (hj : j < st1.regs.val.length) (hj' : j < v.val.length),
      RegOK ar1 ar2 roots kept true st1.regs.val[j] v.val[j])
    (hG : ∀ e ∈ G.val, e ∈ st1.tags.val ∧ Held ar2 v.val carry.val e.1)
    (hT : ∀ e ∈ T.val, e ∈ st1.terms.val ∧ Held ar2 v.val carry.val e)
    (her : er.val = v.val)
    (sia : InArena (ar2, gcState st1 v carry ep er T G Z))
    {Zn' : BeamcProofs.CertCheck.Region.Zones}
    (mach : GcMach Zn Zn' R R' lits roots kept ar1 st1 ar2 (gcState st1 v carry ep er T G Z)) :
    CohAt Zn' R' lits (ar2, gcState st1 v carry ep er T G Z) :=
  cohAt_gcState_gen R R' c fa w8 hcar g12 (fun e he => .inl (regOK_of_mem hlen hreg he)) hG
    (fun e he => .inl (hT e he)) her sia mach

section pending

open BeamcProofs.CertCheck.Extend
open BeamcProofs.CertCheck.SegStep
open BeamcProofs.CertCheck.ApplyWrites

/-- **The live set of a move that interns value nodes ahead of their definition**: the old live
nodes and the new nodes that are not value nodes. A paired barrier's `Val(dst)` (interned by
`paired_results` before the target walk) names a value the barrier has not returned yet: no word
represents it before the barrier, so it is not live until the barrier's collection
(`cohAt_gcState_gen`, `ResNode`) binds it to the result register, where `GcMach` gives its word. -/
def PendL (A : WArena) (n0 : Nat) (E : WEnv) (i : Nat) : Prop :=
  (i < n0 ∧ E.live i) ∨ (n0 ≤ i ∧ ∀ w, A[i]? = some w → isValueNode w = false)

set_option maxHeartbeats 3000000 in
/-- **`cohMove_ex` without the new-value-node obligation**: with the live set `PendL`, a new
value node is not live, so no word has to represent it (`hnv` of `cohMove_ex` is vacuous). -/
theorem cohMove_pend (R : Reads) {ar ar' : Arena} {st st1 : MState}
    {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (hc : Coh Zn R ar st E ρ φ) (ba : Below (ar, st)) (bm : BelowM (ar, st))
    (rb : BeamcProofs.CertCheck.Region.RegionBelow st ar.nodes.val.length)
    (s01 : SStep (ar, st) (ar', st1))
    (wf : Arena.WF (wArena ar')) (fu : FreshUnique (wArena ar')) (opq : OpqFree E)
    (noOvf : ar'.overflow = false) (small : ar'.nodes.val.length ≤ 4294967295) :
    ∃ E' ρ' φ', Coh Zn R ar' st1 E' ρ' φ' ∧ OpqFree E' ∧ E'.memAt = E.memAt ∧
      (∀ x, x < ar.nodes.val.length → ρ' x = ρ x) ∧
      (∀ i, i < ar.nodes.val.length → (E'.live i ↔ E.live i)) ∧
      (∀ i, i < ar.nodes.val.length → E'.valNode i = E.valNode i) := by
  have af : AddsFresh (ar, st) (ar', st1) := (s01.2 ba noOvf).2
  have pre : ar.nodes.val <+: ar'.nodes.val := s01.1.1.1
  have preW : wArena ar <+: wArena ar' := wArena_prefix pre
  have hn0 : (wArena ar).length = ar.nodes.val.length := by simp [wArena]
  set n0 := ar.nodes.val.length with hn0def
  set fv := moveWord R n0 st1
  set flv := moveFlags R st st1
  set E' : WEnv := { Ex (wArena ar') n0 E ρ φ fv flv with live := PendL (wArena ar') n0 E }
  set ρ' := ρx (wArena ar') n0 E ρ φ fv flv
  set φ' := φx (wArena ar') n0 E ρ φ fv flv
  have pv' : PathVal (wArena ar') E' ρ' :=
    extend_pathVal_live (PendL (wArena ar') n0 E) wf fu opq preW hn0 hc.pv
      (fun i h hi => (h.resolve_right (by omega)).2)
      (fun i w hl hi hw hv => by
        rcases hl with ⟨hl, -⟩ | ⟨-, hnv⟩
        · omega
        · rw [hnv w hw] at hv; exact absurd hv (by decide))
  have fv' : FlagsVal (wArena ar') ρ' φ' := extend_flagsVal wf opq preW hn0 hc.fv
  have ρold : ∀ x, x < n0 → ρ' x = ρ x := fun x hx => ρx_old hx
  have φold : ∀ x, x < n0 → φ' x = φ x := fun x hx => φx_old hx
  have freshW : ∀ x k, n0 ≤ x → ar'.nodes.val[x]? = some (.Fresh k) → ρ' x = fv x := by
    intro x k hx hk
    show ρx (wArena ar') n0 E ρ φ fv flv x = fv x
    rw [ρx_new wf hx, wArena_plain hk (by simp [decodeLeaf])]
    rfl
  have freshF : ∀ x k, n0 ≤ x → ar'.nodes.val[x]? = some (.Fresh k) → φ' x = flv x := by
    intro x k hx hk
    show phiOf _ _ _ _ _ _ = _
    unfold phiOf
    rw [if_neg (by omega), wArena_plain hk (by simp [decodeLeaf])]
    rfl
  have memOld : ∀ M, applyWrites ρ' M st.mem.val = applyWrites ρ M st.mem.val :=
    fun M => applyWrites_congr _ M (fun e he => ⟨ρold _ (bm e he).1, ρold _ (bm e he).2⟩)
  have stmem : st1.mem = st.mem := s01.1.2.2.2.1
  have step_ : st1.epoch = st.epoch := s01.1.2.2.2.2.1
  have reg1 := hc.region.extend (E' := E') (ρ' := ρ') rfl rfl rb ρold s01.1.2.2.2.2.2
  refine ⟨E', ρ', φ', ⟨pv', fv', ⟨fun r x hx => ?_, fun hne => ?_, ?_⟩, noOvf, small, ?_, reg1⟩,
    fun k a b hk => opq k a b hk, rfl, ρold,
    fun i hi => ⟨fun h => (h.resolve_right (by omega)).2, fun h => .inl ⟨hi, h⟩⟩, fun i hi => ?_⟩
  · rcases af.1 r x hx with h0 | nf
    · rw [ρold x (ba.2.1 r x h0)]; exact hc.hm.regs r x h0
    · obtain ⟨hx0, k, hk⟩ := nf
      rw [freshW x k hx0 hk]
      have ex : ∃ r, RegHolds st1 r x ∧ n0 ≤ x := ⟨r, hx, hx0⟩
      show _ = moveWord R n0 st1 x
      unfold moveWord
      rw [dif_pos ex]
      have := af.2.1 r _ x hx (Classical.choose_spec ex).1 hx0
      rw [← this]
  · by_cases hf : st1.flags = st.flags
    · have hne' : st.flags.val ≠ 4294967295 := by rw [← hf]; exact hne
      have hlt : st.flags.val < n0 := by
        rcases ba.2.2 with h0 | h0
        · exact absurd (by rw [h0, none_val]) hne'
        · exact h0
      rw [hf, φold _ hlt]
      exact hc.hm.flags hne'
    · obtain ⟨-, hx0, k, hk⟩ := af.2.2 hf
      rw [freshF _ k hx0 hk]
      show R.flagState.Equiv (moveFlags R st st1 st1.flags.val)
      unfold moveFlags
      rw [if_pos ⟨hf, rfl⟩]
      exact fun c => rfl
  · obtain ⟨M, hM, hmem⟩ := hc.hm.mem
    refine ⟨M, by rw [step_]; exact hM, ?_⟩
    rw [hmem, stmem, memOld]
  · rw [stmem]; exact hc.mem8
  · simp [E', Ex, hi]

/-- A node reaching only `L` value nodes, below `n0`, reaches only `L'` value nodes in a
longer arena, for any `L'` that holds where `L` does below `n0`. -/
theorem rl_below {L L' : Nat → Prop} {ar ar' : Arena} {x n0 : Nat} (g : BeamcProofs.CertCheck.AddSound.Grows ar ar')
    (hx : x < n0) (hL : ∀ i, i < n0 → L i → L' i) (h : BeamcProofs.CertCheck.LiveWalk.RL L ar x) :
    BeamcProofs.CertCheck.LiveWalk.RL L' ar' x := fun T g' no sm wf y hy hv =>
  hL y (lt_of_le_of_lt (BeamcProofs.CertCheck.LiveStep.Reaches.le wf hy) hx)
    (h T (BeamcProofs.CertCheck.LiveWalk.grows_trans g g') no sm wf y hy hv)

/-- **`paired_results`' growth keeps `CohAt`** (the state fixed; no `NoNewVal`: the new `Val(dst)`
nodes stay out of the live set, `PendL`, so no word has to represent them). `hb`: the state names
only nodes of the arena (at the path's start: `ar.val` pushes and `start_loc`). -/
theorem cohAt_grow_pend (R : Reads) {ar ar' : Arena} {st : MState} (c : CohAt Zn R lits (ar, st))
    (g : Grow (ar, st) (ar', st)) (fa : Facts ar')
    (hb : ∀ x, BeamcProofs.CertCheck.LiveWalk.StateNodeF st x → x < ar.nodes.val.length) :
    CohAt Zn R lits (ar', st) := by
  have ss : SStep (ar, st) (ar', st) :=
    sstep_same (BeamcProofs.CertCheck.Rebuild.step_of_grows (st := st) g) rfl
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll⟩ := c
  obtain ⟨wf, fu, no, sm⟩ := fa
  obtain ⟨ba', -⟩ := ss.2 ba no
  obtain ⟨E', ρ', φ', hc', opq', -, ρold, hl, -⟩ := cohMove_pend R hc ba bm rb ss wf fu opq no sm
  exact ⟨ba', belowM_mono ss.1 bm, regionBelow_mono ss.1 rb,
    fun p hp => lt_of_lt_of_le (lb p hp) ss.1.1.1.length_le, E', ρ', φ', hc', opq',
    fun x hx => rl_below ss.1.1 (hb x hx) (fun i hi h => (hl i hi).2 h) (cv x hx),
    lt.extend lb ρold, fun p hp => rl_below ss.1.1 (lb p hp) (fun i hi h => (hl i hi).2 h) (ll p hp)⟩

end pending

end BeamcProofs.CertCheck.WalkBarrier
