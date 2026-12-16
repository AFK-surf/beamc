import BeamcProofs.CertCheck.ApplyGc
import BeamcProofs.CertCheck.Walk
import BeamcProofs.CertCheck.MemLeaf

/-!
# `apply_gc`'s memory roots (loop 0)

Loop 0 resolves each memory root / kept slot (`subst` of its address, `mem_read` of its word):
a `Chain` of moves that keep `CohAt` with the pre-collection reads, and while the checks pass every
carried word `(a, width, v)` has a GC-stable address and a value node or GC-stable word `v`.
-/

namespace BeamcProofs.CertCheck.ApplyGcMem

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.Collect (Stable)
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.ApplyGc (Stable.up isValue_of)
open BeamcProofs.CertCheck.GcStable (gc_stable_sound)
open BeamcProofs.CertCheck.AddSound (Grows grows_refl intern_grows imm_grows)
open BeamcProofs.CertCheck.Extend (NoNewVal)
variable {Zn : BeamcProofs.CertCheck.Region.Zones}
variable {hv : BeamcProofs.Sim.HeapView}

abbrev Loc := opt_verify.seg.Loc

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

variable {lits : certcheck_word.Lits}

/-- **A move with fresh bookkeeping keeps `CohAt`.** -/
theorem cohAt_sstep (R : Reads) {ar ar' : Arena} {st st' : MState}
    (ss : SStep (ar, st) (ar', st')) (c : CohAt Zn R hv lits (ar, st)) (fa : Facts ar')
    (nnv : NoNewVal (wArena ar) (wArena ar')) :
    CohAt Zn R hv lits (ar', st') := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw⟩ := c
  obtain ⟨wf, fu, no, sm⟩ := fa
  obtain ⟨ba', -⟩ := ss.2 ba no
  obtain ⟨E', ρ', φ', hc', opq', -, hvw, ρold, hl, -⟩ := cohMove R hc ba bm rb ss wf fu opq no sm nnv
  have cv' := BeamcProofs.CertCheck.LiveWalk.cov_sstep (fun _ => ba) ss cv
  exact ⟨ba', belowM_mono ss.1 bm, regionBelow_mono ss.1 rb,
    fun p hp => lt_of_lt_of_le (lb p hp) ss.1.1.1.length_le, E', ρ', φ', hc', opq', cv'.monoL hl,
    lt.extend lb ρold, fun p hp => ((ll p hp).mono ss.1.1).monoL hl, hvw ▸ vw⟩

/-- `mem_read` only interns. -/
theorem mem_read_grows {ar ar1 : Arena} {st : MState} {a : U32} {w : U8} {x : U32}
    (h : certcheck_mach.mem_read ar st a w = ok (x, ar1)) : Grows ar ar1 := by
  unfold certcheck_mach.mem_read at h
  obtain ⟨out, dn, -, h⟩ := BeamcProofs.CertCheck.Rebuild.bind2 h
  split at h
  · okc h; exact grows_refl _
  · obtain ⟨i1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨e, ar2, himm, h⟩ := BeamcProofs.CertCheck.Rebuild.bind2 h
    have g1 := imm_grows himm
    split at h
    · have g2 := intern_grows h
      exact ⟨g1.1.trans g2.1, fun h => g2.2 (g1.2 h)⟩
    · obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i3, -, h⟩ := (bind_eq_ok _ _ _).mp h
      have g2 := intern_grows h
      exact ⟨g1.1.trans g2.1, fun h => g2.2 (g1.2 h)⟩

theorem chain_grows (R : Reads) {ar ar1 : Arena} {st : MState} (g : Grows ar ar1) :
    Chain R lits (ar, st) (ar1, st) :=
  ⟨BeamcProofs.CertCheck.Rebuild.step_of_grows g, fun fa nnv {_ _} c =>
    cohAt_sstep R (sstep_same (BeamcProofs.CertCheck.Rebuild.step_of_grows g) rfl) c fa nnv⟩

/-- **Arena growth with the state fixed keeps `CohAt`** (`paired_results` and the like). -/
theorem cohAt_grow (R : Reads) {ar ar' : Arena} {st : MState} (c : CohAt Zn R hv lits (ar, st))
    (g : Grow (ar, st) (ar', st)) (fa : Facts ar') (nnv : NoNewVal (wArena ar) (wArena ar')) :
    CohAt Zn R hv lits (ar', st) :=
  (chain_grows (lits := lits) R (st := st) (ar := ar) (ar1 := ar') g).2 fa nnv c

/-- **The same with the environment named**: an extension of `E` that keeps the value nodes and
the CSR words `E` has on the old nodes (`Extend.Ex`). -/
theorem cohGrow_env (R : Reads) {ar ar' : Arena} {st : MState} {E : WEnv}
    {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (hc : Coh Zn R ar st E ρ φ)
    (opq : BeamcProofs.CertCheck.Extend.OpqFree E) (ia : InArena (ar, st)) (g : Grow (ar, st) (ar', st)) (fa : Facts ar')
    (hnv : ∀ i w, ar.nodes.val.length ≤ i → (wArena ar')[i]? = some w →
      BeamcProofs.SsaSym.W.isValueNode w = true →
      ∃ t v, E.valNode i = some (t, v) ∧
        BeamcProofs.Sim.LaneRepr E.view t (moveWord R ar.nodes.val.length st i) v) :
    ∃ E' ρ' φ', Coh Zn R ar' st E' ρ' φ' ∧ BeamcProofs.CertCheck.Extend.OpqFree E' ∧
      E'.memAt = E.memAt ∧ E'.view = E.view ∧
      (∀ x, x < ar.nodes.val.length → ρ' x = ρ x) ∧ (∀ i, E.live i → E'.live i) ∧
      (∀ i, i < ar.nodes.val.length → E'.valNode i = E.valNode i) ∧
      (∀ k v, E.csr k = some v → E'.csr k = some v) := by
  obtain ⟨wf, fu, no, sm⟩ := fa
  have ss : SStep (ar, st) (ar', st) :=
    sstep_same (BeamcProofs.CertCheck.Rebuild.step_of_grows (st := st) g) rfl
  obtain ⟨h1, h2, h3, h3v, h4, h5⟩ := cohMove_ex R hc ia.1 ia.2.1 ia.2.2 ss wf fu opq no sm hnv
  refine ⟨_, _, _, h1, h2, h3, h3v, h4, h5, fun i hi => ?_, fun k v hk => ?_⟩
  · simp [BeamcProofs.CertCheck.Extend.Ex, hi]
  · simp [BeamcProofs.CertCheck.Extend.Ex, hk]

/-- A carried word `(address, width, word)` at `(ar, st)` with the reads `R`: a GC-stable address;
8 bytes wide, the reads' memory holds the word at the address (every coherent valuation); a root
slot `Loc.Mem ad` of that width whose address node `ad` the carried address is (`Good`), holding
a value node, or such a `kept` slot holding a GC-stable word. -/
def CarryOK (R : Reads) (ar : Arena) (st : MState) (roots kept : Slice Loc)
    (e : U32 × U8 × U32) : Prop :=
  Stable (wArena ar) st.epoch.val e.1.val ∧
    (e.2.1 = 8#u8 → ∀ {Zn} E ρ φ, Coh Zn R ar st E ρ φ → R.mem.read64 (ρ e.1.val) = ρ e.2.2.val) ∧
    ((∃ ad, opt_verify.seg.Loc.Mem ad e.2.1 ∈ roots.val ∧ Good R ar st ad e.1 ∧
        ∃ w, (wArena ar)[e.2.2.val]? = some w ∧ BeamcProofs.SsaSym.W.isValueNode w = true) ∨
      (∃ ad, opt_verify.seg.Loc.Mem ad e.2.1 ∈ kept.val ∧ Good R ar st ad e.1 ∧
        Stable (wArena ar) st.epoch.val e.2.2.val))

theorem CarryOK.mono {R : Reads} {ar ar' : Arena} {st st' : MState} {roots kept : Slice Loc}
    {e : U32 × U8 × U32} (hs : Step (ar, st) (ar', st'))
    (h : CarryOK R ar st roots kept e) : CarryOK R ar' st' roots kept e := by
  have preW := wArena_prefix hs.1.1
  have hep : st'.epoch = st.epoch := hs.2.2.2.2.1
  have up : ∀ x, Stable (wArena ar) st.epoch.val x → Stable (wArena ar') st'.epoch.val x :=
    fun x h => by rw [hep]; exact Stable.up preW h
  obtain ⟨ha, hm8, ⟨ad, hm, hg, w, hw, hv⟩ | ⟨ad, hm, hg, hsv⟩⟩ := h
  · exact ⟨up _ ha, fun h8 {_} E ρ φ hc => hm8 h8 E ρ φ (Coh.back hs hc),
      .inl ⟨ad, hm, good_mono R ar st ar' st' ad e.1 hs hg, w,
        BeamcProofs.CertCheck.AddSound.prefix_getElem? preW hw, hv⟩⟩
  · exact ⟨up _ ha, fun h8 {_} E ρ φ hc => hm8 h8 E ρ φ (Coh.back hs hc),
      .inr ⟨ad, hm, good_mono R ar st ar' st' ad e.1 hs hg, up _ hsv⟩⟩

set_option maxHeartbeats 3000000 in
/-- **An 8-byte `mem_read`'s word is the reads' memory at the address.** -/
theorem mem_read_word (R : Reads) {ar ar1 : Arena} {st : MState} {a : U32} {wd : U8} {x1 : U32}
    (h : certcheck_mach.mem_read ar st a wd = ok (x1, ar1)) (hne : x1 ≠ ssa_sym.sym.NONE)
    (h8 : wd = 8#u8) :
    ∀ {Zn} E ρ φ, Coh Zn R ar1 st E ρ φ → R.mem.read64 (ρ a.val) = ρ x1.val := by
  intro _ E ρ φ hc
  have g := mem_read_grows h
  unfold certcheck_mach.mem_read at h
  obtain ⟨out, dn, hloop, h⟩ := BeamcProofs.CertCheck.Rebuild.bind2 h
  have hwd : wd.val = 1 ∨ wd.val = 2 ∨ wd.val = 4 ∨ wd.val = 8 := by subst h8; right; right; right; rfl
  obtain ⟨M, hM, hmem⟩ := hc.hm.mem
  have sem := BeamcProofs.CertCheck.MemReadSem.mem_read_sem_w
    (BeamcProofs.CertCheck.MemLeaf.addrVal_of_pathVal g.1 hc.pv)
    (BeamcProofs.CertCheck.Region.regionApart_of g.1 hc.pv
      (BeamcProofs.CertCheck.MemLeaf.addrVal_of_pathVal g.1 hc.pv) hc.region.apart) hloop hc.mem8 hwd M
  split at h
  · rename_i hdn
    okc h
    obtain ⟨-, hrd⟩ := sem.1 (by simpa using hdn) hne
    rw [hmem]; exact hrd
  · rename_i hdn
    obtain ⟨i1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨e, ar2, himm, h⟩ := BeamcProofs.CertCheck.Rebuild.bind2 h
    obtain ⟨-, -, hnode⟩ := BeamcProofs.CertCheck.ArenaFacts.intern_ok h
    have hx := BeamcProofs.CertCheck.PathValBridge.w_of (hnode hc.noOvf)
    simp only [ofExtractedLeaf, decodeLeaf, Option.getD, ofExtracted] at hx
    have hrd := sem.2 (by simpa using hdn)
    subst h8
    have e8 : ((8#u8 : U8) : Nat) = 8 := rfl
    rw [e8] at hrd
    rw [hmem, hc.pv.load x1.val a st.epoch M hx hM]
    exact hrd

/-- Where loop 0's location comes from: `roots` below its length, `kept` after. -/
theorem loc_origin {roots kept : Slice Loc} {i : Usize} {l : Loc}
    (h : (if i < Slice.len roots then Slice.index_usize roots i else do
      let i6 ← i - Slice.len roots
      Slice.index_usize kept i6) = ok l) :
    (i < Slice.len roots ∧ l ∈ roots.val) ∨ (¬ i < Slice.len roots ∧ l ∈ kept.val) := by
  split at h
  · rename_i hlt
    obtain ⟨hl, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ h
    exact .inl ⟨hlt, List.getElem_mem hl⟩
  · rename_i hge
    obtain ⟨i6, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hl, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ h
    exact .inr ⟨hge, List.getElem_mem hl⟩

/-- The word of one slot: pushed only as a value node or a GC-stable word. -/
theorem slot_spec {ar3 : Arena} {roots : Slice Loc} {i : Usize} {o : Bool} {a v1 : U32} {w : U8}
    {ep : U32} {carry v2 : alloc.vec.Vec (U32 × U8 × U32)} {b2 : Bool}
    (h : (if v1 = ssa_sym.sym.NONE then ok (false, carry) else do
      let b3 ← certcheck_mach.is_value_node ar3 v1
      if b3 then
        let ok3 ← if i ≥ Slice.len roots then do
            let b4 ← certcheck_mach.gc_stable ar3 v1 ep
            if b4 then ok o else ok false
          else ok o
        let carry2 ← alloc.vec.Vec.push carry (a, w, v1)
        ok (ok3, carry2)
      else if i ≥ Slice.len roots then
        let ok3 ← if i ≥ Slice.len roots then do
            let b4 ← certcheck_mach.gc_stable ar3 v1 ep
            if b4 then ok o else ok false
          else ok o
        let carry2 ← alloc.vec.Vec.push carry (a, w, v1)
        ok (ok3, carry2)
      else ok (o, carry)) = ok (b2, v2)) :
    (b2 = true → o = true) ∧ (b2 = true → v2.val = carry.val ∨
      (v2.val = carry.val ++ [(a, w, v1)] ∧ v1 ≠ ssa_sym.sym.NONE ∧
        ((¬ i ≥ Slice.len roots ∧
            ∃ x, (wArena ar3)[v1.val]? = some x ∧ BeamcProofs.SsaSym.W.isValueNode x = true) ∨
          (i ≥ Slice.len roots ∧ Stable (wArena ar3) ep.val v1.val)))) := by
  by_cases hv0 : v1 = ssa_sym.sym.NONE
  · rw [if_pos hv0] at h; okc h; simp
  rw [if_neg hv0] at h
  obtain ⟨b3, hb3, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · rename_i hv; subst hv
    obtain ⟨ok3, ho3, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c2, hc2, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    subst e1 e2
    by_cases hge : i ≥ Slice.len roots
    · rw [if_pos hge] at ho3
      obtain ⟨b4, hb4, ho3⟩ := (bind_eq_ok _ _ _).mp ho3
      cases b4
      · rw [if_neg (by simp)] at ho3
        have := Result.ok_injective ho3; subst this
        simp
      · rw [if_pos rfl] at ho3
        have := Result.ok_injective ho3; subst this
        exact ⟨id, fun _ => .inr ⟨push_ok _ _ _ hc2, hv0, .inr ⟨hge, gc_stable_sound hb4⟩⟩⟩
    · rw [if_neg hge] at ho3
      have := Result.ok_injective ho3; subst this
      exact ⟨id, fun _ => .inr ⟨push_ok _ _ _ hc2, hv0, .inl ⟨hge, isValue_of hb3⟩⟩⟩
  · by_cases hge : i ≥ Slice.len roots
    · rw [if_pos hge] at h
      obtain ⟨ok3, ho3, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨c2, hc2, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e1 e2
      try rw [if_pos hge] at ho3
      obtain ⟨b4, hb4, ho3⟩ := (bind_eq_ok _ _ _).mp ho3
      cases b4
      · rw [if_neg (by simp)] at ho3
        have := Result.ok_injective ho3; subst this
        simp
      · rw [if_pos rfl] at ho3
        have := Result.ok_injective ho3; subst this
        exact ⟨id, fun _ => .inr ⟨push_ok _ _ _ hc2, hv0, .inr ⟨hge, gc_stable_sound hb4⟩⟩⟩
    · rw [if_neg hge] at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e1 e2
      exact ⟨id, fun _ => .inl rfl⟩

/-- The loop invariant. -/
def Inv0 (R : Reads) (roots kept : Slice Loc) (a0 : Arena × MState) (s : Arena × MState × Bool ×
    alloc.vec.Vec (U32 × U8 × U32) × Usize) : Prop :=
  Chain R lits a0 (s.1, s.2.1) ∧
    (s.2.2.1 = true → ∀ e ∈ s.2.2.2.1.val, CarryOK R s.1 s.2.1 roots kept e)

set_option maxHeartbeats 3000000 in
theorem loop0_step (R : Reads) {roots kept : Slice Loc} {a0 : Arena × MState}
    (s s' : Arena × MState × Bool × alloc.vec.Vec (U32 × U8 × U32) × Usize)
    (inv : Inv0 (lits := lits) R roots kept a0 s)
    (step : certcheck_mach.apply_gc_loop0.body roots kept s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 =
      ok (cont s')) : Inv0 (lits := lits) R roots kept a0 s' := by
  obtain ⟨ar, st, o, carry, i⟩ := s
  obtain ⟨ch, hcar⟩ := inv
  dsimp only at ch hcar
  unfold certcheck_mach.apply_gc_loop0.body at step
  try dsimp only at step
  obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
  split at step
  case isFalse => okc step
  split at step
  case isFalse => okc step
  obtain ⟨l, hl, step⟩ := (bind_eq_ok _ _ _).mp step
  have orig := loc_origin hl
  obtain ⟨⟨arN, stN, oN, cN⟩, hm, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨i5, -, step⟩ := (bind_eq_ok _ _ _).mp step
  okc step
  cases l with
  | Reg _ =>
    try dsimp only at hm
    have e := Result.ok_injective hm
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    exact ⟨ch, hcar⟩
  | Flags =>
    try dsimp only at hm
    have e := Result.ok_injective hm
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    exact ⟨ch, hcar⟩
  | Mem addr width =>
    obtain ⟨⟨a, ar2, st2⟩, hs, hm⟩ := (bind_eq_ok _ _ _).mp hm
    change (if a = ssa_sym.sym.NONE then _ else _) = _ at hm
    have ch2 : Chain R lits a0 (ar2, st2) := chain_trans ch (chain_subst R hs)
    have s2 : Step (ar, st) (ar2, st2) := (chain_subst (lits := lits) R hs).1
    by_cases hane : a = ssa_sym.sym.NONE
    · rw [if_pos hane] at hm
      have e := Result.ok_injective hm
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      exact ⟨ch2, fun h => by cases h⟩
    rw [if_neg hane] at hm
    obtain ⟨b, hb, hm⟩ := (bind_eq_ok _ _ _).mp hm
    obtain ⟨⟨a1, b1, v⟩, hab, hm⟩ := (bind_eq_ok _ _ _).mp hm
    have e := Result.ok_injective hm
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    cases b
    · rw [if_neg (by simp)] at hab
      have e := Result.ok_injective hab
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨ch2, fun h => by cases h⟩
    · rw [if_pos rfl] at hab
      obtain ⟨⟨v1, ar3⟩, hr, hab⟩ := (bind_eq_ok _ _ _).mp hab
      obtain ⟨⟨b2, v2⟩, hbv, hab⟩ := (bind_eq_ok _ _ _).mp hab
      have e := Result.ok_injective hab
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have g3 := mem_read_grows hr
      obtain ⟨hoo, hcv⟩ := slot_spec hbv
      refine ⟨chain_trans ch2 (chain_grows R g3), fun ho e he => ?_⟩
      have s3 : Step (ar2, st2) (ar3, st2) := BeamcProofs.CertCheck.Rebuild.step_of_grows g3
      have s23 : Step (ar, st) (ar3, st2) := step_trans _ _ _ s2 s3
      rcases hcv ho with hc | ⟨hc, hv0, hv⟩
      · rw [hc] at he
        exact (hcar (hoo ho) e he).mono s23
      · rw [hc] at he
        simp only [List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact (hcar (hoo ho) e he).mono s23
        · have hg : Good R ar3 st2 addr a := good_mono R ar2 st2 ar3 st2 addr a s3
            ((BeamcProofs.CertCheck.Rebuild.subst_good R
              (BeamcProofs.CertCheck.MemLeaf.memLeafOK R) hs).2 hane)
          refine ⟨Stable.up (wArena_prefix g3.1) (gc_stable_sound hb),
            fun h8 => mem_read_word R hr hv0 h8, ?_⟩
          rcases hv with ⟨hnge, hv⟩ | ⟨hge, hv⟩
          · rcases orig with ⟨-, hm⟩ | ⟨hnlt, -⟩
            · exact .inl ⟨addr, hm, hg, hv⟩
            · exact absurd (not_lt.mp hnlt) hnge
          · rcases orig with ⟨hlt, -⟩ | ⟨-, hm⟩
            · exact absurd hlt (not_lt.mpr hge)
            · exact .inr ⟨addr, hm, hg, hv⟩

/-- **Loop 0's result**: a `Chain` from the start, and (checks passed) every carried word is
`CarryOK`. -/
theorem loop0_spec (R : Reads) {roots kept : Slice Loc} {ar ar1 : Arena} {st st1 : MState}
    {ok1 : Bool} {carry : alloc.vec.Vec (U32 × U8 × U32)}
    (h : certcheck_mach.apply_gc_loop0 ar st roots kept true
      (alloc.vec.Vec.new (U32 × U8 × U32)) 0#usize = ok (ar1, st1, ok1, carry)) :
    Chain R lits (ar, st) (ar1, st1) ∧
      (ok1 = true → ∀ e ∈ carry.val, CarryOK R ar1 st1 roots kept e) := by
  unfold certcheck_mach.apply_gc_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : Arena × MState × Bool × alloc.vec.Vec (U32 × U8 × U32) × Usize) =>
      certcheck_mach.apply_gc_loop0.body roots kept x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (Inv0 (lits := lits) R roots kept (ar, st))
    (fun (y : Arena × MState × Bool × alloc.vec.Vec (U32 × U8 × U32)) =>
      Chain R lits (ar, st) (y.1, y.2.1) ∧
        (y.2.2.1 = true → ∀ e ∈ y.2.2.2.val, CarryOK R y.1 y.2.1 roots kept e))
    (fun s s' inv step => loop0_step R s s' inv step) ?_ _ _ ⟨chain_refl R _, fun _ e he => by
      simp at he⟩ h
  rintro ⟨ar', st', o, c, i⟩ y ⟨ch, hc⟩ step
  unfold certcheck_mach.apply_gc_loop0.body at step
  try dsimp only at step ch hc
  obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
  split at step
  · split at step
    · obtain ⟨l, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · okc step; exact ⟨ch, hc⟩
  · okc step; exact ⟨ch, hc⟩

end BeamcProofs.CertCheck.ApplyGcMem
