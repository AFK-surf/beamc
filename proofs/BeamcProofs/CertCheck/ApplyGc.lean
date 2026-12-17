import BeamcProofs.CertCheck.GcStable
import BeamcProofs.CertCheck.SubstState
import BeamcProofs.CertCheck.LiveStep

/-!
# What `apply_gc` leaves (the checker side of a collection)

`apply_gc`'s register loop (loop 1): every register keeps its register id; its node is either
kept (a root holding a value node or an immediate, or a GC-stable word) or a new `Fresh`.
-/

namespace BeamcProofs.CertCheck.ApplyGc

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok add1_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.Collect
open BeamcProofs.CertCheck.GcStable (gc_stable_sound)

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena
abbrev MState := certcheck_mach.MState
abbrev Loc := opt_verify.seg.Loc

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

/-! ## Node facts -/

theorem isValue_of {ar : Arena} {x : U32} (h : certcheck_mach.is_value_node ar x = ok true) :
    ∃ w, (wArena ar)[x.val]? = some w ∧ isValueNode w = true := by
  unfold certcheck_mach.is_value_node at h
  obtain ⟨n, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn := BeamcProofs.CertCheck.ArenaFacts.get_ok hg
  cases n <;> (try simp at h) <;>
    exact ⟨_, BeamcProofs.CertCheck.Rebuild.w_plain hn rfl, rfl⟩

/-- A leaf without children that is neither a value node nor a read leaf is stable. -/
theorem stable_leaf {A : WArena} {ep x : Nat} {w : WNode} (hw : A[x]? = some w) (hk : kidsW w = [])
    (hv : isValueNode w = false) (hr : isReadLeaf w = false)
    (he : epOK ep w = true := by first | rfl | decide) : Stable A ep x := by
  intro y hy
  rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨c, ⟨w', hw', -, k, hk', -⟩, -⟩
  · exact ⟨w, hw, hv, hr, he⟩
  · rw [hw] at hw'; cases hw'; rw [hk] at hk'; cases hk'

theorem isImm_node {ar : Arena} {x : U32} (h : certcheck_mach.is_immediate_word ar x = ok true) :
    ∃ c, (wArena ar)[x.val]? = some (.Imm c) ∧ c &&& abi.TAG_PRIMARY_MASK = abi.TAG_PRIMARY_IMMED := by
  unfold certcheck_mach.is_immediate_word at h
  obtain ⟨n, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn := BeamcProofs.CertCheck.ArenaFacts.get_ok hg
  cases n with
  | Imm c =>
    refine ⟨c, BeamcProofs.CertCheck.Rebuild.w_plain hn rfl, ?_⟩
    simp only [lift, bind_ok] at h
    have := Result.ok_injective h
    simpa using this
  | _ => simp at h

theorem isImm_stable {ar : Arena} {ep : Nat} {x : U32}
    (h : certcheck_mach.is_immediate_word ar x = ok true) : Stable (wArena ar) ep x.val := by
  unfold certcheck_mach.is_immediate_word at h
  obtain ⟨n, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn := BeamcProofs.CertCheck.ArenaFacts.get_ok hg
  cases n with
  | Imm c => exact stable_leaf (BeamcProofs.CertCheck.Rebuild.w_plain hn rfl) rfl rfl rfl
  | _ => simp at h

/-- A node stable in a prefix is stable in the longer arena. -/
theorem Stable.up {A A' : WArena} (pre : A <+: A') {ep x : Nat} (h : Stable A ep x) :
    Stable A' ep x := by
  have reach : ∀ y, Reaches A' x y → Reaches A x y := by
    intro y hy
    induction hy with
    | refl => exact .refl
    | tail hr hk ih =>
      rename_i b c
      obtain ⟨w', hw', nv, k, hk, rfl⟩ := hk
      obtain ⟨w, hw, -, -, -⟩ := h b ih
      have e : w = w' := by
        have := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hw
        rw [this] at hw'; exact Option.some.inj hw'
      exact .tail ih ⟨w', e ▸ hw, nv, k, hk, rfl⟩
  intro y hy
  obtain ⟨w, hw, hv, hr, he⟩ := h y (reach y hy)
  exact ⟨w, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hw, hv, hr, he⟩

/-- A node stable in a longer well-formed arena is stable in a prefix that holds it. -/
theorem Stable.down {A A' : WArena} (pre : A <+: A') (wf : BeamcProofs.SsaSym.W.Arena.WF A')
    {ep x : Nat} (hx : x < A.length) (h : Stable A' ep x) : Stable A ep x := by
  intro y hy
  have hy' := Reaches.of_prefix pre hy
  have hyl : y < A.length := lt_of_le_of_lt (BeamcProofs.CertCheck.LiveStep.Reaches.le wf hy') hx
  obtain ⟨w, hw, hv, hr, he⟩ := h y hy'
  rw [BeamcProofs.CertCheck.Extend.old_at pre hyl] at hw
  exact ⟨w, hw, hv, hr, he⟩

/-! ## The register loop -/

/-- Why a register keeps its node (`apply_gc`'s rule, P1 (R)): a root holding a value node, a
root holding an immediate word, or a `kept` location holding a GC-stable word. -/
def Keep (ar : Arena) (ep : Nat) (roots kept : Slice Loc) (e : U32 × U32) : Prop :=
  (certcheck_mach.loc_in roots (.Reg e.1) = ok true ∧
    ∃ w, (wArena ar)[e.2.val]? = some w ∧ isValueNode w = true) ∨
  (certcheck_mach.loc_in roots (.Reg e.1) = ok true ∧
    ∃ c, (wArena ar)[e.2.val]? = some (.Imm c) ∧ c &&& abi.TAG_PRIMARY_MASK = abi.TAG_PRIMARY_IMMED) ∨
  (certcheck_mach.loc_in kept (.Reg e.1) = ok true ∧ Stable (wArena ar) ep e.2.val)

theorem Keep.mono {ar ar' : Arena} {ep : Nat} {roots kept : Slice Loc} {e : U32 × U32}
    (pre : ar.nodes.val <+: ar'.nodes.val) (h : Keep ar ep roots kept e) : Keep ar' ep roots kept e := by
  have preW := BeamcProofs.CertCheck.Coh.wArena_prefix pre
  rcases h with ⟨hl, w, hw, hv⟩ | ⟨hl, c, hc, hi⟩ | ⟨hl, hs⟩
  · exact .inl ⟨hl, w, BeamcProofs.CertCheck.AddSound.prefix_getElem? preW hw, hv⟩
  · exact .inr (.inl ⟨hl, c, BeamcProofs.CertCheck.AddSound.prefix_getElem? preW hc, hi⟩)
  · exact .inr (.inr ⟨hl, Stable.up preW hs⟩)

/-- One register after the loop: same id; its old node kept (with `Keep` when the check
passed), or a new `Fresh`. -/
def RegOK (ar1 ar : Arena) (ep : Nat) (roots kept : Slice Loc) (o : Bool) (e0 e : U32 × U32) : Prop :=
  e.1 = e0.1 ∧ ((e.2 = e0.2 ∧ (o = true → Keep ar ep roots kept e)) ∨
    (ar.overflow = false → ar1.nodes.val.length ≤ e.2.val ∧
      ∃ k, ar.nodes.val[e.2.val]? = some (.Fresh k)))

theorem RegOK.mono {ar1 ar ar' : Arena} {ep : Nat} {roots kept : Slice Loc} {o o' : Bool} {e0 e : U32 × U32}
    (pre : ar.nodes.val <+: ar'.nodes.val) (ov : ar.overflow = true → ar'.overflow = true)
    (oo : o' = true → o = true) (h : RegOK ar1 ar ep roots kept o e0 e) :
    RegOK ar1 ar' ep roots kept o' e0 e := by
  obtain ⟨h1, h2 | h2⟩ := h
  · exact ⟨h1, .inl ⟨h2.1, fun ho => (h2.2 (oo ho)).mono pre⟩⟩
  · refine ⟨h1, .inr fun hno => ?_⟩
    have hno' : ar.overflow = false := by
      cases hh : ar.overflow
      · rfl
      · rw [ov hh] at hno; cases hno
    obtain ⟨hle, k, hk⟩ := h2 hno'
    exact ⟨hle, k, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hk⟩

/-- The loop invariant. -/
def Inv1 (ar1 : Arena) (st1 : MState) (roots kept : Slice Loc) (o0 : Bool)
    (s : Arena × MState × Bool × Usize) : Prop :=
  (s.2.2.1 = true → o0 = true) ∧ (ar1.nodes.val <+: s.1.nodes.val ∧ (ar1.overflow = true → s.1.overflow = true) ∧
    (s.1.overflow = false → ∀ k, ar1.nodes.val.length ≤ k → ∀ nd, s.1.nodes.val[k]? = some nd → ∃ f, nd = .Fresh f)) ∧
  s.2.1 = { st1 with regs := s.2.1.regs } ∧
  s.2.1.regs.val.length = st1.regs.val.length ∧
  ∀ j (hj : j < st1.regs.val.length) (hj' : j < s.2.1.regs.val.length),
    (s.2.2.2.val ≤ j → s.2.1.regs.val[j] = st1.regs.val[j]) ∧
    (j < s.2.2.2.val → RegOK ar1 s.1 st1.epoch.val roots kept s.2.2.1 st1.regs.val[j] s.2.1.regs.val[j])

theorem vec_index_mut_ok' {α} {v : alloc.vec.Vec α} {i : Usize} {p : α × (α → alloc.vec.Vec α)}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok p) :
    ∃ hi : i.val < v.val.length, p.1 = v.val[i.val] ∧ ∀ y, (p.2 y).val = v.val.set i.val y := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨x, hx, h⟩ := (bind_eq_ok _ _ _).mp h
  have hx' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
    rw [alloc.vec.Vec.index_slice_index]; exact hx
  obtain ⟨hi, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx'
  refine ⟨hi, ?_, fun y => ?_⟩
  · rw [← Result.ok_injective h]
  · rw [← Result.ok_injective h]; simp

/-- The keep decision: a check that passes keeps `ok`; a kept register passes only with `Keep`. -/
theorem keep_spec {ar : Arena} {roots kept : Slice Loc} {i x ep : U32} {o b asr kp o2 : Bool}
    (hb : certcheck_mach.loc_in roots (.Reg i) = ok b)
    (hasr : (if b then (do
        let b1 ← certcheck_mach.is_value_node ar x
        if b1 then ok true else certcheck_mach.is_immediate_word ar x) else ok false) = ok asr)
    (ho2 : (if kp then (if asr then ok o else (do
        let b1 ← certcheck_mach.gc_stable ar x ep
        if b1 then ok o else ok false)) else ok o) = ok o2)
    (hkpd : (if asr then ok true else certcheck_mach.loc_in kept (.Reg i)) = ok kp) :
    (o2 = true → o = true) ∧ (kp = true → o2 = true → Keep ar ep.val roots kept (i, x)) := by
  have hroot : asr = true → Keep ar ep.val roots kept (i, x) := by
    intro ha
    split at hasr
    · rename_i hbt
      subst hbt
      obtain ⟨b1, hb1, hasr⟩ := (bind_eq_ok _ _ _).mp hasr
      split at hasr
      · rename_i h1; subst h1
        exact .inl ⟨hb, isValue_of hb1⟩
      · subst ha
        exact .inr (.inl ⟨hb, isImm_node hasr⟩)
    · okc hasr; cases ha
  by_cases hk : kp = true
  · subst hk
    by_cases ha : asr = true
    · rw [if_pos rfl, if_pos ha] at ho2
      okc ho2
      exact ⟨id, fun _ _ => hroot ha⟩
    · rw [if_pos rfl, if_neg ha] at ho2
      obtain ⟨b1, hb1, ho2⟩ := (bind_eq_ok _ _ _).mp ho2
      cases b1
      · rw [if_neg (by simp)] at ho2
        okc ho2
        exact ⟨by simp, by simp⟩
      · rw [if_pos rfl] at ho2
        okc ho2
        rw [if_neg ha] at hkpd
        exact ⟨id, fun _ _ => .inr (.inr ⟨hkpd, gc_stable_sound hb1⟩)⟩
  · rw [if_neg hk] at ho2
    okc ho2
    exact ⟨id, fun h => absurd h hk⟩

set_option maxHeartbeats 3000000 in
theorem loop1_step {roots kept : Slice Loc} {ar1 : Arena} {st1 : MState}
    {o0 : Bool} (s s' : Arena × MState × Bool × Usize) (inv : Inv1 ar1 st1 roots kept o0 s)
    (step : certcheck_mach.apply_gc_loop1.body roots kept s.1 s.2.1 s.2.2.1 s.2.2.2 =
      ok (cont s')) : Inv1 ar1 st1 roots kept o0 s' := by
  obtain ⟨ar, st, o, r⟩ := s
  obtain ⟨ho0, ⟨pre, ov, nf⟩, hst, hlen, hall⟩ := inv
  dsimp only at ho0 pre ov nf hst hlen hall
  unfold certcheck_mach.apply_gc_loop1.body at step
  try dsimp only at step
  split at step
  case isFalse => okc step
  rename_i hlt0
  have hlt : r.val < st.regs.val.length := by simpa [alloc.vec.Vec.len] using hlt0
  obtain ⟨⟨i1, i2⟩, hix, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨hix', hixe⟩ := vidx_ok _ _ _ hix
  obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨asr, hasr, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨kp, hkp, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨o2, ho2, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨⟨arN, v⟩, hv, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨r1, hr1, step⟩ := (bind_eq_ok _ _ _).mp step
  okc step
  have hr1' := add1_ok _ _ hr1
  obtain ⟨oo, keep⟩ := keep_spec hb hasr ho2 hkp
  have hrl : r.val < st1.regs.val.length := hlen ▸ hlt
  have e0 : st.regs.val[r.val] = st1.regs.val[r.val] := (hall r.val hrl hlt).1 le_rfl
  split at hv
  · -- kept
    rename_i hk
    okc hv
    refine ⟨fun h => ho0 (oo h), ⟨pre, ov, nf⟩, by rw [hst], hlen, fun j hj hj' => ⟨fun hle => ?_, fun hjl => ?_⟩⟩
    · have hle' : r1.val ≤ j := hle
      exact (hall j hj hj').1 (by omega)
    · dsimp only
      have hjl' : j < r1.val := hjl
      rw [hr1'] at hjl'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjl' with hj2 | rfl
      · exact (hall j hj hj').2 hj2 |>.mono List.prefix_rfl id oo
      · refine ⟨by rw [e0], .inl ⟨by rw [e0], fun ho => ?_⟩⟩
        rw [← hixe]
        have hep : st.epoch = st1.epoch := congrArg (·.epoch) hst
        rw [← hep]
        exact keep hk ho
  · -- a fresh node
    obtain ⟨⟨i3, arF⟩, hf, hv⟩ := (bind_eq_ok _ _ _).mp hv
    obtain ⟨⟨⟨i4, x4⟩, back⟩, hm, hv⟩ := (bind_eq_ok _ _ _).mp hv
    okc hv
    obtain ⟨hix2, hp1, hset⟩ := vec_index_mut_ok' hm
    dsimp only at hp1
    obtain ⟨fpre, fov, -⟩ := BeamcProofs.CertCheck.Rebuild.fresh_grow hf
    have hset' := hset (i4, i3)
    dsimp only at hset'
    have hvlen : (back (i4, i3)).val.length = st.regs.val.length := by rw [hset']; simp
    refine ⟨fun h => ho0 (oo h), ⟨pre.trans fpre, fun h => fov (ov h), fun hno k hk nd hnd => ?_⟩,
      by rw [hst], by rw [hvlen, hlen],
      fun j hj hj' => ⟨fun hle => ?_, fun hjl => ?_⟩⟩
    · have hno' : ar.overflow = false := by
        cases hh : ar.overflow
        · rfl
        · rw [fov hh] at hno; cases hno
      obtain ⟨-, hnodes⟩ := BeamcProofs.CertCheck.SubstState.fresh_node hf hno
      rw [hnodes] at hnd
      rcases lt_or_ge k ar.nodes.val.length with hlt | hge
      · rw [List.getElem?_append_left hlt] at hnd
        exact nf hno' k hk nd hnd
      · have hkl := (List.getElem?_eq_some_iff.mp hnd).1
        simp only [List.length_append, List.length_singleton] at hkl
        have hk' : k = ar.nodes.val.length := by omega
        subst hk'
        simp at hnd
        exact ⟨_, hnd.symm⟩
    · have hle' : r1.val ≤ j := hle
      have hjr : j ≠ r.val := by omega
      have hj'' : j < st.regs.val.length := by rw [← hvlen]; exact hj'
      simp only [hset', List.getElem_set_ne (Ne.symm hjr)]
      exact (hall j hj hj'').1 (by omega)
    · have hj'' : j < st.regs.val.length := by rw [← hvlen]; exact hj'
      have hjl' : j < r1.val := hjl
      rw [hr1'] at hjl'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjl' with hj2 | rfl
      · have hjr : j ≠ r.val := by omega
        simp only [hset', List.getElem_set_ne (Ne.symm hjr)]
        exact (hall j hj hj'').2 hj2 |>.mono fpre fov oo
      · simp only [hset', List.getElem_set_self]
        refine ⟨by show i4 = _; rw [← e0, ← hp1], .inr fun hno => ?_⟩
        obtain ⟨hid, hnodes⟩ := BeamcProofs.CertCheck.SubstState.fresh_node hf hno
        dsimp only
        refine ⟨by rw [hid]; exact pre.length_le, ?_⟩
        rw [hnodes, hid]; simp

/-- **The register loop's result.** -/
theorem loop1_spec {roots kept : Slice Loc} {ar1 : Arena} {st1 : MState}
    {ar2 : Arena} {v v1 : _} {i : U32} {v2 : _} {i1 i2 : I64} {v3 v4 v5 : _} {i3 i4 : U32}
    {i5 : I64} {ok1 ok2 : Bool}
    (h : certcheck_mach.apply_gc_loop1 ar1 st1 roots kept ok1 0#usize =
      ok (ar2, v, v1, i, v2, i1, i2, v3, v4, v5, i3, i4, i5, ok2)) :
    (ok2 = true → ok1 = true) ∧ (ar1.nodes.val <+: ar2.nodes.val ∧ (ar1.overflow = true → ar2.overflow = true) ∧
      (ar2.overflow = false → ∀ k, ar1.nodes.val.length ≤ k → ∀ nd, ar2.nodes.val[k]? = some nd →
        ∃ f, nd = .Fresh f)) ∧
    v1 = st1.mem ∧ i = st1.epoch ∧ v2 = st1.epoch_regs ∧ i1 = st1.stack_lo ∧
    i2 = st1.stack_hi ∧ v3 = st1.terms ∧ v4 = st1.tags ∧ v5 = st1.sizes ∧ i3 = st1.heap_reg ∧
    i4 = st1.heap0 ∧ i5 = st1.room ∧ v.val.length = st1.regs.val.length ∧
    ∀ j (hj : j < st1.regs.val.length) (hj' : j < v.val.length),
      RegOK ar1 ar2 st1.epoch.val roots kept ok2 st1.regs.val[j] v.val[j] := by
  unfold certcheck_mach.apply_gc_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : Arena × MState × Bool × Usize) =>
      certcheck_mach.apply_gc_loop1.body roots kept x.1 x.2.1 x.2.2.1 x.2.2.2) (Inv1 ar1 st1 roots kept ok1)
    (fun (y : Arena × (alloc.vec.Vec (U32 × U32)) × (alloc.vec.Vec (U32 × U8 × U32)) × U32 ×
        (alloc.vec.Vec (U32 × U32)) × I64 × I64 × (alloc.vec.Vec U32) ×
        (alloc.vec.Vec (U32 × U64)) × (alloc.vec.Vec (U32 × I64)) × U32 × U32 × I64 × Bool) =>
      (y.2.2.2.2.2.2.2.2.2.2.2.2.2 = true → ok1 = true) ∧ (ar1.nodes.val <+: y.1.nodes.val ∧ (ar1.overflow = true → y.1.overflow = true) ∧
        (y.1.overflow = false → ∀ k, ar1.nodes.val.length ≤ k → ∀ nd, y.1.nodes.val[k]? = some nd →
          ∃ f, nd = .Fresh f)) ∧
      y.2.2.1 = st1.mem ∧ y.2.2.2.1 = st1.epoch ∧ y.2.2.2.2.1 = st1.epoch_regs ∧
      y.2.2.2.2.2.1 = st1.stack_lo ∧ y.2.2.2.2.2.2.1 = st1.stack_hi ∧
      y.2.2.2.2.2.2.2.1 = st1.terms ∧ y.2.2.2.2.2.2.2.2.1 = st1.tags ∧
      y.2.2.2.2.2.2.2.2.2.1 = st1.sizes ∧ y.2.2.2.2.2.2.2.2.2.2.1 = st1.heap_reg ∧
      y.2.2.2.2.2.2.2.2.2.2.2.1 = st1.heap0 ∧ y.2.2.2.2.2.2.2.2.2.2.2.2.1 = st1.room ∧
      y.2.1.val.length = st1.regs.val.length ∧
      ∀ j (hj : j < st1.regs.val.length) (hj' : j < y.2.1.val.length),
        RegOK ar1 y.1 st1.epoch.val roots kept y.2.2.2.2.2.2.2.2.2.2.2.2.2 st1.regs.val[j] y.2.1.val[j])
    (fun s s' inv step => loop1_step s s' inv step) ?_ _ _ ?_ h
  · rintro ⟨ar, ⟨regs, fl, mem, ep, er, lo, hi, terms, tags, sizes, hreg, h0, room⟩, o, r⟩ y
      ⟨ho0, ⟨pre, ov, nf⟩, hst, hlen, hall⟩ step
    dsimp only at ho0 pre ov nf hst hlen hall step
    obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      certcheck_mach.MState.mk.inj hst
    unfold certcheck_mach.apply_gc_loop1.body at step
    try dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · rename_i hge0
      okc step
      have hge : regs.val.length ≤ r.val := by
        have : ¬ r.val < regs.val.length := by simpa [alloc.vec.Vec.len] using hge0
        omega
      refine ⟨ho0, ⟨pre, ov, nf⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlen,
        fun j hj hj' => (hall j hj hj').2 (by omega)⟩
  · refine ⟨id, ⟨List.prefix_rfl, id, fun _ k hk nd hnd => ?_⟩, rfl, rfl, fun j hj hj' => ⟨fun _ => rfl, fun h => ?_⟩⟩
    · dsimp only at hnd
      have := (List.getElem?_eq_some_iff.mp hnd).1
      omega
    · simp at h

/-! ## Which facts survive (`gc_filter_facts`) -/

/-- A node the collection keeps: held by a register, by a carried word, or GC-stable. -/
def Held (ar : Arena) (ep : Nat) (regs : List (U32 × U32)) (carry : List (U32 × U8 × U32))
    (x : U32) : Prop :=
  (∃ e ∈ regs, e.2 = x) ∨ (∃ c ∈ carry, c.2.2 = x) ∨ Stable (wArena ar) ep x.val

theorem keeps_loop0 {st : MState} {x : U32} {held : Bool} {r : Usize} {out : Bool}
    (h : certcheck_mach.gc_keeps_node_loop0 st x held r = ok out)
    (hh : held = true → ∃ e ∈ st.regs.val, e.2 = x) :
    out = true → ∃ e ∈ st.regs.val, e.2 = x := by
  unfold certcheck_mach.gc_keeps_node_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : Bool × Usize) => certcheck_mach.gc_keeps_node_loop0.body st x y.1 y.2)
    (fun (y : Bool × Usize) => y.1 = true → ∃ e ∈ st.regs.val, e.2 = x)
    (fun r => r = true → ∃ e ∈ st.regs.val, e.2 = x) ?_ ?_ _ _ hh h
  · rintro ⟨hd, rr⟩ y' inv step
    unfold certcheck_mach.gc_keeps_node_loop0.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨⟨a, b⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨h1, hh1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
      intro ht
      obtain ⟨hl, he⟩ := vidx_ok _ _ _ hb
      split at hh1
      · rename_i hbx
        exact ⟨_, List.getElem_mem hl, by rw [← he]; exact hbx⟩
      · okc hh1; exact inv ht
    · okc step
  · rintro ⟨hd, rr⟩ y' inv step
    unfold certcheck_mach.gc_keeps_node_loop0.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨⟨a, b⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨h1, hh1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · okc step; exact inv

theorem keeps_loop1 {carry : Slice (U32 × U8 × U32)} {x : U32} {held : Bool} {r : Usize}
    {out : Bool} {P : Prop}
    (h : certcheck_mach.gc_keeps_node_loop1 carry x held r = ok out)
    (hh : held = true → P ∨ ∃ c ∈ carry.val, c.2.2 = x) :
    out = true → P ∨ ∃ c ∈ carry.val, c.2.2 = x := by
  unfold certcheck_mach.gc_keeps_node_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : Bool × Usize) => certcheck_mach.gc_keeps_node_loop1.body carry x y.1 y.2)
    (fun (y : Bool × Usize) => y.1 = true → P ∨ ∃ c ∈ carry.val, c.2.2 = x)
    (fun r => r = true → P ∨ ∃ c ∈ carry.val, c.2.2 = x) ?_ ?_ _ _ hh h
  · rintro ⟨hd, rr⟩ y' inv step
    unfold certcheck_mach.gc_keeps_node_loop1.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨⟨a, b, c⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨h1, hh1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
      intro ht
      obtain ⟨hl, he⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hb
      split at hh1
      · rename_i hbx
        exact .inr ⟨_, List.getElem_mem hl, by rw [← he]; exact hbx⟩
      · okc hh1; exact inv ht
    · okc step
  · rintro ⟨hd, rr⟩ y' inv step
    unfold certcheck_mach.gc_keeps_node_loop1.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨⟨a, b, c⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨h1, hh1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · okc step; exact inv

/-- **`gc_keeps_node` accepts only held nodes.** -/
theorem keeps_spec {ar : Arena} {st : MState} {carry : Slice (U32 × U8 × U32)} {x ep : U32}
    (h : certcheck_mach.gc_keeps_node ar st carry x ep = ok true) :
    Held ar ep.val st.regs.val carry.val x := by
  unfold certcheck_mach.gc_keeps_node at h
  obtain ⟨h0, hh0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨h1, hh1, h⟩ := (bind_eq_ok _ _ _).mp h
  have k0 := keeps_loop0 hh0 (by simp)
  have k1 := keeps_loop1 (P := ∃ e ∈ st.regs.val, e.2 = x) hh1 (fun ht => .inl (k0 ht))
  split at h
  · rename_i ht
    rcases k1 ht with a | b
    · exact .inl a
    · exact .inr (.inl b)
  · exact .inr (.inr (gc_stable_sound h))

/-- The tag filter keeps only tags of held nodes, each one of the old tags. -/
theorem filter_tags {ar : Arena} {v : alloc.vec.Vec (U32 × U32)} {i : U32}
    {v1 : alloc.vec.Vec (U32 × U8 × U32)} {ep : U32} {v2 : alloc.vec.Vec (U32 × U32)}
    {i1 i2 : I64} {v3 : alloc.vec.Vec U32} {v4 : alloc.vec.Vec (U32 × U64)}
    {v5 : alloc.vec.Vec (U32 × I64)} {i3 i4 : U32} {i5 : I64} {carry : Slice (U32 × U8 × U32)}
    {ep1 : U32} {tags out : alloc.vec.Vec (U32 × U64)} {k : Usize}
    (h : certcheck_mach.gc_filter_facts_loop0 ar v i v1 ep v2 i1 i2 v3 v4 v5 i3 i4 i5 carry ep1
      tags k = ok out)
    (hi : ∀ e ∈ tags.val, e ∈ v4.val ∧ Held ar ep1.val v.val carry.val e.1) :
    ∀ e ∈ out.val, e ∈ v4.val ∧ Held ar ep1.val v.val carry.val e.1 := by
  unfold certcheck_mach.gc_filter_facts_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : alloc.vec.Vec (U32 × U64) × Usize) => certcheck_mach.gc_filter_facts_loop0.body ar v
      i v1 ep v2 i1 i2 v3 v4 v5 i3 i4 i5 carry ep1 y.1 y.2)
    (fun (y : alloc.vec.Vec (U32 × U64) × Usize) =>
      ∀ e ∈ y.1.val, e ∈ v4.val ∧ Held ar ep1.val v.val carry.val e.1)
    (fun r => ∀ e ∈ r.val, e ∈ v4.val ∧ Held ar ep1.val v.val carry.val e.1) ?_ ?_ _ _ hi h
  · rintro ⟨tg, kk⟩ y' inv step
    unfold certcheck_mach.gc_filter_facts_loop0.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨⟨a, b⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨kb, hkb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨t1, ht1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
      obtain ⟨hl, he⟩ := vidx_ok _ _ _ hb
      split at ht1
      · rename_i hkt
        subst hkt
        have hk := keeps_spec hkb
        rw [push_ok _ _ _ ht1]
        intro e he'
        simp only [List.mem_append, List.mem_singleton] at he'
        rcases he' with he' | rfl
        · exact inv e he'
        · exact ⟨by rw [he]; exact List.getElem_mem hl, hk⟩
      · okc ht1; exact inv
    · okc step
  · rintro ⟨tg, kk⟩ y' inv step
    unfold certcheck_mach.gc_filter_facts_loop0.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨⟨a, b⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨kb, hkb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨t1, ht1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · okc step; exact inv

/-- The size filter keeps only sizes of held nodes, each one of the old sizes. -/
theorem filter_sizes {ar : Arena} {v : alloc.vec.Vec (U32 × U32)} {i : U32}
    {v1 : alloc.vec.Vec (U32 × U8 × U32)} {ep : U32} {v2 : alloc.vec.Vec (U32 × U32)}
    {i1 i2 : I64} {v3 : alloc.vec.Vec U32} {v4 : alloc.vec.Vec (U32 × U64)}
    {v5 : alloc.vec.Vec (U32 × I64)} {i3 i4 : U32} {i5 : I64} {carry : Slice (U32 × U8 × U32)}
    {ep1 : U32} {tags out : alloc.vec.Vec (U32 × I64)} {k : Usize}
    (h : certcheck_mach.gc_filter_facts_loop2 ar v i v1 ep v2 i1 i2 v3 v4 v5 i3 i4 i5 carry ep1
      tags k = ok out)
    (hi : ∀ e ∈ tags.val, e ∈ v5.val ∧ Held ar ep1.val v.val carry.val e.1) :
    ∀ e ∈ out.val, e ∈ v5.val ∧ Held ar ep1.val v.val carry.val e.1 := by
  unfold certcheck_mach.gc_filter_facts_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : alloc.vec.Vec (U32 × I64) × Usize) => certcheck_mach.gc_filter_facts_loop2.body ar v
      i v1 ep v2 i1 i2 v3 v4 v5 i3 i4 i5 carry ep1 y.1 y.2)
    (fun (y : alloc.vec.Vec (U32 × I64) × Usize) =>
      ∀ e ∈ y.1.val, e ∈ v5.val ∧ Held ar ep1.val v.val carry.val e.1)
    (fun r => ∀ e ∈ r.val, e ∈ v5.val ∧ Held ar ep1.val v.val carry.val e.1) ?_ ?_ _ _ hi h
  · rintro ⟨tg, kk⟩ y' inv step
    unfold certcheck_mach.gc_filter_facts_loop2.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨⟨a, b⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨kb, hkb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨t1, ht1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
      obtain ⟨hl, he⟩ := vidx_ok _ _ _ hb
      split at ht1
      · rename_i hkt
        subst hkt
        have hk := keeps_spec hkb
        rw [push_ok _ _ _ ht1]
        intro e he'
        simp only [List.mem_append, List.mem_singleton] at he'
        rcases he' with he' | rfl
        · exact inv e he'
        · exact ⟨by rw [he]; exact List.getElem_mem hl, hk⟩
      · okc ht1; exact inv
    · okc step
  · rintro ⟨tg, kk⟩ y' inv step
    unfold certcheck_mach.gc_filter_facts_loop2.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨⟨a, b⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨kb, hkb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨t1, ht1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · okc step; exact inv

/-- The term filter keeps only held nodes, each one of the old terms. -/
theorem filter_terms {ar : Arena} {v : alloc.vec.Vec (U32 × U32)} {i : U32}
    {v1 : alloc.vec.Vec (U32 × U8 × U32)} {ep : U32} {v2 : alloc.vec.Vec (U32 × U32)}
    {i1 i2 : I64} {v3 : alloc.vec.Vec U32} {v4 : alloc.vec.Vec (U32 × U64)}
    {v5 : alloc.vec.Vec (U32 × I64)} {i3 i4 : U32} {i5 : I64} {carry : Slice (U32 × U8 × U32)}
    {ep1 : U32} {terms out : alloc.vec.Vec U32} {k : Usize}
    (h : certcheck_mach.gc_filter_facts_loop1 ar v i v1 ep v2 i1 i2 v3 v4 v5 i3 i4 i5 carry ep1
      terms k = ok out)
    (hi : ∀ e ∈ terms.val, e ∈ v3.val ∧ Held ar ep1.val v.val carry.val e) :
    ∀ e ∈ out.val, e ∈ v3.val ∧ Held ar ep1.val v.val carry.val e := by
  unfold certcheck_mach.gc_filter_facts_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : alloc.vec.Vec U32 × Usize) => certcheck_mach.gc_filter_facts_loop1.body ar v
      i v1 ep v2 i1 i2 v3 v4 v5 i3 i4 i5 carry ep1 y.1 y.2)
    (fun (y : alloc.vec.Vec U32 × Usize) => ∀ e ∈ y.1.val, e ∈ v3.val ∧ Held ar ep1.val v.val carry.val e)
    (fun r => ∀ e ∈ r.val, e ∈ v3.val ∧ Held ar ep1.val v.val carry.val e) ?_ ?_ _ _ hi h
  · rintro ⟨tg, kk⟩ y' inv step
    unfold certcheck_mach.gc_filter_facts_loop1.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨a, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨kb, hkb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨t1, ht1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
      obtain ⟨hl, he⟩ := vidx_ok _ _ _ hb
      split at ht1
      · rename_i hkt
        subst hkt
        have hk := keeps_spec hkb
        rw [push_ok _ _ _ ht1]
        intro e he'
        simp only [List.mem_append, List.mem_singleton] at he'
        rcases he' with he' | rfl
        · exact inv e he'
        · exact ⟨by rw [he]; exact List.getElem_mem hl, hk⟩
      · okc ht1; exact inv
    · okc step
  · rintro ⟨tg, kk⟩ y' inv step
    unfold certcheck_mach.gc_filter_facts_loop1.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨a, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨kb, hkb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨t1, ht1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · okc step; exact inv

end BeamcProofs.CertCheck.ApplyGc
