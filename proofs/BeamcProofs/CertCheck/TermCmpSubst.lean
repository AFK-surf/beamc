import BeamcProofs.CertCheck.ApplyWrites
import BeamcProofs.CertCheck.LiveRebuild
import BeamcProofs.RouteB.E2.TermCmpCode

/-!
# BIFCMP-TERMCMP-WRITE: a segment's term comparison through `subst` and `apply_writes` (P1)

`opt_verify/seg.rs` `term_cmp_write_ok` admits one register write whose value is no machine tree:
`Opaque(OPQ_TERM_CMP_SEG + x, a, b)`, `x < 2`, `a` and `b` machine trees. `rebuild` turns it into
the path code of the current epoch and number of writes over the rebuilt operands.

* `TermCmpNode`: such a node.
* `CmpSub G`: what `subst` returns for it, the operands related by `G` (`Good R` for the words,
  `GoodL L` for the cover).
* `subst_cmp`: `subst` returns it. `cmp_loop0`: so does `apply_writes`' loop 0, for every write
  that is not a flags write.
-/

namespace BeamcProofs.CertCheck.TermCmpSubst

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.E2.TermCmp
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Rebuild (bind2 m_of_ne step_of_grows)
open BeamcProofs.CertCheck.SubstMemo (KidsDone memo_get_mem RebuildSound)
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.ApplyWrites

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

/-- **A segment's term comparison** (`term_cmp_write_ok`): the segment code of `x < 2` over two
operands that are machine trees and not the flags leaf. -/
def TermCmpNode (A : WArena) (i : Nat) : Prop :=
  ∃ (c a b : U32) (x : Nat), A[i]? = some (.Opaque c a b) ∧ u c = opqTermCmpSeg + x ∧ x < 2 ∧
    a ≠ ssa_sym.sym.NONE ∧ b ≠ ssa_sym.sym.NONE ∧ MachTree A a.val ∧ MachTree A b.val ∧
    isFlagsLeaf A[a.val]? = false ∧ isFlagsLeaf A[b.val]? = false

theorem TermCmpNode.mono {A A' : WArena} (pre : A <+: A') {i : Nat} (h : TermCmpNode A i) :
    TermCmpNode A' i := by
  obtain ⟨c, a, b, x, hn, hc, hx, na, nb, ma, mb, fa, fb⟩ := h
  have lt : ∀ {y : Nat}, MachTree A y → A'[y]? = A[y]? := fun mt => by
    obtain ⟨w, hw, -⟩ := BeamcProofs.CertCheck.Rebuild.machTree_inv mt
    rw [BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hw, hw]
  exact ⟨c, a, b, x, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hn, hc, hx, na, nb,
    MachTree.mono pre ma, MachTree.mono pre mb, by rw [lt ma]; exact fa, by rw [lt mb]; exact fb⟩

/-- A segment comparison is no machine tree (`allowedW .Opaque = false`). -/
theorem TermCmpNode.not_tree {A : WArena} {i : Nat} (h : TermCmpNode A i) : ¬ MachTree A i := by
  obtain ⟨c, a, b, x, hn, -⟩ := h
  intro mt
  obtain ⟨w, hw, hal, -⟩ := BeamcProofs.CertCheck.Rebuild.machTree_inv mt
  rw [hn] at hw
  cases hw
  simp [allowedW] at hal

/-- Some write of the step is a segment's term comparison. -/
def CmpWrites (A : WArena) (ws : List SegWrite) : Prop :=
  ∃ k, ∃ hk : k < ws.length, ws[k].val ≠ ssa_sym.sym.NONE ∧ TermCmpNode A ws[k].val.val

/-- **What a write of a term comparison needs of the path's prophecy** (`CMPMEM-PROPHECY` at the
point, `TermCmpWalk.CmpProphecyAt`): the entry of the current epoch and number of writes is the
point's memory. `rebuild` refuses a number of writes at or above `TERM_CMP_WRITES` before it casts it
to 32 bits (TERMCMP-COUNT-U32), so no bound on it is asked here. -/
def CmpAt (cm : Nat → Nat → Option BeamcProofs.Sim.Memory) (R : Reads) (st : MState) : Prop :=
  cm st.epoch.val st.mem.val.length = some R.mem

/-- A substitution moves neither the epoch nor the writes. -/
theorem CmpAt.step {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {R : Reads}
    {a b : Arena × MState} (hs : Step a b) (h : CmpAt cm R a.2) : CmpAt cm R b.2 := by
  unfold CmpAt
  rw [hs.2.2.2.1, hs.2.2.2.2.1]
  exact h

/-- An arena node that reads as `Opaque` is that `Opaque` node (no read leaf). -/
theorem raw_opaque {n : BeamcCore.Opt.ssa_sym.sym.Node} {c a b : U32}
    (h : ofExtractedLeaf n = .Opaque c a b) : n = .Opaque c a b ∧ decodeLeaf n = none := by
  cases n <;> simp only [ofExtractedLeaf, decodeLeaf, ofExtracted, Option.getD_none, reduceCtorEq] at h
  rename_i k x y
  simp only [decodeLeaf]
  split_ifs at h ⊢ <;> simp_all [ofExtracted]

theorem addVal {a b c : U32} (h : a + b = ok c) : c.val = a.val + b.val := by
  have e := UScalar.add_equiv a b
  rw [h] at e; simp at e; omega

theorem subVal {a b c : U32} (h : a - b = ok c) : a.val = c.val + b.val := by
  have e := UScalar.sub_equiv a b
  rw [h] at e; simp at e; omega

theorem mulVal {a b c : U32} (h : a * b = ok c) : c.val = a.val * b.val := by
  have e := UScalar.mul_equiv a b
  have h' : UScalar.mul a b = ok c := h
  rw [h'] at e; simp at e; exact e.2.1

/-- `rebuild`'s truncated count is the number of writes when it fits 32 bits. -/
theorem castLen {n : Nat} (h : n < 4294967296) (i : Usize) (hi : i.val = n) :
    (UScalar.cast .U32 i : U32).val = n := by
  rw [← hi]
  exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)

section
variable (G : Arena → MState → U32 → U32 → Prop)

/-- **What `subst` returns for a segment comparison**: the path code of the state's epoch and
number of writes, over operands related by `G`. -/
def CmpSub (ar : Arena) (st : MState) (i r : U32) : Prop :=
  i.val < ar.nodes.val.length ∧
    ∀ (c a b : U32) (x : Nat), (wArena ar)[i.val]? = some (.Opaque c a b) →
      u c = opqTermCmpSeg + x → x < 2 → a ≠ ssa_sym.sym.NONE → b ≠ ssa_sym.sym.NONE →
      ∃ c' a' b' : U32,
        (ar.overflow = false → ar.nodes.val[r.val]? = some (.Opaque c' a' b')) ∧
        G ar st a a' ∧ G ar st b b' ∧
        st.epoch.val < termCmpEpochs ∧ st.mem.val.length < termCmpWrites ∧
          u c' = termCmpCode st.epoch.val st.mem.val.length x

variable {G}

/-- `CmpSub` along a move. -/
theorem cmpSub_mono
    (mono : ∀ ar st ar' st' x r, Step (ar, st) (ar', st') → G ar st x r → G ar' st' x r)
    {ar ar' : Arena} {st st' : MState} {i r : U32} (hs : Step (ar, st) (ar', st'))
    (h : CmpSub G ar st i r) : CmpSub G ar' st' i r := by
  obtain ⟨hlt, h⟩ := h
  refine ⟨lt_of_lt_of_le hlt hs.1.1.length_le, fun c a b x hn hc hx na nb => ?_⟩
  have em : st'.mem = st.mem := hs.2.2.2.1
  have ee : st'.epoch = st.epoch := hs.2.2.2.2.1
  have hn0 : (wArena ar)[i.val]? = some (.Opaque c a b) := by
    have hl' : i.val < (wArena ar).length := by simpa [wArena] using hlt
    have e := List.getElem?_eq_getElem hl'
    rw [BeamcProofs.CertCheck.AddSound.prefix_getElem? (wArena_prefix hs.1.1) e] at hn
    rw [e]; exact hn
  obtain ⟨c', a', b', h4, h5, h6, h7⟩ := h c a b x hn0 hc hx na nb
  rw [em, ee]
  exact ⟨c', a', b',
    fun no => BeamcProofs.CertCheck.AddSound.prefix_getElem? hs.1.1
      (h4 (BeamcProofs.CertCheck.LiveRebuild.ovf_back hs no)),
    mono _ _ _ _ _ _ hs h5, mono _ _ _ _ _ _ hs h6, h7⟩

set_option maxHeartbeats 1000000 in
/-- **`rebuild` keeps `G` and `CmpSub G`.** -/
theorem rebuild_cmp
    (mono : ∀ ar st ar' st' x r, Step (ar, st) (ar', st') → G ar st x r → G ar' st' x r)
    (reb : RebuildSound G Step) :
    RebuildSound (fun ar st x r => G ar st x r ∧ CmpSub G ar st x r) Step := by
  intro ar st memo top r ar' st' h
  obtain ⟨hs, hg⟩ := reb ar st memo top r ar' st' h
  refine ⟨hs, fun hr hgood kd => ⟨hg hr (fun p hp => (hgood p hp).1) kd, ?_⟩⟩
  unfold certcheck_mach.rebuild at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn' := BeamcProofs.CertCheck.ArenaFacts.get_ok hn
  have hlt : top.val < ar.nodes.val.length := (List.getElem?_eq_some_iff.mp hn').1
  refine ⟨lt_of_lt_of_le hlt hs.1.1.length_le, fun c a b x hw hc hx na nb => ?_⟩
  rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?,
    BeamcProofs.CertCheck.AddSound.prefix_getElem? hs.1.1 hn', Option.map_some,
    Option.some.injEq] at hw
  obtain ⟨rfl, hd⟩ := raw_opaque hw
  have dec := BeamcProofs.CertCheck.LeafDecode.leaf_decode ho
  rw [hd] at dec
  have ho' : o = none := by
    cases o with
    | none => rfl
    | some l => exact absurd dec (by simp)
  subst ho'
  have em : st'.mem = st.mem := hs.2.2.2.1
  have ee : st'.epoch = st.epoch := hs.2.2.2.2.1
  rw [em, ee]
  have hcv : c.val = 2080374784 + x := by
    have : u c = opqTermCmpSeg + x := hc
    unfold opqTermCmpSeg at this; exact this
  -- the segment code is recognised
  dsimp only at h
  obtain ⟨o2, hseg, h⟩ := (bind_eq_ok _ _ _).mp h
  have ho2 : o2.isSome = true := by
    have hS : certcheck_mach.OPQ_TERM_CMP_SEG.val = 2080374784 := by
      simp [certcheck_mach.OPQ_TERM_CMP_SEG]
    unfold certcheck_mach.term_cmp_seg_of at hseg
    dsimp only at hseg
    split at hseg
    · obtain ⟨_, -, hseg⟩ := (bind_eq_ok _ _ _).mp hseg
      have e := Result.ok_injective hseg
      subst e; rfl
    · rename_i hne
      obtain ⟨i, hi, hseg⟩ := (bind_eq_ok _ _ _).mp hseg
      split at hseg
      · obtain ⟨_, -, hseg⟩ := (bind_eq_ok _ _ _).mp hseg
        have e := Result.ok_injective hseg
        subst e; rfl
      · rename_i hne'
        exfalso
        have hiv := UScalar.add_equiv certcheck_mach.OPQ_TERM_CMP_SEG 1#u32
        rw [hi] at hiv
        have h1 : (1#u32 : U32).val = 1 := rfl
        have h2 := hiv.2.1
        rw [hS, h1] at h2
        have h0 : c.val ≠ 2080374784 := fun e => hne (UScalar.eq_of_val_eq (by rw [e, hS]))
        have h3 : c.val ≠ i.val := fun e => hne' (UScalar.eq_of_val_eq e)
        omega
  simp only [core.option.Option.is_some, ho2, if_true] at h
  have hE := termCmpEpochs_eq
  have hW := termCmpWrites_eq
  have hP := opqTermCmp_eq
  split at h
  · okc h; exact absurd rfl hr
  rename_i he
  obtain ⟨w1, hw1, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · okc h; exact absurd rfl hr
  rename_i hw'
  have hlw : st.mem.val.length < termCmpWrites := by
    have e := Result.ok_injective hw1
    have ev : w1.val = certcheck_mach.TERM_CMP_WRITES.val := by
      rw [← e]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    have hl : (alloc.vec.Vec.len st.mem).val = st.mem.val.length := by
      simp
    have hlt : (alloc.vec.Vec.len st.mem).val < w1.val :=
      Nat.lt_of_not_le fun hle => hw' ((UScalar.le_equiv _ _).mpr hle)
    rw [hW, ← ev, ← hl]
    exact hlt
  obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn1v : n1.val = st.mem.val.length := by
    have e := Result.ok_injective hn1
    rw [← e]
    exact castLen (lt_of_lt_of_le hlw (by simp [termCmpWrites])) _
      (by simp [alloc.vec.Vec.len_val, alloc.vec.Vec.length])
  have he' : st.epoch.val < termCmpEpochs := by rw [hE]; scalar_tac
  obtain ⟨i1, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i2, h2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i3, h3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i4, h4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i5, h5, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨k, hk, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨a', ha, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b', hb, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨x1, ar1, hint, h⟩ := bind2 h
  okc h
  have kd' := kd _ (Array.make 3#usize [a, b, ssa_sym.sym.NONE]) hn rfl
  refine ⟨k, a', b', fun no => ?_, ?_, ?_, he', hlw, ?_⟩
  rotate_left 3
  · -- the code
    have hS : certcheck_mach.OPQ_TERM_CMP_SEG.val = 2080374784 := by
      simp [certcheck_mach.OPQ_TERM_CMP_SEG]
    show k.val = _
    unfold termCmpCode
    rw [hP, hW]
    have e1 := mulVal h1
    have e2 := addVal h2
    have e3 := mulVal h3
    have e4 := addVal h4
    have e5 := subVal h5
    have e6 := addVal hk
    have t2 : (2#u32 : U32).val = 2 := rfl
    rw [t2] at e3
    rw [← hn1v, ← e1, ← e2]
    omega
  · exact (BeamcProofs.CertCheck.ArenaFacts.intern_ok hint).2.2 no
  · obtain ⟨v, hv, hvne⟩ := kd' 0 (by simp [Array.make]) na
    have hv' : certcheck_mach.memo_get memo a = ok v := hv
    have hm := m_of_ne na ha
    rw [hm] at hv'
    have e := Result.ok_injective hv'
    subst e
    exact mono _ _ _ _ _ _ hs (hgood _ (memo_get_mem hm hvne)).1
  · obtain ⟨v, hv, hvne⟩ := kd' 1 (by simp [Array.make]) nb
    have hv' : certcheck_mach.memo_get memo b = ok v := hv
    have hm := m_of_ne nb hb
    rw [hm] at hv'
    have e := Result.ok_injective hv'
    subst e
    exact mono _ _ _ _ _ _ hs (hgood _ (memo_get_mem hm hvne)).1

/-- **`subst` of a segment comparison.** -/
theorem subst_cmp
    (mono : ∀ ar st ar' st' x r, Step (ar, st) (ar', st') → G ar st x r → G ar' st' x r)
    (reb : RebuildSound G Step) {ar ar' : Arena} {st st' : MState} {n r : U32}
    (h : certcheck_mach.subst ar st n = ok (r, ar', st')) (hr : r ≠ ssa_sym.sym.NONE) :
    CmpSub G ar' st' n r :=
  ((BeamcProofs.CertCheck.SubstMemo.subst_sound step_refl step_trans
    (fun _ _ _ _ _ _ hs g => ⟨mono _ _ _ _ _ _ hs g.1, cmpSub_mono mono hs g.2⟩)
    (rebuild_cmp mono reb) h).2 hr).2

/-- Loop 0's invariant: a write that is no clobber and no flags write has a `CmpSub` value. -/
def CmpInv0 (G : Arena → MState → U32 → U32 → Prop) (a0 : Arena × MState) (ws : Slice SegWrite)
    (x : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool × Usize) : Prop :=
  SStep a0 (x.1, x.2.1) ∧ x.2.2.1.val.length = x.2.2.2.2.2.val ∧
    (∀ (k : Nat) (v : U32) (w : SegWrite), x.2.2.1.val[k]? = some v → ws.val[k]? = some w →
      w.val ≠ ssa_sym.sym.NONE → w.loc ≠ .Flags → v ≠ ssa_sym.sym.NONE →
      CmpSub G x.1 x.2.1 w.val v)

/-- Loop 0's result. -/
def CmpPost0 (G : Arena → MState → U32 → U32 → Prop) (ws : Slice SegWrite)
    (y : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool) : Prop :=
  ∀ (k : Nat) (v : U32) (w : SegWrite), y.2.2.1.val[k]? = some v → ws.val[k]? = some w →
    w.val ≠ ssa_sym.sym.NONE → w.loc ≠ .Flags → v ≠ ssa_sym.sym.NONE → CmpSub G y.1 y.2.1 w.val v

theorem snoc_getElem? {α} {l : List α} {x y : α} {k : Nat} (h : (l ++ [x])[k]? = some y) :
    l[k]? = some y ∨ (k = l.length ∧ y = x) := by
  by_cases hk : k < l.length
  · left; rwa [List.getElem?_append_left hk] at h
  · right
    rw [List.getElem?_append_right (by omega)] at h
    have : k - l.length = 0 := by
      cases e : k - l.length with
      | zero => rfl
      | succ j => rw [e] at h; simp at h
    rw [this] at h
    simp at h
    exact ⟨by omega, h.symm⟩

/-- `write_val` of a write that is no clobber and no flags write is `subst`. -/
theorem writeVal_subst {ar : Arena} {st : MState} {w : SegWrite} {y : U32 × Arena × MState}
    (h : certcheck_mach.write_val ar st w = ok y) (hn : w.val ≠ ssa_sym.sym.NONE)
    (hf : w.loc ≠ .Flags) : certcheck_mach.subst ar st w.val = ok y := by
  unfold certcheck_mach.write_val at h
  rw [if_neg hn] at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [loc_eq_flags] at hb
  have hb' := (Result.ok_injective hb).symm
  subst hb'
  rw [if_neg (fun e => hf ((isFlagsLoc_iff _).mp e))] at h
  exact h

set_option maxHeartbeats 3000000 in
/-- **`apply_writes`' loop 0** resolves every segment comparison to its path code. -/
theorem cmp_loop0 (R : Reads)
    (mono : ∀ ar st ar' st' x r, Step (ar, st) (ar', st') → G ar st x r → G ar' st' x r)
    (reb : RebuildSound G Step) {ar : Arena} {st : MState} {ws : Slice SegWrite}
    {y : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool}
    (h : certcheck_mach.apply_writes_loop0 ar st ws (alloc.vec.Vec.new U32)
      (alloc.vec.Vec.new U32) true 0#usize = ok y) : CmpPost0 G ws y := by
  unfold certcheck_mach.apply_writes_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _ (CmpInv0 G (ar, st) ws) (CmpPost0 G ws)
    ?cont ?done _ _ ⟨sstep_refl _, by simp [alloc.vec.Vec.new],
      fun k v w hv => by simp [alloc.vec.Vec.new] at hv⟩ h
  case done =>
    rintro ⟨arC, stC, vals, addrs, ok1, i⟩ y ⟨-, -, hk1⟩ hb
    unfold certcheck_mach.apply_writes_loop0.body at hb
    change (if i < Slice.len ws then if ok1 = true then _ else _ else _) = _ at hb
    by_cases hlt : i < Slice.len ws
    · rw [if_pos hlt] at hb
      by_cases hok : ok1 = true
      · rw [if_pos hok] at hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        okc hb
      · rw [if_neg hok] at hb; okc hb
        exact hk1
    · rw [if_neg hlt] at hb; okc hb
      exact hk1
  case cont =>
    rintro ⟨arC, stC, vals, addrs, ok1, i⟩ x' ⟨hs, hlv, hk1⟩ hb
    dsimp only at hs hlv hk1
    unfold certcheck_mach.apply_writes_loop0.body at hb
    change (if i < Slice.len ws then if ok1 = true then _ else _ else _) = _ at hb
    by_cases hlt : i < Slice.len ws
    · rw [if_pos hlt] at hb
      by_cases hok : ok1 = true
      · rw [if_pos hok] at hb
        obtain ⟨w, hw, hb1⟩ := (bind_eq_ok _ _ _).mp hb
        clear hb
        obtain ⟨hiw, hwe⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hw
        rw [hwe] at hb1
        obtain ⟨⟨v, ar1, st1⟩, hv, hb⟩ := (bind_eq_ok _ _ _).mp hb1
        try dsimp only at hb
        obtain ⟨⟨a, ar2, st2⟩, ha, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        have ss1 := (writeVal R hv).1
        have ss2 := (writeAddr R ha).1
        obtain ⟨⟨ar3, st3, ok2⟩, hok2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨vals1, hv1, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨addrs1, ha1, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨i2, hi2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        okc hb
        have hst : ar3 = ar2 ∧ st3 = st2 := by
          split at hok2
          · okc hok2; exact ⟨rfl, rfl⟩
          · split at hok2
            · okc hok2; exact ⟨rfl, rfl⟩
            · obtain ⟨_, -, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
              obtain ⟨⟨m, b1⟩, hb1, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
              okc hok2
              split at hb1
              · okc hb1; exact ⟨rfl, rfl⟩
              · obtain ⟨_, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
                split at hb1
                · okc hb1; exact ⟨rfl, rfl⟩
                · obtain ⟨_, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
                  obtain ⟨_, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
                  okc hb1; exact ⟨rfl, rfl⟩
        obtain ⟨rfl, rfl⟩ := hst
        have hv1' := push_ok _ _ _ hv1
        have hi2v := BeamcProofs.Ssa.add1_ok _ _ hi2
        refine ⟨sstep_trans _ _ _ hs (sstep_trans _ _ _ ss1 ss2), ?_, ?_⟩
        · show vals1.val.length = i2.val
          rw [hv1', hi2v]; simp [hlv]
        · intro k v' w' hk hwk hn hf hne
          change vals1.val[k]? = some v' at hk
          rw [hv1'] at hk
          rcases snoc_getElem? hk with hk | ⟨hki, rfl⟩
          · exact cmpSub_mono mono (step_trans _ _ _ ss1.1 ss2.1) (hk1 k v' w' hk hwk hn hf hne)
          · rw [hki, hlv, List.getElem?_eq_getElem hiw] at hwk
            have e := Option.some.inj hwk
            subst e
            exact cmpSub_mono mono ss2.1 (subst_cmp mono reb (writeVal_subst hv hn hf) hne)
      · rw [if_neg hok] at hb; okc hb
    · rw [if_neg hlt] at hb; okc hb

end

end BeamcProofs.CertCheck.TermCmpSubst
