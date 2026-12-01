/-
Register-allocation interference check, part 1: `Result` helpers, `BitSet` specifications, reasoning from successful loops.
-/
import BeamcCore.Opt.Funs

open Aeneas Aeneas.Std Result ControlFlow

set_option linter.unusedSimpArgs false

namespace BeamcCore.Opt.InterfProofs
open BeamcCore.Opt

/-! ## Generic helpers -/

theorem spec_iff_ok {α} (m : Result α) (p : α → Prop) : WP.spec m p ↔ ∃ v, m = ok v ∧ p v := by
  constructor
  · intro h
    cases m with
    | ret v => exact ⟨v, rfl, by simpa using h⟩
    | vis e k => simp at h
    | div => simp at h
  · rintro ⟨v, rfl, hv⟩; simpa using hv

theorem bind_eq_ok {α β} (x : Result α) (g : α → Result β) (y : β) :
    Std.bind x g = ok y ↔ ∃ a, x = ok a ∧ g a = ok y := by
  cases x with
  | ret a => simp
  | vis e k => simp
  | div => simp

theorem iteT {α} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by simp [h]
theorem iteF {α} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b := by simp [h]

/-! ## `BitSet` -/

/-- Bit `k` of a word. -/
def bit (x : Std.U64) (k : Nat) : Bool := x.val.testBit k

/-- Membership in a `BitSet` (`contains`). -/
def bmem (s : opt.util.BitSet) (i : Nat) : Bool :=
  if h : i / 64 < s.words.val.length then bit (s.words.val[i / 64]) (i % 64) else false

theorem contains_eq (s : opt.util.BitSet) (i : Std.Usize) : opt.util.BitSet.contains s i = ok (bmem s i.val) := by
  unfold opt.util.BitSet.contains
  have hw := (spec_iff_ok _ _).1 (Usize.div_spec i (y := 64#usize) (by simp))
  obtain ⟨w, hw, hwv⟩ := hw
  rw [hw, bind_ok]
  simp only [bmem]
  by_cases h : w ≥ alloc.vec.Vec.len s.words
  · rw [iteT h]
    have : ¬ i.val / 64 < s.words.val.length := by simp at hwv; scalar_tac
    simp [this]
  · rw [iteF h]
    have hl : i.val / 64 < s.words.val.length := by simp at hwv; scalar_tac
    have hwv' : w.val = i.val / 64 := by simpa using hwv
    obtain ⟨x, hx, rfl⟩ := (spec_iff_ok _ _).1 (alloc.vec.Vec.index_usize_spec s.words w (by show w.val < s.words.val.length; omega))
    simp only [alloc.vec.Vec.index_slice_index, hx, bind_ok]
    obtain ⟨k, hk, hkv⟩ := (spec_iff_ok _ _).1 (Usize.rem_spec i (y := 64#usize) (by simp))
    rw [hk, bind_ok]
    have hkv' : k.val = i.val % 64 := by simpa using hkv
    obtain ⟨y, hy, hyv, -⟩ := (spec_iff_ok _ _).1 (U64.ShiftRight_spec s.words.val[w.val] k (by omega))
    rw [hy, bind_ok]
    simp only [lift, bind_ok, dite_eq_left_of_eq_true (eq_true hl), bit]
    congr 1
    simp only [hwv', hkv'] at hyv
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    rw [show (y &&& 1#u64 = 1#u64) ↔ ((y &&& 1#u64).val = 1) from ⟨fun h => by rw [h]; rfl, fun h => by scalar_tac⟩]
    rw [UScalar.val_and, hyv, Nat.testBit]
    generalize (s.words.val[i.val / 64]).val >>> (i.val % 64) = n
    show n &&& 1 = 1 ↔ _
    rw [Nat.and_one_is_mod, Nat.one_and_eq_mod_two]
    simp


theorem bit_eq_bv (x : Std.U64) (k : Nat) : bit x k = x.bv.getLsbD k := by
  unfold bit; exact BitVec.testBit_toNat x.bv

theorem mask_spec (k : Std.Usize) (hk : k.val < 64) :
    ∃ m : Std.U64, (1#u64 <<< k) = ok m ∧ ∀ j, bit m j = decide (j = k.val) := by
  obtain ⟨m, hm, hmv, -⟩ := (spec_iff_ok _ _).1 (U64.ShiftLeft_spec 1#u64 k hk)
  refine ⟨m, hm, fun j => ?_⟩
  simp only [bit, hmv]
  have : (1#u64 : Std.U64).val = 1 := rfl
  have h2 : 2^k.val < 2^64 := Nat.pow_lt_pow_right (by omega) hk
  have h3 : U64.size = 2^64 := by simp [U64.size, U64.numBits]
  rw [this, Nat.one_shiftLeft, h3, Nat.mod_eq_of_lt h2, Nat.testBit_two_pow]
  by_cases e : j = k.val <;> simp [e, Ne.symm]

theorem bit_or (x y : Std.U64) (j : Nat) : bit (x ||| y) j = (bit x j || bit y j) := by
  simp [bit, UScalar.val_or, Nat.testBit_lor]

theorem bit_and (x y : Std.U64) (j : Nat) : bit (x &&& y) j = (bit x j && bit y j) := by
  simp [bit, UScalar.val_and, Nat.testBit_land]

theorem bit_not (x : Std.U64) (j : Nat) (hj : j < 64) : bit (~~~x) j = !bit x j := by
  rw [bit_eq_bv, bit_eq_bv]; show (UScalar.not x).bv.getLsbD j = _; unfold UScalar.not; rw [BitVec.getLsbD_not]
  have : j < UScalarTy.U64.numBits := hj
  simp [this, hj]

theorem bit_zero (j : Nat) : bit 0#u64 j = false := by simp [bit]

/-- Words past the end read as zero. -/
def wordAt (w : List Std.U64) (q : Nat) : Std.U64 := w.getD q 0#u64

theorem bmem_eq (s : opt.util.BitSet) (i : Nat) : bmem s i = bit (wordAt s.words.val (i / 64)) (i % 64) := by
  simp only [bmem, wordAt]
  split
  · rename_i h; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  · rename_i h; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : s.words.val.length ≤ i / 64), bit_zero]


theorem wordAt_set (l : List Std.U64) (w q : Nat) (x : Std.U64) :
    wordAt (l.set w x) q = if q = w ∧ w < l.length then x else wordAt l q := by
  simp only [wordAt, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : w = q
  · subst e; by_cases h : w < l.length <;> simp [h, List.getElem?_eq_none]
  · simp [e, Ne.symm e]

theorem wordAt_resize (l : List Std.U64) (n q : Nat) (hn : l.length ≤ n) : wordAt (l.resize n 0#u64) q = wordAt l q := by
  simp only [wordAt, List.resize, List.getD_eq_getElem?_getD, ge_iff_le, Nat.zero_le, ↓reduceIte,
    List.getElem?_append, List.getElem?_take, List.length_take, List.getElem?_replicate]
  by_cases h1 : q < l.length
  · by_cases h2 : q < n
    · simp [h1, h2]
    · omega
  · simp [h1, show ¬ q < min n l.length by omega, List.getElem?_eq_none (show l.length ≤ q by omega)]
    split <;> rfl

theorem mod64_lt (i : Nat) : i % 64 < 64 := Nat.mod_lt _ (by omega)

theorem eq_iff_div_mod (i j : Nat) : (j / 64 = i / 64 ∧ j % 64 = i % 64) ↔ j = i := by
  constructor
  · rintro ⟨h1, h2⟩; omega
  · rintro rfl; exact ⟨rfl, rfl⟩

theorem insert_spec (s : opt.util.BitSet) (i : Std.Usize) :
    ∃ s', opt.util.BitSet.insert s i = ok (!bmem s i.val, s') ∧
      ∀ j, bmem s' j = (bmem s j || decide (j = i.val)) := by
  unfold opt.util.BitSet.insert
  dsimp only
  obtain ⟨w, hw, hwv⟩ := (spec_iff_ok _ _).1 (Usize.div_spec i (y := 64#usize) (by simp))
  have hwv' : w.val = i.val / 64 := by simpa using hwv
  rw [hw, bind_ok]
  -- the (possibly grown) word vector
  have hv : ∃ v : alloc.vec.Vec Std.U64,
      (if w ≥ alloc.vec.Vec.len s.words then do
          let i2 ← w + 1#usize
          alloc.vec.Vec.resize core.clone.CloneU64 s.words i2 0#u64
        else ok s.words) = ok v ∧ w.val < v.val.length ∧ ∀ q, wordAt v.val q = wordAt s.words.val q := by
    split
    · rename_i hge
      obtain ⟨w1, hw1, hw1v⟩ := (spec_iff_ok _ _).1 (Usize.add_spec (x := w) (y := 1#usize) (by scalar_tac))
      obtain ⟨v, hv, hvv⟩ := (spec_iff_ok _ _).1 (alloc.vec.Vec.resize_spec core.clone.CloneU64 s.words w1 0#u64 rfl)
      refine ⟨v, by rw [hw1, bind_ok, hv], ?_, fun q => by rw [hvv, wordAt_resize _ _ _ (by simp at hw1v; scalar_tac)]⟩
      rw [hvv, List.resize_length]; simp at hw1v; omega
    · rename_i hlt
      exact ⟨s.words, rfl, by scalar_tac, fun _ => rfl⟩
  obtain ⟨v, hv, hwl, hvw⟩ := hv
  rw [hv, bind_ok]
  obtain ⟨k, hk, hkv⟩ := (spec_iff_ok _ _).1 (Usize.rem_spec i (y := 64#usize) (by simp))
  have hkv' : k.val = i.val % 64 := by simpa using hkv
  rw [hk, bind_ok]
  obtain ⟨m, hm, hmb⟩ := mask_spec k (by rw [hkv']; exact mod64_lt _)
  rw [hm, bind_ok]
  obtain ⟨old, ho, rfl⟩ := (spec_iff_ok _ _).1 (alloc.vec.Vec.index_usize_spec v w hwl)
  simp only [alloc.vec.Vec.index_slice_index, ho, bind_ok, alloc.vec.Vec.index_mut_slice_index]
  obtain ⟨⟨o2, back⟩, hom, h1, h2⟩ := (spec_iff_ok _ _).1 (alloc.vec.Vec.index_mut_usize_spec v w hwl)
  rw [hom, bind_ok]
  simp only [uncurry_apply_pair, lift, bind_ok]
  subst h2
  have hold : bmem s i.val = bit v.val[w.val] k.val := by
    rw [bmem_eq, ← hvw, hkv']; simp [wordAt, List.getD_eq_getElem?_getD, hwv', List.getElem?_eq_getElem (hwv' ▸ hwl)]
  refine ⟨{ words := alloc.vec.Vec.set v w (v.val[w.val] ||| m) }, ?_, ?_⟩
  · congr 2
    rw [hold]
    have hz : (v.val[w.val] &&& m = 0#u64) ↔ (v.val[w.val] &&& m).val = 0 :=
      ⟨fun h => by rw [h]; rfl, fun h => by scalar_tac⟩
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hz]
    have hb : ∀ j, (v.val[w.val] &&& m).val.testBit j = (bit v.val[w.val] j && decide (j = k.val)) := by
      intro j; rw [← hmb j, ← bit_and]; rfl
    constructor
    · intro h; have := hb k.val; rw [h] at this; simp at this; simp [this]
    · intro h; apply Nat.eq_of_testBit_eq; intro j; rw [hb j]
      simp at h
      by_cases e : j = k.val
      · subst e; simp [h]
      · simp [e]
  · intro j
    rw [bmem_eq, bmem_eq, alloc.vec.Vec.set_val_eq, wordAt_set, ← hvw]
    by_cases e : j / 64 = w.val
    · rw [iteT ⟨e, hwl⟩, bit_or, hmb]
      have : wordAt v.val (j / 64) = v.val[w.val] := by
        simp [wordAt, List.getD_eq_getElem?_getD, e, List.getElem?_eq_getElem hwl]
      rw [this]
      congr 1
      have := eq_iff_div_mod i.val j
      simp only [decide_eq_decide]
      rw [hkv']; constructor
      · intro h; exact (eq_iff_div_mod i.val j).1 ⟨by omega, h⟩
      · intro h; subst h; rfl
    · rw [iteF (fun h => e h.1)]
      have : j ≠ i.val := fun h => e (by rw [h, hwv'])
      simp [this]


theorem clone_eq (s : opt.util.BitSet) : opt.util.BitSet.Insts.CoreCloneClone.clone s = ok s := by
  unfold opt.util.BitSet.Insts.CoreCloneClone.clone alloc.vec.CloneVec.clone
  obtain ⟨s', h, rfl⟩ := (spec_iff_ok _ _).1 (Slice.clone_spec (clone := core.clone.CloneU64.clone)
    (s := s.words.slice) (fun x _ => rfl))
  rw [h]; simp

theorem new_spec (n : Std.Usize) : ∃ s, opt.util.BitSet.new n = ok s ∧ ∀ j, bmem s j = false := by
  unfold opt.util.BitSet.new
  obtain ⟨d, hd, -⟩ := (spec_iff_ok _ _).1 (UScalar.div_ceil.spec n 64#usize (by simp))
  simp only [core.num.Usize.div_ceil, hd, bind_ok]
  obtain ⟨v, hv, hvv⟩ := (spec_iff_ok _ _).1 (alloc.vec.Vec.resize_spec core.clone.CloneU64 (alloc.vec.Vec.new Std.U64) d 0#u64 rfl)
  rw [hv, bind_ok]
  refine ⟨_, rfl, fun j => ?_⟩
  rw [bmem_eq]
  simp only [wordAt, hvv, List.getD_eq_getElem?_getD]
  simp [List.resize, List.getElem?_replicate]
  split <;> simp [bit_zero]

theorem clear_spec (s : opt.util.BitSet) (i : Std.Usize) :
    ∃ s', opt.util.BitSet.clear_bit s i = ok s' ∧ ∀ j, bmem s' j = (bmem s j && decide (j ≠ i.val)) := by
  unfold opt.util.BitSet.clear_bit
  dsimp only
  obtain ⟨w, hw, hwv⟩ := (spec_iff_ok _ _).1 (Usize.div_spec i (y := 64#usize) (by simp))
  have hwv' : w.val = i.val / 64 := by simpa using hwv
  rw [hw, bind_ok]
  by_cases hlt : w < alloc.vec.Vec.len s.words
  · rw [iteT hlt]
    have hwl : w.val < s.words.val.length := by scalar_tac
    obtain ⟨k, hk, hkv⟩ := (spec_iff_ok _ _).1 (Usize.rem_spec i (y := 64#usize) (by simp))
    have hkv' : k.val = i.val % 64 := by simpa using hkv
    rw [hk, bind_ok]
    obtain ⟨m, hm, hmb⟩ := mask_spec k (by rw [hkv']; exact mod64_lt _)
    rw [hm, bind_ok]
    simp only [lift, bind_ok, alloc.vec.Vec.index_mut_slice_index]
    obtain ⟨⟨o2, back⟩, hom, h1, h2⟩ := (spec_iff_ok _ _).1 (alloc.vec.Vec.index_mut_usize_spec s.words w hwl)
    rw [hom, bind_ok]
    simp only [uncurry_apply_pair, bind_ok]
    subst h2; subst h1
    refine ⟨_, rfl, fun j => ?_⟩
    rw [bmem_eq, bmem_eq, alloc.vec.Vec.set_val_eq, wordAt_set]
    by_cases e : j / 64 = w.val
    · rw [iteT ⟨e, hwl⟩, bit_and, bit_not _ _ (mod64_lt _), hmb]
      have : wordAt s.words.val (j / 64) = s.words.val[w.val] := by
        simp [wordAt, List.getD_eq_getElem?_getD, e, List.getElem?_eq_getElem hwl]
      rw [this]
      congr 1
      rw [hkv']
      by_cases e2 : j = i.val
      · subst e2; simp
      · have : j % 64 ≠ i.val % 64 := fun h => e2 ((eq_iff_div_mod i.val j).1 ⟨by omega, h⟩)
        simp [this, e2]
    · rw [iteF (fun h => e h.1)]
      have : j ≠ i.val := fun h => e (by rw [h, hwv'])
      simp [this]
  · rw [iteF hlt]
    refine ⟨s, rfl, fun j => ?_⟩
    by_cases e : j = i.val
    · subst e
      have : ¬ i.val / 64 < s.words.val.length := by scalar_tac
      simp [bmem, this]
    · simp [e]


theorem wordAt_zero_of_le (l : List Std.U64) (q : Nat) (h : l.length ≤ q) : wordAt l q = 0#u64 := by
  simp [wordAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem wordAt_get (l : List Std.U64) (q : Nat) (h : q < l.length) : wordAt l q = l[q] := by
  simp [wordAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem union_loop_spec (other base : List Std.U64) (ow : alloc.vec.Vec Std.U64) (how : ow.val = other) :
    ∀ m (k : Std.Usize) (st : alloc.vec.Vec Std.U64) ch, other.length - k.val = m → k.val ≤ other.length →
      other.length ≤ st.val.length →
      (∀ q j, bit (wordAt st.val q) j = (bit (wordAt base q) j || (decide (q < k.val) && bit (wordAt other q) j))) →
      ∃ st' ch', opt.util.BitSet.union_with_loop st ow ch k = ok (st', ch') ∧
        ∀ q j, bit (wordAt st'.val q) j = (bit (wordAt base q) j || bit (wordAt other q) j) := by
  intro m
  induction m with
  | zero =>
    intro k st ch hm hk hl hinv
    refine ⟨st, ch, ?_, fun q j => ?_⟩
    · unfold opt.util.BitSet.union_with_loop; rw [loop.eq_1]
      have : ¬ k < alloc.vec.Vec.len ow := by subst how; scalar_tac
      dsimp only
      rw [opt.util.BitSet.union_with_loop.body, iteF this]; simp
    · rw [hinv]
      by_cases hq : q < k.val
      · simp [hq]
      · rw [wordAt_zero_of_le other q (by omega), bit_zero]; simp
  | succ m ih =>
    intro k st ch hm hk hl hinv
    unfold opt.util.BitSet.union_with_loop; rw [loop.eq_1]
    have hlt : k.val < other.length := by omega
    have hc : k < alloc.vec.Vec.len ow := by subst how; scalar_tac
    dsimp only
    rw [opt.util.BitSet.union_with_loop.body, iteT hc]
    have hk1 : k.val < st.val.length := by omega
    obtain ⟨a, ha, haeq⟩ := (spec_iff_ok _ _).1 (alloc.vec.Vec.index_usize_spec st k hk1)
    have hk2 : k.val < ow.val.length := by rw [how]; exact hlt
    obtain ⟨b, hb, hbeq⟩ := (spec_iff_ok _ _).1 (alloc.vec.Vec.index_usize_spec ow k hk2)
    simp only [alloc.vec.Vec.index_slice_index, ha, hb, bind_ok, lift]
    have hwa : wordAt st.val k.val = a := by rw [haeq, wordAt_get _ _ hk1]
    have hwb : wordAt other k.val = b := by rw [hbeq, ← how, wordAt_get _ _ hk2]
    obtain ⟨k1, hk1', hk1v⟩ := (spec_iff_ok _ _).1 (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have hk1v' : k1.val = k.val + 1 := by simpa using hk1v
    have key : ∀ st2 : alloc.vec.Vec Std.U64, (st2.val = st.val.set k.val (a ||| b) ∨
        (st2 = st ∧ (a ||| b) = a)) →
        other.length ≤ st2.val.length ∧
        ∀ q j, bit (wordAt st2.val q) j = (bit (wordAt base q) j || (decide (q < k1.val) && bit (wordAt other q) j)) := by
      intro st2 hst2
      have hw : ∀ q, wordAt st2.val q = if q = k.val then (a ||| b) else wordAt st.val q := by
        intro q
        rcases hst2 with h | ⟨rfl, h⟩
        · rw [h, wordAt_set]; by_cases e : q = k.val <;> simp [e, hk1]
        · by_cases e : q = k.val
          · subst e; rw [h, hwa]; simp
          · simp [e]
      refine ⟨?_, fun q j => ?_⟩
      · rcases hst2 with h | ⟨rfl, -⟩
        · rw [h, List.length_set]; exact hl
        · exact hl
      · rw [hw, hk1v']
        by_cases e : q = k.val
        · subst e
          rw [iteT rfl, bit_or, ← hwa, hinv, hwb]
          simp
        · rw [iteF e, hinv]
          have : (q < k.val) ↔ (q < k.val + 1) := by omega
          simp [this]
    by_cases hn : (a ||| b) != a
    · rw [iteT hn]
      simp only [alloc.vec.Vec.index_mut_slice_index]
      obtain ⟨⟨o2, back⟩, hom, h1, h2⟩ := (spec_iff_ok _ _).1 (alloc.vec.Vec.index_mut_usize_spec st k hk1)
      rw [hom, bind_ok]
      simp only [uncurry_apply_pair, bind_ok, hk1']
      subst h2
      obtain ⟨hl2, hinv2⟩ := key _ (Or.inl (by rw [alloc.vec.Vec.set_val_eq]))
      have ih' := ih k1 _ true (by omega) (by omega) hl2 hinv2
      unfold opt.util.BitSet.union_with_loop at ih'
      dsimp only at ih'
      exact ih'
    · rw [iteF hn]
      simp only [bind_ok, hk1', uncurry_apply_pair]
      have : (a ||| b) = a := by simp only [bne_iff_ne, ne_eq, not_not] at hn; exact hn
      obtain ⟨hl2, hinv2⟩ := key st (Or.inr ⟨rfl, this⟩)
      have ih' := ih k1 st ch (by omega) (by omega) hl2 hinv2
      unfold opt.util.BitSet.union_with_loop at ih'
      dsimp only at ih'
      exact ih'

theorem union_spec (s o : opt.util.BitSet) :
    ∃ ch s', opt.util.BitSet.union_with s o = ok (ch, s') ∧ ∀ j, bmem s' j = (bmem s j || bmem o j) := by
  unfold opt.util.BitSet.union_with
  dsimp only
  have hv : ∃ v : alloc.vec.Vec Std.U64,
      (if alloc.vec.Vec.len o.words > alloc.vec.Vec.len s.words then
          alloc.vec.Vec.resize core.clone.CloneU64 s.words (alloc.vec.Vec.len o.words) 0#u64
        else ok s.words) = ok v ∧ o.words.val.length ≤ v.val.length ∧ ∀ q, wordAt v.val q = wordAt s.words.val q := by
    split
    · rename_i hgt
      obtain ⟨v, hv, hvv⟩ := (spec_iff_ok _ _).1 (alloc.vec.Vec.resize_spec core.clone.CloneU64 s.words (alloc.vec.Vec.len o.words) 0#u64 rfl)
      refine ⟨v, hv, by rw [hvv, List.resize_length]; simp, fun q => by rw [hvv, wordAt_resize _ _ _ (by scalar_tac)]⟩
    · rename_i hle
      exact ⟨s.words, rfl, by scalar_tac, fun _ => rfl⟩
  obtain ⟨v, hv, hvl, hvw⟩ := hv
  rw [hv, bind_ok]
  obtain ⟨st', ch', h1, h2⟩ := union_loop_spec o.words.val s.words.val o.words rfl _ 0#usize v false rfl (by simp) hvl
    (fun q j => by rw [hvw]; simp)
  rw [h1, bind_ok]
  simp only [uncurry_apply_pair]
  refine ⟨ch', _, rfl, fun j => ?_⟩
  rw [bmem_eq, bmem_eq, bmem_eq, h2]


/-! ## Reasoning from a successful run -/

/-- Partial-correctness induction for a terminating-by-measure loop, reasoning from `= ok`. -/
theorem loop_ind {α β} (body : α → Result (ControlFlow α β)) (μ : α → Nat) (I : α → Prop) (Q : β → Prop)
    (hstep : ∀ x, I x → (∀ y, body x = ok (done y) → Q y) ∧
      (∀ x', body x = ok (cont x') → I x' ∧ μ x' < μ x)) :
    ∀ x y, I x → loop body x = ok y → Q y := by
  intro x
  induction h : μ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro y hx hl
    rw [loop.eq_1] at hl
    rw [bind_eq_ok] at hl
    obtain ⟨r, hr, hl⟩ := hl
    cases r with
    | done z => simp at hl; subst hl; exact (hstep x hx).1 z hr
    | cont x' =>
      simp only at hl
      obtain ⟨hi, hμ⟩ := (hstep x hx).2 x' hr
      exact ih (μ x') (h ▸ hμ) x' rfl y hi hl

theorem ite_ok {α} {c : Prop} [Decidable c] {a b : Result α} {y : α} (h : (if c then a else b) = ok y) :
    (c ∧ a = ok y) ∨ (¬ c ∧ b = ok y) := by
  split at h
  · exact Or.inl ⟨by assumption, h⟩
  · exact Or.inr ⟨by assumption, h⟩


theorem sidx_ok {α} (v : Slice α) (i : Std.Usize) (x : α) (h : Slice.index_usize v i = ok x) :
    ∃ hi : i.val < v.val.length, x = v.val[i.val] := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i y hy; simp at h; subst h
    have hi : i.val < v.val.length := by
      by_contra hc; simp [List.getElem?_eq_none (by omega : v.val.length ≤ i.val)] at hy
    refine ⟨hi, ?_⟩
    simp [List.getElem?_eq_getElem hi] at hy; exact hy.symm

theorem vidx_ok {α} (v : alloc.vec.Vec α) (i : Std.Usize) (x : α)
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    ∃ hi : i.val < v.val.length, x = v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  split at h
  · simp at h
  · rename_i y hy; simp at h; subst h
    have hi : i.val < v.val.length := by
      by_contra hc; simp [List.getElem?_eq_none (by omega : v.val.length ≤ i.val)] at hy
    refine ⟨hi, ?_⟩
    simp [List.getElem?_eq_getElem hi] at hy; exact hy.symm

theorem update_ok {α} (v : Slice α) (i : Std.Usize) (x : α) (nv : Slice α) (h : Slice.update v i x = ok nv) :
    i.val < v.val.length ∧ nv.val = v.val.set i.val x := by
  unfold Slice.update at h
  split at h
  · simp at h
  · rename_i y hy; simp at h; subst h
    have hi : i.val < v.val.length := by
      by_contra hc; simp [List.getElem?_eq_none (by omega : v.val.length ≤ i.val)] at hy
    exact ⟨hi, by simp⟩

theorem add1_ok (k k1 : Std.Usize) (h : k + 1#usize = ok k1) : k1.val = k.val + 1 := by
  have := UScalar.add_equiv k 1#usize
  rw [h] at this; simp at this; simpa using this.2.1

theorem none_val : opt.regcheck.LOC_NONE.val = U32.max := by
  unfold opt.regcheck.LOC_NONE; simp [U32.max, U32.rMax, U32.numBits]

theorem cast_usize (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by simp

theorem cast_u32 (x : Std.Usize) (h : x.val ≤ U32.max) : (UScalar.cast .U32 x).val = x.val := by
  obtain ⟨y, hy, hv⟩ := (spec_iff_ok _ _).1 (UScalar.cast_inBounds_spec .U32 x (by scalar_tac))
  simp [lift] at hy; rw [hy]; exact hv

end BeamcCore.Opt.InterfProofs
