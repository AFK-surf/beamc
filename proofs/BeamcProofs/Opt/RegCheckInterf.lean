/-
`beamc_core::opt::regcheck::check_interference`: soundness of the SSA interference and
call-spill checks of `validate_function`, proved directly on the Aeneas extraction in
`BeamcCore/RegCheck/Funs.lean`.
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


/-! ## Locations and the occupancy invariant -/

/-- Location of value `x` (`none` = unassigned or out of range). -/
def locOf (loc : List Std.U32) (x : Nat) : Option Nat :=
  if h : x < loc.length then (if loc[x].val = U32.max then none else some loc[x].val) else none

/-- `occ[l]` names the live value at location `l`, and every live located value is recorded. -/
def Inv (loc occ : List Std.U32) (live : opt.util.BitSet) : Prop :=
  (∀ l (h : l < occ.length), occ[l].val ≠ U32.max → bmem live occ[l].val = true ∧ locOf loc occ[l].val = some l) ∧
  (∀ x l, bmem live x = true → locOf loc x = some l → ∃ h : l < occ.length, occ[l].val = x)

/-- Live located values have pairwise distinct locations. -/
theorem Inv.inj {loc occ live} (h : Inv loc occ live) (x y l : Nat) (hx : bmem live x = true) (hy : bmem live y = true)
    (hlx : locOf loc x = some l) (hly : locOf loc y = some l) : x = y := by
  obtain ⟨h1, e1⟩ := h.2 x l hx hlx
  obtain ⟨h2, e2⟩ := h.2 y l hy hly
  rw [← e1, ← e2]

theorem locOf_lt {loc x l} (h : locOf loc x = some l) : x < loc.length ∧ l = (loc[x]'(by
    unfold locOf at h; split at h <;> simp_all)).val ∧ l ≠ U32.max := by
  unfold locOf at h
  split at h
  · rename_i hx; split at h
    · simp at h
    · simp at h; refine ⟨hx, h.symm, ?_⟩; rw [← h]; assumption
  · simp at h

theorem locOf_some {loc : List Std.U32} {x : Nat} (hx : x < loc.length) (hn : loc[x].val ≠ U32.max) :
    locOf loc x = some loc[x].val := by
  simp [locOf, hx, hn]

theorem locOf_none {loc : List Std.U32} {x : Nat} (h : ¬ (x < loc.length ∧ ∃ hx : x < loc.length, loc[x].val ≠ U32.max)) :
    locOf loc x = none := by
  unfold locOf; split
  · rename_i hx; split
    · rfl
    · exact absurd ⟨hx, hx, by assumption⟩ h
  · rfl


theorem sidx {α} (v : Slice α) (i : Std.Usize) (h : i.val < v.val.length) :
    Slice.index_usize v i = ok v.val[i.val] := by
  obtain ⟨x, hx, rfl⟩ := (spec_iff_ok _ _).1 (Slice.index_usize_spec v i h)
  exact hx

/-- One step of `add_live` on a value `x`: insert it; if it is new and located, claim its
location (failing if another value holds it). -/
theorem add_one_inv (loc occ : List Std.U32) (live live1 : opt.util.BitSet) (x : Nat) (occ' : List Std.U32)
    (hll : loc.length ≤ U32.max)
    (hlive1 : ∀ j, bmem live1 j = (bmem live j || decide (j = x)))
    (hinv : Inv loc occ live)
    (hocc : (bmem live x = true ∧ occ' = occ) ∨ (bmem live x = false ∧ locOf loc x = none ∧ occ' = occ) ∨
      (bmem live x = false ∧ ∃ l, ∃ hl : l < occ.length, locOf loc x = some l ∧
        (occ[l].val = U32.max ∨ occ[l].val = x) ∧ ∃ xv : Std.U32, xv.val = x ∧ occ' = occ.set l xv)) :
    Inv loc occ' live1 := by
  obtain ⟨I1, I2⟩ := hinv
  rcases hocc with ⟨hx, rfl⟩ | ⟨hx, hn, rfl⟩ | ⟨hx, l, hl, hlx, ho, xv, hxv, rfl⟩
  · refine ⟨fun l h hne => ?_, fun y l hy hly => ?_⟩
    · obtain ⟨a, b⟩ := I1 l h hne; exact ⟨by rw [hlive1, a]; simp, b⟩
    · rw [hlive1] at hy
      by_cases e : y = x
      · subst e; exact I2 y l hx hly
      · simp [e] at hy; exact I2 y l hy hly
  · refine ⟨fun l h hne => ?_, fun y l hy hly => ?_⟩
    · obtain ⟨a, b⟩ := I1 l h hne; exact ⟨by rw [hlive1, a]; simp, b⟩
    · rw [hlive1] at hy
      by_cases e : y = x
      · subst e; rw [hn] at hly; simp at hly
      · simp [e] at hy; exact I2 y l hy hly
  · -- `occ[l]` cannot hold `x` (it is not live), so it was free
    have hfree : occ[l].val = U32.max := by
      rcases ho with ho | ho
      · exact ho
      · exfalso
        have := I1 l hl (by rw [ho]; have := (locOf_lt hlx).1; omega)
        rw [ho, hx] at this; simp at this
    refine ⟨fun l' h hne => ?_, fun y l' hy hly => ?_⟩
    · rw [List.length_set] at h
      by_cases e : l' = l
      · subst e; simp [hxv] at hne ⊢; exact ⟨by rw [hlive1]; simp, hlx⟩
      · rw [List.getElem_set_ne (Ne.symm e)] at hne ⊢
        obtain ⟨a, b⟩ := I1 l' h hne; exact ⟨by rw [hlive1, a]; simp, b⟩
    · rw [hlive1] at hy
      by_cases e : y = x
      · subst e; rw [hlx] at hly; simp at hly; subst hly
        exact ⟨by simp; exact hl, by simp [hxv]⟩
      · simp [e] at hy
        obtain ⟨h', e'⟩ := I2 y l' hy hly
        by_cases e2 : l' = l
        · subst e2; rw [hfree] at e'
          have := (locOf_lt hly).1; omega
        · exact ⟨by simp; exact h', by rw [List.getElem_set_ne (Ne.symm e2)]; exact e'⟩


theorem add_live_ok (live : opt.util.BitSet) (vs : Slice ssa.ValId) (loc occ : Slice Std.U32)
    (hll : loc.val.length ≤ U32.max) (ok' : Bool) (live' : opt.util.BitSet) (occ' : Slice Std.U32)
    (h : opt.regcheck.add_live live vs loc occ = ok (ok', live', occ')) :
    (∀ j, bmem live' j = (bmem live j || decide (j ∈ vs.val.map (·.val)))) ∧
    occ'.val.length = occ.val.length ∧
    (ok' = true → Inv loc.val occ.val live → Inv loc.val occ'.val live') := by
  unfold opt.regcheck.add_live opt.regcheck.add_live_loop at h
  refine loop_ind _ (fun (x : opt.util.BitSet × Slice Std.U32 × Bool × Std.Usize) => vs.val.length - x.2.2.2.val)
    (fun x => x.2.2.2.val ≤ vs.val.length ∧
      (∀ j, bmem x.1 j = (bmem live j || decide (j ∈ (vs.val.take x.2.2.2.val).map (·.val)))) ∧
      x.2.1.val.length = occ.val.length ∧
      (x.2.2.1 = true → Inv loc.val occ.val live → Inv loc.val x.2.1.val x.1))
    (fun (y : Bool × opt.util.BitSet × Slice Std.U32) =>
      (∀ j, bmem y.2.1 j = (bmem live j || decide (j ∈ vs.val.map (·.val)))) ∧
      y.2.2.val.length = occ.val.length ∧ (y.1 = true → Inv loc.val occ.val live → Inv loc.val y.2.2.val y.2.1))
    ?_ _ _ ⟨by simp, fun j => by simp, rfl, fun _ h => h⟩ h
  rintro ⟨l1, o1, b1, k⟩ ⟨hk, hmem, hlen, hinv⟩
  simp only at hk hmem hlen hinv
  constructor
  · intro y hy
    simp only [opt.regcheck.add_live_loop.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok, uncurry_apply_pair] at hy
    · rename_i hge
      simp at hy; subst hy
      have : k.val = vs.val.length := by scalar_tac
      rw [this, List.take_length] at hmem
      exact ⟨hmem, hlen, hinv⟩
  · intro x' hx'
    simp only [opt.regcheck.add_live_loop.body] at hx'
    split at hx'
    · rename_i hlt
      have hk' : k.val < vs.val.length := by scalar_tac
      rw [sidx _ _ hk'] at hx'
      simp only [bind_tc_eq, bind_ok, lift] at hx'
      obtain ⟨l2, hins, hl2⟩ := insert_spec l1 (UScalar.cast .Usize vs.val[k.val])
      rw [hins, bind_ok] at hx'
      simp only [uncurry_apply_pair] at hx'
      rw [bind_eq_ok] at hx'
      obtain ⟨⟨l3, o3, b3⟩, hm, hx'⟩ := hx'
      simp only [uncurry_apply_pair] at hx'
      rw [bind_eq_ok] at hx'
      obtain ⟨k1, hk1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hk1v := add1_ok k k1 hk1
      set xv := vs.val[k.val] with hxv
      have hcx : (UScalar.cast .Usize xv).val = xv.val := cast_usize xv
      rw [hcx] at hl2
      have htake : vs.val.take (k.val + 1) = vs.val.take k.val ++ [xv] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk']; rfl
      -- shape of the step result
      have hxle : xv.val ≤ U32.max := by scalar_tac
      have hres : (∀ j, bmem l3 j = (bmem l1 j || decide (j = xv.val))) ∧
          o3.val.length = o1.val.length ∧ (b3 = true → b1 = true ∧ (Inv loc.val o1.val l1 → Inv loc.val o3.val l3)) := by
        have hl3' : ∀ (hl23 : l3 = l2), ∀ j, bmem l3 j = (bmem l1 j || decide (j = xv.val)) := by
          intro hl23 j; rw [hl23, hl2]
        have easy : ∀ (hocc : (bmem l1 xv.val = true) ∨ (bmem l1 xv.val = false ∧ locOf loc.val xv.val = none)),
            l3 = l2 → o3 = o1 → b3 = b1 → (∀ j, bmem l3 j = (bmem l1 j || decide (j = xv.val))) ∧
            o3.val.length = o1.val.length ∧ (b3 = true → b1 = true ∧ (Inv loc.val o1.val l1 → Inv loc.val o3.val l3)) := by
          intro hocc e1 e2 e3
          refine ⟨hl3' e1, by rw [e2], fun hb => ⟨e3 ▸ hb, fun hi => ?_⟩⟩
          rw [e2]
          apply add_one_inv loc.val o1.val l1 l3 xv.val o1.val hll (hl3' e1) hi
          rcases hocc with h | ⟨h, hn⟩
          · exact Or.inl ⟨h, rfl⟩
          · exact Or.inr (Or.inl ⟨h, hn, rfl⟩)
        by_cases hb : bmem l1 xv.val = true
        · rw [iteF (by simp [hb])] at hm; simp at hm; obtain ⟨e1, e2, e3⟩ := hm
          exact easy (Or.inl hb) e1.symm e2.symm e3.symm
        · simp at hb
          rw [iteT (by simp [hb])] at hm
          by_cases hxl : UScalar.cast .Usize xv < Slice.len loc
          · rw [iteT hxl] at hm
            have hxl' : xv.val < loc.val.length := by rw [← hcx]; scalar_tac
            rw [sidx _ _ (by rw [hcx]; exact hxl'), bind_ok] at hm
            simp only [hcx] at hm
            by_cases hn : loc.val[xv.val] != opt.regcheck.LOC_NONE
            · rw [iteT hn] at hm
              have hn' : loc.val[xv.val].val ≠ U32.max := by
                rw [← none_val]; intro e; simp [UScalar.eq_of_val_eq e] at hn
              have hloc := locOf_some hxl' hn'
              try simp only [lift, bind_ok, bind_tc_eq] at hm
              rw [bind_eq_ok] at hm; obtain ⟨o, ho, hm⟩ := hm
              obtain ⟨hol, rfl⟩ := sidx_ok _ _ _ ho
              rw [cast_usize] at hol
              rw [bind_eq_ok] at hm; obtain ⟨⟨l4, b4⟩, hm4, hm⟩ := hm
              simp only [uncurry_apply_pair, bind_ok] at hm
              rw [bind_eq_ok] at hm; obtain ⟨s5, hs5, hm⟩ := hm
              simp at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
              obtain ⟨-, hs5v⟩ := update_ok _ _ _ _ hs5
              have hol' : loc.val[xv.val].val < o1.val.length := hol
              have hl4 : l4 = l2 ∧ (b4 = true → b1 = true ∧
                  ((o1.val[loc.val[xv.val].val]'hol').val = U32.max ∨
                   (o1.val[loc.val[xv.val].val]'hol').val = xv.val)) := by
                simp only [cast_usize] at hm4
                split at hm4
                · rename_i hne
                  split at hm4
                  · simp at hm4; obtain ⟨rfl, rfl⟩ := hm4; exact ⟨rfl, fun h => by simp at h⟩
                  · rename_i heq
                    rw [bind_ok] at hm4
                    simp at hm4; obtain ⟨rfl, rfl⟩ := hm4
                    refine ⟨rfl, fun h => ⟨h, Or.inr ?_⟩⟩
                    simp at heq; exact heq
                · rename_i heq; simp at hm4; obtain ⟨rfl, rfl⟩ := hm4
                  refine ⟨rfl, fun h => ⟨h, Or.inl ?_⟩⟩
                  simp at heq; rw [← none_val, ← heq]
              obtain ⟨hl42, hb4⟩ := hl4
              subst hl42
              refine ⟨hl3' rfl, by rw [hs5v, List.length_set], fun hb' => ⟨(hb4 hb').1, fun hi => ?_⟩⟩
              rw [hs5v]
              apply add_one_inv loc.val o1.val l1 l4 xv.val _ hll (hl3' rfl) hi
              refine Or.inr (Or.inr ⟨hb, loc.val[xv.val].val, hol', hloc, (hb4 hb').2,
                UScalar.cast .U32 (UScalar.cast .Usize xv), by rw [cast_u32 _ (by rw [hcx]; exact hxle), hcx], ?_⟩)
              simp only [cast_usize]
            · rw [iteF hn] at hm; simp at hm; obtain ⟨e1, e2, e3⟩ := hm
              refine easy (Or.inr ⟨hb, locOf_none ?_⟩) e1.symm e2.symm e3.symm
              rintro ⟨-, h1, h2⟩; apply h2; simp at hn; rw [hn, none_val]
          · rw [iteF hxl] at hm; simp at hm; obtain ⟨e1, e2, e3⟩ := hm
            refine easy (Or.inr ⟨hb, locOf_none ?_⟩) e1.symm e2.symm e3.symm
            rintro ⟨h1, -⟩; apply hxl; rw [← hcx] at h1; scalar_tac
      obtain ⟨hm3, hl3, hi3⟩ := hres
      refine ⟨⟨by simp; omega, fun j => ?_, by rw [hl3, hlen], fun hb hi0 => (hi3 hb).2 (hinv (hi3 hb).1 hi0)⟩, by simp; omega⟩
      · rw [hm3, hmem, hk1v, htake]; simp [List.map_append, Bool.or_assoc]
    · simp at hx'


theorem occupy_all_ok (live : opt.util.BitSet) (loc occ : Slice Std.U32)
    (hll : loc.val.length ≤ U32.max) (hfree : ∀ l (h : l < occ.val.length), occ.val[l].val = U32.max)
    (ok' : Bool) (occ' : Slice Std.U32) (h : opt.regcheck.occupy_all live loc occ = ok (ok', occ')) :
    occ'.val.length = occ.val.length ∧ (ok' = true → Inv loc.val occ'.val live) := by
  unfold opt.regcheck.occupy_all opt.regcheck.occupy_all_loop at h
  refine loop_ind _ (fun (x : Slice Std.U32 × Bool × Std.Usize) => loc.val.length - x.2.2.val)
    (fun x => x.2.2.val ≤ loc.val.length ∧ x.1.val.length = occ.val.length ∧
      (x.2.1 = true →
        (∀ l (h : l < x.1.val.length), x.1.val[l].val ≠ U32.max →
          x.1.val[l].val < x.2.2.val ∧ bmem live x.1.val[l].val = true ∧ locOf loc.val x.1.val[l].val = some l) ∧
        (∀ y l, y < x.2.2.val → bmem live y = true → locOf loc.val y = some l →
          ∃ h : l < x.1.val.length, x.1.val[l].val = y)))
    (fun (y : Bool × Slice Std.U32) => y.2.val.length = occ.val.length ∧ (y.1 = true → Inv loc.val y.2.val live))
    ?_ _ _ ⟨by simp, rfl, fun _ => ⟨fun l h hne => absurd (hfree l h) hne, fun y l hy => by simp at hy⟩⟩ h
  rintro ⟨o1, b1, x⟩ ⟨hx, hlen, hinv⟩
  simp only at hx hlen hinv
  constructor
  · intro y hy
    simp only [opt.regcheck.occupy_all_loop.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok, uncurry_apply_pair] at hy
    · rename_i hge
      simp at hy; subst hy
      have hxe : x.val = loc.val.length := by scalar_tac
      refine ⟨hlen, fun hb => ?_⟩
      obtain ⟨I1, I2⟩ := hinv hb
      refine ⟨fun l h hne => (I1 l h hne).2, fun y l hy hly => I2 y l ?_ hy hly⟩
      rw [hxe]; exact (locOf_lt hly).1
  · intro x' hx'
    simp only [opt.regcheck.occupy_all_loop.body] at hx'
    split at hx'
    · rename_i hlt
      have hxl : x.val < loc.val.length := by scalar_tac
      rw [contains_eq, bind_ok] at hx'
      rw [bind_eq_ok] at hx'
      obtain ⟨⟨o3, b3⟩, hm, hx'⟩ := hx'
      simp only [uncurry_apply_pair] at hx'
      rw [bind_eq_ok] at hx'
      obtain ⟨x1, hx1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hx1v := add1_ok x x1 hx1
      refine ⟨⟨by simp; omega, ?_, ?_⟩, by simp; omega⟩
      · split at hm
        · rw [sidx _ _ hxl, bind_ok] at hm
          split at hm
          · simp only [lift, bind_ok] at hm
            rw [bind_eq_ok] at hm; obtain ⟨o, ho, hm⟩ := hm
            obtain ⟨hol, rfl⟩ := sidx_ok _ _ _ ho
            rw [bind_eq_ok] at hm; obtain ⟨b4, -, hm⟩ := hm
            rw [bind_eq_ok] at hm; obtain ⟨s5, hs5, hm⟩ := hm
            simp at hm; obtain ⟨rfl, rfl⟩ := hm
            rw [(update_ok _ _ _ _ hs5).2, List.length_set]; exact hlen
          · simp at hm; obtain ⟨rfl, rfl⟩ := hm; exact hlen
        · simp at hm; obtain ⟨rfl, rfl⟩ := hm; exact hlen
      · intro hb3
        dsimp only at hb3 ⊢
        rw [hx1v]
        have hxle : x.val ≤ U32.max := by omega
        split at hm
        · rename_i hbx
          rw [sidx _ _ hxl, bind_ok] at hm
          split at hm
          · rename_i hn
            have hn' : loc.val[x.val].val ≠ U32.max := by
              rw [← none_val]; intro e; simp [UScalar.eq_of_val_eq e] at hn
            have hloc := locOf_some hxl hn'
            simp only [lift, bind_ok] at hm
            rw [bind_eq_ok] at hm; obtain ⟨o, ho, hm⟩ := hm
            obtain ⟨hol, rfl⟩ := sidx_ok _ _ _ ho
            rw [cast_usize] at hol
            rw [bind_eq_ok] at hm; obtain ⟨b4, hb4, hm⟩ := hm
            rw [bind_eq_ok] at hm; obtain ⟨s5, hs5, hm⟩ := hm
            simp at hm; obtain ⟨rfl, rfl⟩ := hm
            have hs5v := (update_ok _ _ _ _ hs5).2
            simp only [cast_usize] at hs5v
            -- the slot was free
            have hfr : b1 = true ∧ (o1.val[loc.val[x.val].val]'hol).val = U32.max := by
              simp only [cast_usize] at hb4
              split at hb4
              · rename_i hne
                split at hb4
                · simp at hb4; subst hb4; simp at hb3
                · rename_i heq; simp at hb4; subst hb4
                  exfalso
                  have := ((hinv hb3).1 _ hol (by rw [← none_val]; intro e; simp [UScalar.eq_of_val_eq e] at hne)).1
                  simp at heq; rw [heq] at this; omega
              · rename_i heq; simp at hb4; subst hb4
                exact ⟨hb3, by simp at heq; rw [← none_val, ← heq]⟩
            obtain ⟨I1, I2⟩ := hinv hfr.1
            have hxv := cast_u32 x hxle
            constructor
            · intro l h hne
              have h' : l < o1.val.length := by rw [hs5v, List.length_set] at h; exact h
              have hg : s5.val[l] = (o1.val.set loc.val[x.val].val (UScalar.cast .U32 x))[l]'(by simpa using h') := by
                simp only [hs5v]
              rw [hg] at hne ⊢
              clear hg
              by_cases e : l = loc.val[x.val].val
              · subst e; simp [hxv] at hne ⊢
                exact ⟨hbx, hloc⟩
              · rw [List.getElem_set_ne (Ne.symm e)] at hne ⊢
                obtain ⟨a, b, c⟩ := I1 l h' hne; exact ⟨by omega, b, c⟩
            · intro y l hy hby hly
              rw [hs5v]
              by_cases e : y = x.val
              · subst e; rw [hloc] at hly; simp at hly; subst hly
                exact ⟨by simp; exact hol, by simp [hxv]⟩
              · obtain ⟨h', e'⟩ := I2 y l (by omega) hby hly
                by_cases e2 : l = loc.val[x.val].val
                · subst e2; rw [hfr.2] at e'; omega
                · exact ⟨by simp; exact h', by rw [List.getElem_set_ne (Ne.symm e2)]; exact e'⟩
          · rename_i hn
            simp at hm; obtain ⟨rfl, rfl⟩ := hm
            obtain ⟨I1, I2⟩ := hinv hb3
            refine ⟨fun l h hne => ?_, fun y l hy hby hly => ?_⟩
            · obtain ⟨a, b, c⟩ := I1 l h hne; exact ⟨by omega, b, c⟩
            · by_cases e : y = x.val
              · subst e; simp at hn
                rw [locOf_none (by rintro ⟨-, h1, h2⟩; apply h2; rw [hn, none_val])] at hly; simp at hly
              · exact I2 y l (by omega) hby hly
        · rename_i hbx
          simp at hm; obtain ⟨rfl, rfl⟩ := hm
          obtain ⟨I1, I2⟩ := hinv hb3
          refine ⟨fun l h hne => ?_, fun y l hy hby hly => ?_⟩
          · obtain ⟨a, b, c⟩ := I1 l h hne; exact ⟨by omega, b, c⟩
          · by_cases e : y = x.val
            · subst e; simp at hbx; rw [hbx] at hby; simp at hby
            · exact I2 y l (by omega) hby hly
    · simp at hx'


theorem collides_ok (st : opt.util.BitSet) (dv : Std.Usize) (dl : Std.U32) (loc : Slice Std.U32) (c : Bool)
    (h : opt.regcheck.collides st dv dl loc = ok c) (hc : c = false) :
    ∀ x (hx : x < loc.val.length), x ≠ dv.val → bmem st x = true → loc.val[x] ≠ dl := by
  unfold opt.regcheck.collides opt.regcheck.collides_loop at h
  refine loop_ind _ (fun (z : Std.Usize × Bool) => loc.val.length - z.1.val)
    (fun z => z.1.val ≤ loc.val.length ∧ (z.2 = false →
      ∀ x (hx : x < loc.val.length), x < z.1.val → x ≠ dv.val → bmem st x = true → loc.val[x] ≠ dl))
    (fun c => c = false → ∀ x (hx : x < loc.val.length), x ≠ dv.val → bmem st x = true → loc.val[x] ≠ dl)
    ?_ _ _ ⟨by simp, fun _ x _ h => by simp at h⟩ h hc
  rintro ⟨x, c1⟩ ⟨hx, hinv⟩
  simp only at hx hinv
  constructor
  · intro y hy
    simp only [opt.regcheck.collides_loop.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok] at hy
    · simp at hy; subst hy
      intro hc' z hz hne hb
      exact hinv hc' z hz (by scalar_tac) hne hb
  · intro x' hx'
    simp only [opt.regcheck.collides_loop.body] at hx'
    split at hx'
    · rename_i hlt
      have hxl : x.val < loc.val.length := by scalar_tac
      rw [bind_eq_ok] at hx'
      obtain ⟨c2, hm, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'
      obtain ⟨x1, hx1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hx1v := add1_ok x x1 hx1
      refine ⟨⟨by simp; omega, fun hc2 z hz hzx hne hb => ?_⟩, by simp; omega⟩
      simp only at hc2 hzx
      have step : c2 = false → c1 = false ∧ (x.val ≠ dv.val → bmem st x.val = true → loc.val[x.val] ≠ dl) := by
        intro hc2
        split at hm
        · rename_i hne'
          rw [contains_eq, bind_ok] at hm
          split at hm
          · rw [sidx _ _ hxl, bind_ok] at hm
            split at hm
            · simp at hm; rw [hm] at hc2; simp at hc2
            · rename_i hneq; simp at hm; subst hm
              exact ⟨hc2, fun _ _ => hneq⟩
          · rename_i hb'; simp at hm; subst hm
            exact ⟨hc2, fun _ hb2 => by simp_all⟩
        · rename_i heq; simp at hm; subst hm
          exact ⟨hc2, fun hne2 => by simp at heq; exact absurd (by scalar_tac) hne2⟩
      obtain ⟨hc1, hx0⟩ := step hc2
      rw [hx1v] at hzx
      by_cases e : z = x.val
      · subst e; exact hx0 hne hb
      · exact hinv hc1 z hz (by omega) hne hb
    · simp at hx'


/-! ## Error codes -/

theorem c_ok : opt.regcheck.INTERF_OK = 0#u8 := by unfold opt.regcheck.INTERF_OK; rfl
theorem c_live_out : opt.regcheck.INTERF_LIVE_OUT = 1#u8 := by unfold opt.regcheck.INTERF_LIVE_OUT; rfl
theorem c_term : opt.regcheck.INTERF_TERM = 2#u8 := by unfold opt.regcheck.INTERF_TERM; rfl
theorem c_def_live : opt.regcheck.INTERF_DEF_LIVE = 3#u8 := by unfold opt.regcheck.INTERF_DEF_LIVE; rfl
theorem c_def_side : opt.regcheck.INTERF_DEF_SIDE = 4#u8 := by unfold opt.regcheck.INTERF_DEF_SIDE; rfl
theorem c_def_def : opt.regcheck.INTERF_DEF_DEF = 5#u8 := by unfold opt.regcheck.INTERF_DEF_DEF; rfl
theorem c_call : opt.regcheck.INTERF_CALL = 6#u8 := by unfold opt.regcheck.INTERF_CALL; rfl
theorem c_operand : opt.regcheck.INTERF_OPERAND = 7#u8 := by unfold opt.regcheck.INTERF_OPERAND; rfl
theorem c_side : opt.regcheck.INTERF_SIDE = 8#u8 := by unfold opt.regcheck.INTERF_SIDE; rfl
theorem c_param_live : opt.regcheck.INTERF_PARAM_LIVE = 9#u8 := by unfold opt.regcheck.INTERF_PARAM_LIVE; rfl
theorem c_param_param : opt.regcheck.INTERF_PARAM_PARAM = 10#u8 := by unfold opt.regcheck.INTERF_PARAM_PARAM; rfl

/-- The first-error-wins update `if e == OK { e = code }`. -/
theorem first_err (e code : Std.U8) (hc : code ≠ 0#u8) (e' : Std.U8)
    (h : (if e = opt.regcheck.INTERF_OK then ok code else ok e : Result Std.U8) = ok e') :
    e' = 0#u8 → False := by
  rw [c_ok] at h
  split at h <;> simp at h <;> subst h <;> intro h' <;> simp_all

theorem check_params_inner_ok (params : Slice ssa.ValId) (loc : Slice Std.U32) (e : Std.U8) (pl : Std.U32)
    (pj : Std.Usize) (e' : Std.U8) (h : opt.regcheck.check_params_loop0_loop0 params loc e pl pj = ok e')
    (he : e' = 0#u8) : e = 0#u8 ∧ ∀ q (hq : q < params.val.length), pj.val ≤ q →
      ∃ hv : params.val[q].val < loc.val.length, loc.val[params.val[q].val] ≠ pl := by
  unfold opt.regcheck.check_params_loop0_loop0 at h
  refine loop_ind _ (fun (z : Std.U8 × Std.Usize) => params.val.length - z.2.val)
    (fun z => (z.1 = 0#u8 → e = 0#u8 ∧ ∀ q (hq : q < params.val.length), pj.val ≤ q → q < z.2.val →
      ∃ hv : params.val[q].val < loc.val.length, loc.val[params.val[q].val] ≠ pl) ∧ pj.val ≤ z.2.val)
    (fun e2 => e2 = 0#u8 → e = 0#u8 ∧ ∀ q (hq : q < params.val.length), pj.val ≤ q →
      ∃ hv : params.val[q].val < loc.val.length, loc.val[params.val[q].val] ≠ pl)
    ?_ _ _ ⟨fun h0 => ⟨h0, fun q _ h1 h2 => by simp at h2; omega⟩, le_rfl⟩ h he
  rintro ⟨e1, p1⟩ ⟨hinv, hp⟩
  simp only at hinv hp
  constructor
  · intro y hy
    simp only [opt.regcheck.check_params_loop0_loop0.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy
      intro h0; obtain ⟨a, b⟩ := hinv h0
      exact ⟨a, fun q hq h1 => b q hq h1 (by scalar_tac)⟩
  · intro x' hx'
    simp only [opt.regcheck.check_params_loop0_loop0.body] at hx'
    split at hx'
    · rename_i hlt
      have hpl : p1.val < params.val.length := by scalar_tac
      rw [sidx _ _ hpl] at hx'
      simp only [bind_ok, lift] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨i2, hi2, hx'⟩ := hx'
      obtain ⟨hil, rfl⟩ := sidx_ok _ _ _ hi2
      rw [cast_usize] at hil
      rw [bind_eq_ok] at hx'; obtain ⟨e2, he2, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨p2, hp2, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hp2v := add1_ok _ _ hp2
      refine ⟨⟨fun h0 => ?_, by simp; omega⟩, by simp; omega⟩
      simp only at h0 ⊢
      have : e1 = 0#u8 ∧ loc.val[params.val[p1.val].val] ≠ pl := by
        simp only [cast_usize] at he2
        split at he2
        · rw [c_param_param] at he2; exact absurd h0 (first_err e1 10#u8 (by decide) e2 he2)
        · rename_i hne; simp at he2; subst he2; exact ⟨h0, hne⟩
      obtain ⟨a, b⟩ := hinv this.1
      refine ⟨a, fun q hq h1 h2 => ?_⟩
      rw [hp2v] at h2
      by_cases e : q = p1.val
      · subst e; exact ⟨hil, this.2⟩
      · exact b q hq h1 (by omega)
    · simp at hx'


/-- What `check_params` guarantees for parameter `i`. -/
def ParamOK (params : List ssa.ValId) (loc occ : List Std.U32) (i : Nat) (hi : i < params.length) : Prop :=
  ∃ hv : params[i].val < loc.length, loc[params[i].val].val ≠ U32.max →
    (∃ hl : loc[params[i].val].val < occ.length,
      occ[loc[params[i].val].val].val = U32.max ∨ occ[loc[params[i].val].val].val = params[i].val) ∧
    ∀ q (hq : q < params.length), i < q →
      ∃ hv' : params[q].val < loc.length, loc[params[q].val] ≠ loc[params[i].val]

theorem check_params_ok (params : Slice ssa.ValId) (loc occ : Slice Std.U32) (e : Std.U8)
    (h : opt.regcheck.check_params params loc occ = ok e) (he : e = 0#u8) :
    ∀ i (hi : i < params.val.length), ParamOK params.val loc.val occ.val i hi := by
  unfold opt.regcheck.check_params opt.regcheck.check_params_loop0 at h
  rw [c_ok] at h
  refine loop_ind _ (fun (z : Std.U8 × Std.Usize) => params.val.length - z.2.val)
    (fun z => z.1 = 0#u8 → ∀ i (hi : i < params.val.length), i < z.2.val → ParamOK params.val loc.val occ.val i hi)
    (fun e2 => e2 = 0#u8 → ∀ i (hi : i < params.val.length), ParamOK params.val loc.val occ.val i hi)
    ?_ _ _ (fun _ i _ h => by simp at h) h he
  rintro ⟨e1, p1⟩ hinv
  simp only at hinv
  constructor
  · intro y hy
    simp only [opt.regcheck.check_params_loop0.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok, uncurry_apply_pair] at hy
      obtain ⟨_, _, _, _, _, _, hy⟩ := hy
      split at hy <;> simp [bind_tc_eq, bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy
      intro h0 i hi; exact hinv h0 i hi (by scalar_tac)
  · intro x' hx'
    simp only [opt.regcheck.check_params_loop0.body] at hx'
    split at hx'
    · rename_i hlt
      have hpl : p1.val < params.val.length := by scalar_tac
      rw [sidx _ _ hpl] at hx'
      simp only [bind_ok, lift] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨pl, hplv, hx'⟩ := hx'
      obtain ⟨hil, rfl⟩ := sidx_ok _ _ _ hplv
      rw [cast_usize] at hil
      split at hx'
      · rename_i hn
        have hn' : (loc.val[params.val[p1.val].val]).val ≠ U32.max := by
          rw [← none_val]; intro e; simp [cast_usize, UScalar.eq_of_val_eq e] at hn
        simp only [cast_usize, bind_ok, lift] at hx'
        rw [bind_eq_ok] at hx'; obtain ⟨o, ho, hx'⟩ := hx'
        obtain ⟨hol, rfl⟩ := sidx_ok _ _ _ ho
        rw [bind_eq_ok] at hx'; obtain ⟨e2, he2, hx'⟩ := hx'
        rw [bind_eq_ok] at hx'; obtain ⟨pj, hpj, hx'⟩ := hx'
        rw [bind_eq_ok] at hx'; obtain ⟨e3, he3, hx'⟩ := hx'
        rw [bind_eq_ok] at hx'; obtain ⟨p2, hp2, hx'⟩ := hx'
        simp at hx'; subst hx'
        have hp2v := add1_ok _ _ hp2
        have hpjv := add1_ok _ _ hpj
        refine ⟨fun h0 i hi hi2 => ?_, by simp; omega⟩
        simp only at h0 hi2
        obtain ⟨he2', hrest⟩ := check_params_inner_ok params loc e2 _ pj e3 he3 h0
        have hocc : (occ.val[loc.val[params.val[p1.val].val].val]'(by simpa using hol)).val = U32.max ∨
            (occ.val[loc.val[params.val[p1.val].val].val]'(by simpa using hol)).val = params.val[p1.val].val := by
          split at he2
          · rename_i hne
            split at he2
            · rw [c_param_live] at he2; exact absurd he2' (first_err e1 9#u8 (by decide) e2 he2)
            · rename_i heq; simp at he2; right; simp at heq; exact heq
          · rename_i heq; simp at he2; left; simp at heq; rw [← none_val]; exact heq
        have he1 : e1 = 0#u8 := by
          split at he2
          · split at he2
            · rw [c_param_live] at he2; exact absurd he2' (first_err e1 9#u8 (by decide) e2 he2)
            · simp at he2; rw [he2]; exact he2'
          · simp at he2; rw [he2]; exact he2'
        rw [hp2v] at hi2
        by_cases e : i = p1.val
        · subst e
          refine ⟨hil, fun _ => ⟨⟨by simpa using hol, hocc⟩, fun q hq hiq => ?_⟩⟩
          obtain ⟨hv, hne⟩ := hrest q hq (by rw [hpjv]; omega)
          exact ⟨hv, by simpa using hne⟩
        · exact hinv he1 i hi (by omega)
      · rename_i hn
        rw [bind_eq_ok] at hx'; obtain ⟨p2, hp2, hx'⟩ := hx'
        simp at hx'; subst hx'
        have hp2v := add1_ok _ _ hp2
        refine ⟨fun h0 i hi hi2 => ?_, by simp; omega⟩
        simp only at h0 hi2
        rw [hp2v] at hi2
        by_cases e : i = p1.val
        · subst e
          refine ⟨hil, fun hne => absurd ?_ hne⟩
          simp at hn; rw [← none_val]; simpa using hn
        · exact hinv h0 i hi (by omega)
    · simp at hx'


/-! ## `check_instr`: the definitions of one instruction -/

theorem defdef_inner_ok (loc : Slice Std.U32) (e : Std.U8) (ds : alloc.vec.Vec ssa.ValId) (dl : Std.U32)
    (pj : Std.Usize) (e' : Std.U8) (h : opt.regcheck.check_instr_loop0_loop0 loc e ds dl pj = ok e')
    (he : e' = 0#u8) : e = 0#u8 ∧ ∀ q (hq : q < ds.val.length), pj.val ≤ q →
      ∃ hv : ds.val[q].val < loc.val.length, loc.val[ds.val[q].val] ≠ dl := by
  unfold opt.regcheck.check_instr_loop0_loop0 at h
  refine loop_ind _ (fun (z : Std.U8 × Std.Usize) => ds.val.length - z.2.val)
    (fun z => (z.1 = 0#u8 → e = 0#u8 ∧ ∀ q (hq : q < ds.val.length), pj.val ≤ q → q < z.2.val →
      ∃ hv : ds.val[q].val < loc.val.length, loc.val[ds.val[q].val] ≠ dl) ∧ pj.val ≤ z.2.val)
    (fun e2 => e2 = 0#u8 → e = 0#u8 ∧ ∀ q (hq : q < ds.val.length), pj.val ≤ q →
      ∃ hv : ds.val[q].val < loc.val.length, loc.val[ds.val[q].val] ≠ dl)
    ?_ _ _ ⟨fun h0 => ⟨h0, fun q _ h1 h2 => by simp at h2; omega⟩, le_rfl⟩ h he
  rintro ⟨e1, p1⟩ ⟨hinv, hp⟩
  simp only at hinv hp
  constructor
  · intro y hy
    simp only [opt.regcheck.check_instr_loop0_loop0.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy
      intro h0; obtain ⟨a, b⟩ := hinv h0
      exact ⟨a, fun q hq h1 => b q hq h1 (by scalar_tac)⟩
  · intro x' hx'
    simp only [opt.regcheck.check_instr_loop0_loop0.body] at hx'
    split at hx'
    · rename_i hlt
      have hpl : p1.val < ds.val.length := by scalar_tac
      rw [bind_eq_ok] at hx'; obtain ⟨vi, hvi, hx'⟩ := hx'
      obtain ⟨hvil, hvi'⟩ := vidx_ok _ _ _ hvi
      subst hvi'
      simp only [bind_ok, lift] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨i2, hi2, hx'⟩ := hx'
      obtain ⟨hil, rfl⟩ := sidx_ok _ _ _ hi2
      rw [cast_usize] at hil
      rw [bind_eq_ok] at hx'; obtain ⟨e2, he2, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨p2, hp2, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hp2v := add1_ok _ _ hp2
      refine ⟨⟨fun h0 => ?_, by simp; omega⟩, by simp; omega⟩
      simp only at h0 ⊢
      have : e1 = 0#u8 ∧ loc.val[ds.val[p1.val].val] ≠ dl := by
        simp only [cast_usize] at he2
        split at he2
        · rw [c_def_def] at he2; exact absurd h0 (first_err e1 5#u8 (by decide) e2 he2)
        · rename_i hne; simp at he2; subst he2; exact ⟨h0, hne⟩
      obtain ⟨a, b⟩ := hinv this.1
      refine ⟨a, fun q hq h1 h2 => ?_⟩
      rw [hp2v] at h2
      by_cases e : q = p1.val
      · subst e; exact ⟨hil, this.2⟩
      · exact b q hq h1 (by omega)
    · simp at hx'

/-- What the definition checks guarantee for definition `d` of an instruction. -/
def DefOK (ds : List ssa.ValId) (loc occ : List Std.U32) (live_in : List opt.util.BitSet)
    (side : Option ssa.BlockId) (d : Nat) (hd : d < ds.length) : Prop :=
  ∃ hv : ds[d].val < loc.length, loc[ds[d].val].val ≠ U32.max →
    (∃ hl : loc[ds[d].val].val < occ.length,
      occ[loc[ds[d].val].val].val = U32.max ∨ occ[loc[ds[d].val].val].val = ds[d].val) ∧
    (∀ t, side = some t → ∃ ht : t.val < live_in.length,
      ∀ x (hx : x < loc.length), x ≠ ds[d].val → bmem live_in[t.val] x = true → loc[x] ≠ loc[ds[d].val]) ∧
    ∀ q (hq : q < ds.length), d < q →
      ∃ hv' : ds[q].val < loc.length, loc[ds[q].val] ≠ loc[ds[d].val]


theorem defs_loop_ok (loc : Slice Std.U32) (live_in : Slice opt.util.BitSet) (occ : Slice Std.U32)
    (side : Option ssa.BlockId) (ds : alloc.vec.Vec ssa.ValId) (e' : Std.U8)
    (h : opt.regcheck.check_instr_loop0 loc live_in occ opt.regcheck.INTERF_OK side ds 0#usize = ok e')
    (he : e' = 0#u8) :
    ∀ d (hd : d < ds.val.length), DefOK ds.val loc.val occ.val live_in.val side d hd := by
  unfold opt.regcheck.check_instr_loop0 at h
  rw [c_ok] at h
  refine loop_ind _ (fun (z : Std.U8 × Std.Usize) => ds.val.length - z.2.val)
    (fun z => z.1 = 0#u8 → ∀ d (hd : d < ds.val.length), d < z.2.val → DefOK ds.val loc.val occ.val live_in.val side d hd)
    (fun e2 => e2 = 0#u8 → ∀ d (hd : d < ds.val.length), DefOK ds.val loc.val occ.val live_in.val side d hd)
    ?_ _ _ (fun _ i _ h => by simp at h) h he
  rintro ⟨e1, p1⟩ hinv
  simp only at hinv
  constructor
  · intro y hy
    simp only [opt.regcheck.check_instr_loop0.body] at hy
    split at hy
    · try simp only [bind_tc_eq] at hy
      rw [bind_eq_ok] at hy; obtain ⟨_, _, hy⟩ := hy
      simp only [lift, bind_ok] at hy
      rw [bind_eq_ok] at hy; obtain ⟨_, _, hy⟩ := hy
      split at hy <;> simp [bind_tc_eq, bind_eq_ok, uncurry_apply_pair] at hy
    · rename_i hge; simp at hy; subst hy
      intro h0 i hi; exact hinv h0 i hi (by scalar_tac)
  · intro x' hx'
    simp only [opt.regcheck.check_instr_loop0.body] at hx'
    split at hx'
    · rename_i hlt
      have hpl : p1.val < ds.val.length := by scalar_tac
      rw [bind_eq_ok] at hx'; obtain ⟨vi, hvi, hx'⟩ := hx'
      obtain ⟨hvil, hvi'⟩ := vidx_ok _ _ _ hvi
      subst hvi'
      simp only [bind_ok, lift] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨dl, hdl, hx'⟩ := hx'
      obtain ⟨hil, hdl'⟩ := sidx_ok _ _ _ hdl
      subst hdl'
      rw [cast_usize] at hil
      split at hx'
      · rename_i hn
        have hn' : (loc.val[ds.val[p1.val].val]).val ≠ U32.max := by
          rw [← none_val]; intro e; simp [cast_usize, UScalar.eq_of_val_eq e] at hn
        simp only [cast_usize, bind_ok, lift] at hx'
        rw [bind_eq_ok] at hx'; obtain ⟨o, ho, hx'⟩ := hx'
        obtain ⟨hol, ho'⟩ := sidx_ok _ _ _ ho
        subst ho'
        rw [bind_eq_ok] at hx'; obtain ⟨e2, he2, hx'⟩ := hx'
        rw [bind_eq_ok] at hx'; obtain ⟨e3, he3, hx'⟩ := hx'
        rw [bind_eq_ok] at hx'; obtain ⟨pj, hpj, hx'⟩ := hx'
        rw [bind_eq_ok] at hx'; obtain ⟨e4, he4, hx'⟩ := hx'
        rw [bind_eq_ok] at hx'; obtain ⟨p2, hp2, hx'⟩ := hx'
        simp at hx'; subst hx'
        have hp2v := add1_ok _ _ hp2
        have hpjv := add1_ok _ _ hpj
        refine ⟨fun h0 i hi hi2 => ?_, by simp; omega⟩
        simp only at h0 hi2
        obtain ⟨he3', hrest⟩ := defdef_inner_ok loc e3 ds _ pj e4 he4 h0
        -- the side-exit check
        have hside : e2 = 0#u8 ∧ ∀ t, side = some t → ∃ ht : t.val < live_in.val.length,
            ∀ x (hx : x < loc.val.length), x ≠ ds.val[p1.val].val → bmem live_in.val[t.val] x = true →
              loc.val[x] ≠ loc.val[ds.val[p1.val].val] := by
          cases side with
          | none => simp at he3; subst he3; exact ⟨he3', fun t h => by simp at h⟩
          | some t =>
            simp only [lift, bind_ok] at he3
            rw [bind_eq_ok] at he3; obtain ⟨bs, hbs, he3⟩ := he3
            obtain ⟨htl, hbs'⟩ := sidx_ok _ _ _ hbs
            subst hbs'
            rw [bind_eq_ok] at he3; obtain ⟨c, hc, he3⟩ := he3
            split at he3
            · rw [c_def_side] at he3; exact absurd he3' (first_err e2 4#u8 (by decide) e3 he3)
            · rename_i hcf; simp at he3; subst he3
              refine ⟨he3', fun t' ht' => ?_⟩
              simp at ht'; subst ht'
              rw [cast_usize] at htl
              refine ⟨htl, fun x hx hne hb => ?_⟩
              have := collides_ok _ _ _ _ c hc (by simpa using hcf) x hx (by simpa using hne) (by simpa using hb)
              simpa using this
        obtain ⟨he2', hsd⟩ := hside
        have hocc : e1 = 0#u8 ∧ ((occ.val[loc.val[ds.val[p1.val].val].val]'(by simpa using hol)).val = U32.max ∨
            (occ.val[loc.val[ds.val[p1.val].val].val]'(by simpa using hol)).val = ds.val[p1.val].val) := by
          split at he2
          · rename_i hne
            try simp only [bind_ok, lift] at he2
            split at he2
            · rw [c_def_live] at he2; exact absurd he2' (first_err e1 3#u8 (by decide) e2 he2)
            · rename_i heq; simp at he2; subst he2; refine ⟨he2', Or.inr ?_⟩; simp at heq; simpa using heq
          · rename_i heq; simp at he2; subst he2; refine ⟨he2', Or.inl ?_⟩; simp at heq; rw [← none_val]; simpa using heq
        rw [hp2v] at hi2
        by_cases e : i = p1.val
        · subst e
          refine ⟨hil, fun _ => ⟨⟨by simpa using hol, hocc.2⟩, hsd, fun q hq hiq => ?_⟩⟩
          obtain ⟨hv, hne⟩ := hrest q hq (by rw [hpjv]; omega)
          exact ⟨hv, by simpa using hne⟩
        · exact hinv hocc.1 i hi (by omega)
      · rename_i hn
        rw [bind_eq_ok] at hx'; obtain ⟨p2, hp2, hx'⟩ := hx'
        simp at hx'; subst hx'
        have hp2v := add1_ok _ _ hp2
        refine ⟨fun h0 i hi hi2 => ?_, by simp; omega⟩
        simp only at h0 hi2
        rw [hp2v] at hi2
        by_cases e : i = p1.val
        · subst e
          refine ⟨hil, fun hne => absurd ?_ hne⟩
          simp at hn; rw [← none_val]; simpa using hn
        · exact hinv h0 i hi (by omega)
    · simp at hx'


def dsN (ds : alloc.vec.Vec ssa.ValId) : List Nat := ds.val.map (·.val)

theorem clear_loop_ok (ds : alloc.vec.Vec ssa.ValId) (across across' : opt.util.BitSet)
    (h : opt.regcheck.check_instr_loop1 ds 0#usize across = ok across') :
    ∀ j, bmem across' j = (bmem across j && decide (j ∉ dsN ds)) := by
  unfold opt.regcheck.check_instr_loop1 at h
  refine loop_ind _ (fun (z : Std.Usize × opt.util.BitSet) => ds.val.length - z.1.val)
    (fun z => z.1.val ≤ ds.val.length ∧ ∀ j, bmem z.2 j = (bmem across j && decide (j ∉ (ds.val.take z.1.val).map (·.val))))
    (fun a => ∀ j, bmem a j = (bmem across j && decide (j ∉ dsN ds)))
    ?_ _ _ ⟨by simp, fun j => by simp⟩ h
  rintro ⟨d, a⟩ ⟨hd, hinv⟩
  simp only at hd hinv
  constructor
  · intro y hy
    simp only [opt.regcheck.check_instr_loop1.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy
      have : d.val = ds.val.length := by scalar_tac
      intro j; rw [hinv, this, List.take_length]; rfl
  · intro x' hx'
    simp only [opt.regcheck.check_instr_loop1.body] at hx'
    split at hx'
    · rename_i hlt
      have hpl : d.val < ds.val.length := by scalar_tac
      rw [bind_eq_ok] at hx'; obtain ⟨vi, hvi, hx'⟩ := hx'
      obtain ⟨hvil, hvi'⟩ := vidx_ok _ _ _ hvi
      subst hvi'
      simp only [bind_ok, lift] at hx'
      obtain ⟨a2, ha2, ha2v⟩ := clear_spec a (UScalar.cast .Usize ds.val[d.val])
      rw [ha2, bind_ok] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨d1, hd1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hd1v := add1_ok _ _ hd1
      refine ⟨⟨by simp; omega, fun j => ?_⟩, by simp; omega⟩
      simp only
      rw [ha2v, hinv, hd1v, cast_usize]
      have ht : (ds.val.take (d.val+1)).map (·.val) = (ds.val.take d.val).map (·.val) ++ [ds.val[d.val].val] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hpl]; simp only [Option.toList_some, List.map_append,
          List.map_cons, List.map_nil]
      rw [ht]
      by_cases e1 : j ∈ (ds.val.take d.val).map (·.val) <;> by_cases e2 : j = ds.val[d.val].val <;> simp [e1, e2]
    · simp at hx'

theorem spill_loop_ok (is_spill : Slice Bool) (nv : Std.Usize) (e : Std.U8) (across : opt.util.BitSet)
    (e' : Std.U8) (h : opt.regcheck.check_instr_loop2 is_spill nv e across 0#usize = ok e') (he : e' = 0#u8) :
    e = 0#u8 ∧ ∀ x, x < nv.val → bmem across x = true → ∃ hx : x < is_spill.val.length, is_spill.val[x] = true := by
  unfold opt.regcheck.check_instr_loop2 at h
  refine loop_ind _ (fun (z : Std.U8 × Std.Usize) => nv.val - z.2.val)
    (fun z => z.1 = 0#u8 → e = 0#u8 ∧ ∀ x, x < z.2.val → x < nv.val → bmem across x = true →
      ∃ hx : x < is_spill.val.length, is_spill.val[x] = true)
    (fun e2 => e2 = 0#u8 → e = 0#u8 ∧ ∀ x, x < nv.val → bmem across x = true →
      ∃ hx : x < is_spill.val.length, is_spill.val[x] = true)
    ?_ _ _ (fun h0 => ⟨h0, fun x hx => by simp at hx⟩) h he
  rintro ⟨e1, x⟩ hinv
  simp only at hinv
  constructor
  · intro y hy
    simp only [opt.regcheck.check_instr_loop2.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy
      intro h0; obtain ⟨a, b⟩ := hinv h0
      exact ⟨a, fun z hz1 hb => b z (by scalar_tac) hz1 hb⟩
  · intro x' hx'
    simp only [opt.regcheck.check_instr_loop2.body] at hx'
    split at hx'
    · rename_i hlt
      rw [contains_eq, bind_ok] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨e2, he2, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨x1, hx1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hx1v := add1_ok _ _ hx1
      refine ⟨fun h0 => ?_, by simp; scalar_tac⟩
      simp only at h0 ⊢
      have step : e1 = 0#u8 ∧ (bmem across x.val = true → ∃ hx : x.val < is_spill.val.length, is_spill.val[x.val] = true) := by
        split at he2
        · rename_i hb
          rw [bind_eq_ok] at he2; obtain ⟨b1, hb1, he2⟩ := he2
          obtain ⟨hbl, hb1'⟩ := sidx_ok _ _ _ hb1
          subst hb1'
          split at he2
          · rename_i hs; simp at he2; subst he2; exact ⟨h0, fun _ => ⟨hbl, hs⟩⟩
          · rw [c_call] at he2; exact absurd h0 (first_err e1 6#u8 (by decide) e2 he2)
        · rename_i hb; simp at he2; subst he2; exact ⟨h0, fun h => by simp_all⟩
      obtain ⟨a, b⟩ := hinv step.1
      refine ⟨a, fun z hz1 hz2 hb => ?_⟩
      rw [hx1v] at hz1
      by_cases e : z = x.val
      · subst e; exact step.2 hb
      · exact b z (by omega) hz2 hb
    · simp at hx'


theorem remove_ok_3 (loc : Slice Std.U32) (live : opt.util.BitSet) (occ : Slice Std.U32) (ds : alloc.vec.Vec ssa.ValId)
    (hll : loc.val.length ≤ U32.max) (live' : opt.util.BitSet) (occ' : Slice Std.U32)
    (h : opt.regcheck.check_instr_loop3 loc live occ ds 0#usize = ok (live', occ')) :
    (∀ j, bmem live' j = (bmem live j && decide (j ∉ dsN ds))) ∧ occ'.val.length = occ.val.length ∧
    (Inv loc.val occ.val live → Inv loc.val occ'.val live') := by
  unfold opt.regcheck.check_instr_loop3 at h
  refine loop_ind _ (fun (z : opt.util.BitSet × Slice Std.U32 × Std.Usize) => ds.val.length - z.2.2.val)
    (fun z => z.2.2.val ≤ ds.val.length ∧
      (∀ j, bmem z.1 j = (bmem live j && decide (j ∉ (dsN ds).take z.2.2.val))) ∧
      z.2.1.val.length = occ.val.length ∧ (Inv loc.val occ.val live → Inv loc.val z.2.1.val z.1))
    (fun (y : opt.util.BitSet × Slice Std.U32) => (∀ j, bmem y.1 j = (bmem live j && decide (j ∉ dsN ds))) ∧
      y.2.val.length = occ.val.length ∧ (Inv loc.val occ.val live → Inv loc.val y.2.val y.1))
    ?_ _ _ ⟨by simp, fun j => by simp, rfl, id⟩ h
  rintro ⟨l1, o1, d⟩ ⟨hd, hmem, hlen, hinv⟩
  simp only at hd hmem hlen hinv
  constructor
  · intro y hy
    simp only [opt.regcheck.check_instr_loop3.body] at hy
    split at hy
    · try simp only [bind_tc_eq] at hy
      rw [bind_eq_ok] at hy; obtain ⟨_, _, hy⟩ := hy
      simp only [lift, bind_ok] at hy
      rw [bind_eq_ok] at hy; obtain ⟨_, _, hy⟩ := hy
      repeat (first | (rw [bind_eq_ok] at hy; obtain ⟨_, _, hy⟩ := hy) | (split at hy) | (simp only [lift, bind_ok] at hy))
      all_goals simp [bind_tc_eq, bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy
      have : d.val = ds.val.length := by scalar_tac
      refine ⟨fun j => ?_, hlen, hinv⟩
      rw [hmem, this, show ds.val.length = (dsN ds).length by simp [dsN], List.take_length]
  · intro x' hx'
    simp only [opt.regcheck.check_instr_loop3.body] at hx'
    split at hx'
    · rename_i hlt
      have hpl : d.val < ds.val.length := by scalar_tac
      rw [bind_eq_ok] at hx'; obtain ⟨vi, hvi, hx'⟩ := hx'
      obtain ⟨hvil, hvi'⟩ := vidx_ok _ _ _ hvi
      subst hvi'
      simp only [lift, bind_ok, contains_eq, cast_usize] at hx'
      set dv := ds.val[d.val] with hdv
      have ht : (dsN ds).take (d.val+1) = (dsN ds).take d.val ++ [dv.val] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simpa [dsN] using hpl)]; simp [dsN, hdv]
      have hmem' : ∀ (l2 : opt.util.BitSet), (∀ j, bmem l2 j = (bmem l1 j && decide (j ≠ dv.val))) →
          ∀ j, bmem l2 j = (bmem live j && decide (j ∉ (dsN ds).take (d.val+1))) := by
        intro l2 hl2 j
        rw [hl2, hmem, ht]
        by_cases e1 : j ∈ (dsN ds).take d.val <;> by_cases e2 : j = dv.val <;> simp [e1, e2]
      have hmemsame : bmem l1 dv.val = false → ∀ j, bmem l1 j = (bmem live j && decide (j ∉ (dsN ds).take (d.val+1))) := by
        intro hb j
        rw [hmem, ht]
        by_cases e1 : j ∈ (dsN ds).take d.val <;> by_cases e2 : j = dv.val
        · subst e2; simp [e1]
        · simp [e1, e2]
        · rw [e2] at e1 ⊢; rw [hmem] at hb
          have : bmem live dv.val = false := by
            cases h : bmem live dv.val
            · rfl
            · rw [h] at hb; simp_all
          simp [this]
        · simp [e1, e2]
      split at hx'
      · rename_i hb
        obtain ⟨l2, hl2, hl2v⟩ := clear_spec l1 (UScalar.cast .Usize dv)
        rw [hl2, bind_ok] at hx'
        rw [cast_usize] at hl2v
        rw [bind_eq_ok] at hx'; obtain ⟨i1, hi1, hx'⟩ := hx'
        obtain ⟨hil', hi1e⟩ := sidx_ok _ _ _ hi1
        have hil : dv.val < loc.val.length := by simpa [cast_usize] using hil'
        have hi1e' : i1 = loc.val[dv.val] := by rw [hi1e]; simp [cast_usize]
        clear hi1e hil'
        have hdle : dv.val ≤ U32.max := by omega
        have key : ∀ o2 : Slice Std.U32,
            (∀ l (h1 : l < o1.val.length), o1.val[l].val ≠ U32.max → o1.val[l].val ≠ dv.val →
              ∃ h2 : l < o2.val.length, o2.val[l] = o1.val[l]) →
            (∀ l (h2 : l < o2.val.length), o2.val[l].val ≠ U32.max → ∃ h1 : l < o1.val.length, o2.val[l] = o1.val[l] ∧ o1.val[l].val ≠ dv.val) →
            Inv loc.val o1.val l1 → Inv loc.val o2.val l2 := by
          intro o2 hkeep hsub ⟨I1, I2⟩
          refine ⟨fun l h hne => ?_, fun x l hx hlx => ?_⟩
          · obtain ⟨h1, e, hne1⟩ := hsub l h hne
            rw [e] at hne ⊢
            obtain ⟨a, b⟩ := I1 l h1 hne
            exact ⟨by rw [hl2v, a]; simp [hne1], b⟩
          · rw [hl2v] at hx; simp at hx
            obtain ⟨h1, e⟩ := I2 x l hx.1 hlx
            obtain ⟨h2, e2⟩ := hkeep l h1 (by rw [e]; have := (locOf_lt hlx).1; omega) (by rw [e]; exact hx.2)
            exact ⟨h2, by rw [e2, e]⟩
        have hb' : bmem l1 dv.val = true := by simpa using hb
        split at hx'
        · rename_i hn
          have hn' : i1.val ≠ U32.max := by
            rw [← none_val]; intro e; simp [UScalar.eq_of_val_eq e] at hn
          have hloc : locOf loc.val dv.val = some i1.val := by rw [hi1e']; exact locOf_some hil (by rw [← hi1e']; exact hn')
          try simp only [lift, bind_ok] at hx'
          rw [bind_eq_ok] at hx'; obtain ⟨o, ho, hx'⟩ := hx'
          obtain ⟨hol', hoe⟩ := sidx_ok _ _ _ ho
          have hol : i1.val < o1.val.length := by simpa [cast_usize] using hol'
          have hoe' : o = o1.val[i1.val] := by rw [hoe]; simp [cast_usize]
          clear hoe hol'
          split at hx'
          · rename_i heq
            rw [bind_eq_ok] at hx'; obtain ⟨s5, hs5, hx'⟩ := hx'
            rw [bind_eq_ok] at hx'; obtain ⟨d1, hd1, hx'⟩ := hx'
            simp at hx'; subst hx'
            have hd1v := add1_ok _ _ hd1
            have hs5v : s5.val = o1.val.set i1.val opt.regcheck.LOC_NONE := by
              have := (update_ok _ _ _ _ hs5).2; simpa [cast_usize] using this
            have heqv : o.val = dv.val := by
              have := congrArg UScalar.val heq
              rwa [cast_u32 _ (by rw [cast_usize]; exact hdle), cast_usize] at this
            refine ⟨⟨by simp; omega, by simp only; rw [hd1v]; exact hmem' l2 hl2v, by simp only; rw [hs5v, List.length_set, hlen], fun hi0 => ?_⟩, by simp; omega⟩
            simp only
            apply key s5 _ _ (hinv hi0)
            · intro l h1 hne hne2
              refine ⟨by rw [hs5v, List.length_set]; exact h1, ?_⟩
              have : l ≠ i1.val := fun e => by subst e; rw [← hoe'] at hne2; exact hne2 heqv
              simp only [hs5v]; rw [List.getElem_set_ne (Ne.symm this)]
            · intro l h2 hne
              have h1 : l < o1.val.length := by rw [hs5v, List.length_set] at h2; exact h2
              have hli : l ≠ i1.val := by
                intro e; subst e; simp only [hs5v, List.getElem_set_self] at hne; rw [none_val] at hne; exact hne rfl
              refine ⟨h1, by simp only [hs5v]; rw [List.getElem_set_ne (Ne.symm hli)], fun hdv => ?_⟩
              have := ((hinv hi0).1 l h1 (by rw [hdv]; omega)).2
              rw [hdv, hloc] at this; simp at this; exact hli this.symm
          · rename_i hne
            rw [bind_eq_ok] at hx'; obtain ⟨d1, hd1, hx'⟩ := hx'
            simp at hx'; subst hx'
            have hd1v := add1_ok _ _ hd1
            refine ⟨⟨by simp; omega, by simp only; rw [hd1v]; exact hmem' l2 hl2v, hlen, fun hi0 => ?_⟩, by simp; omega⟩
            exfalso
            obtain ⟨h1, e⟩ := (hinv hi0).2 dv.val _ hb' hloc
            apply hne
            apply UScalar.eq_of_val_eq
            rw [cast_u32 _ (by rw [cast_usize]; exact hdle), cast_usize, hoe', e]
        · rename_i hn
          rw [bind_eq_ok] at hx'; obtain ⟨d1, hd1, hx'⟩ := hx'
          simp at hx'; subst hx'
          have hd1v := add1_ok _ _ hd1
          refine ⟨⟨by simp; omega, by simp only; rw [hd1v]; exact hmem' l2 hl2v, hlen, fun hi0 => ?_⟩, by simp; omega⟩
          simp only
          apply key o1 (fun l h1 _ _ => ⟨h1, rfl⟩) _ (hinv hi0)
          intro l h2 hne
          refine ⟨h2, rfl, fun hdv => ?_⟩
          have := ((hinv hi0).1 l h2 hne).2
          rw [hdv, locOf_none] at this; · simp at this
          rintro ⟨-, h1, h2'⟩; apply h2'; simp at hn; rw [← none_val, ← hi1e']; simpa using hn
      · rename_i hb
        rw [bind_eq_ok] at hx'; obtain ⟨d1, hd1, hx'⟩ := hx'
        simp at hx'; subst hx'
        have hd1v := add1_ok _ _ hd1
        simp at hb
        refine ⟨⟨by simp; omega, by simp only; rw [hd1v]; exact hmemsame hb, hlen, hinv⟩, by simp; omega⟩
    · simp at hx'

theorem remove_ok_5 (loc : Slice Std.U32) (live : opt.util.BitSet) (occ : Slice Std.U32) (ds : alloc.vec.Vec ssa.ValId)
    (hll : loc.val.length ≤ U32.max) (live' : opt.util.BitSet) (occ' : Slice Std.U32)
    (h : opt.regcheck.check_instr_loop5 loc live occ ds 0#usize = ok (live', occ')) :
    (∀ j, bmem live' j = (bmem live j && decide (j ∉ dsN ds))) ∧ occ'.val.length = occ.val.length ∧
    (Inv loc.val occ.val live → Inv loc.val occ'.val live') := by
  unfold opt.regcheck.check_instr_loop5 at h
  refine loop_ind _ (fun (z : opt.util.BitSet × Slice Std.U32 × Std.Usize) => ds.val.length - z.2.2.val)
    (fun z => z.2.2.val ≤ ds.val.length ∧
      (∀ j, bmem z.1 j = (bmem live j && decide (j ∉ (dsN ds).take z.2.2.val))) ∧
      z.2.1.val.length = occ.val.length ∧ (Inv loc.val occ.val live → Inv loc.val z.2.1.val z.1))
    (fun (y : opt.util.BitSet × Slice Std.U32) => (∀ j, bmem y.1 j = (bmem live j && decide (j ∉ dsN ds))) ∧
      y.2.val.length = occ.val.length ∧ (Inv loc.val occ.val live → Inv loc.val y.2.val y.1))
    ?_ _ _ ⟨by simp, fun j => by simp, rfl, id⟩ h
  rintro ⟨l1, o1, d⟩ ⟨hd, hmem, hlen, hinv⟩
  simp only at hd hmem hlen hinv
  constructor
  · intro y hy
    simp only [opt.regcheck.check_instr_loop5.body] at hy
    split at hy
    · try simp only [bind_tc_eq] at hy
      rw [bind_eq_ok] at hy; obtain ⟨_, _, hy⟩ := hy
      simp only [lift, bind_ok] at hy
      rw [bind_eq_ok] at hy; obtain ⟨_, _, hy⟩ := hy
      repeat (first | (rw [bind_eq_ok] at hy; obtain ⟨_, _, hy⟩ := hy) | (split at hy) | (simp only [lift, bind_ok] at hy))
      all_goals simp [bind_tc_eq, bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy
      have : d.val = ds.val.length := by scalar_tac
      refine ⟨fun j => ?_, hlen, hinv⟩
      rw [hmem, this, show ds.val.length = (dsN ds).length by simp [dsN], List.take_length]
  · intro x' hx'
    simp only [opt.regcheck.check_instr_loop5.body] at hx'
    split at hx'
    · rename_i hlt
      have hpl : d.val < ds.val.length := by scalar_tac
      rw [bind_eq_ok] at hx'; obtain ⟨vi, hvi, hx'⟩ := hx'
      obtain ⟨hvil, hvi'⟩ := vidx_ok _ _ _ hvi
      subst hvi'
      simp only [lift, bind_ok, contains_eq, cast_usize] at hx'
      set dv := ds.val[d.val] with hdv
      have ht : (dsN ds).take (d.val+1) = (dsN ds).take d.val ++ [dv.val] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simpa [dsN] using hpl)]; simp [dsN, hdv]
      have hmem' : ∀ (l2 : opt.util.BitSet), (∀ j, bmem l2 j = (bmem l1 j && decide (j ≠ dv.val))) →
          ∀ j, bmem l2 j = (bmem live j && decide (j ∉ (dsN ds).take (d.val+1))) := by
        intro l2 hl2 j
        rw [hl2, hmem, ht]
        by_cases e1 : j ∈ (dsN ds).take d.val <;> by_cases e2 : j = dv.val <;> simp [e1, e2]
      have hmemsame : bmem l1 dv.val = false → ∀ j, bmem l1 j = (bmem live j && decide (j ∉ (dsN ds).take (d.val+1))) := by
        intro hb j
        rw [hmem, ht]
        by_cases e1 : j ∈ (dsN ds).take d.val <;> by_cases e2 : j = dv.val
        · subst e2; simp [e1]
        · simp [e1, e2]
        · rw [e2] at e1 ⊢; rw [hmem] at hb
          have : bmem live dv.val = false := by
            cases h : bmem live dv.val
            · rfl
            · rw [h] at hb; simp_all
          simp [this]
        · simp [e1, e2]
      split at hx'
      · rename_i hb
        obtain ⟨l2, hl2, hl2v⟩ := clear_spec l1 (UScalar.cast .Usize dv)
        rw [hl2, bind_ok] at hx'
        rw [cast_usize] at hl2v
        rw [bind_eq_ok] at hx'; obtain ⟨i1, hi1, hx'⟩ := hx'
        obtain ⟨hil', hi1e⟩ := sidx_ok _ _ _ hi1
        have hil : dv.val < loc.val.length := by simpa [cast_usize] using hil'
        have hi1e' : i1 = loc.val[dv.val] := by rw [hi1e]; simp [cast_usize]
        clear hi1e hil'
        have hdle : dv.val ≤ U32.max := by omega
        have key : ∀ o2 : Slice Std.U32,
            (∀ l (h1 : l < o1.val.length), o1.val[l].val ≠ U32.max → o1.val[l].val ≠ dv.val →
              ∃ h2 : l < o2.val.length, o2.val[l] = o1.val[l]) →
            (∀ l (h2 : l < o2.val.length), o2.val[l].val ≠ U32.max → ∃ h1 : l < o1.val.length, o2.val[l] = o1.val[l] ∧ o1.val[l].val ≠ dv.val) →
            Inv loc.val o1.val l1 → Inv loc.val o2.val l2 := by
          intro o2 hkeep hsub ⟨I1, I2⟩
          refine ⟨fun l h hne => ?_, fun x l hx hlx => ?_⟩
          · obtain ⟨h1, e, hne1⟩ := hsub l h hne
            rw [e] at hne ⊢
            obtain ⟨a, b⟩ := I1 l h1 hne
            exact ⟨by rw [hl2v, a]; simp [hne1], b⟩
          · rw [hl2v] at hx; simp at hx
            obtain ⟨h1, e⟩ := I2 x l hx.1 hlx
            obtain ⟨h2, e2⟩ := hkeep l h1 (by rw [e]; have := (locOf_lt hlx).1; omega) (by rw [e]; exact hx.2)
            exact ⟨h2, by rw [e2, e]⟩
        have hb' : bmem l1 dv.val = true := by simpa using hb
        split at hx'
        · rename_i hn
          have hn' : i1.val ≠ U32.max := by
            rw [← none_val]; intro e; simp [UScalar.eq_of_val_eq e] at hn
          have hloc : locOf loc.val dv.val = some i1.val := by rw [hi1e']; exact locOf_some hil (by rw [← hi1e']; exact hn')
          try simp only [lift, bind_ok] at hx'
          rw [bind_eq_ok] at hx'; obtain ⟨o, ho, hx'⟩ := hx'
          obtain ⟨hol', hoe⟩ := sidx_ok _ _ _ ho
          have hol : i1.val < o1.val.length := by simpa [cast_usize] using hol'
          have hoe' : o = o1.val[i1.val] := by rw [hoe]; simp [cast_usize]
          clear hoe hol'
          split at hx'
          · rename_i heq
            rw [bind_eq_ok] at hx'; obtain ⟨s5, hs5, hx'⟩ := hx'
            rw [bind_eq_ok] at hx'; obtain ⟨d1, hd1, hx'⟩ := hx'
            simp at hx'; subst hx'
            have hd1v := add1_ok _ _ hd1
            have hs5v : s5.val = o1.val.set i1.val opt.regcheck.LOC_NONE := by
              have := (update_ok _ _ _ _ hs5).2; simpa [cast_usize] using this
            have heqv : o.val = dv.val := by
              have := congrArg UScalar.val heq
              rwa [cast_u32 _ (by rw [cast_usize]; exact hdle), cast_usize] at this
            refine ⟨⟨by simp; omega, by simp only; rw [hd1v]; exact hmem' l2 hl2v, by simp only; rw [hs5v, List.length_set, hlen], fun hi0 => ?_⟩, by simp; omega⟩
            simp only
            apply key s5 _ _ (hinv hi0)
            · intro l h1 hne hne2
              refine ⟨by rw [hs5v, List.length_set]; exact h1, ?_⟩
              have : l ≠ i1.val := fun e => by subst e; rw [← hoe'] at hne2; exact hne2 heqv
              simp only [hs5v]; rw [List.getElem_set_ne (Ne.symm this)]
            · intro l h2 hne
              have h1 : l < o1.val.length := by rw [hs5v, List.length_set] at h2; exact h2
              have hli : l ≠ i1.val := by
                intro e; subst e; simp only [hs5v, List.getElem_set_self] at hne; rw [none_val] at hne; exact hne rfl
              refine ⟨h1, by simp only [hs5v]; rw [List.getElem_set_ne (Ne.symm hli)], fun hdv => ?_⟩
              have := ((hinv hi0).1 l h1 (by rw [hdv]; omega)).2
              rw [hdv, hloc] at this; simp at this; exact hli this.symm
          · rename_i hne
            rw [bind_eq_ok] at hx'; obtain ⟨d1, hd1, hx'⟩ := hx'
            simp at hx'; subst hx'
            have hd1v := add1_ok _ _ hd1
            refine ⟨⟨by simp; omega, by simp only; rw [hd1v]; exact hmem' l2 hl2v, hlen, fun hi0 => ?_⟩, by simp; omega⟩
            exfalso
            obtain ⟨h1, e⟩ := (hinv hi0).2 dv.val _ hb' hloc
            apply hne
            apply UScalar.eq_of_val_eq
            rw [cast_u32 _ (by rw [cast_usize]; exact hdle), cast_usize, hoe', e]
        · rename_i hn
          rw [bind_eq_ok] at hx'; obtain ⟨d1, hd1, hx'⟩ := hx'
          simp at hx'; subst hx'
          have hd1v := add1_ok _ _ hd1
          refine ⟨⟨by simp; omega, by simp only; rw [hd1v]; exact hmem' l2 hl2v, hlen, fun hi0 => ?_⟩, by simp; omega⟩
          simp only
          apply key o1 (fun l h1 _ _ => ⟨h1, rfl⟩) _ (hinv hi0)
          intro l h2 hne
          refine ⟨h2, rfl, fun hdv => ?_⟩
          have := ((hinv hi0).1 l h2 hne).2
          rw [hdv, locOf_none] at this; · simp at this
          rintro ⟨-, h1, h2'⟩; apply h2'; simp at hn; rw [← none_val, ← hi1e']; simpa using hn
      · rename_i hb
        rw [bind_eq_ok] at hx'; obtain ⟨d1, hd1, hx'⟩ := hx'
        simp at hx'; subst hx'
        have hd1v := add1_ok _ _ hd1
        simp at hb
        refine ⟨⟨by simp; omega, by simp only; rw [hd1v]; exact hmemsame hb, hlen, hinv⟩, by simp; omega⟩
    · simp at hx'


def bsAt (l : List opt.util.BitSet) (t j : Nat) : Bool := if h : t < l.length then bmem l[t] j else false

theorem push_ok {α} (v : alloc.vec.Vec α) (x : α) (w : alloc.vec.Vec α) (h : alloc.vec.Vec.push v x = ok w) :
    w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · simp at h; subst h; simp
  · simp at h

theorem extra_ok_4 (live_in : Slice opt.util.BitSet) (nv : Std.Usize) (t : ssa.BlockId) (extra : alloc.vec.Vec ssa.ValId)
    (hnv : nv.val ≤ U32.max + 1)
    (h : opt.regcheck.check_instr_loop4 live_in nv t (alloc.vec.Vec.new ssa.ValId) 0#usize = ok extra) :
    ∀ j, j ∈ extra.val.map (·.val) ↔ (j < nv.val ∧ bsAt live_in.val t.val j = true) := by
  unfold opt.regcheck.check_instr_loop4 at h
  refine loop_ind _ (fun (z : ssa.BlockId × alloc.vec.Vec ssa.ValId × Std.Usize) => nv.val - z.2.2.val)
    (fun z => z.1 = t ∧ z.2.2.val ≤ nv.val ∧ ∀ j, j ∈ z.2.1.val.map (·.val) ↔ (j < z.2.2.val ∧ bsAt live_in.val t.val j = true))
    (fun (e : alloc.vec.Vec ssa.ValId) => ∀ j, j ∈ e.val.map (·.val) ↔ (j < nv.val ∧ bsAt live_in.val t.val j = true))
    ?_ _ _ ⟨rfl, by simp, fun j => by simp⟩ h
  rintro ⟨t1, ex, x⟩ ⟨ht, hx, hinv⟩
  simp only at ht hx hinv
  subst ht
  constructor
  · intro y hy
    simp only [opt.regcheck.check_instr_loop4.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok, lift] at hy
    · rename_i hge; simp at hy; subst hy
      have : x.val = nv.val := by scalar_tac
      rw [this] at hinv; exact hinv
  · intro x' hx'
    simp only [opt.regcheck.check_instr_loop4.body] at hx'
    split at hx'
    · rename_i hlt
      have hxl : x.val < nv.val := by scalar_tac
      simp only [lift, bind_ok] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨bs, hbs, hx'⟩ := hx'
      obtain ⟨htl, hbs'⟩ := sidx_ok _ _ _ hbs
      rw [cast_usize] at htl
      have hbse : bs = live_in.val[t1.val] := by rw [hbs']; simp [cast_usize]
      clear hbs'
      rw [contains_eq, bind_ok] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨ex2, hex2, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨x1, hx1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hx1v := add1_ok _ _ hx1
      have hba : bsAt live_in.val t1.val x.val = bmem bs x.val := by simp [bsAt, htl, hbse]
      refine ⟨⟨rfl, by simp; omega, fun j => ?_⟩, by simp; omega⟩
      simp only
      split at hex2
      · rename_i hb
        have hxvv : (UScalar.cast .U32 x).val = x.val := cast_u32 x (by omega)
        have hw := push_ok _ _ _ hex2
        rw [hw, List.map_append, List.mem_append, hinv, hx1v]
        simp only [List.map_cons, List.map_nil, List.mem_singleton, hxvv]
        have hbt : bsAt live_in.val t1.val x.val = true := by rw [hba]; simpa using hb
        constructor
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨by omega, h2⟩
          · exact ⟨by omega, hbt⟩
        · rintro ⟨h1, h2⟩
          by_cases e : j = x.val
          · right; exact e
          · left; exact ⟨by omega, h2⟩
      · rename_i hb
        simp at hex2; subst hex2
        rw [hinv, hx1v]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          by_contra hc
          have : j = x.val := by omega
          subst this; rw [hba] at h2; simp at hb; rw [hb] at h2; simp at h2
    · simp at hx'

theorem extra_ok_6 (live_in : Slice opt.util.BitSet) (nv : Std.Usize) (t : ssa.BlockId) (extra : alloc.vec.Vec ssa.ValId)
    (hnv : nv.val ≤ U32.max + 1)
    (h : opt.regcheck.check_instr_loop6 live_in nv t (alloc.vec.Vec.new ssa.ValId) 0#usize = ok extra) :
    ∀ j, j ∈ extra.val.map (·.val) ↔ (j < nv.val ∧ bsAt live_in.val t.val j = true) := by
  unfold opt.regcheck.check_instr_loop6 at h
  refine loop_ind _ (fun (z : ssa.BlockId × alloc.vec.Vec ssa.ValId × Std.Usize) => nv.val - z.2.2.val)
    (fun z => z.1 = t ∧ z.2.2.val ≤ nv.val ∧ ∀ j, j ∈ z.2.1.val.map (·.val) ↔ (j < z.2.2.val ∧ bsAt live_in.val t.val j = true))
    (fun (e : alloc.vec.Vec ssa.ValId) => ∀ j, j ∈ e.val.map (·.val) ↔ (j < nv.val ∧ bsAt live_in.val t.val j = true))
    ?_ _ _ ⟨rfl, by simp, fun j => by simp⟩ h
  rintro ⟨t1, ex, x⟩ ⟨ht, hx, hinv⟩
  simp only at ht hx hinv
  subst ht
  constructor
  · intro y hy
    simp only [opt.regcheck.check_instr_loop6.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok, lift] at hy
    · rename_i hge; simp at hy; subst hy
      have : x.val = nv.val := by scalar_tac
      rw [this] at hinv; exact hinv
  · intro x' hx'
    simp only [opt.regcheck.check_instr_loop6.body] at hx'
    split at hx'
    · rename_i hlt
      have hxl : x.val < nv.val := by scalar_tac
      simp only [lift, bind_ok] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨bs, hbs, hx'⟩ := hx'
      obtain ⟨htl, hbs'⟩ := sidx_ok _ _ _ hbs
      rw [cast_usize] at htl
      have hbse : bs = live_in.val[t1.val] := by rw [hbs']; simp [cast_usize]
      clear hbs'
      rw [contains_eq, bind_ok] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨ex2, hex2, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨x1, hx1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hx1v := add1_ok _ _ hx1
      have hba : bsAt live_in.val t1.val x.val = bmem bs x.val := by simp [bsAt, htl, hbse]
      refine ⟨⟨rfl, by simp; omega, fun j => ?_⟩, by simp; omega⟩
      simp only
      split at hex2
      · rename_i hb
        have hxvv : (UScalar.cast .U32 x).val = x.val := cast_u32 x (by omega)
        have hw := push_ok _ _ _ hex2
        rw [hw, List.map_append, List.mem_append, hinv, hx1v]
        simp only [List.map_cons, List.map_nil, List.mem_singleton, hxvv]
        have hbt : bsAt live_in.val t1.val x.val = true := by rw [hba]; simpa using hb
        constructor
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨by omega, h2⟩
          · exact ⟨by omega, hbt⟩
        · rintro ⟨h1, h2⟩
          by_cases e : j = x.val
          · right; exact e
          · left; exact ⟨by omega, h2⟩
      · rename_i hb
        simp at hex2; subst hex2
        rw [hinv, hx1v]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          by_contra hc
          have : j = x.val := by omega
          subst this; rw [hba] at h2; simp at hb; rw [hb] at h2; simp at h2
    · simp at hx'


/-- Values live into the side exit `side` (if any). -/
def sideIn (live_in : List opt.util.BitSet) (side : Option ssa.BlockId) (j : Nat) : Bool :=
  match side with
  | none => false
  | some t => bsAt live_in t.val j

theorem add_live_true (live : opt.util.BitSet) (vs : Slice ssa.ValId) (loc occ : Slice Std.U32)
    (hll : loc.val.length ≤ U32.max) (b : Bool) (live' : opt.util.BitSet) (occ' : Slice Std.U32)
    (h : opt.regcheck.add_live live vs loc occ = ok (b, live', occ')) (e : Std.U8) (code : Std.U8) (hc : code ≠ 0#u8)
    (e' : Std.U8) (he : (if b then ok e else (if e = opt.regcheck.INTERF_OK then ok code else ok e)) = ok e')
    (he' : e' = 0#u8) : e = 0#u8 ∧ b = true := by
  split at he
  · simp at he; subst he; exact ⟨he', by assumption⟩
  · exact absurd he' (first_err e code hc e' he)

@[simp] theorem deref_val {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem tail_ok (ins : ssa.SsaInstr) (loc : Slice Std.U32) (live_in : Slice opt.util.BitSet)
    (side : Option ssa.BlockId) (ds : alloc.vec.Vec ssa.ValId) (nv : Nat) (hll : loc.val.length ≤ U32.max)
    (xl : ssa.BlockId → Result (alloc.vec.Vec ssa.ValId))
    (hxl : ∀ t ex, xl t = ok ex → ∀ j, j ∈ ex.val.map (·.val) ↔ (j < nv ∧ bsAt live_in.val t.val j = true))
    (live : opt.util.BitSet) (occ : Slice Std.U32) (e1 : Std.U8) (l1 : opt.util.BitSet) (o1 : Slice Std.U32)
    (hl1 : ∀ j, bmem l1 j = (bmem live j && decide (j ∉ dsN ds))) (ho1 : o1.val.length = occ.val.length)
    (hi1 : Inv loc.val occ.val live → Inv loc.val o1.val l1)
    (e : Std.U8) (live' : opt.util.BitSet) (occ' : Slice Std.U32)
    (h : (do
        let uses ← opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId)
        let s := alloc.vec.Vec.deref uses
        let (b, live2, occ2) ← opt.regcheck.add_live l1 s loc o1
        let (live3, occ3, e2) ←
          if b then ok (live2, occ2, e1)
          else do
            let i ← if e1 = opt.regcheck.INTERF_OK then ok opt.regcheck.INTERF_OPERAND else ok e1
            ok (live2, occ2, i)
        match (generalizing := false) side with
        | none => ok (e2, live3, occ3)
        | some t => do
          let extra ← xl t
          let s1 := alloc.vec.Vec.deref extra
          let (b1, live4, occ4) ← opt.regcheck.add_live live3 s1 loc occ3
          if b1 then ok (e2, live4, occ4)
          else if e2 = opt.regcheck.INTERF_OK then ok (opt.regcheck.INTERF_SIDE, live4, occ4)
          else ok (e2, live4, occ4) : Result (Std.U8 × opt.util.BitSet × Slice Std.U32)) = ok (e, live', occ'))
    (he : e = 0#u8) :
    e1 = 0#u8 ∧ ∃ uses, opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok uses ∧
      (∀ j, bmem live' j = ((bmem live j && decide (j ∉ dsN ds)) || decide (j ∈ dsN uses) ||
        (decide (j < nv) && sideIn live_in.val side j))) ∧
      occ'.val.length = occ.val.length ∧ (Inv loc.val occ.val live → Inv loc.val occ'.val live') := by
  rw [bind_eq_ok] at h; obtain ⟨uses, huses, h⟩ := h
  simp only [] at h
  rw [bind_eq_ok] at h; obtain ⟨⟨b, l2, o2⟩, hal, h⟩ := h
  obtain ⟨am, al, ai⟩ := add_live_ok _ _ _ _ hll _ _ _ hal
  simp only [uncurry_apply_pair] at h
  rw [bind_eq_ok] at h; obtain ⟨⟨l3, o3, e2⟩, h3, h⟩ := h
  have h3' : l3 = l2 ∧ o3 = o2 ∧ (if b then ok e1 else (if e1 = opt.regcheck.INTERF_OK then ok opt.regcheck.INTERF_OPERAND else ok e1) : Result Std.U8) = ok e2 := by
    split at h3
    · simp at h3; obtain ⟨rfl, rfl, rfl⟩ := h3; rename_i hb; simp [hb]
    · rename_i hb; rw [bind_eq_ok] at h3; obtain ⟨i, hi, h3⟩ := h3; simp at h3; obtain ⟨rfl, rfl, rfl⟩ := h3
      simp [hb]; exact hi
  obtain ⟨rfl, rfl, he2⟩ := h3'
  simp only [uncurry_apply_pair] at h
  have hdsN : ∀ j, j ∈ (alloc.vec.Vec.deref uses).val.map (·.val) ↔ j ∈ dsN uses := by intro j; rw [deref_val]; rfl
  cases side with
  | none =>
    simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨he1, hb⟩ := add_live_true _ _ _ _ hll _ _ _ hal e1 7#u8 (by decide) e2 (by rw [← c_operand]; exact he2) he
    refine ⟨he1, uses, huses, fun j => ?_, by rw [al, ho1], fun hi => ai hb (hi1 hi)⟩
    rw [am, hl1]; simp [sideIn, dsN, Bool.or_assoc]
  | some t =>
    simp only at h
    rw [bind_eq_ok] at h; obtain ⟨ex, hex, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨⟨b1, l4, o4⟩, hal4, h⟩ := h
    obtain ⟨am4, al4, ai4⟩ := add_live_ok _ _ _ _ hll _ _ _ hal4
    simp only [uncurry_apply_pair] at h
    have hres : e = e2 ∧ live' = l4 ∧ occ' = o4 ∧ (b1 = true ∨ e2 ≠ 0#u8) := by
      split at h
      · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, Or.inl (by assumption)⟩
      · split at h
        · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; rw [c_side] at he; simp at he
        · rename_i hne; simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, Or.inr (by rw [c_ok] at hne; exact hne)⟩
    obtain ⟨rfl, rfl, rfl, hb1⟩ := hres
    have hb1' : b1 = true := by rcases hb1 with h | h; exact h; exact absurd he h
    obtain ⟨he1, hb⟩ := add_live_true _ _ _ _ hll _ _ _ hal e1 7#u8 (by decide) e (by rw [← c_operand]; exact he2) he
    refine ⟨he1, uses, huses, fun j => ?_, by rw [al4, al, ho1], fun hi => ai4 hb1' (ai hb (hi1 hi))⟩
    rw [am4, am, hl1]
    have hx := hxl t ex hex j
    have : decide (j ∈ (alloc.vec.Vec.deref ex).val.map (·.val)) = (decide (j < nv) && bsAt live_in.val t.val j) := by
      rw [deref_val]
      by_cases e : j ∈ ex.val.map (·.val)
      · rw [decide_eq_true e]; rw [hx] at e; simp [e.1, e.2]
      · rw [decide_eq_false e]; rw [hx] at e
        by_cases e2 : j < nv
        · simp [e2]; simpa [e2] using e
        · simp [e2]
    rw [this]; simp [sideIn, dsN, Bool.or_assoc]


/-- **One instruction of the backward walk.** -/
theorem check_instr_ok (f : ssa.SsaFunction) (ins : ssa.SsaInstr) (loc : Slice Std.U32) (is_spill : Slice Bool)
    (live_in : Slice opt.util.BitSet) (call : Bool) (live : opt.util.BitSet) (occ : Slice Std.U32)
    (hll : loc.val.length ≤ U32.max) (hnv : f.val_types.val.length ≤ U32.max + 1)
    (e : Std.U8) (live' : opt.util.BitSet) (occ' : Slice Std.U32)
    (h : opt.regcheck.check_instr f ins loc is_spill live_in call live occ = ok (e, live', occ')) (he : e = 0#u8) :
    ∃ side ds uses, opt.ir.instr_side_exit ins = ok side ∧
      opt.ir.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok ds ∧
      opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok uses ∧
      (∀ d (hd : d < ds.val.length), DefOK ds.val loc.val occ.val live_in.val side d hd) ∧
      (call = true → ∀ x, x < f.val_types.val.length → (bmem live x || sideIn live_in.val side x) = true →
        x ∉ dsN ds → ∃ hx : x < is_spill.val.length, is_spill.val[x] = true) ∧
      (∀ j, bmem live' j = ((bmem live j && decide (j ∉ dsN ds)) || decide (j ∈ dsN uses) ||
        (decide (j < f.val_types.val.length) && sideIn live_in.val side j))) ∧
      occ'.val.length = occ.val.length ∧ (Inv loc.val occ.val live → Inv loc.val occ'.val live') := by
  unfold opt.regcheck.check_instr at h
  dsimp only at h
  rw [bind_eq_ok] at h; obtain ⟨side, hside, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨ds, hds, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨e0, he0, h⟩ := h
  have hnv' : (alloc.vec.Vec.len f.val_types).val ≤ U32.max + 1 := by simpa using hnv
  split at h
  · rename_i hcall
    rw [clone_eq, bind_ok] at h
    rw [bind_eq_ok] at h; obtain ⟨a1, ha1, h⟩ := h
    have ha1v : ∀ j, bmem a1 j = (bmem live j || sideIn live_in.val side j) := by
      cases side with
      | none => simp at ha1; subst ha1; intro j; simp [sideIn]
      | some t =>
        simp only [lift, bind_ok] at ha1
        rw [bind_eq_ok] at ha1; obtain ⟨bs, hbs, ha1⟩ := ha1
        obtain ⟨htl, hbse⟩ := sidx_ok _ _ _ hbs
        rw [cast_usize] at htl
        obtain ⟨ch, s', hu, hus⟩ := union_spec live bs
        rw [hu, bind_ok] at ha1; simp at ha1; subst ha1
        intro j; rw [hus, hbse]; simp [sideIn, bsAt, htl, cast_usize]
    rw [bind_eq_ok] at h; obtain ⟨a2, ha2, h⟩ := h
    have ha2v := clear_loop_ok ds a1 a2 ha2
    rw [bind_eq_ok] at h; obtain ⟨e1, he1, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨⟨l1, o1⟩, hl1, h⟩ := h
    obtain ⟨rm, rl, ri⟩ := remove_ok_3 loc live occ ds hll _ _ hl1
    simp only [uncurry_apply_pair] at h
    obtain ⟨he1', uses, huses, hm, hl, hi⟩ := tail_ok ins loc live_in side ds f.val_types.val.length hll
      (fun t => opt.regcheck.check_instr_loop4 live_in (alloc.vec.Vec.len f.val_types) t (alloc.vec.Vec.new ssa.ValId) 0#usize)
      (fun t ex hex => by simpa using extra_ok_4 live_in _ t ex hnv' hex)
      live occ e1 l1 o1 rm rl ri e live' occ' h he
    obtain ⟨he0', hsp⟩ := spill_loop_ok is_spill _ e0 a2 e1 he1 he1'
    refine ⟨side, ds, uses, hside, hds, huses, defs_loop_ok loc live_in occ side ds e0 he0 he0',
      fun _ x hx hb hnd => ?_, hm, hl, hi⟩
    apply hsp x (by simpa using hx)
    rw [ha2v, ha1v, hb]; simp [hnd]
  · rename_i hcall
    rw [bind_eq_ok] at h; obtain ⟨⟨l1, o1⟩, hl1, h⟩ := h
    obtain ⟨rm, rl, ri⟩ := remove_ok_5 loc live occ ds hll _ _ hl1
    simp only [uncurry_apply_pair] at h
    obtain ⟨he0', uses, huses, hm, hl, hi⟩ := tail_ok ins loc live_in side ds f.val_types.val.length hll
      (fun t => opt.regcheck.check_instr_loop6 live_in (alloc.vec.Vec.len f.val_types) t (alloc.vec.Vec.new ssa.ValId) 0#usize)
      (fun t ex hex => by simpa using extra_ok_6 live_in _ t ex hnv' hex)
      live occ e0 l1 o1 rm rl ri e live' occ' h he
    refine ⟨side, ds, uses, hside, hds, huses, defs_loop_ok loc live_in occ side ds e0 he0 he0',
      fun hc => absurd hc (by simpa using hcall), hm, hl, hi⟩


/-! ## Blocks -/

/-- Union of the live-in sets of the successors `succ`. -/
def unionAt (live_in : List opt.util.BitSet) (succ : List ssa.BlockId) (j : Nat) : Bool :=
  succ.any (fun s => bsAt live_in s.val j)

theorem live_out_ok (f : ssa.SsaFunction) (b : Std.Usize) (live_in : Slice opt.util.BitSet) (s : opt.util.BitSet)
    (h : opt.regcheck.live_out f b live_in = ok s) :
    ∃ hb : b.val < f.blocks.val.length, ∃ succ, opt.ir.term_succs (f.blocks.val[b.val]).term (alloc.vec.Vec.new ssa.BlockId) = ok succ ∧
      ∀ j, bmem s j = unionAt live_in.val succ.val j := by
  unfold opt.regcheck.live_out at h
  dsimp only at h
  obtain ⟨s0, hs0, hs0v⟩ := new_spec (alloc.vec.Vec.len f.val_types)
  rw [hs0, bind_ok] at h
  rw [bind_eq_ok] at h; obtain ⟨sb, hsb, h⟩ := h
  obtain ⟨hbl, hsb'⟩ := vidx_ok _ _ _ hsb
  subst hsb'
  rw [bind_eq_ok] at h; obtain ⟨succ, hsucc, h⟩ := h
  refine ⟨hbl, succ, hsucc, ?_⟩
  unfold opt.regcheck.live_out_loop at h
  refine loop_ind _ (fun (z : opt.util.BitSet × Std.Usize) => succ.val.length - z.2.val)
    (fun z => z.2.val ≤ succ.val.length ∧ ∀ j, bmem z.1 j = unionAt live_in.val (succ.val.take z.2.val) j)
    (fun (r : opt.util.BitSet) => ∀ j, bmem r j = unionAt live_in.val succ.val j)
    ?_ _ _ ⟨by simp, fun j => by simp [hs0v, unionAt]⟩ h
  rintro ⟨st, k⟩ ⟨hk, hinv⟩
  simp only at hk hinv
  constructor
  · intro y hy
    simp only [opt.regcheck.live_out_loop.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok, lift] at hy
    · rename_i hge; simp at hy; subst hy
      have : k.val = succ.val.length := by scalar_tac
      rw [this, List.take_length] at hinv; exact hinv
  · intro x' hx'
    simp only [opt.regcheck.live_out_loop.body] at hx'
    split at hx'
    · rename_i hlt
      have hkl : k.val < succ.val.length := by scalar_tac
      rw [bind_eq_ok] at hx'; obtain ⟨bi, hbi, hx'⟩ := hx'
      obtain ⟨hbil, hbi'⟩ := vidx_ok _ _ _ hbi
      simp only [lift, bind_ok] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨bs, hbs, hx'⟩ := hx'
      obtain ⟨htl, hbs'⟩ := sidx_ok _ _ _ hbs
      rw [cast_usize] at htl
      obtain ⟨ch, s2, hu, hus⟩ := union_spec st bs
      rw [hu, bind_ok] at hx'
      simp only [uncurry_apply_pair] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨k1, hk1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hk1v := add1_ok _ _ hk1
      refine ⟨⟨by simp; omega, fun j => ?_⟩, by simp; omega⟩
      simp only
      rw [hus, hinv, hk1v, List.take_add_one, List.getElem?_eq_getElem hkl]
      simp only [unionAt, Option.toList_some, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
      congr 1
      rw [hbs', bsAt]; subst hbi'; simp [cast_usize, htl]
    · simp at hx'


/-! ## The specification: live sets along a block -/

open Classical in
/-- Side exit of an instruction (`ir::instr_side_exit`). -/
noncomputable def sideOf (ins : ssa.SsaInstr) : Option ssa.BlockId :=
  if h : ∃ s, opt.ir.instr_side_exit ins = ok s then h.choose else none

open Classical in
/-- Values defined by an instruction (`ir::instr_defs`). -/
noncomputable def defsOf (ins : ssa.SsaInstr) : List Nat :=
  if h : ∃ ds, opt.ir.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok ds then dsN h.choose else []

open Classical in
/-- Values used by an instruction (`ir::instr_uses`). -/
noncomputable def usesOf (ins : ssa.SsaInstr) : List Nat :=
  if h : ∃ us, opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us then dsN h.choose else []

theorem ok_choose {α} {m : Result α} {x : α} (h : m = ok x) (h' : ∃ y, m = ok y) : h'.choose = x := by
  have hs : m = ok h'.choose := h'.choose_spec
  have := h.symm.trans hs; simp at this; exact this.symm

theorem sideOf_eq {ins s} (h : opt.ir.instr_side_exit ins = ok s) : sideOf ins = s := by
  unfold sideOf; rw [dite_eq_left_of_eq_true (eq_true ⟨s, h⟩)]; exact ok_choose h _
theorem defsOf_eq {ins ds} (h : opt.ir.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok ds) : defsOf ins = dsN ds := by
  unfold defsOf; rw [dite_eq_left_of_eq_true (eq_true ⟨ds, h⟩), ok_choose h]
theorem usesOf_eq {ins us} (h : opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us) : usesOf ins = dsN us := by
  unfold usesOf; rw [dite_eq_left_of_eq_true (eq_true ⟨us, h⟩), ok_choose h]

/-- The live set before instruction `ins`, from the live set `S` after it: defs leave, uses
and (values `< nv` of) the side exit's live-in enter. -/
noncomputable def stepSet (nv : Nat) (live_in : List opt.util.BitSet) (ins : ssa.SsaInstr) (S : Nat → Bool) :
    Nat → Bool :=
  fun j => (S j && decide (j ∉ defsOf ins)) || decide (j ∈ usesOf ins) ||
    (decide (j < nv) && sideIn live_in (sideOf ins) j)

/-- `walk … k`: the live set just before instruction `k` (`S` at and past the end). -/
noncomputable def walk (nv : Nat) (live_in : List opt.util.BitSet) (instrs : List ssa.SsaInstr) (S : Nat → Bool) :
    Nat → Nat → Bool
  | k => if h : k < instrs.length then stepSet nv live_in instrs[k] (walk nv live_in instrs S (k + 1)) else S
termination_by k => instrs.length - k

theorem walk_end (nv live_in instrs S) (k : Nat) (h : instrs.length ≤ k) : walk nv live_in instrs S k = S := by
  rw [walk]; simp [show ¬ k < instrs.length by omega]

theorem walk_step (nv live_in instrs S) (k : Nat) (h : k < instrs.length) :
    walk nv live_in instrs S k = stepSet nv live_in instrs[k] (walk nv live_in instrs S (k + 1)) := by
  rw [walk]; simp [h]

/-- No two values of `S` share a location. -/
def Inj (loc : List Std.U32) (S : Nat → Bool) : Prop :=
  ∀ x y l, S x = true → S y = true → locOf loc x = some l → locOf loc y = some l → x = y

theorem Inv.inj' {loc occ live} (h : Inv loc occ live) : Inj loc (bmem live) :=
  fun x y l hx hy hlx hly => h.inj x y l hx hy hlx hly

/-- What the checker guarantees at instruction `ins` with live-after set `A` (on the located
values): its definitions clobber no other value live after it or live into its side exit,
distinct results get distinct locations, and across a call-like instruction every value that
stays live is spilled. -/
def InstrSafe (nv : Nat) (loc : List Std.U32) (is_spill : List Bool) (live_in : List opt.util.BitSet)
    (ins : ssa.SsaInstr) (call : Bool) (A : Nat → Bool) : Prop :=
  (∀ d l, d ∈ defsOf ins → locOf loc d = some l →
    (∀ v, A v = true → v ≠ d → locOf loc v ≠ some l) ∧
    (∀ x, sideIn live_in (sideOf ins) x = true → x ≠ d → locOf loc x ≠ some l)) ∧
  (∀ i j (hi : i < (defsOf ins).length) (hj : j < (defsOf ins).length), i < j →
    locOf loc (defsOf ins)[i] = none ∨ locOf loc (defsOf ins)[j] ≠ locOf loc (defsOf ins)[i]) ∧
  (call = true → ∀ x, x < nv → (A x || sideIn live_in (sideOf ins) x) = true → x ∉ defsOf ins →
    ∃ hx : x < is_spill.length, is_spill[x] = true)


theorem locOf_val {loc : List Std.U32} {x l : Nat} (h : locOf loc x = some l) :
    ∃ hx : x < loc.length, loc[x].val = l ∧ l ≠ U32.max := by
  unfold locOf at h
  split at h
  · rename_i hx; split at h
    · simp at h
    · simp at h; exact ⟨hx, h, by rw [← h]; assumption⟩
  · simp at h

theorem instr_sem (f : ssa.SsaFunction) (ins : ssa.SsaInstr) (loc : Slice Std.U32) (is_spill : Slice Bool)
    (live_in : Slice opt.util.BitSet) (call : Bool) (live : opt.util.BitSet) (occ : Slice Std.U32)
    (hll : loc.val.length ≤ U32.max) (hnv : f.val_types.val.length ≤ U32.max + 1)
    (live' : opt.util.BitSet) (occ' : Slice Std.U32)
    (h : opt.regcheck.check_instr f ins loc is_spill live_in call live occ = ok (0#u8, live', occ'))
    (hinv : Inv loc.val occ.val live) :
    InstrSafe f.val_types.val.length loc.val is_spill.val live_in.val ins call (bmem live) ∧
    bmem live' = stepSet f.val_types.val.length live_in.val ins (bmem live) ∧
    Inv loc.val occ'.val live' ∧ occ'.val.length = occ.val.length := by
  obtain ⟨side, ds, uses, hs, hd, hu, hdef, hcall, hm, hl, hi⟩ := check_instr_ok f ins loc is_spill live_in call
    live occ hll hnv 0#u8 live' occ' h rfl
  unfold InstrSafe stepSet
  simp only [sideOf_eq hs]
  have hdN := defsOf_eq hd
  have huN := usesOf_eq hu
  refine ⟨⟨?_, ?_, ?_⟩, ?_, hi hinv, hl⟩
  · intro d l hdm hld
    rw [hdN] at hdm
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hdm
    simp only [dsN, List.getElem_map] at hld ⊢
    have hil : i < ds.val.length := by simpa [dsN] using hi'
    obtain ⟨hv, hrest⟩ := hdef i hil
    obtain ⟨hx, hlv, hlne⟩ := locOf_val hld
    have hn : loc.val[ds.val[i].val].val ≠ U32.max := by rw [hlv]; exact hlne
    obtain ⟨⟨hol, hocc⟩, hside, -⟩ := hrest hn
    refine ⟨fun v hvl hne hlv' => ?_, fun x hx' hne hlx => ?_⟩
    · have hvlt := (locOf_val hlv').1
      subst hlv
      obtain ⟨h1, e⟩ := hinv.2 v _ hvl hlv'
      rcases hocc with ho | ho
      · rw [e] at ho; omega
      · rw [e] at ho; exact hne ho
    · cases side with
      | none => simp [sideIn] at hx'
      | some t =>
        obtain ⟨ht, hcol⟩ := hside t rfl
        simp [sideIn, bsAt, ht] at hx'
        obtain ⟨hxl, hxv, -⟩ := locOf_val hlx
        apply hcol x hxl hne hx'
        apply UScalar.eq_of_val_eq; rw [hxv, hlv]
  · rw [hdN]
    intro i j hi'' hj'' hij
    have hi' : i < ds.val.length := by simpa [dsN] using hi''
    have hj' : j < ds.val.length := by simpa [dsN] using hj''
    simp only [dsN, List.getElem_map]
    obtain ⟨hv, hrest⟩ := hdef i hi'
    by_cases hn : loc.val[ds.val[i].val].val = U32.max
    · left; simp [locOf, hv, hn]
    · right
      obtain ⟨-, -, hdd⟩ := hrest hn
      obtain ⟨hv', hne⟩ := hdd j hj' hij
      rw [locOf_some hv hn]
      intro e
      obtain ⟨hx2, e2, -⟩ := locOf_val e
      exact hne (UScalar.eq_of_val_eq e2)
  · intro hc x hx hA hnd
    rw [hdN] at hnd
    exact hcall hc x hx hA hnd
  · funext j
    rw [hm j, hdN, huN]


/-- **A block's instructions, last to first.** -/
theorem check_instrs_ok (f : ssa.SsaFunction) (instrs : Slice ssa.SsaInstr) (loc : Slice Std.U32)
    (is_spill : Slice Bool) (live_in : Slice opt.util.BitSet) (calls : Slice Bool)
    (live : opt.util.BitSet) (occ : Slice Std.U32)
    (hll : loc.val.length ≤ U32.max) (hnv : f.val_types.val.length ≤ U32.max + 1)
    (live' : opt.util.BitSet) (occ' : Slice Std.U32)
    (h : opt.regcheck.check_instrs f instrs loc is_spill live_in calls live occ = ok (0#u8, live', occ'))
    (hinv : Inv loc.val occ.val live) :
    let W := walk f.val_types.val.length live_in.val instrs.val (bmem live)
    (∀ k (hk : k < instrs.val.length), ∃ hc : k < calls.val.length,
      InstrSafe f.val_types.val.length loc.val is_spill.val live_in.val instrs.val[k] calls.val[k] (W (k + 1))) ∧
    (∀ k, k ≤ instrs.val.length → Inj loc.val (W k)) ∧
    bmem live' = W 0 ∧ Inv loc.val occ'.val live' := by
  intro W
  unfold opt.regcheck.check_instrs opt.regcheck.check_instrs_loop at h
  dsimp only at h
  rw [c_ok] at h
  have hWn : W instrs.val.length = bmem live := walk_end _ _ _ _ _ le_rfl
  refine loop_ind _ (fun (z : opt.util.BitSet × Slice Std.U32 × Std.U8 × Std.Usize) => z.2.2.2.val)
    (fun z => z.2.2.2.val ≤ instrs.val.length ∧ (z.2.2.1 = 0#u8 →
      bmem z.1 = W z.2.2.2.val ∧ Inv loc.val z.2.1.val z.1 ∧
      (∀ k (hk : k < instrs.val.length), z.2.2.2.val ≤ k → ∃ hc : k < calls.val.length,
        InstrSafe f.val_types.val.length loc.val is_spill.val live_in.val instrs.val[k] calls.val[k] (W (k + 1))) ∧
      (∀ k, z.2.2.2.val ≤ k → k ≤ instrs.val.length → Inj loc.val (W k))))
    (fun (y : Std.U8 × opt.util.BitSet × Slice Std.U32) => y.1 = 0#u8 →
      (∀ k (hk : k < instrs.val.length), ∃ hc : k < calls.val.length,
        InstrSafe f.val_types.val.length loc.val is_spill.val live_in.val instrs.val[k] calls.val[k] (W (k + 1))) ∧
      (∀ k, k ≤ instrs.val.length → Inj loc.val (W k)) ∧ bmem y.2.1 = W 0 ∧ Inv loc.val y.2.2.val y.2.1)
    ?_ _ _ ⟨by simp, fun _ => ⟨by simp [hWn], hinv, fun k hk hk2 => by simp at hk2; omega,
      fun k hk1 hk2 => by simp at hk1; rw [show k = instrs.val.length by omega, hWn]; exact hinv.inj'⟩⟩ h rfl
  rintro ⟨l1, o1, e1, i⟩ ⟨hi, hinv1⟩
  simp only at hi hinv1
  constructor
  · intro y hy
    simp only [opt.regcheck.check_instrs_loop.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok] at hy
      obtain ⟨_, _, hy⟩ := hy
      split at hy <;> simp [bind_tc_eq, bind_eq_ok, uncurry_apply_pair] at hy
    · rename_i hz; simp at hy; subst hy
      have hz' : i.val = 0 := by scalar_tac
      intro h0
      obtain ⟨a, b, c, d⟩ := hinv1 h0
      rw [hz'] at a c d
      exact ⟨fun k hk => c k hk (Nat.zero_le _), fun k hk => d k (Nat.zero_le _) hk, a, b⟩
  · intro x' hx'
    simp only [opt.regcheck.check_instrs_loop.body] at hx'
    split at hx'
    · rename_i hpos
      rw [bind_eq_ok] at hx'; obtain ⟨i1, hi1, hx'⟩ := hx'
      have hi1v : i1.val = i.val - 1 := by
        have := (spec_iff_ok _ _).1 (Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
        obtain ⟨z, hz, hzv⟩ := this; rw [hz] at hi1; simp at hi1; subst hi1; simp at hzv; exact hzv.1
      have hipos : 0 < i.val := by scalar_tac
      split at hx'
      · rename_i he1
        rw [c_ok] at he1
        rw [bind_eq_ok] at hx'; obtain ⟨si, hsi, hx'⟩ := hx'
        obtain ⟨hsil, hsi'⟩ := sidx_ok _ _ _ hsi
        rw [bind_eq_ok] at hx'; obtain ⟨cb, hcb, hx'⟩ := hx'
        obtain ⟨hcbl, hcb'⟩ := sidx_ok _ _ _ hcb
        rw [bind_eq_ok] at hx'; obtain ⟨⟨e2, l2, o2⟩, hci, hx'⟩ := hx'
        simp only [uncurry_apply_pair] at hx'
        simp at hx'; subst hx'
        refine ⟨⟨by simp; omega, fun h0 => ?_⟩, by simp; omega⟩
        simp only at h0 ⊢
        subst h0
        obtain ⟨a, b, c, d⟩ := hinv1 he1
        obtain ⟨isafe, hstep, hinv2, -⟩ := instr_sem f si loc is_spill live_in cb l1 o1 hll hnv l2 o2 hci b
        have hWi : W i1.val = stepSet f.val_types.val.length live_in.val instrs.val[i1.val] (W (i1.val + 1)) :=
          walk_step _ _ _ _ _ (by omega)
        have hi1' : i1.val + 1 = i.val := by omega
        rw [hi1'] at hWi
        have hW2 : W i1.val = bmem l2 := by rw [hWi, ← hsi', ← a, ← hstep]
        refine ⟨hW2.symm, hinv2, fun k hk hk2 => ?_, fun k hk1 hk2 => ?_⟩
        · by_cases e : k = i1.val
          · subst e; refine ⟨hcbl, ?_⟩; rw [← hcb', ← hsi', hi1', ← a]; exact isafe
          · exact c k hk (by omega)
        · by_cases e : k = i1.val
          · subst e; rw [hW2]; exact hinv2.inj'
          · exact d k (by omega) hk2
      · rename_i he1
        simp at hx'; subst hx'
        refine ⟨⟨by simp; omega, fun h0 => absurd h0 (by rw [c_ok] at he1; exact he1)⟩, by simp; omega⟩
    · simp at hx'


/-- What `check_params` guarantees at block entry (live set `A`). -/
def ParamsSafe (loc : List Std.U32) (params : List ssa.ValId) (A : Nat → Bool) : Prop :=
  ∀ i (hi : i < params.length) l, locOf loc params[i].val = some l →
    (∀ v, A v = true → v ≠ params[i].val → locOf loc v ≠ some l) ∧
    (∀ q (hq : q < params.length), i < q → locOf loc params[q].val ≠ some l)

theorem params_sem (params : Slice ssa.ValId) (loc occ : Slice Std.U32) (live : opt.util.BitSet)
    (hll : loc.val.length ≤ U32.max) (hinv : Inv loc.val occ.val live) (h : opt.regcheck.check_params params loc occ = ok 0#u8) :
    ParamsSafe loc.val params.val (bmem live) := by
  intro i hi l hl
  obtain ⟨hv, hrest⟩ := check_params_ok params loc occ _ h rfl i hi
  obtain ⟨hx, hlv, hlne⟩ := locOf_val hl
  obtain ⟨⟨hol, hocc⟩, hdd⟩ := hrest (by rw [hlv]; exact hlne)
  refine ⟨fun v hvl hne hlv' => ?_, fun q hq hiq hlq => ?_⟩
  · have hvlt := (locOf_val hlv').1
    subst hlv
    obtain ⟨h1, e⟩ := hinv.2 v _ hvl hlv'
    rcases hocc with ho | ho
    · rw [e] at ho; omega
    · rw [e] at ho; exact hne ho
  · obtain ⟨hv', hne⟩ := hdd q hq hiq
    obtain ⟨hq2, e2, -⟩ := locOf_val hlq
    exact hne (UScalar.eq_of_val_eq (by rw [e2, hlv]))

/-- **Soundness of one block's check.** If `check_block` accepts block `b` (= `blk`), then with
`LO` the union of the successors' live-in sets and `A_T = LO ∪ uses(terminator)`, and `W k` the
live set before instruction `k` (backward dataflow from `A_T`): no two values live out of the
block share a location, no two values live at any program point share a location, every
instruction satisfies `InstrSafe` (definitions never clobber a live value or a value live into
its side exit, results are pairwise distinct, values live across a call are spilled), and the
block parameters satisfy `ParamsSafe`. -/
theorem check_block_ok (f : ssa.SsaFunction) (blk : ssa.SsaBlock) (b nlocs : Std.Usize) (loc : Slice Std.U32)
    (is_spill : Slice Bool) (live_in : Slice opt.util.BitSet) (calls : Slice Bool)
    (hll : loc.val.length ≤ U32.max) (hnv : f.val_types.val.length ≤ U32.max + 1)
    (h : opt.regcheck.check_block f blk b nlocs loc is_spill live_in calls = ok 0#u8) :
    ∃ hb : b.val < f.blocks.val.length, ∃ succ tu,
      opt.ir.term_succs (f.blocks.val[b.val]).term (alloc.vec.Vec.new ssa.BlockId) = ok succ ∧
      opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok tu ∧
      let LO := unionAt live_in.val succ.val
      let W := walk f.val_types.val.length live_in.val blk.instrs.val (fun j => LO j || decide (j ∈ dsN tu))
      Inj loc.val LO ∧
      (∀ k (hk : k < blk.instrs.val.length), ∃ hc : k < calls.val.length,
        InstrSafe f.val_types.val.length loc.val is_spill.val live_in.val blk.instrs.val[k] calls.val[k] (W (k + 1))) ∧
      (∀ k, k ≤ blk.instrs.val.length → Inj loc.val (W k)) ∧
      ParamsSafe loc.val blk.params.val (W 0) := by
  unfold opt.regcheck.check_block at h
  rw [bind_eq_ok] at h; obtain ⟨occ, hocc, h⟩ := h
  have hoccv : occ.val = List.replicate nlocs.val opt.regcheck.LOC_NONE := by
    obtain ⟨o, ho, hov⟩ := (spec_iff_ok _ _).1 (alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) nlocs opt.regcheck.LOC_NONE rfl)
    rw [hocc] at ho; simp at ho; subst ho; rw [hov]; simp [List.resize]
  rw [bind_eq_ok] at h; obtain ⟨live, hlive, h⟩ := h
  obtain ⟨hb, succ, hsucc, hlo⟩ := live_out_ok f b live_in live hlive
  simp only [lift, bind_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair] at h
  rw [bind_eq_ok] at h; obtain ⟨⟨b1, s1⟩, hoa, h⟩ := h
  obtain ⟨hs1l, hs1i⟩ := occupy_all_ok live loc occ.slice hll (fun l hl => by
    have : occ.slice.val = occ.val := rfl
    simp only [this, hoccv, List.getElem_replicate, none_val]) b1 s1 hoa
  simp only [uncurry_apply_pair] at h
  rw [bind_eq_ok] at h; obtain ⟨⟨e, occ1⟩, he, h⟩ := h
  simp only [uncurry_apply_pair] at h
  rw [bind_eq_ok] at h; obtain ⟨tmp, htmp, h⟩ := h
  try simp only [lift, bind_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair] at h
  rw [bind_eq_ok] at h; obtain ⟨⟨tok, live1, s4⟩, hal, h⟩ := h
  obtain ⟨am, al, ai⟩ := add_live_ok _ _ _ _ hll _ _ _ hal
  simp only [uncurry_apply_pair] at h
  rw [bind_eq_ok] at h; obtain ⟨⟨e1, occ2, live2⟩, he1, h⟩ := h
  simp only [uncurry_apply_pair] at h
  rw [bind_eq_ok] at h; obtain ⟨⟨e2, occ3⟩, he2, h⟩ := h
  simp only [uncurry_apply_pair] at h
  split at h
  · rename_i he20
    rw [c_ok] at he20; subst he20
    -- every earlier stage passed
    have hb1 : b1 = true ∧ e = 0#u8 ∧ occ1.slice = s1 := by
      split at he
      · simp at he; obtain ⟨rfl, rfl⟩ := he; rename_i hb1; exact ⟨hb1, by rw [c_ok], rfl⟩
      · simp at he; obtain ⟨rfl, rfl⟩ := he
        exfalso
        split at he1
        · simp at he1; obtain ⟨rfl, -, -⟩ := he1
          split at he2
          · rw [c_ok, c_live_out] at *; simp_all
          · rw [c_live_out] at he2; simp at he2
        · rw [bind_eq_ok] at he1; obtain ⟨⟨i, v⟩, hiv, he1⟩ := he1; simp at he1; obtain ⟨rfl, -, -⟩ := he1
          split at hiv
          · rw [c_ok, c_live_out] at *; simp_all
          · simp at hiv; obtain ⟨rfl, -⟩ := hiv
            split at he2
            · rw [c_ok, c_live_out] at *; simp_all
            · rw [c_live_out] at he2; simp at he2
    obtain ⟨hb1, rfl, hocc1⟩ := hb1
    have hI0 := hs1i hb1
    -- the terminator operands were accepted
    have hterm : tok = true ∧ e1 = 0#u8 ∧ occ2.slice = s4 ∧ live2 = live1 := by
      split at he1
      · simp at he1; obtain ⟨rfl, rfl, rfl⟩ := he1; rename_i ht; exact ⟨ht, rfl, rfl, rfl⟩
      · exfalso
        rw [bind_eq_ok] at he1; obtain ⟨⟨i, v⟩, hiv, he1⟩ := he1; simp at he1; obtain ⟨rfl, -, -⟩ := he1
        split at hiv
        · simp at hiv; obtain ⟨rfl, -⟩ := hiv
          split at he2
          · rw [c_ok, c_term] at *; simp_all
          · rw [c_term] at he2; simp at he2
        · rename_i hne; rw [c_ok] at hne; exact hne rfl
    obtain ⟨htok, rfl, hocc2, rfl⟩ := hterm
    rw [iteT (by rw [c_ok])] at he2
    try simp only [lift, bind_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair] at he2
    rw [bind_eq_ok] at he2; obtain ⟨⟨e3, l3, s7⟩, hci, he2⟩ := he2
    simp only [uncurry_apply_pair] at he2
    simp at he2; obtain ⟨rfl, rfl⟩ := he2
    rw [hocc2] at hci
    have hinv1 : Inv loc.val s4.val live2 := ai htok (by rw [← hocc1] at hI0; exact hI0)
    obtain ⟨isafe, inj, hwalk, hinv3⟩ := check_instrs_ok f (alloc.vec.Vec.deref blk.instrs) loc is_spill live_in calls
      live2 s4 hll hnv l3 s7 hci hinv1
    have hAT : bmem live2 = fun j => unionAt live_in.val succ.val j || decide (j ∈ dsN tmp) := by
      funext j; rw [am, hlo]; simp [dsN]
    refine ⟨hb, succ, tmp, hsucc, htmp, ?_, ?_, ?_, ?_⟩
    · have := hI0.inj'; rw [show bmem live = unionAt live_in.val succ.val from funext hlo] at this
      exact this
    · intro k hk
      have := isafe k (by simpa using hk)
      simpa [hAT] using this
    · intro k hk
      have := inj k (by simpa using hk)
      simpa [hAT] using this
    · have hp := params_sem (alloc.vec.Vec.deref blk.params) loc (alloc.vec.Vec.deref { slice := s7 }) l3 hll
        (by rw [deref_val]; exact hinv3) h
      rw [hwalk] at hp
      simpa [hAT] using hp
  · rename_i hne; simp at h; rw [c_ok] at hne; exact absurd h hne


theorem check_interference_blocks (f : ssa.SsaFunction) (nlocs : Std.Usize) (loc : Slice Std.U32)
    (is_spill : Slice Bool) (live_in : Slice opt.util.BitSet) (rpo : Slice Std.U32)
    (calls : Slice (alloc.vec.Vec Bool))
    (h : opt.regcheck.check_interference f nlocs loc is_spill live_in rpo calls = ok 0#u8) :
    ∀ r (hr : r < rpo.val.length), ∃ hb : rpo.val[r].val < f.blocks.val.length,
      ∃ hc : rpo.val[r].val < calls.val.length,
      opt.regcheck.check_block f f.blocks.val[rpo.val[r].val] (UScalar.cast .Usize rpo.val[r])
        nlocs loc is_spill live_in (alloc.vec.Vec.deref calls.val[rpo.val[r].val]) = ok 0#u8 := by
  unfold opt.regcheck.check_interference opt.regcheck.check_interference_loop at h
  rw [c_ok] at h
  let P := fun r (hr : r < rpo.val.length) => ∃ hb : rpo.val[r].val < f.blocks.val.length,
      ∃ hc : rpo.val[r].val < calls.val.length,
      opt.regcheck.check_block f f.blocks.val[rpo.val[r].val] (UScalar.cast .Usize rpo.val[r])
        nlocs loc is_spill live_in (alloc.vec.Vec.deref calls.val[rpo.val[r].val]) = ok 0#u8
  refine loop_ind _ (fun (z : ssa.SsaFunction × Std.U8 × Std.Usize) => rpo.val.length - z.2.2.val)
    (fun z => z.1 = f ∧ (z.2.1 = 0#u8 → ∀ r (hr : r < rpo.val.length), r < z.2.2.val → P r hr))
    (fun e => e = 0#u8 → ∀ r (hr : r < rpo.val.length), P r hr)
    ?_ _ _ ⟨rfl, fun _ r _ h => by simp at h⟩ h rfl
  rintro ⟨f1, e1, r⟩ ⟨hf, hinv⟩
  simp only at hf hinv
  subst hf
  constructor
  · intro y hy
    simp only [opt.regcheck.check_interference_loop.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok, uncurry_apply_pair] at hy
    · rename_i hge; simp at hy; subst hy
      intro h0 r' hr'; exact hinv h0 r' hr' (by scalar_tac)
  · intro x' hx'
    simp only [opt.regcheck.check_interference_loop.body] at hx'
    split at hx'
    · rename_i hlt
      have hrl : r.val < rpo.val.length := by scalar_tac
      rw [bind_eq_ok] at hx'; obtain ⟨⟨f2, e2⟩, hm, hx'⟩ := hx'
      simp only [uncurry_apply_pair] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨r1, hr1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hr1v := add1_ok _ _ hr1
      split at hm
      · rename_i he1
        rw [sidx _ _ hrl, bind_ok] at hm
        simp only [lift, bind_ok] at hm
        rw [bind_eq_ok] at hm; obtain ⟨sb, hsb, hm⟩ := hm
        obtain ⟨hbl, hsb'⟩ := vidx_ok _ _ _ hsb
        rw [bind_eq_ok] at hm; obtain ⟨v, hv, hm⟩ := hm
        obtain ⟨hvl, hv'⟩ := sidx_ok _ _ _ hv
        rw [bind_eq_ok] at hm; obtain ⟨e3, he3, hm⟩ := hm
        simp at hm; obtain ⟨rfl, rfl⟩ := hm
        refine ⟨⟨rfl, fun h0 r' hr' hr2 => ?_⟩, by simp; omega⟩
        simp only at h0 hr2
        rw [c_ok] at he1
        rw [hr1v] at hr2
        by_cases e : r' = r.val
        · subst e
          rw [cast_usize] at hbl hvl
          refine ⟨hbl, hvl, ?_⟩
          subst h0
          rw [hsb', hv'] at he3
          simpa [cast_usize] using he3
        · exact hinv he1 r' hr' (by omega)
      · rename_i he1
        simp at hm; obtain ⟨rfl, rfl⟩ := hm
        refine ⟨⟨rfl, fun h0 => absurd h0 (by rw [c_ok] at he1; exact he1)⟩, by simp; omega⟩
    · simp at hx'


/-- **Zero-TCB register-allocation interference soundness.** If `check_interference` (the
interference stage of `validate_function`) returns `INTERF_OK`, then for every block `b` of the
reverse post-order, relative to the given block live-in sets (`live_in`) and call-like flags
(`calls[b]`): with `LO` the union of the successors' live-in sets, `A_T = LO ∪ uses(term)` and
`W k` the live set before instruction `k`,
* no two values live out of `b` share a location (`Inj LO`);
* no two values live at any program point of `b` share a location (`Inj (W k)`);
* every instruction is `InstrSafe`: its definitions never clobber another value live after it
  or live into its side exit, its results get pairwise distinct locations, and every value live
  across a call-like instruction is in a spill slot;
* the block parameters never share a location with another value live at block entry, nor with
  each other (`ParamsSafe`). -/
theorem check_interference_sound (f : ssa.SsaFunction) (nlocs : Std.Usize) (loc : Slice Std.U32)
    (is_spill : Slice Bool) (live_in : Slice opt.util.BitSet) (rpo : Slice Std.U32)
    (calls : Slice (alloc.vec.Vec Bool))
    (hll : loc.val.length ≤ U32.max) (hnv : f.val_types.val.length ≤ U32.max + 1)
    (h : opt.regcheck.check_interference f nlocs loc is_spill live_in rpo calls = ok 0#u8) :
    ∀ r (hr : r < rpo.val.length),
      ∃ hb : rpo.val[r].val < f.blocks.val.length, ∃ hc : rpo.val[r].val < calls.val.length,
      ∃ succ tu,
      opt.ir.term_succs (f.blocks.val[rpo.val[r].val]).term (alloc.vec.Vec.new ssa.BlockId) = ok succ ∧
      opt.ir.term_uses (f.blocks.val[rpo.val[r].val]).term (alloc.vec.Vec.new ssa.ValId) = ok tu ∧
      let blk := f.blocks.val[rpo.val[r].val]
      let LO := unionAt live_in.val succ.val
      let W := walk f.val_types.val.length live_in.val blk.instrs.val (fun j => LO j || decide (j ∈ dsN tu))
      Inj loc.val LO ∧
      (∀ k (hk : k < blk.instrs.val.length), ∃ hc' : k < (calls.val[rpo.val[r].val]).val.length,
        InstrSafe f.val_types.val.length loc.val is_spill.val live_in.val blk.instrs.val[k]
          (calls.val[rpo.val[r].val]).val[k] (W (k + 1))) ∧
      (∀ k, k ≤ blk.instrs.val.length → Inj loc.val (W k)) ∧
      ParamsSafe loc.val blk.params.val (W 0) := by
  intro r hr
  obtain ⟨hb, hc, hblk⟩ := check_interference_blocks f nlocs loc is_spill live_in rpo calls h r hr
  obtain ⟨hb', succ, tu, hs, ht, rest⟩ := check_block_ok f _ _ nlocs loc is_spill live_in _ hll hnv hblk
  simp only [cast_usize] at hs
  refine ⟨hb, hc, succ, tu, hs, ht, ?_⟩
  simpa using rest

end BeamcCore.Opt.InterfProofs
