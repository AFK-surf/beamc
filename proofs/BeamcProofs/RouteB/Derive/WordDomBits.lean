
/-! # The word domain's bit-level facts (DERIVE `AX_W_FWD` / `AX_W_BWD`, B3)

`certcheck_derive.rs` keeps per node known-zero bits `z`, known-one bits `o`, a signed and an
unsigned interval and excluded points. A word `x` is in the known-bits part when
`x &&& z = 0 ∧ x &&& o = o` (`KB z o x`). Each forward / backward transfer of a word operation is
one lemma here, stated on `BitVec 64` and proved bit by bit (`KB_bit`, kernel-checked); the interval transfers are
arithmetic (`sadd` / `uadd`).
-/

namespace BeamcProofs.RouteB.Derive

/-- `x` agrees with the known bits: no known-zero bit set, every known-one bit set. -/
def KB (z o x : BitVec 64) : Prop := x &&& z = 0 ∧ x &&& o = o

/-- One bit of a bit-vector equation. -/
theorem bit {a b : BitVec 64} (h : a = b) (i : Nat) : a.getLsbD i = b.getLsbD i :=
  congrArg (fun v => v.getLsbD i) h

/-- Case-split the listed `Bool` atoms, then close every case by `simp_all` (a kernel-checked
truth-table proof of a per-bit statement). -/
scoped syntax "bcases" "[" term,* "]" : tactic
macro_rules
  | `(tactic| bcases []) => `(tactic| simp_all)
  | `(tactic| bcases [$t]) => `(tactic| (cases _h : $t <;> simp_all))
  | `(tactic| bcases [$t, $ts,*]) => `(tactic| (cases _h : $t <;> bcases [$ts,*]))

/-- `KB` bit by bit. -/
theorem KB_bit {z o x : BitVec 64} :
    KB z o x ↔ ∀ i, (z.getLsbD i = true → x.getLsbD i = false) ∧
      (o.getLsbD i = true → x.getLsbD i = true) := by
  constructor
  · rintro ⟨h1, h2⟩ i
    have e1 := bit h1 i
    have e2 := bit h2 i
    simp only [BitVec.getLsbD_and] at e1 e2
    constructor <;> intro h <;> simp_all
  · intro h
    constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi; have := h i
                     simp only [BitVec.getLsbD_and]
                     cases hx : x.getLsbD i <;> cases hz : z.getLsbD i <;> cases ho : o.getLsbD i <;>
                       simp_all)

theorem KB.top (x : BitVec 64) : KB 0 0 x := by
  constructor <;> simp

theorem KB.exact (k : BitVec 64) : KB (~~~k) k k := by
  rw [KB_bit]; intro i; simp [BitVec.getLsbD_not]

/-- Known bits are consistent: a word in them has no bit both known 0 and known 1. -/
theorem KB.disjoint {z o x : BitVec 64} (h : KB z o x) : z &&& o = 0 := by
  have hb := KB_bit.mp h
  apply BitVec.eq_of_getLsbD_eq; intro i hi; have := hb i
  simp only [BitVec.getLsbD_and]
  bcases [z.getLsbD i, o.getLsbD i, x.getLsbD i]

/-- A known-one bit is set: `o &&& ~~~x = 0`. -/
theorem KB.not_one {z o x : BitVec 64} (h : KB z o x) : o &&& ~~~x = 0 := by
  have hb := KB_bit.mp h
  apply BitVec.eq_of_getLsbD_eq; intro i hi; have := hb i
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
  bcases [z.getLsbD i, o.getLsbD i, x.getLsbD i]

/-- A known-zero bit is clear: `z &&& x = 0`. -/
theorem KB.zero_and {z o x : BitVec 64} (h : KB z o x) : z &&& x = 0 := by
  have hb := KB_bit.mp h
  apply BitVec.eq_of_getLsbD_eq; intro i hi; have := hb i
  simp only [BitVec.getLsbD_and]
  bcases [z.getLsbD i, o.getLsbD i, x.getLsbD i]

theorem KB.meet {z o z' o' x : BitVec 64} (h : KB z o x) (h' : KB z' o' x) :
    KB (z ||| z') (o ||| o') x := by
  rw [KB_bit] at h h' ⊢; intro i; have a := h i; have b := h' i
  simp only [BitVec.getLsbD_or]
  bcases [z.getLsbD i, z'.getLsbD i, o.getLsbD i, o'.getLsbD i, x.getLsbD i]

/-- Known bits bound the unsigned value: `o ≤ x ≤ ~~~z`. -/
theorem KB.ule {z o x : BitVec 64} (h : KB z o x) : o ≤ x ∧ x ≤ ~~~z := by
  obtain ⟨h1, h2⟩ := h
  have e : x &&& ~~~z = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; have a := bit h1 i
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not] at a ⊢
    bcases [x.getLsbD i, z.getLsbD i]
  constructor
  · rw [← h2, BitVec.le_def, BitVec.toNat_and]; exact Nat.and_le_left
  · rw [← e, BitVec.le_def, BitVec.toNat_and]; exact Nat.and_le_right

theorem sign_bit : (0x8000000000000000#64 : BitVec 64) = BitVec.twoPow 64 63 := by decide

theorem KB.sign_zero {z o x : BitVec 64} (h : KB z o x) (hs : z &&& 0x8000000000000000#64 ≠ 0) :
    x.msb = false := by
  have hb := KB_bit.mp h 63
  have hz : z.getLsbD 63 = true := by
    cases hc : z.getLsbD 63
    · exfalso; apply hs; rw [sign_bit]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_twoPow]
      by_cases e : i = 63
      · subst e; simp_all
      · simp_all; omega
    · rfl
  rw [BitVec.msb_eq_getLsbD_last]; exact hb.1 hz

theorem KB.sign_one {z o x : BitVec 64} (h : KB z o x) (hs : o &&& 0x8000000000000000#64 ≠ 0) :
    x.msb = true := by
  have hb := KB_bit.mp h 63
  have ho : o.getLsbD 63 = true := by
    cases hc : o.getLsbD 63
    · exfalso; apply hs; rw [sign_bit]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_twoPow]
      by_cases e : i = 63
      · subst e; simp_all
      · simp_all; omega
    · rfl
  rw [BitVec.msb_eq_getLsbD_last]; exact hb.2 ho

theorem fwd_and {zx ox zy oy x y : BitVec 64} (hx : KB zx ox x) (hy : KB zy oy y) :
    KB (zx ||| zy) (ox &&& oy) (x &&& y) := by
  rw [KB_bit] at hx hy ⊢; intro i; have a := hx i; have b := hy i
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  bcases [zx.getLsbD i, ox.getLsbD i, zy.getLsbD i, oy.getLsbD i, x.getLsbD i, y.getLsbD i]

theorem fwd_or {zx ox zy oy x y : BitVec 64} (hx : KB zx ox x) (hy : KB zy oy y) :
    KB (zx &&& zy) (ox ||| oy) (x ||| y) := by
  rw [KB_bit] at hx hy ⊢; intro i; have a := hx i; have b := hy i
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  bcases [zx.getLsbD i, ox.getLsbD i, zy.getLsbD i, oy.getLsbD i, x.getLsbD i, y.getLsbD i]

theorem fwd_xor {zx ox zy oy x y : BitVec 64} (hx : KB zx ox x) (hy : KB zy oy y) :
    let kn := (zx ||| ox) &&& (zy ||| oy)
    let o := ((ox &&& zy) ||| (zx &&& oy)) &&& kn
    KB (kn &&& ~~~o) o (x ^^^ y) := by
  dsimp only
  rw [KB_bit] at hx hy ⊢; intro i; have a := hx i; have b := hy i
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not]
  bcases [zx.getLsbD i, ox.getLsbD i, zy.getLsbD i, oy.getLsbD i, x.getLsbD i, y.getLsbD i,
    decide (i < 64)]

theorem bwd_and_a {zr or_ zy oy x y : BitVec 64} (hr : KB zr or_ (x &&& y)) (hy : KB zy oy y) :
    KB (zr &&& oy) or_ x := by
  rw [KB_bit] at hr hy ⊢; intro i; have a := hr i; have b := hy i
  simp only [BitVec.getLsbD_and] at a b ⊢
  bcases [zr.getLsbD i, or_.getLsbD i, zy.getLsbD i, oy.getLsbD i, x.getLsbD i, y.getLsbD i]

theorem bwd_or_a {zr or_ zy oy x y : BitVec 64} (hr : KB zr or_ (x ||| y)) (hy : KB zy oy y) :
    KB zr (or_ &&& zy) x := by
  rw [KB_bit] at hr hy ⊢; intro i; have a := hr i; have b := hy i
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at a b ⊢
  bcases [zr.getLsbD i, or_.getLsbD i, zy.getLsbD i, oy.getLsbD i, x.getLsbD i, y.getLsbD i]

theorem bwd_xor_a {zr or_ zy oy x y : BitVec 64} (hr : KB zr or_ (x ^^^ y)) (hy : KB zy oy y) :
    let ka := (zr ||| or_) &&& (zy ||| oy)
    let oa := ((or_ &&& zy) ||| (zr &&& oy)) &&& ka
    KB (ka &&& ~~~oa) oa x := by
  dsimp only
  rw [KB_bit] at hr hy ⊢; intro i; have a := hr i; have b := hy i
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not] at a b ⊢
  bcases [zr.getLsbD i, or_.getLsbD i, zy.getLsbD i, oy.getLsbD i, x.getLsbD i, y.getLsbD i,
    decide (i < 64)]

/-! ## Shifts (amount `s < 64`, a bit-vector as the extracted `<<<` / `>>>` take it) -/

/-- The `s` low bits set. -/
def lowMask (s : BitVec 64) : BitVec 64 := if s = 0 then 0 else (~~~0#64) >>> (64#64 - s)

theorem toNat_lt64 {s : BitVec 64} (hs : s < 64#64) : s.toNat < 64 := by
  rw [BitVec.lt_def] at hs; simpa using hs

theorem sub64_toNat {s : BitVec 64} (hs : s.toNat ≤ 64) : (64#64 - s).toNat = 64 - s.toNat := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simpa using hs))]; simp

theorem lowMask_bit {t : BitVec 64} (ht : t.toNat ≤ 64) (i : Nat) :
    (lowMask t).getLsbD i = decide (i < t.toNat) := by
  unfold lowMask
  split
  · rename_i h0; subst h0; simp
  · rename_i h0
    have tn0 : t.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
    rw [BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, sub64_toNat ht, BitVec.getLsbD_not]
    by_cases h : i < t.toNat <;> simp [h] <;> omega

theorem fwd_shl {zx ox x s : BitVec 64} (hs : s < 64#64) (hx : KB zx ox x) :
    KB ((zx <<< s) ||| lowMask s) (ox <<< s) (x <<< s) := by
  have hn := toNat_lt64 hs
  rw [KB_bit] at hx ⊢; intro i
  have a := hx (i - s.toNat); clear hx
  simp only [BitVec.shiftLeft_eq', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    lowMask_bit (Nat.le_of_lt hn)]
  by_cases h0 : i < 64
  · by_cases h1 : i < s.toNat
    · simp_all
    · simp_all
      try (rintro (h | h) <;> first | exact a.1 h | omega)
  · have h1 : ¬ i < s.toNat := by omega
    simp [h0, h1]

theorem fwd_shr {zx ox x s : BitVec 64} (hs : s < 64#64) (hx : KB zx ox x) :
    KB ((zx >>> s) ||| ~~~((~~~0#64) >>> s)) (ox >>> s) (x >>> s) := by
  rw [KB_bit] at hx ⊢; intro i
  have a := hx (s.toNat + i)
  have g : 64 ≤ s.toNat + i → x.getLsbD (s.toNat + i) = false := BitVec.getLsbD_of_ge x _
  simp only [BitVec.ushiftRight_eq', BitVec.getLsbD_or, BitVec.getLsbD_not,
    BitVec.getLsbD_ushiftRight]
  by_cases h1 : s.toNat + i < 64 <;> by_cases h0 : i < 64 <;> simp_all

theorem fwd_sar {zx ox x s : BitVec 64} (hs : s < 64#64) (hx : KB zx ox x) :
    KB (zx.sshiftRight' s) (ox.sshiftRight' s) (x.sshiftRight' s) := by
  rw [KB_bit] at hx ⊢; intro i
  have a := hx (s.toNat + i)
  have m := hx 63
  simp only [BitVec.getLsbD_sshiftRight', BitVec.msb_eq_getLsbD_last]
  by_cases h0 : 64 ≤ i <;> by_cases h1 : s.toNat + i < 64 <;> simp_all

theorem bwd_shl {zr or_ x s : BitVec 64} (hs : s < 64#64) (hr : KB zr or_ (x <<< s)) :
    KB ((zr >>> s) &&& lowMask (64#64 - s)) (or_ >>> s) x := by
  have hn := toNat_lt64 hs
  have ht := sub64_toNat (Nat.le_of_lt hn)
  rw [KB_bit] at hr ⊢; intro i
  have a := hr (s.toNat + i)
  have g : 64 ≤ s.toNat + i → or_.getLsbD (s.toNat + i) = false := BitVec.getLsbD_of_ge or_ _
  simp only [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    lowMask_bit (by rw [ht]; omega : (64#64 - s).toNat ≤ 64), ht] at a ⊢
  by_cases h1 : s.toNat + i < 64 <;> simp_all <;> omega

theorem bwd_shr {zr or_ x s : BitVec 64} (hs : s < 64#64) (hr : KB zr or_ (x >>> s)) :
    KB ((zr &&& ((~~~0#64) >>> s)) <<< s) ((or_ &&& ((~~~0#64) >>> s)) <<< s) x := by
  rw [KB_bit] at hr ⊢; intro i
  have a := hr (i - s.toNat); clear hr
  simp only [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_not] at a ⊢
  by_cases h1 : i < s.toNat
  · simp [h1]
  · have e : s.toNat + (i - s.toNat) = i := by omega
    simp only [e] at a ⊢
    by_cases h0 : i < 64
    · simp_all
    · simp [h0]

theorem bwd_sar {zr or_ x s : BitVec 64} (hs : s < 64#64) (hr : KB zr or_ (x.sshiftRight' s)) :
    KB ((zr &&& ((~~~0#64) >>> s >>> 1#64)) <<< s) ((or_ &&& ((~~~0#64) >>> s >>> 1#64)) <<< s) x := by
  rw [KB_bit] at hr ⊢; intro i
  have a := hr (i - s.toNat); clear hr
  simp only [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_not,
    BitVec.getLsbD_sshiftRight', BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at a ⊢
  by_cases h1 : i < s.toNat
  · simp [h1]
  · have e : s.toNat + (i - s.toNat) = i := by omega
    have e2 : s.toNat + (1 + (i - s.toNat)) = i + 1 := by omega
    simp only [e, e2] at a ⊢
    by_cases h0 : i < 64
    · have hlt : i - s.toNat < 64 := by omega
      have hlt' : ¬ 64 ≤ i - s.toNat := by omega
      by_cases h2 : i + 1 < 64 <;> simp_all
    · simp [h0]

/-! ## Intervals -/

theorem toInt_range (x : BitVec 64) : -2 ^ 63 ≤ x.toInt ∧ x.toInt < 2 ^ 63 := by
  have a := BitVec.toInt_lt (x := x)
  have b := BitVec.le_toInt (x := x)
  exact ⟨by simpa using b, by simpa using a⟩

/-- `sadd`: two signed intervals add without wrapping when both end sums are in range. -/
theorem sadd_sound {x y : BitVec 64} {alo ahi blo bhi : Int}
    (hx : alo ≤ x.toInt ∧ x.toInt ≤ ahi) (hy : blo ≤ y.toInt ∧ y.toInt ≤ bhi)
    (hlo : -2 ^ 63 ≤ alo + blo) (hhi : ahi + bhi < 2 ^ 63) :
    alo + blo ≤ (x + y).toInt ∧ (x + y).toInt ≤ ahi + bhi := by
  have e : (x + y).toInt = x.toInt + y.toInt := by
    rw [BitVec.toInt_add]
    have := toInt_range x
    have := toInt_range y
    rw [Int.bmod_eq_of_le_mul_two (by simp; omega) (by simp; omega)]
  rw [e]; omega

/-- `uadd`: two unsigned intervals add without wrapping when the high sum fits. -/
theorem uadd_sound {x y : BitVec 64} {alo ahi blo bhi : Nat}
    (hx : alo ≤ x.toNat ∧ x.toNat ≤ ahi) (hy : blo ≤ y.toNat ∧ y.toNat ≤ bhi)
    (hhi : ahi + bhi < 2 ^ 64) :
    alo + blo ≤ (x + y).toNat ∧ (x + y).toNat ≤ ahi + bhi := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega

/-- `x - k` for a constant: the signed interval shifts when it does not wrap. -/
theorem ssub_const {x k : BitVec 64} {lo hi : Int} (hx : lo ≤ x.toInt ∧ x.toInt ≤ hi)
    (hlo : -2 ^ 63 ≤ lo - k.toInt) (hhi : hi - k.toInt < 2 ^ 63) :
    lo - k.toInt ≤ (x - k).toInt ∧ (x - k).toInt ≤ hi - k.toInt := by
  have e : (x - k).toInt = x.toInt - k.toInt := by
    rw [BitVec.toInt_sub]
    have := toInt_range x
    have := toInt_range k
    rw [Int.bmod_eq_of_le_mul_two (by simp; omega) (by simp; omega)]
  rw [e]; omega

/-- `Sub` forward, signed: `[alo - bhi, ahi - blo]` when neither end wraps. -/
theorem ssub_sound {x y : BitVec 64} {alo ahi blo bhi : Int}
    (hx : alo ≤ x.toInt ∧ x.toInt ≤ ahi) (hy : blo ≤ y.toInt ∧ y.toInt ≤ bhi)
    (hlo : -2 ^ 63 ≤ alo - bhi) (hhi : ahi - blo < 2 ^ 63) :
    alo - bhi ≤ (x - y).toInt ∧ (x - y).toInt ≤ ahi - blo := by
  have e : (x - y).toInt = x.toInt - y.toInt := by
    rw [BitVec.toInt_sub]
    have := toInt_range x
    have := toInt_range y
    rw [Int.bmod_eq_of_le_mul_two (by simp; omega) (by simp; omega)]
  rw [e]; omega

/-- `Sub` forward, unsigned: `[alo - bhi, ahi - blo]` when `alo ≥ bhi` (no borrow). -/
theorem usub_sound {x y : BitVec 64} {alo ahi blo bhi : Nat}
    (hx : alo ≤ x.toNat ∧ x.toNat ≤ ahi) (hy : blo ≤ y.toNat ∧ y.toNat ≤ bhi) (hb : bhi ≤ alo) :
    alo - bhi ≤ (x - y).toNat ∧ (x - y).toNat ≤ ahi - blo := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]; omega

/-- `Shr` forward: the unsigned interval shifts. -/
theorem shr_interval {x : BitVec 64} {lo hi k : Nat} (hx : lo ≤ x.toNat ∧ x.toNat ≤ hi) :
    lo >>> k ≤ (x >>> k).toNat ∧ (x >>> k).toNat ≤ hi >>> k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow]
  exact ⟨Nat.div_le_div_right hx.1, Nat.div_le_div_right hx.2⟩

/-- `Sar` forward: the signed interval shifts (floor). -/
theorem sar_interval {x : BitVec 64} {lo hi : Int} {k : Nat} (hx : lo ≤ x.toInt ∧ x.toInt ≤ hi) :
    lo >>> k ≤ (x.sshiftRight k).toInt ∧ (x.sshiftRight k).toInt ≤ hi >>> k := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, Int.shiftRight_eq_div_pow,
    Int.shiftRight_eq_div_pow]
  have : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
  exact ⟨Int.ediv_le_ediv this hx.1, Int.ediv_le_ediv this hx.2⟩

/-- `Add` backward with a constant `k` (`r = a + k`): `a ∈ [lo - k, hi - k]` when it does not wrap. -/
theorem add_bwd_const {a k : BitVec 64} {lo hi : Int} (hr : lo ≤ (a + k).toInt ∧ (a + k).toInt ≤ hi)
    (hlo : -2 ^ 63 ≤ lo - k.toInt) (hhi : hi - k.toInt < 2 ^ 63) :
    lo - k.toInt ≤ a.toInt ∧ a.toInt ≤ hi - k.toInt := by
  have := ssub_const hr hlo hhi
  have e : a + k - k = a := BitVec.add_sub_cancel _ _
  rwa [e] at this

/-- `Sub` backward with a constant `k` (`r = a - k`): `a ∈ [lo + k, hi + k]` when it does not wrap. -/
theorem sub_bwd_const {a k : BitVec 64} {lo hi : Int} (hr : lo ≤ (a - k).toInt ∧ (a - k).toInt ≤ hi)
    (hlo : -2 ^ 63 ≤ lo + k.toInt) (hhi : hi + k.toInt < 2 ^ 63) :
    lo + k.toInt ≤ a.toInt ∧ a.toInt ≤ hi + k.toInt := by
  have := sadd_sound hr (⟨Int.le_refl _, Int.le_refl _⟩ : k.toInt ≤ k.toInt ∧ k.toInt ≤ k.toInt) hlo hhi
  have e : a - k + k = a := BitVec.sub_add_cancel _ _
  rwa [e] at this

/-! ## `AX_MASK` / `AX_AND_ALL` (RULES.md §DERIVE rows) -/

/-- `AX_MASK`: `x & m = v`, `m' ⊆ m` ⇒ `x & m' = v & m'`. -/
theorem mask_sub {x m m' v : BitVec 64} (h : x &&& m = v) (hs : m' &&& m = m') :
    x &&& m' = v &&& m' := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have a := bit h i; have b := bit hs i
  simp only [BitVec.getLsbD_and] at a b ⊢
  bcases [x.getLsbD i, m.getLsbD i, m'.getLsbD i, v.getLsbD i]

/-- `AX_MASK`: two mask facts disagreeing on `m ∩ m'` close the path. -/
theorem mask_clash {x m m' v v' : BitVec 64} (h : x &&& m = v) (h' : x &&& m' = v')
    (hd : v &&& m' ≠ v' &&& m) : False := by
  apply hd; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have a := bit h i; have b := bit h' i
  simp only [BitVec.getLsbD_and] at a b ⊢
  bcases [x.getLsbD i, m.getLsbD i, m'.getLsbD i, v.getLsbD i, v'.getLsbD i]

/-- `AX_AND_ALL`: `(x & y) & m = m` ⇒ `x & m = m`. -/
theorem and_and_all {x y m : BitVec 64} (h : (x &&& y) &&& m = m) : x &&& m = m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have a := bit h i
  simp only [BitVec.getLsbD_and] at a ⊢
  bcases [x.getLsbD i, y.getLsbD i, m.getLsbD i]

/-! ## Shifts by a `Nat` amount `k < 64` (as the extracted `<<<` / `>>>` / `sshiftRight` take it) -/

/-- `low_mask k`: the `k` low bits set. -/
def lowMaskN (k : Nat) : BitVec 64 := if k = 0 then 0 else (~~~0#64) >>> (64 - k)

private theorem ofNat_toNat {k : Nat} (hk : k < 64) : (BitVec.ofNat 64 k).toNat = k := by
  rw [BitVec.toNat_ofNat]; omega

theorem fwd_shl_n {zx ox x : BitVec 64} {k : Nat} (hk : k < 64) (hx : KB zx ox x) :
    KB ((zx <<< k) ||| lowMaskN k) (ox <<< k) (x <<< k) := by
  have hs : BitVec.ofNat 64 k < 64#64 := by
    rw [BitVec.lt_def, ofNat_toNat hk]; simp; omega
  have h := fwd_shl hs hx
  have lm : lowMask (BitVec.ofNat 64 k) = lowMaskN k := by
    unfold lowMask lowMaskN
    by_cases h0 : k = 0
    · subst h0; simp
    · have : BitVec.ofNat 64 k ≠ 0 := by
        intro e; apply h0; have := congrArg BitVec.toNat e; rw [ofNat_toNat hk] at this; simpa using this
      rw [if_neg this, if_neg h0, BitVec.ushiftRight_eq']
      congr 1
      rw [BitVec.toNat_sub, ofNat_toNat hk]; simp; omega
  simp only [BitVec.shiftLeft_eq', ofNat_toNat hk, lm] at h
  exact h

theorem fwd_shr_n {zx ox x : BitVec 64} {k : Nat} (hk : k < 64) (hx : KB zx ox x) :
    KB ((zx >>> k) ||| ~~~((~~~0#64) >>> k)) (ox >>> k) (x >>> k) := by
  have hs : BitVec.ofNat 64 k < 64#64 := by
    rw [BitVec.lt_def, ofNat_toNat hk]; simp; omega
  have h := fwd_shr hs hx
  simp only [BitVec.ushiftRight_eq', ofNat_toNat hk] at h
  exact h

theorem fwd_sar_n {zx ox x : BitVec 64} {k : Nat} (hk : k < 64) (hx : KB zx ox x) :
    KB (zx.sshiftRight k) (ox.sshiftRight k) (x.sshiftRight k) := by
  have hs : BitVec.ofNat 64 k < 64#64 := by
    rw [BitVec.lt_def, ofNat_toNat hk]; simp; omega
  have h := fwd_sar hs hx
  simp only [BitVec.sshiftRight', ofNat_toNat hk] at h
  exact h

theorem lowMask_ofNat {k : Nat} (hk : k ≤ 64) : lowMask (BitVec.ofNat 64 k) = lowMaskN k := by
  unfold lowMask lowMaskN
  by_cases h0 : k = 0
  · subst h0; simp
  · by_cases h64 : k = 64
    · subst h64; decide
    · have hk' : k < 64 := by omega
      have : BitVec.ofNat 64 k ≠ 0 := by
        intro e; apply h0; have := congrArg BitVec.toNat e; rw [ofNat_toNat hk'] at this; simpa using this
      rw [if_neg this, if_neg h0, BitVec.ushiftRight_eq']
      congr 1
      rw [BitVec.toNat_sub, ofNat_toNat hk']; simp; omega

theorem bwd_shl_n {zr or_ x : BitVec 64} {k : Nat} (hk : k < 64) (hr : KB zr or_ (x <<< k)) :
    KB ((zr >>> k) &&& lowMaskN (64 - k)) (or_ >>> k) x := by
  have hs : BitVec.ofNat 64 k < 64#64 := by
    rw [BitVec.lt_def, ofNat_toNat hk]; simp; omega
  have hr' : KB zr or_ (x <<< BitVec.ofNat 64 k) := by
    simp only [BitVec.shiftLeft_eq', ofNat_toNat hk]; exact hr
  have h := bwd_shl hs hr'
  have e : (64#64 - BitVec.ofNat 64 k) = BitVec.ofNat 64 (64 - k) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, ofNat_toNat hk, BitVec.toNat_ofNat]; simp; omega
  rw [e, lowMask_ofNat (by omega)] at h
  simp only [BitVec.ushiftRight_eq', ofNat_toNat hk] at h
  exact h

theorem bwd_shr_n {zr or_ x : BitVec 64} {k : Nat} (hk : k < 64) (hr : KB zr or_ (x >>> k)) :
    KB ((zr &&& ((~~~0#64) >>> k)) <<< k) ((or_ &&& ((~~~0#64) >>> k)) <<< k) x := by
  have hs : BitVec.ofNat 64 k < 64#64 := by
    rw [BitVec.lt_def, ofNat_toNat hk]; simp; omega
  have hr' : KB zr or_ (x >>> BitVec.ofNat 64 k) := by
    simp only [BitVec.ushiftRight_eq', ofNat_toNat hk]; exact hr
  have h := bwd_shr hs hr'
  simp only [BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', ofNat_toNat hk] at h
  exact h

theorem bwd_sar_n {zr or_ x : BitVec 64} {k : Nat} (hk : k < 64) (hr : KB zr or_ (x.sshiftRight k)) :
    KB ((zr &&& ((~~~0#64) >>> k >>> 1)) <<< k) ((or_ &&& ((~~~0#64) >>> k >>> 1)) <<< k) x := by
  have hs : BitVec.ofNat 64 k < 64#64 := by
    rw [BitVec.lt_def, ofNat_toNat hk]; simp; omega
  have hr' : KB zr or_ (x.sshiftRight' (BitVec.ofNat 64 k)) := by
    simp only [BitVec.sshiftRight', ofNat_toNat hk]; exact hr
  have h := bwd_sar hs hr'
  simp only [BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', ofNat_toNat hk] at h
  simpa using h

end BeamcProofs.RouteB.Derive
