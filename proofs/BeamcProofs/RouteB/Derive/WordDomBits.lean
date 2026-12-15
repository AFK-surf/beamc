import Std.Tactic.BVDecide

/-! # The word domain's bit-level facts (DERIVE `AX_W_FWD` / `AX_W_BWD`, B3)

`certcheck_derive.rs` keeps per node known-zero bits `z`, known-one bits `o`, a signed and an
unsigned interval and excluded points. A word `x` is in the known-bits part when
`x &&& z = 0 ∧ x &&& o = o` (`KB z o x`). Each forward / backward transfer of a word operation is
one lemma here, stated on `BitVec 64` and proved by `bv_decide`; the interval transfers are
arithmetic (`sadd` / `uadd`).
-/

namespace BeamcProofs.RouteB.Derive

/-- `x` agrees with the known bits: no known-zero bit set, every known-one bit set. -/
def KB (z o x : BitVec 64) : Prop := x &&& z = 0 ∧ x &&& o = o

theorem KB.top (x : BitVec 64) : KB 0 0 x := by
  constructor <;> bv_decide

theorem KB.exact (k : BitVec 64) : KB (~~~k) k k := by
  constructor <;> bv_decide

/-- Known bits are consistent: a word in them has no bit both known 0 and known 1. -/
theorem KB.disjoint {z o x : BitVec 64} (h : KB z o x) : z &&& o = 0 := by
  obtain ⟨h1, h2⟩ := h; bv_decide

theorem KB.meet {z o z' o' x : BitVec 64} (h : KB z o x) (h' : KB z' o' x) :
    KB (z ||| z') (o ||| o') x := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨h3, h4⟩ := h'; constructor <;> bv_decide

/-- Known bits bound the unsigned value: `o ≤ x ≤ ~~~z`. -/
theorem KB.ule {z o x : BitVec 64} (h : KB z o x) : o ≤ x ∧ x ≤ ~~~z := by
  obtain ⟨h1, h2⟩ := h; constructor <;> bv_decide

theorem KB.sign_zero {z o x : BitVec 64} (h : KB z o x) (hs : z &&& 0x8000000000000000#64 ≠ 0) :
    x.msb = false := by
  obtain ⟨h1, h2⟩ := h; bv_decide

theorem KB.sign_one {z o x : BitVec 64} (h : KB z o x) (hs : o &&& 0x8000000000000000#64 ≠ 0) :
    x.msb = true := by
  obtain ⟨h1, h2⟩ := h; bv_decide

theorem fwd_and {zx ox zy oy x y : BitVec 64} (hx : KB zx ox x) (hy : KB zy oy y) :
    KB (zx ||| zy) (ox &&& oy) (x &&& y) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy; constructor <;> bv_decide

theorem fwd_or {zx ox zy oy x y : BitVec 64} (hx : KB zx ox x) (hy : KB zy oy y) :
    KB (zx &&& zy) (ox ||| oy) (x ||| y) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy; constructor <;> bv_decide

theorem fwd_xor {zx ox zy oy x y : BitVec 64} (hx : KB zx ox x) (hy : KB zy oy y) :
    let kn := (zx ||| ox) &&& (zy ||| oy)
    let o := ((ox &&& zy) ||| (zx &&& oy)) &&& kn
    KB (kn &&& ~~~o) o (x ^^^ y) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy; constructor <;> bv_decide

theorem bwd_and_a {zr or_ zy oy x y : BitVec 64} (hr : KB zr or_ (x &&& y)) (hy : KB zy oy y) :
    KB (zr &&& oy) or_ x := by
  obtain ⟨h1, h2⟩ := hr; obtain ⟨h3, h4⟩ := hy; constructor <;> bv_decide

theorem bwd_or_a {zr or_ zy oy x y : BitVec 64} (hr : KB zr or_ (x ||| y)) (hy : KB zy oy y) :
    KB zr (or_ &&& zy) x := by
  obtain ⟨h1, h2⟩ := hr; obtain ⟨h3, h4⟩ := hy; constructor <;> bv_decide

theorem bwd_xor_a {zr or_ zy oy x y : BitVec 64} (hr : KB zr or_ (x ^^^ y)) (hy : KB zy oy y) :
    let ka := (zr ||| or_) &&& (zy ||| oy)
    let oa := ((or_ &&& zy) ||| (zr &&& oy)) &&& ka
    KB (ka &&& ~~~oa) oa x := by
  obtain ⟨h1, h2⟩ := hr; obtain ⟨h3, h4⟩ := hy; constructor <;> bv_decide

/-! ## Shifts (amount `s < 64`, a bit-vector as the extracted `<<<` / `>>>` take it) -/

/-- The `s` low bits set. -/
def lowMask (s : BitVec 64) : BitVec 64 := if s = 0 then 0 else (~~~0#64) >>> (64#64 - s)

theorem fwd_shl {zx ox x s : BitVec 64} (hs : s < 64#64) (hx : KB zx ox x) :
    KB ((zx <<< s) ||| lowMask s) (ox <<< s) (x <<< s) := by
  obtain ⟨h1, h2⟩ := hx; unfold lowMask; constructor <;> bv_decide

theorem fwd_shr {zx ox x s : BitVec 64} (hs : s < 64#64) (hx : KB zx ox x) :
    KB ((zx >>> s) ||| ~~~((~~~0#64) >>> s)) (ox >>> s) (x >>> s) := by
  obtain ⟨h1, h2⟩ := hx; constructor <;> bv_decide

theorem fwd_sar {zx ox x s : BitVec 64} (hs : s < 64#64) (hx : KB zx ox x) :
    KB (zx.sshiftRight' s) (ox.sshiftRight' s) (x.sshiftRight' s) := by
  obtain ⟨h1, h2⟩ := hx; constructor <;> bv_decide

theorem bwd_shl {zr or_ x s : BitVec 64} (hs : s < 64#64) (hr : KB zr or_ (x <<< s)) :
    KB ((zr >>> s) &&& lowMask (64#64 - s)) (or_ >>> s) x := by
  obtain ⟨h1, h2⟩ := hr; unfold lowMask; constructor <;> bv_decide

theorem bwd_shr {zr or_ x s : BitVec 64} (hs : s < 64#64) (hr : KB zr or_ (x >>> s)) :
    KB ((zr &&& ((~~~0#64) >>> s)) <<< s) ((or_ &&& ((~~~0#64) >>> s)) <<< s) x := by
  obtain ⟨h1, h2⟩ := hr; constructor <;> bv_decide

theorem bwd_sar {zr or_ x s : BitVec 64} (hs : s < 64#64) (hr : KB zr or_ (x.sshiftRight' s)) :
    KB ((zr &&& ((~~~0#64) >>> s >>> 1#64)) <<< s) ((or_ &&& ((~~~0#64) >>> s >>> 1#64)) <<< s) x := by
  obtain ⟨h1, h2⟩ := hr; constructor <;> bv_decide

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
  have e : a + k - k = a := by bv_decide
  rwa [e] at this

/-- `Sub` backward with a constant `k` (`r = a - k`): `a ∈ [lo + k, hi + k]` when it does not wrap. -/
theorem sub_bwd_const {a k : BitVec 64} {lo hi : Int} (hr : lo ≤ (a - k).toInt ∧ (a - k).toInt ≤ hi)
    (hlo : -2 ^ 63 ≤ lo + k.toInt) (hhi : hi + k.toInt < 2 ^ 63) :
    lo + k.toInt ≤ a.toInt ∧ a.toInt ≤ hi + k.toInt := by
  have := sadd_sound hr (⟨Int.le_refl _, Int.le_refl _⟩ : k.toInt ≤ k.toInt ∧ k.toInt ≤ k.toInt) hlo hhi
  have e : a - k + k = a := by bv_decide
  rwa [e] at this

/-! ## `AX_MASK` / `AX_AND_ALL` (RULES.md §DERIVE rows) -/

/-- `AX_MASK`: `x & m = v`, `m' ⊆ m` ⇒ `x & m' = v & m'`. -/
theorem mask_sub {x m m' v : BitVec 64} (h : x &&& m = v) (hs : m' &&& m = m') :
    x &&& m' = v &&& m' := by
  bv_decide

/-- `AX_MASK`: two mask facts disagreeing on `m ∩ m'` close the path. -/
theorem mask_clash {x m m' v v' : BitVec 64} (h : x &&& m = v) (h' : x &&& m' = v')
    (hd : v &&& m' ≠ v' &&& m) : False := by
  bv_decide

/-- `AX_AND_ALL`: `(x & y) & m = m` ⇒ `x & m = m`. -/
theorem and_and_all {x y m : BitVec 64} (h : (x &&& y) &&& m = m) : x &&& m = m := by
  bv_decide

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
