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

end BeamcProofs.RouteB.Derive
