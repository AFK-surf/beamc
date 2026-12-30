import BeamcProofs.RouteB.Derive.WordDom

/-! # `AX_W_FWD` / `AX_W_BWD` at the value level (B3)

`row_w_fwd` / `row_w_bwd` of `certcheck_derive.rs`, operation by operation, on the value-level
domain `D`: `γ` of the operands (and of the result, backward) gives `γ` of the domain the row
meets in. The extracted rows reduce to these through the `U64`/`I64` bridge in `derive_sound`.
-/

namespace BeamcProofs.RouteB.Derive

/-- `sadd`: the signed sum of two intervals, or the full interval when an end sum leaves `i64`. -/
def saddI (alo ahi blo bhi : Int) : Int × Int :=
  if -2 ^ 63 ≤ alo + blo ∧ alo + blo < 2 ^ 63 ∧ -2 ^ 63 ≤ ahi + bhi ∧ ahi + bhi < 2 ^ 63 then
    (alo + blo, ahi + bhi)
  else (-2 ^ 63, 2 ^ 63 - 1)

/-- `uadd`: the unsigned sum of two intervals, or the full interval when the high sum wraps. -/
def uaddI (alo ahi blo bhi : Nat) : Nat × Nat :=
  if 2 ^ 64 - 1 < ahi + bhi then (0, 2 ^ 64 - 1) else (alo + blo, ahi + bhi)

theorem saddI_sound {x y : BitVec 64} {alo ahi blo bhi : Int}
    (hx : alo ≤ x.toInt ∧ x.toInt ≤ ahi) (hy : blo ≤ y.toInt ∧ y.toInt ≤ bhi) :
    (saddI alo ahi blo bhi).1 ≤ (x + y).toInt ∧ (x + y).toInt ≤ (saddI alo ahi blo bhi).2 := by
  unfold saddI
  split
  · exact sadd_sound hx hy (by omega) (by omega)
  · have := toInt_range (x + y); simp only; omega

theorem uaddI_sound {x y : BitVec 64} {alo ahi blo bhi : Nat}
    (hx : alo ≤ x.toNat ∧ x.toNat ≤ ahi) (hy : blo ≤ y.toNat ∧ y.toNat ≤ bhi) :
    (uaddI alo ahi blo bhi).1 ≤ (x + y).toNat ∧ (x + y).toNat ≤ (uaddI alo ahi blo bhi).2 := by
  unfold uaddI
  split
  · have := toNat_lt (x + y); simp only; omega
  · exact uadd_sound hx hy (by omega)

/-- `top` with some components replaced keeps `γ` once each replaced component holds. -/
theorem D.top_with {x : BitVec 64} {z o : BitVec 64} {slo shi : Int} {ulo uhi : Nat}
    (hk : KB z o x) (hs : slo ≤ x.toInt ∧ x.toInt ≤ shi) (hu : ulo ≤ x.toNat ∧ x.toNat ≤ uhi) :
    (⟨z, o, slo, shi, ulo, uhi⟩ : D).gam x :=
  ⟨hk, hs.1, hs.2, hu.1, hu.2⟩

theorem D.gam_s {d : D} {x : BitVec 64} (h : d.gam x) : d.slo ≤ x.toInt ∧ x.toInt ≤ d.shi :=
  ⟨h.2.1, h.2.2.1⟩

theorem D.gam_u {d : D} {x : BitVec 64} (h : d.gam x) : d.ulo ≤ x.toNat ∧ x.toNat ≤ d.uhi :=
  ⟨h.2.2.2.1, h.2.2.2.2⟩

theorem D.top_s (x : BitVec 64) : -2 ^ 63 ≤ x.toInt ∧ x.toInt ≤ 2 ^ 63 - 1 := by
  have := toInt_range x; omega

theorem D.top_u (x : BitVec 64) : 0 ≤ x.toNat ∧ x.toNat ≤ 2 ^ 64 - 1 := by
  have := toNat_lt x; omega

/-! ## Forward -/

def fwdAnd (a b : D) : D := ⟨a.z ||| b.z, a.o &&& b.o, -2 ^ 63, 2 ^ 63 - 1, 0, 2 ^ 64 - 1⟩
def fwdOr (a b : D) : D := ⟨a.z &&& b.z, a.o ||| b.o, -2 ^ 63, 2 ^ 63 - 1, 0, 2 ^ 64 - 1⟩
def fwdXor (a b : D) : D :=
  let kn := (a.z ||| a.o) &&& (b.z ||| b.o)
  let o := ((a.o &&& b.z) ||| (a.z &&& b.o)) &&& kn
  ⟨kn &&& ~~~o, o, -2 ^ 63, 2 ^ 63 - 1, 0, 2 ^ 64 - 1⟩
def fwdAdd (a b : D) : D :=
  ⟨0, 0, (saddI a.slo a.shi b.slo b.shi).1, (saddI a.slo a.shi b.slo b.shi).2,
    (uaddI a.ulo a.uhi b.ulo b.uhi).1, (uaddI a.ulo a.uhi b.ulo b.uhi).2⟩
/-- `Sub`: signed through `a + (-b)` unless `b.slo = MIN`; unsigned when `a.ulo ≥ b.uhi`. -/
def fwdSub (a b : D) : D :=
  ⟨0, 0,
    if b.slo ≠ -2 ^ 63 then (saddI a.slo a.shi (-b.shi) (-b.slo)).1 else -2 ^ 63,
    if b.slo ≠ -2 ^ 63 then (saddI a.slo a.shi (-b.shi) (-b.slo)).2 else 2 ^ 63 - 1,
    if b.uhi ≤ a.ulo then a.ulo - b.uhi else 0,
    if b.uhi ≤ a.ulo then a.uhi - b.ulo else 2 ^ 64 - 1⟩
def fwdShl (a : D) (s : BitVec 64) : D :=
  ⟨(a.z <<< s) ||| lowMask s, a.o <<< s, -2 ^ 63, 2 ^ 63 - 1, 0, 2 ^ 64 - 1⟩
def fwdShr (a : D) (s : BitVec 64) : D :=
  ⟨(a.z >>> s) ||| ~~~((~~~0#64) >>> s), a.o >>> s, -2 ^ 63, 2 ^ 63 - 1,
    a.ulo >>> s.toNat, a.uhi >>> s.toNat⟩
def fwdSar (a : D) (s : BitVec 64) : D :=
  ⟨a.z.sshiftRight' s, a.o.sshiftRight' s, a.slo >>> s.toNat, a.shi >>> s.toNat, 0, 2 ^ 64 - 1⟩

theorem fwdAnd_gam {a b : D} {x y : BitVec 64} (ha : a.gam x) (hb : b.gam y) :
    (fwdAnd a b).gam (x &&& y) :=
  D.top_with (fwd_and ha.1 hb.1) (D.top_s _) (D.top_u _)

theorem fwdOr_gam {a b : D} {x y : BitVec 64} (ha : a.gam x) (hb : b.gam y) :
    (fwdOr a b).gam (x ||| y) :=
  D.top_with (fwd_or ha.1 hb.1) (D.top_s _) (D.top_u _)

theorem fwdXor_gam {a b : D} {x y : BitVec 64} (ha : a.gam x) (hb : b.gam y) :
    (fwdXor a b).gam (x ^^^ y) :=
  D.top_with (fwd_xor ha.1 hb.1) (D.top_s _) (D.top_u _)

theorem fwdAdd_gam {a b : D} {x y : BitVec 64} (ha : a.gam x) (hb : b.gam y) :
    (fwdAdd a b).gam (x + y) :=
  D.top_with (KB.top _) (saddI_sound (D.gam_s ha) (D.gam_s hb)) (uaddI_sound (D.gam_u ha) (D.gam_u hb))

/-- `hb0`: `b.slo` is an `i64` (the bridge gives it). -/
theorem fwdSub_gam {a b : D} {x y : BitVec 64} (ha : a.gam x) (hb : b.gam y) (hb0 : -2 ^ 63 ≤ b.slo) :
    (fwdSub a b).gam (x - y) := by
  refine D.top_with (KB.top _) ?_ ?_
  · show _ ∧ _
    split
    · have hs := saddI_sound (x := x) (y := -y) (D.gam_s ha)
        (alo := a.slo) (ahi := a.shi) (blo := -b.shi) (bhi := -b.slo) (by
          have := D.gam_s hb
          have e : (-y).toInt = -y.toInt := by
            rw [BitVec.toInt_neg]
            have := toInt_range y
            rw [Int.bmod_eq_of_le_mul_two (by simp; omega) (by simp; omega)]
          rw [e]; omega)
      rwa [BitVec.sub_eq_add_neg]
    · exact D.top_s _
  · show _ ∧ _
    split
    · have := usub_sound (D.gam_u ha) (D.gam_u hb) (by omega); exact this
    · exact D.top_u _

theorem fwdShl_gam {a : D} {x s : BitVec 64} (hs : s < 64#64) (ha : a.gam x) :
    (fwdShl a s).gam (x <<< s) :=
  D.top_with (fwd_shl hs ha.1) (D.top_s _) (D.top_u _)

theorem fwdShr_gam {a : D} {x s : BitVec 64} (hs : s < 64#64) (ha : a.gam x) :
    (fwdShr a s).gam (x >>> s) :=
  D.top_with (fwd_shr hs ha.1) (D.top_s _) (shr_interval (k := s.toNat) (D.gam_u ha))

theorem fwdSar_gam {a : D} {x s : BitVec 64} (hs : s < 64#64) (ha : a.gam x) :
    (fwdSar a s).gam (x.sshiftRight' s) :=
  D.top_with (fwd_sar hs ha.1) (sar_interval (k := s.toNat) (D.gam_s ha)) (D.top_u _)

/-! ## Backward (operand `a`; `b` by commutativity where the row is symmetric) -/

def bwdAnd (r other : D) : D := ⟨r.z &&& other.o, r.o, -2 ^ 63, 2 ^ 63 - 1, 0, 2 ^ 64 - 1⟩
def bwdOr (r other : D) : D := ⟨r.z, r.o &&& other.z, -2 ^ 63, 2 ^ 63 - 1, 0, 2 ^ 64 - 1⟩
def bwdXor (r other : D) : D :=
  let ka := (r.z ||| r.o) &&& (other.z ||| other.o)
  let oa := ((r.o &&& other.z) ||| (r.z &&& other.o)) &&& ka
  ⟨ka &&& ~~~oa, oa, -2 ^ 63, 2 ^ 63 - 1, 0, 2 ^ 64 - 1⟩

theorem bwdAnd_a {r b : D} {x y : BitVec 64} (hr : r.gam (x &&& y)) (hb : b.gam y) :
    (bwdAnd r b).gam x :=
  D.top_with (bwd_and_a hr.1 hb.1) (D.top_s _) (D.top_u _)

theorem bwdAnd_b {r a : D} {x y : BitVec 64} (hr : r.gam (x &&& y)) (ha : a.gam x) :
    (bwdAnd r a).gam y :=
  bwdAnd_a (by rwa [BitVec.and_comm] at hr) ha

theorem bwdOr_a {r b : D} {x y : BitVec 64} (hr : r.gam (x ||| y)) (hb : b.gam y) :
    (bwdOr r b).gam x :=
  D.top_with (bwd_or_a hr.1 hb.1) (D.top_s _) (D.top_u _)

theorem bwdOr_b {r a : D} {x y : BitVec 64} (hr : r.gam (x ||| y)) (ha : a.gam x) :
    (bwdOr r a).gam y :=
  bwdOr_a (by rwa [BitVec.or_comm] at hr) ha

theorem bwdXor_a {r b : D} {x y : BitVec 64} (hr : r.gam (x ^^^ y)) (hb : b.gam y) :
    (bwdXor r b).gam x :=
  D.top_with (bwd_xor_a hr.1 hb.1) (D.top_s _) (D.top_u _)

theorem bwdXor_b {r a : D} {x y : BitVec 64} (hr : r.gam (x ^^^ y)) (ha : a.gam x) :
    (bwdXor r a).gam y :=
  bwdXor_a (by rwa [BitVec.xor_comm] at hr) ha

/-- `Add` with a constant `k` (`r = a + k`, `k ≠ MIN`): `a ∈ sadd(r, -k)`. -/
def bwdAddK (r : D) (k : BitVec 64) : D :=
  ⟨0, 0, (saddI r.slo r.shi (-k.toInt) (-k.toInt)).1, (saddI r.slo r.shi (-k.toInt) (-k.toInt)).2,
    0, 2 ^ 64 - 1⟩

theorem bwdAddK_gam {r : D} {a k : BitVec 64} (hr : r.gam (a + k)) : (bwdAddK r k).gam a := by
  refine D.top_with (KB.top _) ?_ (D.top_u _)
  simp only [saddI]
  split
  · have := add_bwd_const (D.gam_s hr) (by omega) (by omega); omega
  · exact D.top_s _

theorem bwdAddK_gam' {r : D} {a k : BitVec 64} (hr : r.gam (k + a)) : (bwdAddK r k).gam a :=
  bwdAddK_gam (by rwa [BitVec.add_comm] at hr)

/-- `Sub` with a constant `k` (`r = a - k`): `a ∈ sadd(r, k)`. -/
def bwdSubK (r : D) (k : BitVec 64) : D :=
  ⟨0, 0, (saddI r.slo r.shi k.toInt k.toInt).1, (saddI r.slo r.shi k.toInt k.toInt).2, 0, 2 ^ 64 - 1⟩

theorem bwdSubK_gam {r : D} {a k : BitVec 64} (hr : r.gam (a - k)) : (bwdSubK r k).gam a := by
  refine D.top_with (KB.top _) ?_ (D.top_u _)
  simp only [saddI]
  split
  · have := sub_bwd_const (D.gam_s hr) (by omega) (by omega); omega
  · exact D.top_s _

def bwdShl (r : D) (s : BitVec 64) : D :=
  ⟨(r.z >>> s) &&& lowMask (64#64 - s), r.o >>> s, -2 ^ 63, 2 ^ 63 - 1, 0, 2 ^ 64 - 1⟩
def bwdShr (r : D) (s : BitVec 64) : D :=
  ⟨(r.z &&& ((~~~0#64) >>> s)) <<< s, (r.o &&& ((~~~0#64) >>> s)) <<< s, -2 ^ 63, 2 ^ 63 - 1, 0,
    2 ^ 64 - 1⟩
def bwdSar (r : D) (s : BitVec 64) : D :=
  ⟨(r.z &&& ((~~~0#64) >>> s >>> 1#64)) <<< s, (r.o &&& ((~~~0#64) >>> s >>> 1#64)) <<< s,
    -2 ^ 63, 2 ^ 63 - 1, 0, 2 ^ 64 - 1⟩

theorem bwdShl_gam {r : D} {x s : BitVec 64} (hs : s < 64#64) (hr : r.gam (x <<< s)) :
    (bwdShl r s).gam x :=
  D.top_with (bwd_shl hs hr.1) (D.top_s _) (D.top_u _)

theorem bwdShr_gam {r : D} {x s : BitVec 64} (hs : s < 64#64) (hr : r.gam (x >>> s)) :
    (bwdShr r s).gam x :=
  D.top_with (bwd_shr hs hr.1) (D.top_s _) (D.top_u _)

theorem bwdSar_gam {r : D} {x s : BitVec 64} (hs : s < 64#64) (hr : r.gam (x.sshiftRight' s)) :
    (bwdSar r s).gam x :=
  D.top_with (bwd_sar hs hr.1) (D.top_s _) (D.top_u _)

end BeamcProofs.RouteB.Derive
