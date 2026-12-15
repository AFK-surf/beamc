import BeamcProofs.RouteB.Derive.DeriveLit

/-! # `AX_W_FWD` (`row_w_fwd`) is sound on the extracted replay (B3)

`WordSem ρ ar`: the word operations of `ar` are what `ρ` says (`PathVal`'s `add` / `sub` / `band` /
`bor` / `bxor` / `shift` rows, and `imm`). Under it, `row_w_fwd ar st n` meets into `n` a domain
holding `ρ n` (`WordTransfer`'s forward lemmas through the `absD` bridge), so `DomsOk` / `ExOk`
stay and `bottom` is not set.
-/

namespace BeamcProofs.RouteB.Derive

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)

/-- The word semantics of `ar`'s constants and arithmetic nodes under `ρ`. -/
structure WordSem (ρ : Nat → BitVec 64) (ar : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop where
  imm : ∀ (m : U32) k, ar.nodes.val[m.val]? = some (.Imm k) → ρ m.val = k.bv
  add : ∀ i (a b : U32), ar.nodes.val[i]? = some (.Add a b) → ρ i = ρ a.val + ρ b.val
  sub : ∀ i (a b : U32), ar.nodes.val[i]? = some (.Sub a b) → ρ i = ρ a.val - ρ b.val
  band : ∀ i (a b : U32), ar.nodes.val[i]? = some (.And a b) → ρ i = ρ a.val &&& ρ b.val
  bor : ∀ i (a b : U32), ar.nodes.val[i]? = some (.Or a b) → ρ i = ρ a.val ||| ρ b.val
  bxor : ∀ i (a b : U32), ar.nodes.val[i]? = some (.Xor a b) → ρ i = ρ a.val ^^^ ρ b.val

theorem i64_min_val : (core.num.I64.MIN).val = -2 ^ 63 := by first | rfl | decide | simp [core.num.I64.MIN]
theorem i64_max_val : (core.num.I64.MAX).val = 2 ^ 63 - 1 := by first | rfl | decide | simp [core.num.I64.MAX]
theorem u64_max_val : (core.num.U64.MAX).val = 2 ^ 64 - 1 := by first | rfl | decide | simp [core.num.U64.MAX]

theorem i64_add_ok {a b r : I64} (h : a + b = ok r) :
    r.val = a.val + b.val ∧ -2 ^ 63 ≤ a.val + b.val ∧ a.val + b.val ≤ 2 ^ 63 - 1 := by
  have e := IScalar.add_equiv a b; rw [h] at e
  obtain ⟨hb, hv, -⟩ := e
  simp [IScalar.inBounds] at hb
  exact ⟨hv, by omega, by omega⟩

theorem i64_neg_ok {x r : I64} (h : (-. x) = ok r) : r.val = -x.val := by
  have e := IScalar.tryMk_eq .I64 (-x.val)
  have h' : IScalar.tryMk .I64 (-x.val) = ok r := h
  rw [h'] at e; exact e.1

theorem u64_sub_ok {a b r : U64} (h : a - b = ok r) : r.val = a.val - b.val ∧ b.val ≤ a.val := by
  have e := UScalar.sub_equiv a b; rw [h] at e; obtain ⟨e1, e2, -⟩ := e; omega

theorem u64_add_ok {a b r : U64} (h : a + b = ok r) : r.val = a.val + b.val := by
  have e := UScalar.add_equiv a b; rw [h] at e; exact e.2.1

/-- Extracted `sadd`: the signed sum of the intervals (or the full interval). -/
theorem sadd_ok {alo ahi blo bhi lo hi : I64} {x y : BitVec 64}
    (hx : alo.val ≤ x.toInt ∧ x.toInt ≤ ahi.val) (hy : blo.val ≤ y.toInt ∧ y.toInt ≤ bhi.val)
    (h : certcheck_derive.sadd alo ahi blo bhi = ok (lo, hi)) :
    lo.val ≤ (x + y).toInt ∧ (x + y).toInt ≤ hi.val := by
  have tr := toInt_range (x + y)
  unfold certcheck_derive.sadd at h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · split at h
    · obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      ok_inj h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      obtain ⟨v1, l1, -⟩ := i64_add_ok hi
      obtain ⟨v2, -, u2⟩ := i64_add_ok hi1
      rw [v1, v2]
      exact sadd_sound hx hy (by omega) (by omega)
    · ok_inj h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      rw [i64_min_val, i64_max_val]; omega
  · ok_inj h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    rw [i64_min_val, i64_max_val]; omega

/-- Extracted `uadd`: the unsigned sum of the intervals (or the full interval). -/
theorem uadd_ok {alo ahi blo bhi lo hi : U64} {x y : BitVec 64}
    (hx : alo.val ≤ x.toNat ∧ x.toNat ≤ ahi.val) (hy : blo.val ≤ y.toNat ∧ y.toNat ≤ bhi.val)
    (h : certcheck_derive.uadd alo ahi blo bhi = ok (lo, hi)) :
    lo.val ≤ (x + y).toNat ∧ (x + y).toNat ≤ hi.val := by
  have nr := toNat_lt (x + y)
  unfold certcheck_derive.uadd at h
  obtain ⟨m, hm, h⟩ := (bind_eq_ok _ _ _).mp h
  have hmv : m.val = 2 ^ 64 - 1 - bhi.val := by
    rw [(u64_sub_ok hm).1, u64_max_val]
  split at h
  · ok_inj h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    rw [u64_max_val]; simp; omega
  · rename_i hle
    have hle' : ahi.val ≤ m.val := by simpa using hle
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    ok_inj h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    rw [u64_add_ok hi1, u64_add_ok hi2]
    have := bhi.hBounds
    exact uadd_sound hx hy (by omega)

/-- The common tail: meeting a domain holding `ρ n` keeps the invariants. -/
theorem fwd_meet {ρ : Nat → BitVec 64} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_derive.St} {n : U32} {d : certcheck_derive.Dom} (ws : WordSem ρ ar)
    (hd : DomsOk ρ st) (hx : ExOk ρ st) (hn : (absD d).gam (ρ n.val))
    (h : certcheck_derive.meet ar st n d = ok st') :
    DomsOk ρ st' ∧ ExOk ρ st' ∧ SameBut st st' := by
  obtain ⟨D1, S1⟩ := meet_ok hd hx (ws.imm n) hn h
  exact ⟨D1, by unfold ExOk; rw [S1.1]; exact hx, S1⟩

set_option maxHeartbeats 8000000 in
/-- **`AX_W_FWD`** for `And` / `Or` / `Xor` / `Add` / `Sub` (shifts: `row_w_fwd_shift`). -/
theorem row_w_fwd_ok {ρ : Nat → BitVec 64} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_derive.St} {n : U32} (ws : WordSem ρ ar)
    (hd : DomsOk ρ st) (hx : ExOk ρ st)
    (hnoshift : ∀ s a k, ar.nodes.val[n.val]? ≠ some (.Shift s a k))
    (h : certcheck_derive.row_w_fwd ar st n = ok st') :
    DomsOk ρ st' ∧ ExOk ρ st' ∧ SameBut st st' := by
  unfold certcheck_derive.row_w_fwd at h
  obtain ⟨d, hdt, h⟩ := (bind_eq_ok _ _ _).mp h
  have dt := top_gam hdt
  obtain ⟨nd, hnd, h⟩ := (bind_eq_ok _ _ _).mp h
  have hg := BeamcProofs.CertCheck.ArenaOk.get_ok hnd
  have bad : ∀ s : certcheck_derive.St, s = { st with bad := true } →
      DomsOk ρ s ∧ ExOk ρ s ∧ SameBut st s := by
    rintro s rfl; exact ⟨hd, hx, rfl, rfl, rfl, rfl⟩
  cases nd
  all_goals first | (ok_inj h; exact bad _ h.symm) | skip
  case Add a b =>
    obtain ⟨x, hxd, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨y, hyd, h⟩ := (bind_eq_ok _ _ _).mp h
    have gx := dom_of_gam hd (ws.imm a) hxd
    have gy := dom_of_gam hd (ws.imm b) hyd
    obtain ⟨p, hp, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨lo, hi⟩ := p
    try dsimp only at h
    obtain ⟨q, hq, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨ul, uh⟩ := q
    try dsimp only at h
    have e := ws.add _ _ _ hg
    have s := sadd_ok ⟨gx.2.1, gx.2.2.1⟩ ⟨gy.2.1, gy.2.2.1⟩ hp
    have u := uadd_ok ⟨gx.2.2.2.1, gx.2.2.2.2⟩ ⟨gy.2.2.2.1, gy.2.2.2.2⟩ hq
    rw [← e] at s u
    have t := dt (ρ n.val)
    exact fwd_meet ws hd hx ⟨t.1, s.1, s.2, u.1, u.2⟩ h
  case And a b =>
    obtain ⟨x, hxd, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨y, hyd, h⟩ := (bind_eq_ok _ _ _).mp h
    have gx := dom_of_gam hd (ws.imm a) hxd
    have gy := dom_of_gam hd (ws.imm b) hyd
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hi; ok_inj hi; subst hi
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hi1; ok_inj hi1; subst hi1
    have e := ws.band _ _ _ hg
    have t := dt (ρ n.val)
    have k := fwd_and gx.1 gy.1
    rw [← e] at k
    exact fwd_meet ws hd hx ⟨k, t.2⟩ h
  case Or a b =>
    obtain ⟨x, hxd, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨y, hyd, h⟩ := (bind_eq_ok _ _ _).mp h
    have gx := dom_of_gam hd (ws.imm a) hxd
    have gy := dom_of_gam hd (ws.imm b) hyd
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hi; ok_inj hi; subst hi
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hi1; ok_inj hi1; subst hi1
    have e := ws.bor _ _ _ hg
    have t := dt (ρ n.val)
    have k := fwd_or gx.1 gy.1
    rw [← e] at k
    exact fwd_meet ws hd hx ⟨k, t.2⟩ h
  case Xor a b =>
    obtain ⟨x, hxd, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨y, hyd, h⟩ := (bind_eq_ok _ _ _).mp h
    have gx := dom_of_gam hd (ws.imm a) hxd
    have gy := dom_of_gam hd (ws.imm b) hyd
    repeat (obtain ⟨_, hl, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hl; ok_inj hl; subst hl)
    have e := ws.bxor _ _ _ hg
    have t := dt (ρ n.val)
    have k := fwd_xor gx.1 gy.1
    rw [← e] at k
    exact fwd_meet ws hd hx ⟨k, t.2⟩ h
  case Sub a b =>
    obtain ⟨x, hxd, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨y, hyd, h⟩ := (bind_eq_ok _ _ _).mp h
    have gx := dom_of_gam hd (ws.imm a) hxd
    have gy := dom_of_gam hd (ws.imm b) hyd
    have e := ws.sub _ _ _ hg
    have t := dt (ρ n.val)
    obtain ⟨p, hp, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨d1, x1⟩ := p
    try dsimp only at h
    -- the signed part: `x + (-y)` when `y.slo ≠ MIN`
    have S : (absD d1).gam (ρ n.val) ∧ x1 = x := by
      split at hp
      · rename_i hmin
        obtain ⟨i, hi, hp⟩ := (bind_eq_ok _ _ _).mp hp
        obtain ⟨i1, hi1, hp⟩ := (bind_eq_ok _ _ _).mp hp
        obtain ⟨q, hq, hp⟩ := (bind_eq_ok _ _ _).mp hp
        obtain ⟨lo, hi'⟩ := q
        try dsimp only at hp
        ok_inj hp; simp only [Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
        have en1 := i64_neg_ok hi
        have en2 := i64_neg_ok hi1
        have ty := toInt_range (ρ b.val)
        have nv : (-(ρ b.val)).toInt = -(ρ b.val).toInt := by
          have hne : y.slo.val ≠ -2 ^ 63 := by
            intro c; apply (show ¬ (y.slo != core.num.I64.MIN) = false from by simpa using hmin)
            simp only [bne_eq_false_iff_eq]; exact IScalar.eq_of_val_eq (by rw [c, i64_min_val])
          rw [BitVec.toInt_neg, Int.bmod_eq_of_le_mul_two (by simp; omega) (by simp; omega)]
        have s := sadd_ok (x := ρ a.val) (y := -(ρ b.val)) ⟨gx.2.1, gx.2.2.1⟩
          ⟨by rw [nv, en1]; omega, by rw [nv, en2]; omega⟩ hq
        rw [← BitVec.sub_eq_add_neg, ← e] at s
        exact ⟨⟨t.1, s.1, s.2, t.2.2.2⟩, rfl⟩
      · ok_inj hp; simp only [Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp; exact ⟨t, rfl⟩
    obtain ⟨S1, rfl⟩ := S
    obtain ⟨d2, hd2, h⟩ := (bind_eq_ok _ _ _).mp h
    have S2 : (absD d2).gam (ρ n.val) := by
      split at hd2
      · rename_i hge
        have hge' : y.uhi.val ≤ x1.ulo.val := by simpa using hge
        obtain ⟨i, hi, hd2⟩ := (bind_eq_ok _ _ _).mp hd2
        obtain ⟨i1, hi1, hd2⟩ := (bind_eq_ok _ _ _).mp hd2
        ok_inj hd2; subst hd2
        have e1 := u64_sub_ok hi
        have e2 := u64_sub_ok hi1
        have u := usub_sound ⟨gx.2.2.2.1, gx.2.2.2.2⟩ ⟨gy.2.2.2.1, gy.2.2.2.2⟩ hge'
        rw [← e] at u
        refine ⟨S1.1, S1.2.1, S1.2.2.1, ?_, ?_⟩
        · show i.val ≤ _; rw [e1.1]; exact u.1
        · show _ ≤ i1.val; rw [e2.1]; exact u.2
      · ok_inj hd2; subst hd2; exact S1
    exact fwd_meet ws hd hx S2 h
  case Shift s a k => exact (hnoshift s a k hg).elim

end BeamcProofs.RouteB.Derive
