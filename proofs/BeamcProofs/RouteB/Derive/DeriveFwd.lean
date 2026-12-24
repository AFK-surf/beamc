import BeamcProofs.RouteB.Derive.DeriveLit
import BeamcProofs.Opt.Interf.Base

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
  shift : ∀ i s (a : U32) (k : U8) op, ar.nodes.val[i]? = some (.Shift s a k) →
    BeamcProofs.SsaSym.W.shiftOfCode s.val = some op → ρ i = BeamcProofs.Sim.shiftVal op (ρ a.val) (k.val % 64)

/-- An accepted `have y := v; if p y then a y else b y` took one of its branches (`split` does not
see through the `have`). -/
theorem have_ite_ok {α β : Type} {v : β} {p : β → Prop} [∀ y, Decidable (p y)]
    {a b : β → Result α} {x : α}
    (h : (have y := v; if p y then a y else b y) = ok x) :
    (p v ∧ a v = ok x) ∨ (¬ p v ∧ b v = ok x) := by
  have h' : (if p v then a v else b v) = ok x := h
  by_cases hp : p v
  · exact .inl ⟨hp, by rw [if_pos hp] at h'; exact h'⟩
  · exact .inr ⟨hp, by rw [if_neg hp] at h'; exact h'⟩

/-- `split at h`, also through a leading `have`. -/
scoped macro "hsplit " h:ident : tactic =>
  `(tactic| first
    | (rcases have_ite_ok $h:ident with ⟨_, $h:ident⟩ | ⟨_, $h:ident⟩)
    | (split at $h:ident)
    | (simp only [] at $h:ident; split at $h:ident)
    | (dsimp only [] at $h:ident; split at $h:ident)
    | (rw [show ∀ {γ} (v : γ) (f : γ → _), (have y := v; f y) = f v from fun _ _ => rfl] at $h:ident;
       split at $h:ident))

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
  have e := UScalar.add_equiv a b; rw [h] at e; simp at e; omega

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
      ok_inj h; obtain ⟨rfl, rfl⟩ := h
      obtain ⟨v1, l1, -⟩ := i64_add_ok hi
      obtain ⟨v2, -, u2⟩ := i64_add_ok hi1
      rw [v1, v2]
      exact sadd_sound hx hy (by omega) (by omega)
    · ok_inj h; obtain ⟨rfl, rfl⟩ := h
      rw [i64_min_val, i64_max_val]; omega
  · ok_inj h; obtain ⟨rfl, rfl⟩ := h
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
  · ok_inj h; obtain ⟨rfl, rfl⟩ := h
    rw [u64_max_val]; simp; omega
  · rename_i hle
    have hle' : ahi.val ≤ m.val := by simpa using hle
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    ok_inj h; obtain ⟨rfl, rfl⟩ := h
    rw [u64_add_ok hi1, u64_add_ok hi2]
    have hb : bhi.val < 2 ^ 64 := by have := bhi.hBounds; simpa using this
    rw [hmv] at hle'
    exact uadd_sound hx hy (by omega)


theorem spec_iff_ok' {α} (m : Result α) (p : α → Prop) : WP.spec m p ↔ ∃ v, m = ok v ∧ p v :=
  BeamcCore.Opt.InterfProofs.spec_iff_ok m p

theorem u64_max_bv : UScalar.bv core.num.U64.MAX = ~~~0#64 := by
  first
    | rfl
    | (apply BitVec.eq_of_toNat_eq; rw [← u64_val, u64_max_val]; simp)

/-- `low_mask k` is `lowMaskN k`. -/
theorem low_mask_bv {k : U32} {m : U64} (hk : k.val ≤ 64) (h : certcheck_derive.low_mask k = ok m) :
    UScalar.bv m = lowMaskN k.val := by
  unfold certcheck_derive.low_mask at h
  unfold lowMaskN
  split at h
  · rename_i h0
    ok_inj h; subst h
    have : k.val = 0 := by rw [h0]; rfl
    rw [if_pos this]; rfl
  · rename_i h0
    have hk0 : k.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    obtain ⟨j, hj, h⟩ := (bind_eq_ok _ _ _).mp h
    have jv : j.val = 64 - k.val := by
      have e := UScalar.sub_equiv 64#u32 k; rw [hj] at e; simp at e; omega
    obtain ⟨y, hy, -, hyb⟩ := (spec_iff_ok' _ _).1
      (UScalar.ShiftRight_spec core.num.U64.MAX j (by simp; omega))
    rw [hy] at h; ok_inj h; subst h
    rw [if_neg hk0, hyb, jv, u64_max_bv]

/-- The common tail: meeting a domain holding `ρ n` keeps the invariants. -/
theorem fwd_meet {ρ : Nat → BitVec 64} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_derive.St} {n : U32} {d : certcheck_derive.Dom} (ws : WordSem ρ ar)
    (hd : DomsOk ρ st) (hx : ExOk ρ st) (hn : (absD d).gam (ρ n.val))
    (h : certcheck_derive.meet ar st n d = ok st') :
    DomsOk ρ st' ∧ ExOk ρ st' ∧ SameBut st st' := by
  obtain ⟨D1, S1⟩ := meet_ok hd hx (ws.imm n) hn h
  exact ⟨D1, by unfold ExOk; rw [S1.1]; exact hx, S1⟩

set_option maxHeartbeats 3000000 in
/-- **`AX_W_FWD`**: `row_w_fwd` (`And` / `Or` / `Xor` / `Add` / `Sub` / `Shl` / `Shr` / `Sar`). -/
theorem row_w_fwd_ok {ρ : Nat → BitVec 64} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_derive.St} {n : U32} (ws : WordSem ρ ar)
    (hd : DomsOk ρ st) (hx : ExOk ρ st)
    (h : certcheck_derive.row_w_fwd ar st n = ok st') :
    DomsOk ρ st' ∧ ExOk ρ st' ∧ SameBut st st' := by
  unfold certcheck_derive.row_w_fwd at h
  obtain ⟨d, hdt, h⟩ := (bind_eq_ok _ _ _).mp h
  have dt := top_gam hdt
  obtain ⟨nd, hnd, h⟩ := (bind_eq_ok _ _ _).mp h
  have hg0 := node_in_ok hnd
  have bad : ∀ s : certcheck_derive.St, s = { st with bad := true } →
      DomsOk ρ s ∧ ExOk ρ s ∧ SameBut st s := by
    rintro s rfl; exact ⟨hd, hx, rfl, rfl, rfl, rfl⟩
  cases nd
  all_goals first | (ok_inj h; exact bad _ h.symm) | skip
  all_goals try have hg := hg0.resolve_right (by simp)
  case Add a b =>
    obtain ⟨x, hxd, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨y, hyd, h⟩ := (bind_eq_ok _ _ _).mp h
    have gx := dom_of_gam hd (ws.imm a) hxd
    have gy := dom_of_gam hd (ws.imm b) hyd
    obtain ⟨p, hp, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨lo, hi⟩ := p
    try simp only [uncurry_apply_pair] at h
    obtain ⟨q, hq, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨ul, uh⟩ := q
    try simp only [uncurry_apply_pair] at h
    have e := ws.add _ _ _ hg
    have s := sadd_ok ⟨gx.2.1, gx.2.2.1⟩ ⟨gy.2.1, gy.2.2.1⟩ hp
    have u := uadd_ok ⟨gx.2.2.2.1, gx.2.2.2.2⟩ ⟨gy.2.2.2.1, gy.2.2.2.2⟩ hq
    rw [← e] at s u
    have t := dt (ρ n.val)
    refine fwd_meet ws hd hx ?_ h
    exact ⟨t.1, s.1, s.2, u.1, u.2⟩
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
    refine fwd_meet ws hd hx ?_ h
    exact ⟨k, t.2⟩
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
    refine fwd_meet ws hd hx ?_ h
    exact ⟨k, t.2⟩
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
    refine fwd_meet ws hd hx ?_ h
    exact ⟨k, t.2⟩
  case Sub a b =>
    obtain ⟨x, hxd, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨y, hyd, h⟩ := (bind_eq_ok _ _ _).mp h
    have gx := dom_of_gam hd (ws.imm a) hxd
    have gy := dom_of_gam hd (ws.imm b) hyd
    have e := ws.sub _ _ _ hg
    have t := dt (ρ n.val)
    peel_bind h as ⟨d1, x1⟩ with hp
    simp only [uncurry_apply_pair] at h
    -- the signed part: `x + (-y)` when `y.slo ≠ MIN`
    have S : (absD d1).gam (ρ n.val) ∧ x1 = x := by
      split at hp
      · rename_i hmin
        peel_bind hp as i with hi
        peel_bind hp as i1 with hi1
        peel_bind hp as ⟨lo, hi'⟩ with hq
        try simp only [uncurry_apply_pair] at hp
        ok_inj hp; obtain ⟨rfl, rfl⟩ := hp
        have en1 := i64_neg_ok hi
        have en2 := i64_neg_ok hi1
        have ty := toInt_range (ρ b.val)
        have gyl : y.slo.val ≤ (ρ b.val).toInt := gy.2.1
        have gyh : (ρ b.val).toInt ≤ y.shi.val := gy.2.2.1
        have ylb : -2 ^ 63 ≤ y.slo.val := by scalar_tac
        have nv : (-(ρ b.val)).toInt = -(ρ b.val).toInt := by
          have hne : y.slo.val ≠ -2 ^ 63 := by
            intro c; apply (show ¬ (y.slo != core.num.I64.MIN) = false from by simpa using hmin)
            simp only [bne_eq_false_iff_eq]; exact IScalar.eq_of_val_eq (by rw [c, i64_min_val])
          rw [BitVec.toInt_neg, Int.bmod_eq_of_le_mul_two (by simp; omega) (by simp; omega)]
        have s := sadd_ok (x := ρ a.val) (y := -(ρ b.val)) ⟨gx.2.1, gx.2.2.1⟩
          ⟨by rw [nv, en1]; omega, by rw [nv, en2]; omega⟩ hq
        rw [← BitVec.sub_eq_add_neg, ← e] at s
        exact ⟨⟨t.1, s.1, s.2, t.2.2.2⟩, rfl⟩
      · ok_inj hp; obtain ⟨rfl, rfl⟩ := hp; exact ⟨t, rfl⟩
    obtain ⟨S1, hx1⟩ := S
    rw [hx1] at h
    peel_bind h as d2 with hd2
    have S2 : (absD d2).gam (ρ n.val) := by
      split at hd2
      · rename_i hge
        have hge' : y.uhi.val ≤ x.ulo.val := by simpa using hge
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
  case Shift s a k =>
    obtain ⟨x, hxd, h⟩ := (bind_eq_ok _ _ _).mp h
    have gx := dom_of_gam hd (ws.imm a) hxd
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    have hiv : i.val = k.val % 64 := by
      obtain ⟨i', hi', hv⟩ := (spec_iff_ok' _ _).1 (UScalar.rem_spec k (y := 64#u8) (by simp))
      rw [hi'] at hi; ok_inj hi; subst hi; simpa using hv
    obtain ⟨k1, hk1, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hk1; ok_inj hk1; subst hk1
    have k64 : k.val % 64 < 64 := Nat.mod_lt _ (by decide)
    have kv : (UScalar.cast .U32 i).val = k.val % 64 := by
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp; omega)]; exact hiv
    have t := dt (ρ n.val)
    split at h
    · -- `Shl`
      rename_i hsh
      have sv : s.val = 0 := by have := c_val hsh; simpa [certcheck_derive.SH_SHL] using this
      have e := ws.shift _ _ _ _ .Shl hg (by rw [sv]; rfl)
      obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨y1, hy1, -, hb1⟩ := (spec_iff_ok' _ _).1
        (UScalar.ShiftLeft_spec x.o (UScalar.cast .U32 i) (UScalar.size .U64) (by rw [kv]; simp; omega) rfl)
      rw [hy1] at ho1; ok_inj ho1; subst ho1
      obtain ⟨z1, hz1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨y2, hy2, -, hb2⟩ := (spec_iff_ok' _ _).1
        (UScalar.ShiftLeft_spec x.z (UScalar.cast .U32 i) (UScalar.size .U64) (by rw [kv]; simp; omega) rfl)
      rw [hy2] at hz1; ok_inj hz1; subst hz1
      obtain ⟨m, hm, h⟩ := (bind_eq_ok _ _ _).mp h
      have hmv := low_mask_bv (by rw [kv]; omega) hm
      obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hi4; ok_inj hi4; subst hi4
      have kb := fwd_shl_n k64 gx.1
      rw [kv] at hb1 hb2 hmv
      have kb' : KB (UScalar.bv y2 ||| UScalar.bv m) (UScalar.bv y1) (ρ n.val) := by
        rw [hb1, hb2, hmv, e]; exact kb
      refine fwd_meet ws hd hx ?_ h
      exact ⟨kb', t.2⟩
    split at h
    · -- `Shr`
      rename_i _ hsh
      have sv : s.val = 2 := by have := c_val hsh; simpa [certcheck_derive.SH_SHR] using this
      have e := ws.shift _ _ _ _ .Shr hg (by rw [sv]; rfl)
      simp only [BeamcProofs.Sim.shiftVal] at e
      have hk' : (UScalar.cast .U32 i).val < UScalarTy.U64.numBits := by rw [kv]; simp; omega
      obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨y1, hy1, -, hb1⟩ := (spec_iff_ok' _ _).1 (UScalar.ShiftRight_spec x.o _ hk')
      rw [hy1] at ho1; ok_inj ho1; subst ho1
      obtain ⟨z1, hz1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨y2, hy2, -, hb2⟩ := (spec_iff_ok' _ _).1 (UScalar.ShiftRight_spec x.z _ hk')
      rw [hy2] at hz1; ok_inj hz1; subst hz1
      obtain ⟨m1, hm1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨y3, hy3, -, hb3⟩ := (spec_iff_ok' _ _).1 (UScalar.ShiftRight_spec core.num.U64.MAX _ hk')
      rw [hy3] at hm1; ok_inj hm1; subst hm1
      obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hi4; ok_inj hi4; subst hi4
      obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hi5; ok_inj hi5; subst hi5
      obtain ⟨l1, hl1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨y4, hy4, hv4, -⟩ := (spec_iff_ok' _ _).1 (UScalar.ShiftRight_spec x.ulo _ hk')
      rw [hy4] at hl1; ok_inj hl1; subst hl1
      obtain ⟨l2, hl2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨y5, hy5, hv5, -⟩ := (spec_iff_ok' _ _).1 (UScalar.ShiftRight_spec x.uhi _ hk')
      rw [hy5] at hl2; ok_inj hl2; subst hl2
      have kb := fwd_shr_n k64 gx.1
      rw [kv] at hb1 hb2 hb3 hv4 hv5
      have kb' : KB (UScalar.bv y2 ||| ~~~(UScalar.bv y3)) (UScalar.bv y1) (ρ n.val) := by
        rw [hb1, hb2, hb3, u64_max_bv, e]; exact kb
      have iv := shr_interval (k := k.val % 64) ⟨gx.2.2.2.1, gx.2.2.2.2⟩
      rw [← e] at iv
      refine fwd_meet ws hd hx ?_ h
      refine ⟨kb', t.2.1, t.2.2.1, ?_, ?_⟩
      · show y4.val ≤ _; rw [hv4]; exact iv.1
      · show _ ≤ y5.val; rw [hv5]; exact iv.2
    split at h
    · -- `Sar`
      rename_i _ _ hsh
      have sv : s.val = 1 := by have := c_val hsh; simpa [certcheck_derive.SH_SAR] using this
      have e := ws.shift _ _ _ _ .Sar hg (by rw [sv]; rfl)
      simp only [BeamcProofs.Sim.shiftVal] at e
      have hk' : (UScalar.cast .U32 i).val < IScalarTy.I64.numBits := by rw [kv]; simp; omega
      obtain ⟨c1, hc1, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hc1; ok_inj hc1; subst hc1
      obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨y1, hy1, -, hb1⟩ := (spec_iff_ok' _ _).1 (IScalar.ShiftRight_spec (UScalar.hcast .I64 x.o) _ hk')
      rw [hy1] at ho1; ok_inj ho1; subst ho1
      obtain ⟨c2, hc2, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hc2; ok_inj hc2; subst hc2
      obtain ⟨c3, hc3, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hc3; ok_inj hc3; subst hc3
      obtain ⟨o2, ho2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨y2, hy2, -, hb2⟩ := (spec_iff_ok' _ _).1 (IScalar.ShiftRight_spec (UScalar.hcast .I64 x.z) _ hk')
      rw [hy2] at ho2; ok_inj ho2; subst ho2
      obtain ⟨c4, hc4, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hc4; ok_inj hc4; subst hc4
      obtain ⟨l1, hl1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨y4, hy4, hv4, -⟩ := (spec_iff_ok' _ _).1 (IScalar.ShiftRight_spec x.slo _ hk')
      rw [hy4] at hl1; ok_inj hl1; subst hl1
      obtain ⟨l2, hl2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨y5, hy5, hv5, -⟩ := (spec_iff_ok' _ _).1 (IScalar.ShiftRight_spec x.shi _ hk')
      rw [hy5] at hl2; ok_inj hl2; subst hl2
      have kb := fwd_sar_n k64 gx.1
      rw [kv] at hb1 hb2 hv4 hv5
      have kb' : KB (UScalar.bv (IScalar.hcast .U64 y2)) (UScalar.bv (IScalar.hcast .U64 y1)) (ρ n.val) := by
        rw [IScalar.hcast_bv_eq, IScalar.hcast_bv_eq, hb1, hb2, UScalar.hcast_bv_eq, UScalar.hcast_bv_eq, e]
        simpa [absD] using kb
      have iv := sar_interval (k := k.val % 64) ⟨gx.2.1, gx.2.2.1⟩
      rw [← e] at iv
      refine fwd_meet ws hd hx ?_ h
      refine ⟨kb', ?_, ?_, t.2.2.2.1, t.2.2.2.2⟩
      · show y4.val ≤ _; rw [hv4]; exact iv.1
      · show _ ≤ y5.val; rw [hv5]; exact iv.2
    · ok_inj h; exact bad _ h.symm

end BeamcProofs.RouteB.Derive
