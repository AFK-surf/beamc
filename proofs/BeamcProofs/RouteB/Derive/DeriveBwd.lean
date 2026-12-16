import BeamcProofs.RouteB.Derive.DeriveFwd

/-! # `AX_W_BWD` (`row_w_bwd`) is sound on the extracted replay (B3)

`row_w_bwd ar st n` reads the domain `r` of `n` (holding `ρ n`) and, for a word operation node,
meets into a non-constant operand a domain that holds its word (`WordTransfer` / `WordDomBits`
backward lemmas): `Add` / `Sub` with a constant operand (signed interval), `And` / `Or` / `Xor`
(known bits), `Shl` / `Shr` / `Sar` (known bits). `DomsOk` / `ExOk` are kept and nothing else but
`doms` changes (`SameBut`).
-/

namespace BeamcProofs.RouteB.Derive

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)

theorem SameBut.refl (st : certcheck_derive.St) : SameBut st st := ⟨rfl, rfl, rfl, rfl⟩

theorem SameBut.trans {a b c : certcheck_derive.St} (h1 : SameBut a b) (h2 : SameBut b c) :
    SameBut a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

/-- The invariant `row_w_bwd` keeps. -/
def BwdInv (ρ : Nat → BitVec 64) (st st' : certcheck_derive.St) : Prop :=
  DomsOk ρ st' ∧ ExOk ρ st' ∧ SameBut st st'

theorem BwdInv.refl {ρ : Nat → BitVec 64} {st : certcheck_derive.St} (hd : DomsOk ρ st)
    (hx : ExOk ρ st) : BwdInv ρ st st := ⟨hd, hx, SameBut.refl st⟩

theorem BwdInv.meet {ρ : Nat → BitVec 64} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st0 st st' : certcheck_derive.St} {m : U32} {d : certcheck_derive.Dom} (ws : WordSem ρ ar)
    (hI : BwdInv ρ st0 st) (hm : (absD d).gam (ρ m.val)) (h : certcheck_derive.meet ar st m d = ok st') :
    BwdInv ρ st0 st' := by
  obtain ⟨hd, hx, hs⟩ := hI
  obtain ⟨D1, X1, S1⟩ := fwd_meet ws hd hx hm h
  exact ⟨D1, X1, hs.trans S1⟩

/-- A domain from `top` with new known bits. -/
theorem top_kb {d : certcheck_derive.Dom} (hdt : certcheck_derive.top = ok d) {z o : U64} {x : BitVec 64}
    (hk : KB (UScalar.bv z) (UScalar.bv o) x) : (absD { d with z := z, o := o }).gam x :=
  ⟨hk, (top_gam hdt x).2⟩

/-- A domain from `top` with a new signed interval. -/
theorem top_s {d : certcheck_derive.Dom} (hdt : certcheck_derive.top = ok d) {lo hi : I64} {x : BitVec 64}
    (hs : lo.val ≤ x.toInt ∧ x.toInt ≤ hi.val) : (absD { d with slo := lo, shi := hi }).gam x :=
  ⟨(top_gam hdt x).1, hs.1, hs.2, (top_gam hdt x).2.2.2⟩

theorem neg_toInt {k : U64} (hne : (UScalar.hcast .I64 k).val ≠ -2 ^ 63) :
    (-(k.bv)).toInt = -(k.bv.toInt) := by
  have e := hcastI_toInt k
  have ty := toInt_range k.bv
  rw [BitVec.toInt_neg, Int.bmod_eq_of_le_mul_two (by simp; omega) (by simp; omega)]

theorem min_ne {ks : I64} (h : (ks != core.num.I64.MIN) = true) : ks.val ≠ -2 ^ 63 := by
  intro c; simp only [bne_iff_ne, ne_eq] at h; apply h
  exact IScalar.eq_of_val_eq (by rw [c, i64_min_val])

/-- `a` from `r = a + k` (or `k + a`): `[r.slo - k, r.shi - k]` (`sadd` with `-k`). -/
theorem bwd_add_const {r : certcheck_derive.Dom} {k : U64} {ks i lo hi : I64}
    {w a : BitVec 64} (gr : (absD r).gam w) (hw : w = a + k.bv) (hks : UScalar.hcast .I64 k = ks)
    (hmin : (ks != core.num.I64.MIN) = true) (hneg : (-. ks) = ok i)
    (h : certcheck_derive.sadd r.slo r.shi i i = ok (lo, hi)) :
    lo.val ≤ a.toInt ∧ a.toInt ≤ hi.val := by
  subst hks
  have ne := min_ne hmin
  have nv := neg_toInt (k := k) ne
  have en := i64_neg_ok hneg
  have e := hcastI_toInt k
  have s := sadd_ok (x := w) (y := -(k.bv)) ⟨gr.2.1, gr.2.2.1⟩ ⟨by rw [nv, en, e], by rw [nv, en, e]⟩ h
  have : w + -(k.bv) = a := by
    rw [hw]
    first
      | (rw [← BitVec.sub_toAdd]; exact BitVec.add_sub_cancel _ _)
      | (rw [BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero])
      | simp
  rwa [this] at s

set_option maxHeartbeats 16000000 in
/-- **`AX_W_BWD`**: `row_w_bwd` keeps `DomsOk` / `ExOk` and changes only `doms`. -/
theorem row_w_bwd_ok {ρ : Nat → BitVec 64} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_derive.St} {n : U32} (ws : WordSem ρ ar)
    (hd : DomsOk ρ st) (hx : ExOk ρ st)
    (h : certcheck_derive.row_w_bwd ar st n = ok st') :
    BwdInv ρ st st' := by
  have I0 := BwdInv.refl hd hx
  unfold certcheck_derive.row_w_bwd at h
  obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  have gr := dom_of_gam hd (ws.imm n) hr
  obtain ⟨nd, hnd, h⟩ := (bind_eq_ok _ _ _).mp h
  have hg0 := node_in_ok hnd
  cases nd
  all_goals first | (ok_inj h; subst h; exact I0) | skip
  all_goals try have hg := hg0.resolve_right (by simp)
  case Add a b =>
    have e := ws.add _ _ _ hg
    obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
    cases o with
    | none =>
      cases o1 with
      | none => ok_inj h; subst h; exact I0
      | some k =>
        have hk := ws.imm _ _ (imm_in_some ho1)
        obtain ⟨ks, hks, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hks; ok_inj hks
        hsplit h
        · rename_i hmin
          obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨lo, hi'⟩, hs, h⟩ := (bind_eq_ok _ _ _).mp h
          try simp only [uncurry_apply_pair] at h
          obtain ⟨d, hdt, h⟩ := (bind_eq_ok _ _ _).mp h
          have s := bwd_add_const (a := ρ a.val) gr (by rw [e, hk]) hks hmin hi hs
          exact BwdInv.meet ws I0 (top_s hdt s) h
        · ok_inj h; subst h; exact I0
    | some k =>
      have hk := ws.imm _ _ (imm_in_some ho)
      cases o1 with
      | none =>
        obtain ⟨ks, hks, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hks; ok_inj hks
        hsplit h
        · rename_i hmin
          obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨lo, hi'⟩, hs, h⟩ := (bind_eq_ok _ _ _).mp h
          try simp only [uncurry_apply_pair] at h
          obtain ⟨d, hdt, h⟩ := (bind_eq_ok _ _ _).mp h
          have s := bwd_add_const (a := ρ b.val) gr (by rw [e, hk, BitVec.add_comm]) hks hmin hi hs
          exact BwdInv.meet ws I0 (top_s hdt s) h
        · ok_inj h; subst h; exact I0
      | some _ => ok_inj h; subst h; exact I0
  case Sub a b =>
    have e := ws.sub _ _ _ hg
    obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
    cases o with
    | none =>
      cases o1 with
      | none => ok_inj h; subst h; exact I0
      | some k =>
        have hk := ws.imm _ _ (imm_in_some ho1)
        obtain ⟨ks, hks, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hks; ok_inj hks; subst hks
        obtain ⟨⟨lo, hi'⟩, hs, h⟩ := (bind_eq_ok _ _ _).mp h
        try simp only [uncurry_apply_pair] at h
        obtain ⟨d, hdt, h⟩ := (bind_eq_ok _ _ _).mp h
        have ek := hcastI_toInt k
        have s := sadd_ok (x := ρ n.val) (y := k.bv) ⟨gr.2.1, gr.2.2.1⟩ ⟨by rw [ek], by rw [ek]⟩ hs
        have : ρ n.val + k.bv = ρ a.val := by
          rw [e, hk]
          first | exact BitVec.sub_add_cancel _ _ | exact BitVec.add_sub_cancel _ _ | simp
        rw [this] at s
        exact BwdInv.meet ws I0 (top_s hdt s) h
    | some _ => ok_inj h; subst h; exact I0
  case And a b =>
    have e := ws.band _ _ _ hg
    obtain ⟨x, hxd, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨y, hyd, h⟩ := (bind_eq_ok _ _ _).mp h
    have gx := dom_of_gam hd (ws.imm a) hxd
    have gy := dom_of_gam hd (ws.imm b) hyd
    obtain ⟨da, hdt, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hi; ok_inj hi; subst hi
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hi1; ok_inj hi1; subst hi1
    have kr : KB (absD r).z (absD r).o (ρ a.val &&& ρ b.val) := e ▸ gr.1
    obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨st1, hst1, h⟩ := (bind_eq_ok _ _ _).mp h
    have I1 : BwdInv ρ st st1 := by
      split at hst1
      · exact BwdInv.meet ws I0 (top_kb hdt (bwd_and_a kr gy.1)) hst1
      · ok_inj hst1; subst hst1; exact I0
    obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
    hsplit h
    · have kr' : KB (absD r).z (absD r).o (ρ b.val &&& ρ a.val) := by rw [BitVec.and_comm]; exact kr
      exact BwdInv.meet ws I1 (top_kb hdt (bwd_and_a kr' gx.1)) h
    · ok_inj h; subst h; exact I1
  case Or a b =>
    have e := ws.bor _ _ _ hg
    obtain ⟨x, hxd, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨y, hyd, h⟩ := (bind_eq_ok _ _ _).mp h
    have gx := dom_of_gam hd (ws.imm a) hxd
    have gy := dom_of_gam hd (ws.imm b) hyd
    obtain ⟨da, hdt, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hi; ok_inj hi; subst hi
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hi1; ok_inj hi1; subst hi1
    have kr : KB (absD r).z (absD r).o (ρ a.val ||| ρ b.val) := e ▸ gr.1
    obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨st1, hst1, h⟩ := (bind_eq_ok _ _ _).mp h
    have I1 : BwdInv ρ st st1 := by
      split at hst1
      · exact BwdInv.meet ws I0 (top_kb hdt (bwd_or_a kr gy.1)) hst1
      · ok_inj hst1; subst hst1; exact I0
    obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
    hsplit h
    · have kr' : KB (absD r).z (absD r).o (ρ b.val ||| ρ a.val) := by rw [BitVec.or_comm]; exact kr
      exact BwdInv.meet ws I1 (top_kb hdt (bwd_or_a kr' gx.1)) h
    · ok_inj h; subst h; exact I1
  case Xor a b =>
    have e := ws.bxor _ _ _ hg
    obtain ⟨x, hxd, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨y, hyd, h⟩ := (bind_eq_ok _ _ _).mp h
    have gx := dom_of_gam hd (ws.imm a) hxd
    have gy := dom_of_gam hd (ws.imm b) hyd
    repeat (obtain ⟨_, hl, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hl; ok_inj hl; subst hl)
    obtain ⟨da, hdt, h⟩ := (bind_eq_ok _ _ _).mp h
    repeat (obtain ⟨_, hl, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hl; ok_inj hl; subst hl)
    have kr : KB (absD r).z (absD r).o (ρ a.val ^^^ ρ b.val) := e ▸ gr.1
    obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨st1, hst1, h⟩ := (bind_eq_ok _ _ _).mp h
    have I1 : BwdInv ρ st st1 := by
      split at hst1
      · exact BwdInv.meet ws I0 (top_kb hdt (bwd_xor_a kr gy.1)) hst1
      · ok_inj hst1; subst hst1; exact I0
    obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
    hsplit h
    · have kr' : KB (absD r).z (absD r).o (ρ b.val ^^^ ρ a.val) := by rw [BitVec.xor_comm]; exact kr
      exact BwdInv.meet ws I1 (top_kb hdt (bwd_xor_a kr' gx.1)) h
    · ok_inj h; subst h; exact I1
  case Shift s a k =>
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    have hiv : i.val = k.val % 64 := by
      obtain ⟨i', hi', hv⟩ := (spec_iff_ok' _ _).1 (UScalar.rem_spec k (y := 64#u8) (by simp))
      rw [hi'] at hi; ok_inj hi; subst hi; simpa using hv
    obtain ⟨k1, hk1, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hk1; ok_inj hk1; subst hk1
    have k64 : k.val % 64 < 64 := Nat.mod_lt _ (by decide)
    have kv : (UScalar.cast .U32 i).val = k.val % 64 := by
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp; omega)]; exact hiv
    have hk' : (UScalar.cast .U32 i).val < UScalarTy.U64.numBits := by rw [kv]; simp; omega
    obtain ⟨d, hdt, h⟩ := (bind_eq_ok _ _ _).mp h
    hsplit h
    · -- `Shl`
      rename_i hsh
      have sv : s.val = 0 := by have := c_val hsh; simpa [certcheck_derive.SH_SHL] using this
      have e := ws.shift _ _ _ _ .Shl hg (by rw [sv]; rfl)
      simp only [BeamcProofs.Sim.shiftVal] at e
      have kr : KB (absD r).z (absD r).o (ρ a.val <<< (k.val % 64)) := e ▸ gr.1
      obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨y1, hy1, -, hb1⟩ := (spec_iff_ok' _ _).1 (UScalar.ShiftRight_spec r.o _ hk')
      rw [hy1] at ho1; ok_inj ho1; subst ho1
      obtain ⟨z1, hz1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨y2, hy2, -, hb2⟩ := (spec_iff_ok' _ _).1 (UScalar.ShiftRight_spec r.z _ hk')
      rw [hy2] at hz1; ok_inj hz1; subst hz1
      obtain ⟨j, hj, h⟩ := (bind_eq_ok _ _ _).mp h
      have jv : j.val = 64 - k.val % 64 := by
        have e := UScalar.sub_equiv 64#u32 (UScalar.cast .U32 i); rw [hj] at e; simp at e; omega
      obtain ⟨m, hm, h⟩ := (bind_eq_ok _ _ _).mp h
      have hmv := low_mask_bv (by rw [jv]; omega) hm
      obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hi5; ok_inj hi5; subst hi5
      obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
      hsplit h
      · have kb := bwd_shl_n k64 kr
        rw [kv] at hb1 hb2
        rw [jv] at hmv
        have kb' : KB (UScalar.bv y2 &&& UScalar.bv m) (UScalar.bv y1) (ρ a.val) := by
          rw [hb1, hb2, hmv]; exact kb
        exact BwdInv.meet ws I0 (top_kb hdt kb') h
      · ok_inj h; subst h; exact I0
    hsplit h
    · -- `Shr`
      rename_i _ hsh
      have sv : s.val = 2 := by have := c_val hsh; simpa [certcheck_derive.SH_SHR] using this
      have e := ws.shift _ _ _ _ .Shr hg (by rw [sv]; rfl)
      simp only [BeamcProofs.Sim.shiftVal] at e
      have kr : KB (absD r).z (absD r).o (ρ a.val >>> (k.val % 64)) := e ▸ gr.1
      obtain ⟨keep, hkeep, h⟩ := (bind_eq_ok _ _ _).mp h
      try rw [if_pos hsh] at hkeep
      obtain ⟨y0, hy0, -, hb0⟩ := (spec_iff_ok' _ _).1 (UScalar.ShiftRight_spec core.num.U64.MAX _ hk')
      rw [hy0] at hkeep; ok_inj hkeep; subst hkeep
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hi1; ok_inj hi1; subst hi1
      obtain ⟨o2, ho2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨y2, hy2, -, hb2⟩ := (spec_iff_ok' _ _).1
        (UScalar.ShiftLeft_spec (r.o &&& y0) (UScalar.cast .U32 i) (UScalar.size .U64) hk' rfl)
      rw [hy2] at ho2; ok_inj ho2; subst ho2
      obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hi3; ok_inj hi3; subst hi3
      obtain ⟨o4, ho4, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨y4, hy4, -, hb4⟩ := (spec_iff_ok' _ _).1
        (UScalar.ShiftLeft_spec (r.z &&& y0) (UScalar.cast .U32 i) (UScalar.size .U64) hk' rfl)
      rw [hy4] at ho4; ok_inj ho4; subst ho4
      obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
      hsplit h
      · have kb := bwd_shr_n k64 kr
        rw [kv] at hb0 hb2 hb4
        have kb' : KB (UScalar.bv y4) (UScalar.bv y2) (ρ a.val) := by
          rw [hb2, hb4]
          show KB ((UScalar.bv r.z &&& UScalar.bv y0) <<< (k.val % 64))
            ((UScalar.bv r.o &&& UScalar.bv y0) <<< (k.val % 64)) (ρ a.val)
          rw [hb0, u64_max_bv]; exact kb
        exact BwdInv.meet ws I0 (top_kb hdt kb') h
      · ok_inj h; subst h; exact I0
    hsplit h
    · -- `Sar`
      rename_i hshr hsh
      have sv : s.val = 1 := by have := c_val hsh; simpa [certcheck_derive.SH_SAR] using this
      have e := ws.shift _ _ _ _ .Sar hg (by rw [sv]; rfl)
      simp only [BeamcProofs.Sim.shiftVal] at e
      have kr : KB (absD r).z (absD r).o ((ρ a.val).sshiftRight (k.val % 64)) := e ▸ gr.1
      obtain ⟨keep, hkeep, h⟩ := (bind_eq_ok _ _ _).mp h
      try rw [if_neg hshr] at hkeep
      obtain ⟨y0, hy0, -, hb0⟩ := (spec_iff_ok' _ _).1 (UScalar.ShiftRight_spec core.num.U64.MAX _ hk')
      obtain ⟨m0, hm0, hkeep⟩ := (bind_eq_ok _ _ _).mp hkeep
      rw [hy0] at hm0; ok_inj hm0; subst hm0
      obtain ⟨y1, hy1, -, hb1⟩ := (spec_iff_ok' _ _).1
        (UScalar.ShiftRight_IScalar_spec y0 1#i32 (by decide) (by decide))
      rw [hy1] at hkeep; ok_inj hkeep; subst hkeep
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hi1; ok_inj hi1; subst hi1
      obtain ⟨o2, ho2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨y2, hy2, -, hb2⟩ := (spec_iff_ok' _ _).1
        (UScalar.ShiftLeft_spec (r.o &&& y1) (UScalar.cast .U32 i) (UScalar.size .U64) hk' rfl)
      rw [hy2] at ho2; ok_inj ho2; subst ho2
      obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hi3; ok_inj hi3; subst hi3
      obtain ⟨o4, ho4, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨y4, hy4, -, hb4⟩ := (spec_iff_ok' _ _).1
        (UScalar.ShiftLeft_spec (r.z &&& y1) (UScalar.cast .U32 i) (UScalar.size .U64) hk' rfl)
      rw [hy4] at ho4; ok_inj ho4; subst ho4
      obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
      hsplit h
      · have kb := bwd_sar_n k64 kr
        rw [kv] at hb0 hb2 hb4
        have kb' : KB (UScalar.bv y4) (UScalar.bv y2) (ρ a.val) := by
          rw [hb2, hb4]
          show KB ((UScalar.bv r.z &&& UScalar.bv y1) <<< (k.val % 64))
            ((UScalar.bv r.o &&& UScalar.bv y1) <<< (k.val % 64)) (ρ a.val)
          rw [hb1, hb0, u64_max_bv]; simpa [absD] using kb
        exact BwdInv.meet ws I0 (top_kb hdt kb') h
      · ok_inj h; subst h; exact I0
    · ok_inj h; subst h; exact I0

end BeamcProofs.RouteB.Derive
