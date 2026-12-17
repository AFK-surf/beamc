import BeamcProofs.RouteB.Derive.DeriveDom
import BeamcProofs.RouteB.Checker.WordRule

/-! # `constrain` and `AX_LIT` (`row_lit`) are sound (B3)

A literal `(n, pol)` of `Γ.lits` is true under `ρ` (`ρ n = boolWord pol`), `n` is
`SetCC(c, x, y)`. `row_lit` meets the domain `x c k` (`constrain`), records an excluded point,
records a relation `(c, x, y)`, or (two constants) closes the path when the compare is false. Each
keeps `DomsOk` / `ExOk` / `RelOk` and does not set `bottom`.
-/

namespace BeamcProofs.RouteB.Derive

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.SsaSym.W (condOfCode)

/-- Every recorded relation `(c, x, y)` holds of `ρ x`, `ρ y` (when `c` has a word meaning). -/
def RelOk (ρ : Nat → BitVec 64) (st : certcheck_derive.St) : Prop :=
  ∀ t ∈ st.rel.val, ∀ cond r, condOfCode t.1.val = some cond →
    BeamcProofs.Sim.cmpCond cond (ρ t.2.1.val) (ρ t.2.2.val) = some r → r = true

/-- The compare `c` of `x` and `k` holds (whenever it has a word meaning). -/
def CmpTrue (c : U8) (x k : BitVec 64) : Prop :=
  ∀ cond r, condOfCode c.val = some cond → BeamcProofs.Sim.cmpCond cond x k = some r → r = true

theorem gam_shi {d : certcheck_derive.Dom} {i : I64} {x : BitVec 64} (h : (absD d).gam x)
    (hi : x.toInt ≤ i.val) : (absD { d with shi := i }).gam x := ⟨h.1, h.2.1, hi, h.2.2.2⟩
theorem gam_slo {d : certcheck_derive.Dom} {i : I64} {x : BitVec 64} (h : (absD d).gam x)
    (hi : i.val ≤ x.toInt) : (absD { d with slo := i }).gam x := ⟨h.1, hi, h.2.2.1, h.2.2.2⟩
theorem gam_uhi {d : certcheck_derive.Dom} {i : U64} {x : BitVec 64} (h : (absD d).gam x)
    (hi : x.toNat ≤ i.val) : (absD { d with uhi := i }).gam x :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hi⟩
theorem gam_ulo {d : certcheck_derive.Dom} {i : U64} {x : BitVec 64} (h : (absD d).gam x)
    (hi : i.val ≤ x.toNat) : (absD { d with ulo := i }).gam x :=
  ⟨h.1, h.2.1, h.2.2.1, hi, h.2.2.2.2⟩

theorem hcastI_toInt (k : U64) : (UScalar.hcast .I64 k).val = k.bv.toInt := by
  rw [i64_val, UScalar.hcast_bv_eq]; simp

theorem c_val {c : U8} {m : U8} (h : c = m) : c.val = m.val := by rw [h]

/-- An accepted `if` took one of its branches (without `split`'s `simp` on the whole term). -/
theorem ite_ok {α} {p : Prop} [Decidable p] {a b : Result α} {x : α}
    (h : (if p then a else b) = ok x) : (p ∧ a = ok x) ∨ (¬p ∧ b = ok x) := by
  by_cases hp : p
  · exact .inl ⟨hp, by rw [if_pos hp] at h; exact h⟩
  · exact .inr ⟨hp, by rw [if_neg hp] at h; exact h⟩

set_option maxHeartbeats 3000000 in
/-- **`constrain`**: with `x c k` true of `ρ n`, the state stays sound and `bottom` unchanged. -/
theorem constrain_ok {ρ : Nat → BitVec 64} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_derive.St} {n : U32} {c : U8} {k : U64}
    (hd : DomsOk ρ st) (hx : ExOk ρ st)
    (himm : ∀ k, ar.nodes.val[n.val]? = some (.Imm k) → ρ n.val = k.bv)
    (hc : CmpTrue c (ρ n.val) k.bv) (h : certcheck_derive.constrain ar st n c k = ok st') :
    DomsOk ρ st' ∧ ExOk ρ st' ∧ st'.rel = st.rel ∧ st'.vals = st.vals ∧ st'.bottom = st.bottom := by
  have tr := toInt_range (ρ n.val)
  have nr := toNat_lt (ρ n.val)
  have hks := hcastI_toInt k
  unfold certcheck_derive.constrain at h
  obtain ⟨ks, hks', h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hks'; ok_inj hks'; subst hks'
  obtain ⟨d, hdt, h⟩ := (bind_eq_ok _ _ _).mp h
  have dt := top_gam hdt (ρ n.val)
  -- finish from `meet` on the same `ex`
  have fin : ∀ (st1 : certcheck_derive.St) (d1 : certcheck_derive.Dom), DomsOk ρ st1 → ExOk ρ st1 →
      st1.rel = st.rel → st1.vals = st.vals → st1.bottom = st.bottom →
      (absD d1).gam (ρ n.val) → certcheck_derive.meet ar st1 n d1 = ok st' →
      DomsOk ρ st' ∧ ExOk ρ st' ∧ st'.rel = st.rel ∧ st'.vals = st.vals ∧ st'.bottom = st.bottom := by
    intro st1 d1 h1 h2 h3 h4 h5 h6 hm
    obtain ⟨D1, e1, e2, e3, e4⟩ := meet_ok h1 h2 himm h6 hm
    exact ⟨D1, by unfold ExOk; rw [e1]; exact h2, e2.trans h3, e3.trans h4, e4.trans h5⟩
  have T (cond : beamc_core.mach.Cond) (hcc : condOfCode c.val = some cond) :
      BeamcProofs.Sim.cmpCond cond (ρ n.val) k.bv ≠ some false := by
    intro e; have := hc cond false hcc e; cases this
  rcases ite_ok h with ⟨hc0, h⟩ | ⟨-, h⟩
  · skip
    have e := c_val hc0; simp only [certcheck_derive.C_EQ] at e
    obtain ⟨d1, hd1, h⟩ := (bind_eq_ok _ _ _).mp h
    have ex : ρ n.val = k.bv := by
      exact of_decide_eq_true (hc .Eq _ (by rw [e]; rfl) rfl)
    exact fin st d1 hd hx rfl rfl rfl (ex ▸ exact_gam hd1) h
  split at h
  · rename_i hc0
    have e := c_val hc0; simp only [certcheck_derive.C_NE] at e
    obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    have ne : ρ n.val ≠ k.bv := by
      exact of_decide_eq_true (hc .Ne _ (by rw [e]; rfl) rfl)
    refine fin { st with ex := v } d hd ?_ rfl rfl rfl dt h
    intro p hp
    have ev := BeamcProofs.Ssa.push_ok _ _ _ hv
    try simp only at hp
    rw [ev] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hx p hp
    · simp at hp; subst hp; exact ne
  split at h
  · rename_i hc0
    have e := c_val hc0; simp only [certcheck_derive.C_LT] at e
    have lt : (ρ n.val).toInt < k.bv.toInt := by
      have := hc .Lt _ (by rw [e]; rfl) rfl
      exact BitVec.slt_iff_toInt_lt.mp this
    obtain ⟨q, hq, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨st1, d1⟩ := q
    split at hq
    · rename_i hmin
      have : (UScalar.hcast .I64 k).val = -2 ^ 63 := by rw [hmin]; rfl
      omega
    · obtain ⟨i, hi, hq⟩ := (bind_eq_ok _ _ _).mp hq
      ok_inj hq; obtain ⟨rfl, rfl⟩ := hq
      exact fin st _ hd hx rfl rfl rfl (gam_shi dt (by rw [i64_sub1 hi]; omega)) h
  split at h
  · rename_i hc0
    have e := c_val hc0; simp only [certcheck_derive.C_LE] at e
    have le : (ρ n.val).toInt ≤ k.bv.toInt := by
      have := hc .Le _ (by rw [e]; rfl) rfl
      exact BitVec.sle_iff_toInt_le.mp this
    exact fin st _ hd hx rfl rfl rfl (gam_shi dt (by omega)) h
  split at h
  · rename_i hc0
    have e := c_val hc0; simp only [certcheck_derive.C_GT] at e
    have gt : k.bv.toInt < (ρ n.val).toInt := by
      have := hc .Gt _ (by rw [e]; rfl) rfl
      exact BitVec.slt_iff_toInt_lt.mp this
    obtain ⟨q, hq, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨st1, d1⟩ := q
    split at hq
    · rename_i hmax
      have : (UScalar.hcast .I64 k).val = 2 ^ 63 - 1 := by rw [hmax]; rfl
      omega
    · obtain ⟨i, hi, hq⟩ := (bind_eq_ok _ _ _).mp hq
      ok_inj hq; obtain ⟨rfl, rfl⟩ := hq
      exact fin st _ hd hx rfl rfl rfl (gam_slo dt (by rw [i64_add1 hi]; omega)) h
  split at h
  · rename_i hc0
    have e := c_val hc0; simp only [certcheck_derive.C_GE] at e
    have ge : k.bv.toInt ≤ (ρ n.val).toInt := by
      have := hc .Ge _ (by rw [e]; rfl) rfl
      exact BitVec.sle_iff_toInt_le.mp this
    exact fin st _ hd hx rfl rfl rfl (gam_slo dt (by omega)) h
  split at h
  · rename_i hc0
    have e := c_val hc0; simp only [certcheck_derive.C_ULT] at e
    have lt : (ρ n.val).toNat < k.val := by
      have := hc .Ult _ (by rw [e]; rfl) rfl
      rw [u64_val]; exact BitVec.ult_iff_lt.mp this
    obtain ⟨q, hq, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨st1, d1⟩ := q
    split at hq
    · rename_i hz
      have : k.val = 0 := by rw [hz]; rfl
      omega
    · obtain ⟨i, hi, hq⟩ := (bind_eq_ok _ _ _).mp hq
      ok_inj hq; obtain ⟨rfl, rfl⟩ := hq
      exact fin st _ hd hx rfl rfl rfl (gam_uhi dt (by rw [u64_sub1 hi]; omega)) h
  split at h
  · rename_i hc0
    have e := c_val hc0; simp only [certcheck_derive.C_ULE] at e
    have le : (ρ n.val).toNat ≤ k.val := by
      have := hc .Ule _ (by rw [e]; rfl) rfl
      rw [u64_val]; exact BitVec.ule_iff_le.mp this
    exact fin st _ hd hx rfl rfl rfl (gam_uhi dt le) h
  split at h
  · rename_i hc0
    have e := c_val hc0; simp only [certcheck_derive.C_UGT] at e
    have gt : k.val < (ρ n.val).toNat := by
      have := hc .Ugt _ (by rw [e]; rfl) rfl
      rw [u64_val]; exact BitVec.ult_iff_lt.mp this
    obtain ⟨q, hq, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨st1, d1⟩ := q
    split at hq
    · rename_i hm
      have : k.val = 2 ^ 64 - 1 := by rw [hm]; rfl
      omega
    · obtain ⟨i, hi, hq⟩ := (bind_eq_ok _ _ _).mp hq
      ok_inj hq; obtain ⟨rfl, rfl⟩ := hq
      exact fin st _ hd hx rfl rfl rfl (gam_ulo dt (by rw [u64_add1 hi]; omega)) h
  split at h
  · rename_i hc0
    have e := c_val hc0; simp only [certcheck_derive.C_UGE] at e
    have ge : k.val ≤ (ρ n.val).toNat := by
      have := hc .Uge _ (by rw [e]; rfl) rfl
      rw [u64_val]; exact BitVec.ule_iff_le.mp this
    exact fin st _ hd hx rfl rfl rfl (gam_ulo dt ge) h
  ok_inj h; subst h
  exact ⟨hd, hx, rfl, rfl, rfl⟩

/-! ## `negate`, `swap` (derive's own) -/

/-- Derive's `negate`: `255`, or a negated pair among the order codes `0..9`. -/
theorem dnegate_spec {c nc : U8} (h : certcheck_derive.negate c = ok nc) :
    nc = 255#u8 ∨ ((c.val, nc.val) ∈ BeamcProofs.RouteB.Cut.Word.negPairs ∧ nc.val ≤ 9) := by
  unfold certcheck_derive.negate at h
  repeat' split at h
  all_goals ok_inj h; subst h
  all_goals first
    | (left; rfl)
    | (right
       rename_i hc
       have e := c_val hc
       simp only [certcheck_derive.C_EQ, certcheck_derive.C_NE, certcheck_derive.C_LT,
         certcheck_derive.C_LE, certcheck_derive.C_GT, certcheck_derive.C_GE, certcheck_derive.C_ULT,
         certcheck_derive.C_ULE, certcheck_derive.C_UGT, certcheck_derive.C_UGE] at e ⊢
       rw [e]; decide)

/-- The order-code pairs `swap` relates (`EQ` / `NE` are symmetric). -/
def swapPairs : List (Nat × Nat) :=
  [(0, 0), (1, 1), (2, 4), (4, 2), (3, 5), (5, 3), (6, 8), (8, 6), (7, 9), (9, 7)]

theorem dswap_spec {c sc : U8} (h : certcheck_derive.swap c = ok sc) (hc9 : c.val ≤ 9) :
    (c.val, sc.val) ∈ swapPairs := by
  unfold certcheck_derive.swap at h
  repeat' split at h
  all_goals ok_inj h; subst h
  all_goals first
    | (rename_i hc
       have e := c_val hc
       simp only [certcheck_derive.C_EQ, certcheck_derive.C_NE, certcheck_derive.C_LT, certcheck_derive.C_LE, certcheck_derive.C_GT, certcheck_derive.C_GE, certcheck_derive.C_ULT, certcheck_derive.C_ULE, certcheck_derive.C_UGT, certcheck_derive.C_UGE] at e ⊢
       rw [e]; decide)
    | skip
  all_goals
    have n1 : c.val ≠ 2 := fun e => ‹¬c = certcheck_derive.C_LT› (UScalar.eq_of_val_eq (by rw [e]; simp only [certcheck_derive.C_LT]; try decide))
    have n2 : c.val ≠ 4 := fun e => ‹¬c = certcheck_derive.C_GT› (UScalar.eq_of_val_eq (by rw [e]; simp only [certcheck_derive.C_GT]; try decide))
    have n3 : c.val ≠ 3 := fun e => ‹¬c = certcheck_derive.C_LE› (UScalar.eq_of_val_eq (by rw [e]; simp only [certcheck_derive.C_LE]; try decide))
    have n4 : c.val ≠ 5 := fun e => ‹¬c = certcheck_derive.C_GE› (UScalar.eq_of_val_eq (by rw [e]; simp only [certcheck_derive.C_GE]; try decide))
    have n5 : c.val ≠ 6 := fun e => ‹¬c = certcheck_derive.C_ULT› (UScalar.eq_of_val_eq (by rw [e]; simp only [certcheck_derive.C_ULT]; try decide))
    have n6 : c.val ≠ 8 := fun e => ‹¬c = certcheck_derive.C_UGT› (UScalar.eq_of_val_eq (by rw [e]; simp only [certcheck_derive.C_UGT]; try decide))
    have n7 : c.val ≠ 7 := fun e => ‹¬c = certcheck_derive.C_ULE› (UScalar.eq_of_val_eq (by rw [e]; simp only [certcheck_derive.C_ULE]; try decide))
    have n8 : c.val ≠ 9 := fun e => ‹¬c = certcheck_derive.C_UGE› (UScalar.eq_of_val_eq (by rw [e]; simp only [certcheck_derive.C_UGE]; try decide))
    have hc' : c.val = 0 ∨ c.val = 1 := by omega
    rcases hc' with e | e <;> (rw [e]; decide)

/-- `x c y` ⇔ `y (swap c) x` on the order codes. -/
theorem dswap_sem {c sc : U8} (h : certcheck_derive.swap c = ok sc) (hc9 : c.val ≤ 9)
    {x y : BitVec 64} (ht : CmpTrue c x y) : CmpTrue sc y x := by
  intro cond r hcs hr
  have hm := dswap_spec h hc9
  simp only [swapPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp <;> obtain ⟨e1, e2⟩ := hp <;>
    (rw [e2] at hcs
     simp only [condOfCode, Option.some.injEq] at hcs
     subst hcs
     refine ht _ r (by rw [e1]; rfl) ?_
     rw [← hr]
     first | rfl | simp [BeamcProofs.Sim.cmpCond, eq_comm])

end BeamcProofs.RouteB.Derive
