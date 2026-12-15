import BeamcProofs.RouteB.Derive.DeriveFwd

/-! # `AX_LIT` (`row_lit`) is sound on the extracted replay (B3)

A literal `(n, pol)` of `Γ.lits` is true under `ρ` (`ρ n = boolWord pol`) and `n` is
`SetCC(c, x, y)` whose word is the compare of `ρ x`, `ρ y` (`SetSem`). `row_lit` then records only
true facts: a domain for `x` / `y` (`constrain`), a relation `(c', x, y)`, or, for two constants,
nothing (the compare is true, so `bottom` is not set). Codes past `C_UGE` derive nothing (R3
`5d659cf7`).
-/

namespace BeamcProofs.RouteB.Derive

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.SsaSym.W (condOfCode)
open BeamcProofs.Sim (cmpCond boolWord)

/-- `SetCC` nodes of `ar` hold their compare under `ρ`. -/
def SetSem (ρ : Nat → BitVec 64) (ar : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop :=
  ∀ i c (a b : U32) cond r, ar.nodes.val[i]? = some (.SetCC c a b) → condOfCode c.val = some cond →
    cmpCond cond (ρ a.val) (ρ b.val) = some r → ρ i = boolWord r

theorem imm_of_some {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {n : U32} {k : U64}
    (ho : ssa_sym.sym.Arena.imm_of ar n = ok (some k)) : ar.nodes.val[n.val]? = some (.Imm k) := by
  unfold ssa_sym.sym.Arena.imm_of at ho
  obtain ⟨m, hm, ho⟩ := (bind_eq_ok _ _ _).mp ho
  have hg := BeamcProofs.CertCheck.ArenaOk.get_ok hm
  cases m <;> simp at ho
  subst ho; exact hg

/-- The compares of codes `0..11` always have a value. -/
theorem cmpCond_some {c : Nat} {cond : beamc_core.mach.Cond} (hc : condOfCode c = some cond)
    (h11 : c ≤ 11) (a b : BitVec 64) : ∃ r, cmpCond cond a b = some r := by
  interval_cases c <;> simp only [condOfCode, Option.some.injEq] at hc <;> subst hc <;>
    exact ⟨_, rfl⟩

theorem condOfCode_le9 {c : Nat} (h : c ≤ 9) : ∃ cond, condOfCode c = some cond := by
  interval_cases c <;> exact ⟨_, rfl⟩

theorem negPairs_le11 {c nc : Nat} (hp : (c, nc) ∈ BeamcProofs.RouteB.Cut.Word.negPairs) :
    c ≤ 11 ∧ nc ≤ 11 := by
  simp only [BeamcProofs.RouteB.Cut.Word.negPairs, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hp
  omega

/-- A true literal on `SetCC(c, x, y)`, read with its polarity (`c1`), is a true compare. -/
theorem lit_cmp_true {ρ : Nat → BitVec 64} {ar : BeamcCore.Opt.ssa_sym.sym.Arena} (hs : SetSem ρ ar)
    {n : U32} {pol : Bool} {c c1 : U8} {x y : U32}
    (hn : ar.nodes.val[n.val]? = some (.SetCC c x y)) (ht : ρ n.val = boolWord pol)
    (hc1 : (if pol then ok c else certcheck_derive.negate c) = ok c1) (h255 : c1 ≠ 255#u8)
    (h9 : c1.val ≤ 9) : CmpTrue c1 (ρ x.val) (ρ y.val) := by
  intro cond' r hc' hr
  cases pol
  · simp only [Bool.false_eq_true, ↓reduceIte] at hc1
    rcases dnegate_spec hc1 with e | ⟨hp, -⟩
    · exact absurd e h255
    obtain ⟨h11, -⟩ := negPairs_le11 hp
    obtain ⟨cond, hc⟩ := (show ∃ cond, condOfCode c.val = some cond by
      interval_cases hcv : c.val <;> exact ⟨_, rfl⟩)
    obtain ⟨r0, hr0⟩ := cmpCond_some hc h11 (ρ x.val) (ρ y.val)
    have e0 := hs _ _ _ _ _ _ hn hc hr0
    rw [ht] at e0
    have := BeamcProofs.RouteB.Cut.Word.boolWord_inj e0
    subst this
    have hm := BeamcProofs.RouteB.Cut.Word.negPairs_sem hp hc hc' (ρ x.val) (ρ y.val)
    rw [hr, hr0] at hm
    simp at hm
    exact hm.symm ▸ rfl
  · simp only [↓reduceIte] at hc1
    ok_inj hc1; subst hc1
    obtain ⟨r0, hr0⟩ := cmpCond_some hc' (by omega) (ρ x.val) (ρ y.val)
    have e0 := hs _ _ _ _ _ _ hn hc' hr0
    rw [ht] at e0
    have := BeamcProofs.RouteB.Cut.Word.boolWord_inj e0
    rw [hr] at hr0; ok_inj hr0; subst hr0; exact this.symm

/-- `const_cond` agrees with a true order compare. -/
theorem const_cond_true {c : U8} {a b : U64} {r : Bool} (ht : CmpTrue c a.bv b.bv)
    (h : certcheck_derive.const_cond c a b = ok r) : r = true := by
  unfold certcheck_derive.const_cond at h
  obtain ⟨sa, hsa, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hsa; ok_inj hsa; subst hsa
  obtain ⟨sb, hsb, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hsb; ok_inj hsb; subst hsb
  have ea := hcastI_toInt a
  have eb := hcastI_toInt b
  have ua := u64_val a
  have ub := u64_val b
  repeat' split at h
  all_goals ok_inj h; subst h
  all_goals first
    | rfl
    | (rename_i hcc
       have e := c_val hcc
       simp only [certcheck_derive.C_EQ, certcheck_derive.C_NE, certcheck_derive.C_LT,
         certcheck_derive.C_LE, certcheck_derive.C_GT, certcheck_derive.C_GE, certcheck_derive.C_ULT,
         certcheck_derive.C_ULE, certcheck_derive.C_UGT, certcheck_derive.C_UGE] at e
       have := ht _ _ (by rw [e]; rfl) rfl
       simp only [decide_eq_true_eq, bne_iff_ne, ne_eq, BitVec.slt, BitVec.sle, BitVec.ult,
         BitVec.ule, UScalar.lt_equiv, UScalar.le_equiv, IScalar.lt_equiv, IScalar.le_equiv,
         gt_iff_lt, ge_iff_le, UScalar.eq_equiv_bv_eq, U64.bv, I64.bv] at this ⊢
       first
         | exact this
         | omega
         | (rw [ea, eb]; omega)
         | (rw [ua, ub]; omega))

/-- The state invariants `row_lit` keeps. -/
def LitInv (ρ : Nat → BitVec 64) (st : certcheck_derive.St) : Prop :=
  DomsOk ρ st ∧ ExOk ρ st ∧ RelOk ρ st

theorem with_bad_inv {ρ : Nat → BitVec 64} {st : certcheck_derive.St} (h : LitInv ρ st) :
    LitInv ρ { st with bad := true } := h

set_option maxHeartbeats 8000000 in
/-- **`AX_LIT`**: `row_lit` keeps `DomsOk` / `ExOk` / `RelOk`, `vals` and `bottom`. -/
theorem row_lit_ok {ρ : Nat → BitVec 64} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {g : certcheck_derive.Gamma} {st st' : certcheck_derive.St} {i : U32}
    (hw : WordSem ρ ar) (hs : SetSem ρ ar)
    (hlits : ∀ p ∈ g.lits.v.val, ρ p.1.val = boolWord p.2)
    (hI : LitInv ρ st) (h : certcheck_derive.row_lit ar g st i = ok st') :
    LitInv ρ st' ∧ st'.vals = st.vals ∧ st'.bottom = st.bottom := by
  obtain ⟨hd, hx, hr⟩ := hI
  unfold certcheck_derive.row_lit at h
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · ok_inj h; subst h; exact ⟨⟨hd, hx, hr⟩, rfl, rfl⟩
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨n, pol⟩, hp, h⟩ := (bind_eq_ok _ _ _).mp h
  have hmem : (n, pol) ∈ g.lits.v.val := by
    obtain ⟨hlt, he⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hp
    rw [he]; exact List.getElem_mem hlt
  have ht := hlits _ hmem
  obtain ⟨nd, hnd, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn := BeamcProofs.CertCheck.ArenaOk.get_ok hnd
  cases nd
  case SetCC c x y =>
    obtain ⟨c1, hc1, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · ok_inj h; subst h; exact ⟨⟨hd, hx, hr⟩, rfl, rfl⟩
    rename_i h255
    split at h
    · ok_inj h; subst h; exact ⟨⟨hd, hx, hr⟩, rfl, rfl⟩
    rename_i hgt
    have h9 : c1.val ≤ 9 := by
      have : ¬ c1.val > 9 := by
        intro e; apply hgt
        simp only [certcheck_derive.C_UGE, gt_iff_lt, UScalar.lt_equiv]; simpa using e
      omega
    have hct := lit_cmp_true hs hn ht hc1 h255 h9
    obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
    cases o with
    | none =>
      cases o1 with
      | none =>
        obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
        ok_inj h; subst h
        refine ⟨⟨hd, hx, ?_⟩, rfl, rfl⟩
        intro t ht' cond r hc hcr
        have e := BeamcProofs.Ssa.push_ok _ _ _ hv
        simp only at ht'
        rw [e] at ht'
        rcases List.mem_append.mp ht' with ht' | ht'
        · exact hr t ht' cond r hc hcr
        · simp at ht'; subst ht'; exact hct cond r hc hcr
      | some k =>
        have hk := imm_of_some ho1
        have hy : ρ y.val = k.bv := hw.imm _ _ hk
        obtain ⟨D1, X1, R1, V1, B1⟩ := constrain_ok hd hx (hw.imm x) (by rw [← hy]; exact hct) h
        exact ⟨⟨D1, X1, by unfold RelOk; rw [R1]; exact hr⟩, V1, B1⟩
    | some kx =>
      have hkx := imm_of_some ho
      have hxv : ρ x.val = kx.bv := hw.imm _ _ hkx
      cases o1 with
      | none =>
        obtain ⟨sc, hsc, h⟩ := (bind_eq_ok _ _ _).mp h
        have hsw := dswap_sem hsc h9 hct
        obtain ⟨D1, X1, R1, V1, B1⟩ := constrain_ok hd hx (hw.imm y) (by rw [← hxv]; exact hsw) h
        exact ⟨⟨D1, X1, by unfold RelOk; rw [R1]; exact hr⟩, V1, B1⟩
      | some ky =>
        have hky := imm_of_some ho1
        have hyv : ρ y.val = ky.bv := hw.imm _ _ hky
        obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
        have bt := const_cond_true (by rw [← hxv, ← hyv]; exact hct) hb
        subst bt
        simp only [↓reduceIte] at h
        ok_inj h; subst h; exact ⟨⟨hd, hx, hr⟩, rfl, rfl⟩
  all_goals (ok_inj h; subst h; exact ⟨⟨hd, hx, hr⟩, rfl, rfl⟩)

/-- **`AX_SEED`**: `row_seed` (every literal of `Γ` through `row_lit`) keeps the invariants. -/
theorem row_seed_ok {ρ : Nat → BitVec 64} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {g : certcheck_derive.Gamma} {st st' : certcheck_derive.St}
    (hw : WordSem ρ ar) (hs : SetSem ρ ar)
    (hlits : ∀ p ∈ g.lits.v.val, ρ p.1.val = boolWord p.2)
    (hI : LitInv ρ st) (h : certcheck_derive.row_seed ar g st = ok st') :
    LitInv ρ st' ∧ st'.vals = st.vals ∧ st'.bottom = st.bottom := by
  unfold certcheck_derive.row_seed certcheck_derive.row_seed_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (q : certcheck_derive.St × Usize) => LitInv ρ q.1 ∧ q.1.vals = st.vals ∧ q.1.bottom = st.bottom)
    (fun (r : certcheck_derive.St) => LitInv ρ r ∧ r.vals = st.vals ∧ r.bottom = st.bottom) ?_ ?_ _ _
    ⟨hI, rfl, rfl⟩ h
  · rintro ⟨s1, j⟩ ⟨s2, j2⟩ ⟨I1, v1, b1⟩ hb
    unfold certcheck_derive.row_seed_loop.body at hb
    dsimp only at hb ⊢
    split at hb
    · split at hb
      · ok_inj hb
      split at hb
      · ok_inj hb
      obtain ⟨i2, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨s3, hs3, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨i3, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      ok_inj hb; obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨I3, v3, b3⟩ := row_lit_ok hw hs hlits I1 hs3
      exact ⟨I3, v3.trans v1, b3.trans b1⟩
    · ok_inj hb
  · rintro ⟨s1, j⟩ r inv hb
    unfold certcheck_derive.row_seed_loop.body at hb
    dsimp only at hb ⊢
    split at hb
    · split at hb
      · ok_inj hb; subst hb; exact inv
      split at hb
      · ok_inj hb; subst hb; exact inv
      obtain ⟨i2, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨s3, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨i3, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      ok_inj hb
    · ok_inj hb; subst hb; exact inv

end BeamcProofs.RouteB.Derive
