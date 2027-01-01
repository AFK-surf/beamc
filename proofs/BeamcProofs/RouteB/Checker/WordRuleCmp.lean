import BeamcProofs.RouteB.Checker.WordOpnds
import BeamcProofs.ScalarEval

/-!
# `W_EXACT_EQ_IMM` and `W_TERM_CMP` (DECIDE-SOUND (a); B3)

A term comparison `Op(OP_CMP + c, a, b)` accepted by either code holds the comparison's result.
Each of the four rules `W_TERM_CMP` tries gives a `Decides`: whenever the source comparison of the
represented values has a result, it is `holds`.
-/

namespace BeamcProofs.RouteB.Cut.Word

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.Sim.ReprRules
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf decodeLeaf PathVal)
open BeamcProofs.RouteB.E2.TermCmp (termCmpCode termCmpEpochs termCmpWrites opqTermCmp)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.Checker.JustifiesFrame

/-- The alive leaves of a run, over the slice `wexpand` reads. -/
theorem alive_deref {v : alloc.vec.Vec Std.U32} {p : Std.U32 → Prop} (h : ∀ u ∈ v.val, p u) :
    ∀ u ∈ (alloc.vec.Vec.deref v).val, p u := by
  have e : (alloc.vec.Vec.deref v).val = v.val := by
    show (Slice.from v.val v.property).val = v.val
    rw [Slice.from_val]
  rw [e]; exact h

/-- The operation is a term comparison of two operands. -/
def CmpOp (op : Std.U16) (wb : Std.U32) : Prop :=
  200 ≤ op.val ∧ op.val < 206 ∧ wb ≠ ssa_sym.sym.NONE

/-- On `va`, `vb` the comparison `op` can only give `holds`. -/
def Decides (names : List String) (op : Std.U16) (va vb : FullVal) (holds : Bool) : Prop :=
  ∀ c r, BeamcProofs.SsaSym.cmpOfCode (op.val - 200) = some c →
    FullSsa.ExtCmp.result names va vb c = some r → r = holds

/-- `lit_says` refuses an absent second word. -/
theorem lit_says_ne {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {lit : Std.U32} {pol : Bool}
    {c : Std.U8} {a b : Std.U32} {holds : Bool}
    (h : certcheck_mach.path_check.lit_says ar lit pol c a b holds = ok (true, ar1)) :
    b ≠ ssa_sym.sym.NONE := by
  unfold certcheck_mach.path_check.lit_says at h
  rintro rfl
  split at h
  · ok_inj h; exact h.1.elim
  · rw [if_pos rfl] at h; ok_inj h; exact h.1.elim

theorem evalOpX_cmp {names : List String} {o : Nat} (h1 : 200 ≤ o) (h2 : o < 300) {va vb v : FullVal}
    (h : BeamcProofs.SsaSym.evalOpX names o va (some vb) = some v) :
    ∃ c r, BeamcProofs.SsaSym.cmpOfCode (o - 200) = some c ∧
      FullSsa.ExtCmp.result names va vb c = some r ∧ v = .bool r := by
  unfold BeamcProofs.SsaSym.evalOpX at h
  rw [opRow_mid (by omega)] at h
  dsimp only at h
  unfold BeamcProofs.SsaSym.extEval at h
  rw [if_neg (by omega), if_pos ⟨h1, h2⟩] at h
  cases hc : BeamcProofs.SsaSym.cmpOfCode (o - 200) with
  | none => rw [hc] at h; simp at h
  | some c =>
    rw [hc] at h
    simp only at h
    cases hr : FullSsa.ExtCmp.result names va vb c with
    | none => rw [hr] at h; simp at h
    | some r => rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; exact ⟨c, r, rfl, hr, h.symm⟩

theorem opSig_cmp {o : Nat} (h1 : 200 ≤ o) (h2 : o < 300) :
    BeamcProofs.SsaSym.opSig o = some ([some .Term, some .Term], .Bool) := by
  unfold BeamcProofs.SsaSym.opSig
  rw [if_neg (by omega), if_pos ⟨h1, h2⟩]

theorem opCmp_val : (ssa_sym.ssa.OP_CMP : Std.U16).val = 200 := by unfold ssa_sym.ssa.OP_CMP; rfl

theorem add16_val {x y z : Std.U16} (h : x + y = ok z) : z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  rw [h] at e
  exact e.2.1

theorem sub16_val {x y z : Std.U16} (h : x - y = ok z) : z.val = x.val - y.val := by
  have e := UScalar.sub_equiv x y
  rw [h] at e
  have := e.2.1; omega

/-! ## `exact_eq_imm_rule` -/

/-- `immediate_imm`: the word's primary tag is the immediates'. -/
theorem immediate_imm_word {ar T : BeamcCore.Opt.ssa_sym.sym.Arena} {E : WEnv} {ρ : Nat → BitVec 64}
    (hp : PathVal (wArena T) E ρ) (g : Wexpand.Grows ar T) {w : Std.U32}
    (h : certcheck_mach.path_check.immediate_imm ar w = ok true) : ρ w.val &&& 3#64 = 3#64 := by
  unfold certcheck_mach.path_check.immediate_imm at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨o, ho, h⟩ := h
  cases o with
  | none => simp at h
  | some c =>
    dsimp only at h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i, hi, h⟩ := h
    have hi' : i = c &&& 3#u64 := by simp only [lift] at hi; ok_inj hi; exact hi.symm
    subst hi'
    have e : c &&& 3#u64 = 3#u64 := of_decide_eq_true (Result.ok_injective h)
    rw [imm_word_of hp g ho]
    have := congrArg UScalar.bv e
    simpa using this

/-- `lit_vs_imm`: `lit` is `SetCC cc x kn` with `imm_of ar kn = ok (some k)`. -/
private theorem lit_vs_imm_spec {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {lit x : Std.U32} {k : Std.U64}
    (h : certcheck_mach.path_check.lit_vs_imm ar lit = ok (some (x, k))) :
    ∃ cc kn, ssa_sym.sym.Arena.get ar lit = ok (.SetCC cc x kn) ∧
      ssa_sym.sym.Arena.imm_of ar kn = ok (some k) := by
  unfold certcheck_mach.path_check.lit_vs_imm at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  cases n <;> try simp at h
  rename_i cc p q
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none =>
    simp [core.option.Option.map] at h
  | some c =>
    unfold core.option.Option.map at h
    dsimp only at h
    obtain ⟨mapped, hm, h⟩ := (bind_eq_ok _ _ _).mp h
    have e : mapped = (x, k) := Option.some.inj (Result.ok_injective h)
    unfold certcheck_mach.path_check.lit_vs_imm.closure.Insts.CoreOpsFunctionFnOnceTupleU64PairU32U64.call_once at hm
    have hm_eq : mapped = (p, c) := Result.ok_injective hm.symm
    obtain ⟨hp_eq, hc_eq⟩ := Prod.mk.inj (hm_eq.symm.trans e)
    exact ⟨cc, q, hp_eq ▸ hn, hc_eq ▸ ho⟩

/-- Helper for `exact_eq_tag_excl_ne` when `x` is `And w mnode` (either operand order). -/
private theorem tag_excl_close {ar T : BeamcCore.Opt.ssa_sym.sym.Arena} {w x lit kn mnode : Std.U32}
    {c k m : Std.U64} {cc : Std.U8} {pol : Bool} {E : WEnv} {ρ : Nat → BitVec 64}
    (g : Wexpand.Grows ar T) (hp : PathVal (wArena T) E ρ) (hlit : LitTrue ρ lit.val pol)
    (hx : (wArena T)[x.val]? = some (.And w mnode) ∨ (wArena T)[x.val]? = some (.And mnode w))
    (hm : ssa_sym.sym.Arena.imm_of ar mnode = ok (some m))
    (hkn : ssa_sym.sym.Arena.imm_of ar kn = ok (some k))
    (hln : ssa_sym.sym.Arena.get ar lit = ok (.SetCC cc x kn))
    (hne : (cc = 1#u8 ∧ pol = true) ∨ (cc = 0#u8 ∧ pol = false))
    (hcm : c.bv &&& m.bv = k.bv) :
    ρ w.val ≠ c.bv := by
  have hxval : ρ x.val = ρ w.val &&& m.bv := by
    have hmw : ρ mnode.val = m.bv := imm_word_of hp g hm
    rcases hx with h | h
    · have h1 := hp.band x.val w mnode h
      change ρ x.val = ρ w.val &&& ρ mnode.val at h1
      rw [h1, hmw]
    · have h1 := hp.band x.val mnode w h
      change ρ x.val = ρ mnode.val &&& ρ w.val at h1
      rw [h1, hmw, BitVec.and_comm]
  have hkval : ρ kn.val = k.bv := imm_word_of hp g hkn
  have hlw : (wArena T)[lit.val]? = some (.SetCC cc x kn) :=
    Wexpand.word_node (BeamcProofs.CertCheck.ArenaOk.get_ok hln) g rfl
  intro heq
  have hxk : ρ x.val = k.bv := by rw [hxval, heq, hcm]
  rcases hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hcc := hp.setCC lit.val 1#u8 x kn .Ne (decide (ρ x.val ≠ ρ kn.val)) hlw rfl
      (by change cmpCond .Ne (ρ x.val) (ρ kn.val) = _; simp [cmpCond])
    have := hlit.symm.trans hcc
    simp only [boolWord, Bool.true_eq, decide_eq_true_eq] at this
    have hne_val : ρ x.val ≠ ρ kn.val := by
      intro e; simp [e] at this
    exact hne_val (by rw [hxk, hkval])
  · have hcc := hp.setCC lit.val 0#u8 x kn .Eq (decide (ρ x.val = ρ kn.val)) hlw rfl
      (by change cmpCond .Eq (ρ x.val) (ρ kn.val) = _; simp [cmpCond])
    have := hlit.symm.trans hcc
    simp only [boolWord] at this
    have hne_val : ρ x.val ≠ ρ kn.val := by
      intro e; simp [e] at this
    exact hne_val (by rw [hxk, hkval])

/-- `exact_eq_tag_excl`: `(w & m) != k ∧ (c & m) = k ⇒ w ≠ c`. -/
theorem exact_eq_tag_excl_ne {ar T : BeamcCore.Opt.ssa_sym.sym.Arena} {w lit : Std.U32}
    {c : Std.U64} {pol : Bool} {E : WEnv} {ρ : Nat → BitVec 64}
    (h : certcheck_mach.path_check.exact_eq_tag_excl ar w c lit pol = ok true)
    (g : Wexpand.Grows ar T) (hp : PathVal (wArena T) E ρ) (hlit : LitTrue ρ lit.val pol) :
    ρ w.val ≠ c.bv := by
  unfold certcheck_mach.path_check.exact_eq_tag_excl at h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none => simp at h
  | some p =>
    obtain ⟨x, k⟩ := p
    dsimp only at h
    obtain ⟨cc0, kn, hln0, hkn⟩ := lit_vs_imm_spec ho
    obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
    cases n <;> try simp at h
    rename_i a b
    have hne_of : ∀ {cc : Std.U8} {ne : Bool},
        (if cc = 1#u8 then ok pol
         else if cc = 0#u8 then if pol = true then ok false else ok true else ok false) = ok ne →
        ne = true → (cc = 1#u8 ∧ pol = true) ∨ (cc = 0#u8 ∧ pol = false) := by
      intro cc ne hne rfl
      by_cases h1 : cc = 1#u8
      · subst h1; simp only [↓reduceIte, Result.ok.injEq] at hne
        exact .inl ⟨rfl, hne⟩
      · rw [if_neg h1] at hne
        by_cases h0 : cc = 0#u8
        · subst h0; simp only [↓reduceIte] at hne
          cases pol
          · exact .inr ⟨rfl, rfl⟩
          · simp at hne
        · rw [if_neg h0] at hne; simp at hne
    by_cases haw : a = w
    · subst haw
      rw [if_pos rfl] at h
      obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
      cases o1 with
      | none => simp at h
      | some m =>
        obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
        cases n1 <;> try simp at h
        rename_i cc s1 s2
        rw [hln0] at hn1; cases Result.ok_injective hn1
        obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
        have hi1 : i = 1#u8 := Wexpand.cc_val hi; subst hi1
        obtain ⟨eq_cc, heq_cc, h⟩ := (bind_eq_ok _ _ _).mp h
        have heq0 : eq_cc = 0#u8 := Wexpand.cc_val heq_cc; subst heq0
        obtain ⟨ne, hne, h⟩ := (bind_eq_ok _ _ _).mp h
        cases ne
        · exact absurd (Result.ok_injective h) (by decide)
        · obtain ⟨i1, hi1', h⟩ := (bind_eq_ok _ _ _).mp h
          have hcm : c.bv &&& m.bv = k.bv := by
            have := congrArg UScalar.bv (of_decide_eq_true (Result.ok_injective h))
            have e : i1 = c &&& m := by simp only [lift] at hi1'; exact (Result.ok_injective hi1').symm
            subst e; simpa using this
          exact tag_excl_close g hp hlit (.inl (Wexpand.word_node (BeamcProofs.CertCheck.ArenaOk.get_ok hn) g rfl)) ho1 hkn hln0
            (hne_of hne rfl) hcm
    · rw [if_neg haw] at h
      by_cases hbw : b = w
      · subst hbw
        rw [if_pos rfl] at h
        obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
        cases o1 with
        | none => simp at h
        | some m =>
          obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
          cases n1 <;> try simp at h
          rename_i cc s1 s2
          rw [hln0] at hn1; cases Result.ok_injective hn1
          obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
          have hi1 : i = 1#u8 := Wexpand.cc_val hi; subst hi1
          obtain ⟨eq_cc, heq_cc, h⟩ := (bind_eq_ok _ _ _).mp h
          have heq0 : eq_cc = 0#u8 := Wexpand.cc_val heq_cc; subst heq0
          obtain ⟨ne, hne, h⟩ := (bind_eq_ok _ _ _).mp h
          cases ne
          · exact absurd (Result.ok_injective h) (by decide)
          · obtain ⟨i1, hi1', h⟩ := (bind_eq_ok _ _ _).mp h
            have hcm : c.bv &&& m.bv = k.bv := by
              have := congrArg UScalar.bv (of_decide_eq_true (Result.ok_injective h))
              have e : i1 = c &&& m := by simp only [lift] at hi1'; exact (Result.ok_injective hi1').symm
              subst e; simpa using this
            exact tag_excl_close g hp hlit (.inr (Wexpand.word_node (BeamcProofs.CertCheck.ArenaOk.get_ok hn) g rfl)) ho1 hkn hln0
              (hne_of hne rfl) hcm
      · rw [if_neg hbw] at h; simp at h

/-- Helper for `small_range_lit_spec`: decode the `SetCC` tail into `Ule`/`Ugt` bounds. -/
private theorem small_range_tail {ar T : BeamcCore.Opt.ssa_sym.sym.Arena} {w lit x kn : Std.U32}
    {cc : Std.U8} {pol want : Bool} {lo0 span hi0 lo hi : Std.U64} {E : WEnv} {ρ : Nat → BitVec 64}
    (g : Wexpand.Grows ar T) (hp : PathVal (wArena T) E ρ) (hlit : LitTrue ρ lit.val pol)
    (hln : ssa_sym.sym.Arena.get ar lit = ok (.SetCC cc x kn))
    (hkn : ssa_sym.sym.Arena.imm_of ar kn = ok (some span))
    (hsub : ρ x.val = ρ w.val - lo0.bv)
    (hlo_tag : lo0.bv &&& 15#64 = 15#64)
    (hsp_tag : span.bv &&& 15#64 = 0#64)
    (hhi : hi0.val = lo0.val + span.val)
    (hcond :
      (do
        let ule_cc ← ssa_sym.sym.cond_code beamc_core.mach.Cond.Ule
        let ugt_cc ← ssa_sym.sym.cond_code beamc_core.mach.Cond.Ugt
        let is_ule ←
          if cc = ule_cc then ok pol
          else if cc = ugt_cc then if pol then ok false else ok true
          else ok false
        let is_ugt ←
          if cc = ugt_cc then ok pol
          else if cc = ule_cc then if pol then ok false else ok true
          else ok false
        if want then
          if is_ule then ok (some (lo0, hi0))
          else if want then ok none else if is_ugt then ok (some (lo0, hi0)) else ok none
        else
          if want then ok none else if is_ugt then ok (some (lo0, hi0)) else ok none) = ok (some (lo, hi))) :
    lo.bv &&& 15#64 = 15#64 ∧ lo.bv ≤ hi.bv ∧ (hi.bv - lo.bv) &&& 15#64 = 0#64 ∧
      (want = true → lo.bv ≤ ρ w.val ∧ ρ w.val ≤ hi.bv) ∧
      (want = false → ρ w.val < lo.bv ∨ hi.bv < ρ w.val) := by
  obtain ⟨ule_cc, hule0, hcond⟩ := (bind_eq_ok _ _ _).mp hcond
  have hule_eq : ule_cc = 7#u8 := Wexpand.cc_val hule0; subst hule_eq
  obtain ⟨ugt_cc, hugt0, hcond⟩ := (bind_eq_ok _ _ _).mp hcond
  have hugt_eq : ugt_cc = 8#u8 := Wexpand.cc_val hugt0; subst hugt_eq
  have hlw : (wArena T)[lit.val]? = some (.SetCC cc x kn) :=
    Wexpand.word_node (BeamcProofs.CertCheck.ArenaOk.get_ok hln) g rfl
  have hspv : ρ kn.val = span.bv := imm_word_of hp g hkn
  obtain ⟨iu, hiu, hcond⟩ := (bind_eq_ok _ _ _).mp hcond
  obtain ⟨ig, hig, hcond⟩ := (bind_eq_ok _ _ _).mp hcond
  have hpair : lo0 = lo ∧ hi0 = hi := by
    cases want <;> cases iu <;> cases ig <;> simp at hcond
    all_goals exact hcond
  obtain ⟨rfl, rfl⟩ := hpair
  have hle_lh : lo0.bv ≤ hi0.bv := by
    change lo0.val ≤ hi0.val
    omega
  have hdiff : hi0.bv - lo0.bv = span.bv := by
    have hhi_bv : hi0.bv = lo0.bv + span.bv := by
      apply BitVec.eq_of_toNat_eq
      change hi0.val = (lo0.val + span.val) % 2^64
      have hlt : hi0.val < 2^64 := hi0.hBounds
      rw [← hhi, Nat.mod_eq_of_lt hlt]
    rw [hhi_bv]; bv_omega
  have h_is_ule : (cc = 7#u8 ∧ pol = true) ∨ (cc = 8#u8 ∧ pol = false) →
      lo0.bv ≤ ρ w.val ∧ ρ w.val ≤ hi0.bv := by
    have hhi_bv : hi0.bv = lo0.bv + span.bv := by
      apply BitVec.eq_of_toNat_eq
      change hi0.val = (lo0.val + span.val) % 2^64
      have hlt : hi0.val < 2^64 := hi0.hBounds
      rw [← hhi, Nat.mod_eq_of_lt hlt]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have hcc := hp.setCC lit.val 7#u8 x kn .Ule (BitVec.ule (ρ x.val) (ρ kn.val)) hlw rfl rfl
      have := hlit.symm.trans hcc
      have hle : ρ w.val - lo0.bv ≤ span.bv := by
        rw [← hsub, ← hspv]
        have hu : BitVec.ule (ρ x.val) (ρ kn.val) = true := by
          cases hb : BitVec.ule (ρ x.val) (ρ kn.val)
          · rw [hb] at this; simp [boolWord] at this
          · rfl
        exact BitVec.ule_iff_le.mp hu
      bv_omega
    · have hcc := hp.setCC lit.val 8#u8 x kn .Ugt (BitVec.ult (ρ kn.val) (ρ x.val)) hlw rfl rfl
      have := hlit.symm.trans hcc
      have hle : ρ w.val - lo0.bv ≤ span.bv := by
        rw [← hsub, ← hspv]
        have hu : BitVec.ult (ρ kn.val) (ρ x.val) = false := by
          cases hb : BitVec.ult (ρ kn.val) (ρ x.val)
          · rfl
          · rw [hb] at this; simp [boolWord] at this
        have hnot : ¬ (ρ kn.val < ρ x.val) := fun h => by
          have := BitVec.ult_iff_lt.mpr h; simp [this] at hu
        bv_omega
      bv_omega
  have h_is_ugt : (cc = 8#u8 ∧ pol = true) ∨ (cc = 7#u8 ∧ pol = false) →
      ρ w.val < lo0.bv ∨ hi0.bv < ρ w.val := by
    have hhi_bv : hi0.bv = lo0.bv + span.bv := by
      apply BitVec.eq_of_toNat_eq
      change hi0.val = (lo0.val + span.val) % 2^64
      have hlt : hi0.val < 2^64 := hi0.hBounds
      rw [← hhi, Nat.mod_eq_of_lt hlt]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have hcc := hp.setCC lit.val 8#u8 x kn .Ugt (BitVec.ult (ρ kn.val) (ρ x.val)) hlw rfl rfl
      have := hlit.symm.trans hcc
      have hlt : span.bv < ρ w.val - lo0.bv := by
        rw [← hsub, ← hspv]
        have hu : BitVec.ult (ρ kn.val) (ρ x.val) = true := by
          cases hb : BitVec.ult (ρ kn.val) (ρ x.val)
          · rw [hb] at this; simp [boolWord] at this
          · rfl
        exact BitVec.ult_iff_lt.mp hu
      bv_omega
    · have hcc := hp.setCC lit.val 7#u8 x kn .Ule (BitVec.ule (ρ x.val) (ρ kn.val)) hlw rfl rfl
      have := hlit.symm.trans hcc
      have hlt : span.bv < ρ w.val - lo0.bv := by
        rw [← hsub, ← hspv]
        have hu : BitVec.ule (ρ x.val) (ρ kn.val) = false := by
          cases hb : BitVec.ule (ρ x.val) (ρ kn.val)
          · rfl
          · rw [hb] at this; simp [boolWord] at this
        have hnot : ¬ (ρ x.val ≤ ρ kn.val) := fun h => by
          have := BitVec.ule_iff_le.mpr h; simp [this] at hu
        bv_omega
      bv_omega
  refine ⟨hlo_tag, hle_lh, by rwa [hdiff], ?_, ?_⟩
  · rintro rfl
    cases iu <;> simp_all
    by_cases h7 : cc = 7#u8
    · subst h7; simp only [↓reduceIte, Result.ok.injEq] at hiu; exact h_is_ule (.inl ⟨rfl, hiu⟩)
    · rw [if_neg h7] at hiu
      by_cases h8 : cc = 8#u8
      · subst h8; simp only [↓reduceIte] at hiu
        cases pol
        · exact h_is_ule (.inr ⟨rfl, rfl⟩)
        · simp at hiu
      · rw [if_neg h8] at hiu; simp at hiu
  · rintro rfl
    cases ig <;> simp_all
    by_cases h8 : cc = 8#u8
    · subst h8; simp only [↓reduceIte, Result.ok.injEq] at hig; exact h_is_ugt (.inl ⟨rfl, hig⟩)
    · rw [if_neg h8] at hig
      by_cases h7 : cc = 7#u8
      · subst h7; simp only [↓reduceIte] at hig
        cases pol
        · exact h_is_ugt (.inr ⟨rfl, rfl⟩)
        · simp at hig
      · rw [if_neg h7] at hig; simp at hig

/-- **`small_range_lit` soundness**: if `small_range_lit ar w lit pol want = ok (some (lo, hi))`,
then `lo, hi` are 16-aligned with `lo ≤ hi` (no wrap), and `lit` implies `w ∈ [lo, hi]` (if `want = true`)
or `w ∉ [lo, hi]` (if `want = false`). -/
theorem small_range_lit_spec {ar T : BeamcCore.Opt.ssa_sym.sym.Arena} {w lit : Std.U32}
    {pol want : Bool} {lo hi : Std.U64} {E : WEnv} {ρ : Nat → BitVec 64}
    (h : certcheck_mach.path_check.small_range_lit ar w lit pol want = ok (some (lo, hi)))
    (g : Wexpand.Grows ar T) (hp : PathVal (wArena T) E ρ) (hlit : LitTrue ρ lit.val pol) :
    lo.bv &&& 15#64 = 15#64 ∧ lo.bv ≤ hi.bv ∧ (hi.bv - lo.bv) &&& 15#64 = 0#64 ∧
      (want = true → lo.bv ≤ ρ w.val ∧ ρ w.val ≤ hi.bv) ∧
      (want = false → ρ w.val < lo.bv ∨ hi.bv < ρ w.val) := by
  unfold certcheck_mach.path_check.small_range_lit at h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none => simp at h
  | some p =>
    obtain ⟨x, span⟩ := p
    dsimp only at h
    obtain ⟨cc0, kn, hln0, hkn⟩ := lit_vs_imm_spec ho
    obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
    cases n <;> try simp at h
    · rename_i a b
      by_cases haw : a = w
      · subst haw; rw [if_pos rfl] at h
        obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
        cases o1 with
        | none => simp at h
        | some v =>
          obtain ⟨lo0, hlo0, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨i, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
          split at h
          · rename_i hlt
            obtain ⟨i1, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
            split at h
            · rename_i hsp
              obtain ⟨i2, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
              split at h
              · exact (Option.some_ne_none _ (Result.ok_injective h).symm).elim
              · obtain ⟨hi0, hhi0, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
                cases n1 <;> try simp at h
                rename_i cc s1 s2
                rw [hln0] at hn1; cases Result.ok_injective hn1
                have hlo_tag : lo0.bv &&& 15#64 = 15#64 := by
                  have ei : i = lo0 &&& 15#u64 := by simp only [lift] at hi1; exact (Result.ok_injective hi1).symm
                  have hv : i.val = 15 := hlt
                  rw [ei] at hv; exact BitVec.eq_of_toNat_eq hv
                have hsp_tag : span.bv &&& 15#64 = 0#64 := by
                  have ei : i1 = span &&& 15#u64 := by simp only [lift] at hi2; exact (Result.ok_injective hi2).symm
                  have hv : i1.val = 0 := hsp
                  rw [ei] at hv; exact BitVec.eq_of_toNat_eq hv
                have hhi_val : hi0.val = lo0.val + span.val := by
                  have e := UScalar.add_equiv lo0 span; rw [hhi0] at e; exact e.2.1
                have hsub : ρ x.val = ρ a.val - lo0.bv := by
                  have hadd := hp.add x.val a b (Wexpand.word_node (BeamcProofs.CertCheck.ArenaOk.get_ok hn) g rfl)
                  change ρ x.val = ρ a.val + ρ b.val at hadd
                  have hbv : ρ b.val = v.bv := imm_word_of hp g ho1
                  have hlo_bv : lo0.bv = 0#64 - v.bv := by
                    simp only [lift, core.num.U64.wrapping_sub] at hlo0
                    have := congrArg UScalar.bv (Result.ok_injective hlo0)
                    simpa using this.symm
                  rw [hadd, hbv, hlo_bv]; bv_omega
                exact small_range_tail g hp hlit hln0 hkn hsub hlo_tag hsp_tag hhi_val h
            · exact (Option.some_ne_none _ (Result.ok_injective h).symm).elim
          · exact (Option.some_ne_none _ (Result.ok_injective h).symm).elim
      · rw [if_neg haw] at h
        by_cases hbw : b = w
        · subst hbw; rw [if_pos rfl] at h
          obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
          cases o1 with
          | none => simp at h
          | some v =>
            obtain ⟨lo0, hlo0, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨i, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
            split at h
            · rename_i hlt
              obtain ⟨i1, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
              split at h
              · rename_i hsp
                obtain ⟨i2, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
                split at h
                · exact (Option.some_ne_none _ (Result.ok_injective h).symm).elim
                · obtain ⟨hi0, hhi0, h⟩ := (bind_eq_ok _ _ _).mp h
                  obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
                  cases n1 <;> try simp at h
                  rename_i cc s1 s2
                  rw [hln0] at hn1; cases Result.ok_injective hn1
                  have hlo_tag : lo0.bv &&& 15#64 = 15#64 := by
                    have ei : i = lo0 &&& 15#u64 := by simp only [lift] at hi1; exact (Result.ok_injective hi1).symm
                    have hv : i.val = 15 := hlt
                    rw [ei] at hv; exact BitVec.eq_of_toNat_eq hv
                  have hsp_tag : span.bv &&& 15#64 = 0#64 := by
                    have ei : i1 = span &&& 15#u64 := by simp only [lift] at hi2; exact (Result.ok_injective hi2).symm
                    have hv : i1.val = 0 := hsp
                    rw [ei] at hv; exact BitVec.eq_of_toNat_eq hv
                  have hhi_val : hi0.val = lo0.val + span.val := by
                    have e := UScalar.add_equiv lo0 span; rw [hhi0] at e; exact e.2.1
                  have hsub : ρ x.val = ρ b.val - lo0.bv := by
                    have hadd := hp.add x.val a b (Wexpand.word_node (BeamcProofs.CertCheck.ArenaOk.get_ok hn) g rfl)
                    change ρ x.val = ρ a.val + ρ b.val at hadd
                    have hav : ρ a.val = v.bv := imm_word_of hp g ho1
                    have hlo_bv : lo0.bv = 0#64 - v.bv := by
                      simp only [lift, core.num.U64.wrapping_sub] at hlo0
                      have := congrArg UScalar.bv (Result.ok_injective hlo0)
                      simpa using this.symm
                    rw [hadd, hav, hlo_bv]; bv_omega
                  exact small_range_tail g hp hlit hln0 hkn hsub hlo_tag hsp_tag hhi_val h
              · exact (Option.some_ne_none _ (Result.ok_injective h).symm).elim
            · exact (Option.some_ne_none _ (Result.ok_injective h).symm).elim
        · rw [if_neg hbw] at h; simp at h
    · rename_i a b
      by_cases haw : a = w
      · subst haw; rw [if_pos rfl] at h
        obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
        cases o1 with
        | none => simp at h
        | some lo0 =>
          obtain ⟨i, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
          split at h
          · rename_i hlt
            obtain ⟨i1, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
            split at h
            · rename_i hsp
              obtain ⟨i2, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
              split at h
              · exact (Option.some_ne_none _ (Result.ok_injective h).symm).elim
              · obtain ⟨hi0, hhi0, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
                cases n1 <;> try simp at h
                rename_i cc s1 s2
                rw [hln0] at hn1; cases Result.ok_injective hn1
                have hlo_tag : lo0.bv &&& 15#64 = 15#64 := by
                  have ei : i = lo0 &&& 15#u64 := by simp only [lift] at hi1; exact (Result.ok_injective hi1).symm
                  have hv : i.val = 15 := hlt
                  rw [ei] at hv; exact BitVec.eq_of_toNat_eq hv
                have hsp_tag : span.bv &&& 15#64 = 0#64 := by
                  have ei : i1 = span &&& 15#u64 := by simp only [lift] at hi2; exact (Result.ok_injective hi2).symm
                  have hv : i1.val = 0 := hsp
                  rw [ei] at hv; exact BitVec.eq_of_toNat_eq hv
                have hhi_val : hi0.val = lo0.val + span.val := by
                  have e := UScalar.add_equiv lo0 span; rw [hhi0] at e; exact e.2.1
                have hsub : ρ x.val = ρ a.val - lo0.bv := by
                  have hs := hp.sub x.val a b (Wexpand.word_node (BeamcProofs.CertCheck.ArenaOk.get_ok hn) g rfl)
                  change ρ x.val = ρ a.val - ρ b.val at hs
                  have hbv : ρ b.val = lo0.bv := imm_word_of hp g ho1
                  rw [hs, hbv]
                exact small_range_tail g hp hlit hln0 hkn hsub hlo_tag hsp_tag hhi_val h
            · exact (Option.some_ne_none _ (Result.ok_injective h).symm).elim
          · exact (Option.some_ne_none _ (Result.ok_injective h).symm).elim
      · rw [if_neg haw] at h; simp at h

/-- `exact_eq_range_excl`: `lit` constrains `w` to a small-int range excluding `c` (or outside it including `c`). -/
theorem exact_eq_range_excl_ne {ar T : BeamcCore.Opt.ssa_sym.sym.Arena} {w lit : Std.U32}
    {c : Std.U64} {pol : Bool} {E : WEnv} {ρ : Nat → BitVec 64}
    (h : certcheck_mach.path_check.exact_eq_range_excl ar w c lit pol = ok true)
    (g : Wexpand.Grows ar T) (hp : PathVal (wArena T) E ρ) (hlit : LitTrue ρ lit.val pol) :
    ρ w.val ≠ c.bv := by
  unfold certcheck_mach.path_check.exact_eq_range_excl at h
  have htrue : ∀ {lo hi : Std.U64},
      certcheck_mach.path_check.small_range_lit ar w lit pol true = ok (some (lo, hi)) →
      (if c < lo then ok true else if c > hi then ok true else ok false) = ok true →
      ρ w.val ≠ c.bv := by
    intro lo hi ho1 hbr
    have ⟨_, _, _, hin, _⟩ := small_range_lit_spec ho1 g hp hlit
    have ⟨hlo, hhi⟩ := hin rfl
    by_cases h1 : c < lo
    · intro heq; rw [heq] at hlo
      have : c.val < lo.val := h1
      have : lo.val ≤ c.val := hlo
      omega
    · rw [if_neg h1] at hbr
      by_cases h2 : c > hi
      · intro heq; rw [heq] at hhi
        have : hi.val < c.val := h2
        have : c.val ≤ hi.val := hhi
        omega
      · rw [if_neg h2] at hbr
        exact (Bool.false_ne_true (Result.ok_injective hbr)).elim
  have htrue_opt : ∀ {o1 : Option (Std.U64 × Std.U64)},
      certcheck_mach.path_check.small_range_lit ar w lit pol true = ok o1 →
      (match o1 with
       | none => ok false
       | some p => let (lo, hi) := p; if c < lo then ok true else if c > hi then ok true else ok false) = ok true →
      ρ w.val ≠ c.bv := by
    intro o1 ho1 hbr
    cases o1 with
    | none => exact (Bool.false_ne_true (Result.ok_injective hbr)).elim
    | some p => obtain ⟨lo, hi⟩ := p; exact htrue ho1 hbr
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none =>
    dsimp only at h
    obtain ⟨o1, ho1, hbr⟩ := (bind_eq_ok _ _ _).mp h
    exact htrue_opt ho1 hbr
  | some p =>
    obtain ⟨lo, hi⟩ := p
    dsimp only at h
    by_cases h1 : lo.val ≤ c.val
    · by_cases h2 : c.val ≤ hi.val
      · have ⟨_, _, _, _, hout⟩ := small_range_lit_spec ho g hp hlit
        have hdisj := hout rfl
        intro heq; rw [heq] at hdisj
        rcases hdisj with hl | hr
        · have : c.val < lo.val := hl; omega
        · have : hi.val < c.val := hr; omega
      · simp [h1, h2] at h
        obtain ⟨o1, ho1, hbr⟩ := (bind_eq_ok _ _ _).mp h
        cases o1 with
        | none => exact (Bool.false_ne_true (Result.ok_injective hbr)).elim
        | some p1 =>
          obtain ⟨lo1, hi1⟩ := p1
          have ⟨_, _, _, hin, _⟩ := small_range_lit_spec ho1 g hp hlit
          have ⟨hl1, hh1⟩ := hin rfl
          by_cases ha : c.val < lo1.val
          · intro heq; rw [heq] at hl1; have : lo1.val ≤ c.val := hl1; omega
          · by_cases hb : hi1.val < c.val
            · intro heq; rw [heq] at hh1; have : c.val ≤ hi1.val := hh1; omega
            · simp [ha, hb] at hbr
    · simp [h1] at h
      obtain ⟨o1, ho1, hbr⟩ := (bind_eq_ok _ _ _).mp h
      cases o1 with
      | none => exact (Bool.false_ne_true (Result.ok_injective hbr)).elim
      | some p1 =>
        obtain ⟨lo1, hi1⟩ := p1
        have ⟨_, _, _, hin, _⟩ := small_range_lit_spec ho1 g hp hlit
        have ⟨hl1, hh1⟩ := hin rfl
        by_cases ha : c.val < lo1.val
        · intro heq; rw [heq] at hl1; have : lo1.val ≤ c.val := hl1; omega
        · by_cases hb : hi1.val < c.val
          · intro heq; rw [heq] at hh1; have : c.val ≤ hi1.val := hh1; omega
          · simp [ha, hb] at hbr

set_option maxHeartbeats 800000 in
theorem exact_eq_imm_decides {ar ar' T : BeamcCore.Opt.ssa_sym.sym.Arena} {op : Std.U16}
    {wa wb lit : Std.U32} {pol holds : Bool} {E : WEnv} {ρ : Nat → BitVec 64}
    (h : certcheck_mach.path_check.exact_eq_imm_rule ar op wa wb lit pol holds = ok (true, ar'))
    (hov : T.overflow = false) (g : Wexpand.Grows ar' T) (hp : PathVal (wArena T) E ρ)
    (hlit : LitTrue ρ lit.val pol) (names : List String) :
    CmpOp op wb ∧ ∀ va vb, FullRepr E.view (ρ wa.val) va → FullRepr E.view (ρ wb.val) vb →
      Decides names op va vb holds := by
  have g0 : Wexpand.Grows ar T :=
    (grows_of_gtw (g := fun x => x.2) gtw_exact_eq_imm_rule h).trans g
  unfold certcheck_mach.path_check.exact_eq_imm_rule at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i, hi, h⟩ := h
  have hiv : i.val = 201 := by rw [add16_val hi, opCmp_val]; rfl
  -- Shared epilogue for all four `(op = 200 | 201) × (imm_a | imm_b)` branches.
  have finish : ∀ {want_eq imm_a imm_b : Bool} {ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {b : Bool},
      (op.val = 200 ∧ want_eq = holds ∨ op.val = 201 ∧ want_eq = !holds) →
      (imm_a = true → ρ wa.val &&& 3#64 = 3#64) →
      ((wb != ssa_sym.sym.NONE) = true → imm_b = true → ρ wb.val &&& 3#64 = 3#64) →
      (imm_a = true ∨ imm_b = true) →
      certcheck_mach.path_check.lit_says ar lit pol 0#u8 wa wb want_eq = ok (b, ar1) →
      (if b = true then ok (true, ar1)
       else if want_eq = true then ok (false, ar1)
       else if (wb != ssa_sym.sym.NONE) = true then
         if imm_b = true then do
           let o ← ssa_sym.sym.Arena.imm_of ar1 wb
           match o with
           | none => ok (false, ar1)
           | some v =>
             let b1 ← certcheck_mach.path_check.exact_eq_tag_excl ar1 wa v lit pol
             if b1 = true then ok (true, ar1)
             else
               let b2 ← certcheck_mach.path_check.exact_eq_range_excl ar1 wa v lit pol
               if b2 = true then ok (true, ar1) else ok (false, ar1)
         else do
           let o ← ssa_sym.sym.Arena.imm_of ar1 wa
           match o with
           | none => ok (false, ar1)
           | some v =>
             let b1 ← certcheck_mach.path_check.exact_eq_tag_excl ar1 wb v lit pol
             if b1 = true then ok (true, ar1)
             else
               let b2 ← certcheck_mach.path_check.exact_eq_range_excl ar1 wb v lit pol
               if b2 = true then ok (true, ar1) else ok (false, ar1)
       else ok (false, ar1)) = ok (true, ar') →
      CmpOp op wb ∧ ∀ va vb, FullRepr E.view (ρ wa.val) va → FullRepr E.view (ρ wb.val) vb →
        Decides names op va vb holds := by
    intro want_eq imm_a imm_b ar1 b hop ha hb himm hls htail
    have h_ar1 : ar1 = ar' := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at htail
        cases want_eq
        · simp only [Bool.false_eq_true, ↓reduceIte] at htail
          split at htail
          · split at htail
            · obtain ⟨o, -, htail⟩ := (bind_eq_ok _ _ _).mp htail
              cases o with
              | none => simp at htail
              | some v =>
                dsimp only at htail
                obtain ⟨b1, -, htail⟩ := (bind_eq_ok _ _ _).mp htail
                cases b1
                · simp only [Bool.false_eq_true, ↓reduceIte] at htail
                  obtain ⟨b2, -, htail⟩ := (bind_eq_ok _ _ _).mp htail
                  cases b2
                  · simp at htail
                  · simp only [↓reduceIte, Result.ok.injEq, Prod.mk.injEq, true_and] at htail; exact htail
                · simp only [↓reduceIte, Result.ok.injEq, Prod.mk.injEq, true_and] at htail; exact htail
            · obtain ⟨o, -, htail⟩ := (bind_eq_ok _ _ _).mp htail
              cases o with
              | none => simp at htail
              | some v =>
                dsimp only at htail
                obtain ⟨b1, -, htail⟩ := (bind_eq_ok _ _ _).mp htail
                cases b1
                · simp only [Bool.false_eq_true, ↓reduceIte] at htail
                  obtain ⟨b2, -, htail⟩ := (bind_eq_ok _ _ _).mp htail
                  cases b2
                  · simp at htail
                  · simp only [↓reduceIte, Result.ok.injEq, Prod.mk.injEq, true_and] at htail; exact htail
                · simp only [↓reduceIte, Result.ok.injEq, Prod.mk.injEq, true_and] at htail; exact htail
          · simp at htail
        · simp at htail
      · simp only [↓reduceIte, Result.ok.injEq, Prod.mk.injEq, true_and] at htail; exact htail
    have g1 : Wexpand.Grows ar1 T := h_ar1 ▸ g
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at htail
      cases want_eq
      · simp only [Bool.false_eq_true, ↓reduceIte] at htail
        by_cases hwn : (wb != ssa_sym.sym.NONE) = true
        · rw [if_pos hwn] at htail
          have hwb : wb ≠ ssa_sym.sym.NONE := by simpa using hwn
          have hne_word : ∀ va vb, FullRepr E.view (ρ wa.val) va → FullRepr E.view (ρ wb.val) vb →
              va.exactEq vb = false := by
            intro va vb ra rb
            by_cases hib : imm_b = true
            · rw [if_pos hib] at htail
              obtain ⟨o, ho, htail⟩ := (bind_eq_ok _ _ _).mp htail
              cases o with
              | none => simp at htail
              | some v =>
                dsimp only at htail
                obtain ⟨b1, hb1, htail⟩ := (bind_eq_ok _ _ _).mp htail
                have hneq : ρ wa.val ≠ v.bv := by
                  cases b1
                  · simp only [Bool.false_eq_true, ↓reduceIte] at htail
                    obtain ⟨b2, hb2, htail⟩ := (bind_eq_ok _ _ _).mp htail
                    cases b2
                    · simp at htail
                    · exact exact_eq_range_excl_ne hb2 g1 hp hlit
                  · exact exact_eq_tag_excl_ne hb1 g1 hp hlit
                have hvb : ρ wb.val = v.bv := imm_word_of hp g1 ho
                have hneq' : ρ wa.val ≠ ρ wb.val := hvb.symm ▸ hneq
                have e2 := imm_exactEq_iff ra rb (.inr (hb hwn hib))
                cases hx : va.exactEq vb
                · rfl
                · exact absurd (e2.mp hx) hneq'
            · rw [if_neg hib] at htail
              have hia : imm_a = true := himm.resolve_right hib
              obtain ⟨o, ho, htail⟩ := (bind_eq_ok _ _ _).mp htail
              cases o with
              | none => simp at htail
              | some v =>
                dsimp only at htail
                obtain ⟨b1, hb1, htail⟩ := (bind_eq_ok _ _ _).mp htail
                have hneq : ρ wb.val ≠ v.bv := by
                  cases b1
                  · simp only [Bool.false_eq_true, ↓reduceIte] at htail
                    obtain ⟨b2, hb2, htail⟩ := (bind_eq_ok _ _ _).mp htail
                    cases b2
                    · simp at htail
                    · exact exact_eq_range_excl_ne hb2 g1 hp hlit
                  · exact exact_eq_tag_excl_ne hb1 g1 hp hlit
                have hva : ρ wa.val = v.bv := imm_word_of hp g1 ho
                have hneq' : ρ wa.val ≠ ρ wb.val := hva.symm ▸ hneq.symm
                have e2 := imm_exactEq_iff ra rb (.inl (ha hia))
                cases hx : va.exactEq vb
                · rfl
                · exact absurd (e2.mp hx) hneq'
          have hopv : op.val = 200 ∨ op.val = 201 := hop.imp (·.1) (·.1)
          refine ⟨⟨by omega, by omega, hwb⟩, fun va vb ra rb c r hcc hr => ?_⟩
          rcases hop with ⟨h200, hw⟩ | ⟨h201, hw⟩
          · rw [h200] at hcc
            simp only [BeamcProofs.SsaSym.cmpOfCode, Nat.sub_self, Option.some.injEq] at hcc
            subst hcc; simp only [FullSsa.ExtCmp.result, Option.some.injEq] at hr
            rw [← hr, hne_word va vb ra rb]; exact hw
          · rw [h201] at hcc
            have hcc' : c = FullSsa.ExtCmp.neExact := by
              change BeamcProofs.SsaSym.cmpOfCode 1 = some c at hcc
              exact (Option.some.inj hcc).symm
            subst hcc'; simp only [FullSsa.ExtCmp.result, Comparison.test, Option.some.injEq] at hr
            rw [← hr, hne_word va vb ra rb]; cases holds <;> cases hw <;> rfl
        · rw [if_neg hwn] at htail; simp at htail
      · simp at htail
    · simp only [↓reduceIte, Result.ok.injEq, Prod.mk.injEq, true_and] at htail
      subst htail
      have hwb : wb ≠ ssa_sym.sym.NONE := lit_says_ne hls
      have himm' : ρ wa.val &&& 3#64 = 3#64 ∨ ρ wb.val &&& 3#64 = 3#64 :=
        himm.elim (fun h1 => .inl (ha h1)) (fun h2 => .inr (hb (by simpa using hwb) h2))
      have hopv : op.val = 200 ∨ op.val = 201 := hop.imp (·.1) (·.1)
      refine ⟨⟨by omega, by omega, hwb⟩, fun va vb ra rb c r hcc hr => ?_⟩
      have e1 := lit_says_eq rfl hls hov g1 hp hlit
      have e2 := imm_exactEq_iff ra rb himm'
      have e : va.exactEq vb = want_eq := by
        cases want_eq
        · cases hx : va.exactEq vb
          · rfl
          · exact absurd (e2.mp hx) (by simpa using e1)
        · exact e2.mpr (by simpa using e1)
      rcases hop with ⟨h200, hw⟩ | ⟨h201, hw⟩
      · rw [h200] at hcc
        simp only [BeamcProofs.SsaSym.cmpOfCode, Nat.sub_self, Option.some.injEq] at hcc
        subst hcc; simp only [FullSsa.ExtCmp.result, Option.some.injEq] at hr
        rw [← hr, e, hw]
      · rw [h201] at hcc
        have hcc' : c = FullSsa.ExtCmp.neExact := by
          change BeamcProofs.SsaSym.cmpOfCode 1 = some c at hcc
          exact (Option.some.inj hcc).symm
        subst hcc'; simp only [FullSsa.ExtCmp.result, Comparison.test, Option.some.injEq] at hr
        rw [← hr, e, hw]; cases holds <;> rfl
  by_cases hop200 : op = ssa_sym.ssa.OP_CMP
  · rw [if_pos hop200] at h
    have hov2 : op.val = 200 := by rw [hop200, opCmp_val]
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨imm_a, hia, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨imm_b, hib, h⟩ := h
    have ha : imm_a = true → ρ wa.val &&& 3#64 = 3#64 := fun e => immediate_imm_word hp g0 (e ▸ hia)
    have hb : (wb != ssa_sym.sym.NONE) = true → imm_b = true → ρ wb.val &&& 3#64 = 3#64 := by
      intro hw e; rw [if_pos hw] at hib; exact immediate_imm_word hp g0 (e ▸ hib)
    by_cases hia' : imm_a = true
    · rw [if_pos hia'] at h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨want_eq, hwq, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨c0, hc0, h⟩ := h
      have hc0' : c0 = 0#u8 := Wexpand.cc_val hc0; subst hc0'
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨b, ar1⟩, hls, h⟩ := h
      exact finish (.inl ⟨hov2, by rw [if_pos hop200] at hwq; exact Result.ok_injective hwq.symm⟩) ha hb (.inl hia') hls h
    · rw [if_neg hia'] at h
      by_cases hib' : imm_b = true
      · rw [if_pos hib'] at h
        replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨want_eq, hwq, h⟩ := h
        replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨c0, hc0, h⟩ := h
        have hc0' : c0 = 0#u8 := Wexpand.cc_val hc0; subst hc0'
        replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨b, ar1⟩, hls, h⟩ := h
        exact finish (.inl ⟨hov2, by rw [if_pos hop200] at hwq; exact Result.ok_injective hwq.symm⟩) ha hb (.inr hib') hls h
      · rw [if_neg hib'] at h; exact absurd (Result.ok_injective h) (by simp)
  · rw [if_neg hop200] at h
    by_cases hop201 : op = i
    · rw [if_pos hop201] at h
      have hov2 : op.val = 201 := by rw [hop201, hiv]
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨imm_a, hia, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨imm_b, hib, h⟩ := h
      have ha : imm_a = true → ρ wa.val &&& 3#64 = 3#64 := fun e => immediate_imm_word hp g0 (e ▸ hia)
      have hb : (wb != ssa_sym.sym.NONE) = true → imm_b = true → ρ wb.val &&& 3#64 = 3#64 := by
        intro hw e; rw [if_pos hw] at hib; exact immediate_imm_word hp g0 (e ▸ hib)
      by_cases hia' : imm_a = true
      · rw [if_pos hia'] at h
        replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨want_eq, hwq, h⟩ := h
        replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨c0, hc0, h⟩ := h
        have hc0' : c0 = 0#u8 := Wexpand.cc_val hc0; subst hc0'
        replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨b, ar1⟩, hls, h⟩ := h
        exact finish (.inr ⟨hov2, by rw [if_neg hop200] at hwq; cases holds <;> exact Result.ok_injective hwq.symm⟩) ha hb (.inl hia') hls h
      · rw [if_neg hia'] at h
        by_cases hib' : imm_b = true
        · rw [if_pos hib'] at h
          replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨want_eq, hwq, h⟩ := h
          replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨c0, hc0, h⟩ := h
          have hc0' : c0 = 0#u8 := Wexpand.cc_val hc0; subst hc0'
          replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨b, ar1⟩, hls, h⟩ := h
          exact finish (.inr ⟨hov2, by rw [if_neg hop200] at hwq; cases holds <;> exact Result.ok_injective hwq.symm⟩) ha hb (.inr hib') hls h
        · rw [if_neg hib'] at h; exact absurd (Result.ok_injective h) (by simp)
    · rw [if_neg hop201] at h; exact absurd (Result.ok_injective h) (by simp)

/-! ## `term_order_rule` -/

theorem term_order_decides {ar ar' T : BeamcCore.Opt.ssa_sym.sym.Arena} {pre : certcheck_word.Lits}
    {op : Std.U16} {wa wb lit : Std.U32} {pol holds : Bool} {E : WEnv} {ρ : Nat → BitVec 64}
    (h : certcheck_mach.path_check.term_order_rule ar pre op wa wb lit pol holds = ok (true, ar'))
    (hwa0 : wa ≠ ssa_sym.sym.NONE)
    (hov : T.overflow = false) (g : Wexpand.Grows ar' T) (hp : PathVal (wArena T) E ρ)
    (hpre : LitsTrue ρ pre) (hlit : LitTrue ρ lit.val pol) (names : List String) :
    CmpOp op wb ∧ ∀ va vb, FullRepr E.view (ρ wa.val) va → FullRepr E.view (ρ wb.val) vb →
      Decides names op va vb holds := by
  obtain ⟨hwbn, ar3, ar4, h', hcase, hs1, hs2, hls⟩ := term_order_spec h
  have g5 : Wexpand.Grows ar4 ar' := grows_of_gtw (g := fun x => x.2) gtw_lit_says hls
  have g4 := Wexpand.is_small_grows hs2
  have hopv : op.val = 204 ∨ op.val = 205 := hcase.imp (·.1) (·.1)
  refine ⟨⟨by omega, by omega, hwbn⟩, ?_⟩
  intro va vb ra rb
  have ta := ((Wexpand.is_small_sound hp hov hs1).2 rfl (g4.trans (g5.trans g)) hwa0 hpre).1
  have tb := ((Wexpand.is_small_sound hp hov hs2).2 rfl (g5.trans g) hwbn hpre).1
  obtain ⟨x, rfl, fx⟩ := Wexpand.fullRepr_tag15 ra (Wexpand.tag15_toNat ta)
  obtain ⟨y, rfl, fy⟩ := Wexpand.fullRepr_tag15 rb (Wexpand.tag15_toNat tb)
  have hcmp := lit_says_lt (c := 2#u8) rfl hls hov g hp hlit
  rw [Wexpand.fullRepr_int_small ra fx, Wexpand.fullRepr_int_small rb fy, rule_term_order fx fy] at hcmp
  intro c r hcc hr
  have ev : BeamcProofs.SsaSym.evalOpX names op.val (.int x) (some (.int y)) = some (.bool r) := by
    unfold BeamcProofs.SsaSym.evalOpX
    rw [opRow_mid (by omega)]
    dsimp only
    unfold BeamcProofs.SsaSym.extEval
    rw [if_neg (by omega), if_pos (by omega)]
    simp only [hcc, hr, Option.map_some]
  rcases hcase with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · rw [e, (evalOpX_term_order names x y).1] at ev
    simp only [Option.some.injEq, FullVal.bool.injEq] at ev
    rw [← ev, hcmp]
  · rw [e, (evalOpX_term_order names x y).2] at ev
    simp only [Option.some.injEq, FullVal.bool.injEq] at ev
    rw [← ev, hcmp, Bool.not_not]

/-! ## `term_cmp_rule` -/

theorem opq_vals : (certcheck_mach.OPQ_TERM_CMP : Std.U32).val = opqTermCmp ∧
    (certcheck_mach.TERM_CMP_EPOCHS : Std.U32).val = termCmpEpochs ∧
    (certcheck_mach.TERM_CMP_WRITES : Std.U32).val = termCmpWrites :=
  ⟨BeamcProofs.RouteB.E2.TermCmp.opqTermCmp_eq.symm,
   BeamcProofs.RouteB.E2.TermCmp.termCmpEpochs_eq.symm,
   BeamcProofs.RouteB.E2.TermCmp.termCmpWrites_eq.symm⟩

theorem umul32_val {x y z : Std.U32} (h : x * y = ok z) : z.val = x.val * y.val := by
  have e := UScalar.mul_equiv x y
  rw [show UScalar.mul x y = x * y from rfl, h] at e
  first | exact e.2.1 | (simp at e; exact e.2.1)

theorem usub32_val {x y z : Std.U32} (h : x - y = ok z) : y.val ≤ x.val ∧ z.val = x.val - y.val := by
  have e := UScalar.sub_equiv x y
  rw [h] at e
  exact ⟨e.1, by have := e.2.1; omega⟩

theorem udiv32_val {x y z : Std.U32} (hy : y.val ≠ 0) (h : x / y = ok z) : z.val = x.val / y.val := by
  obtain ⟨z', hz', hv⟩ := UScalar.div_spec x hy
  rw [hz'] at h
  rw [← Result.ok_injective h, hv]

theorem urem32_val {x y z : Std.U32} (hy : y.val ≠ 0) (h : x % y = ok z) : z.val = x.val % y.val := by
  have e : x % y = UScalar.rem x y := rfl
  rw [e] at h
  unfold UScalar.rem at h
  have hy' : (y.val != 0) = true := by simpa using hy
  rw [if_pos hy'] at h
  rw [← Result.ok_injective h]
  show (x.bv % y.bv).toNat = _
  exact BitVec.toNat_umod ..

/-- **`term_cmp_of`**: a resolved comparison node, with its flag, epoch and write count. -/
theorem term_cmp_of_spec {n : BeamcCore.Opt.ssa_sym.sym.Node} {x a b y z : Std.U32}
    (h : certcheck_word.term_cmp_of n = ok (some (x, a, b, y, z))) :
    ∃ k : Std.U32, n = .Opaque k a b ∧ k.val = termCmpCode y.val z.val x.val ∧ x.val < 2 ∧
      y.val < termCmpEpochs ∧ z.val < termCmpWrites := by
  unfold certcheck_word.term_cmp_of at h
  cases n <;> try (simp at h)
  case Opaque k a0 b0 =>
    split at h
    · replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i, hi, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i1, hi1, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i2, hi2, h⟩ := h
      split at h
      · rename_i hlt
        replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨y0, hy0, h⟩ := h
        replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i3, hi3, h⟩ := h
        replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i4, hi4, h⟩ := h
        replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i5, hi5, h⟩ := h
        have h' := Result.ok_injective h
        simp only [Option.some.injEq, Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h'
        obtain ⟨ev, ee, ew⟩ := opq_vals
        have two : (2#u32 : Std.U32).val = 2 := rfl
        have wn : (certcheck_mach.TERM_CMP_WRITES : Std.U32).val ≠ 0 := by
          rw [ew]; decide
        obtain ⟨hge, e0⟩ := usub32_val hi
        have e1 := umul32_val hi1
        have e2 := umul32_val hi2
        have e3 := udiv32_val (by rw [two]; decide) hy0
        have e4 := urem32_val (by rw [two]; decide) hi3
        have e5 := udiv32_val wn hi4
        have e6 := urem32_val wn hi5
        have hlt' : i.val < i2.val := (UScalar.lt_equiv _ _).mp hlt
        rw [ev] at hge e0
        rw [ee, two] at e1
        rw [e1, ew] at e2
        rw [two] at e3 e4
        rw [ew] at e5 e6
        refine ⟨k, rfl, ?_, ?_, ?_, ?_⟩ <;>
          simp only [termCmpCode, termCmpWrites, termCmpEpochs, opqTermCmp] at * <;> omega
      · simp at h
    · simp at h

/-- A comparison node is no read leaf. -/
theorem decodeLeaf_termCmp {k a b : Std.U32} (hk : opqTermCmp ≤ k.val) :
    decodeLeaf (.Opaque k a b) = none := by
  simp only [opqTermCmp] at hk
  simp only [decodeLeaf]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem termCmpCode_ge {e n x : Nat} : opqTermCmp ≤ termCmpCode e n x := by
  unfold termCmpCode; omega

/-- The comparison's `exact` flag, as the runtime's. -/
theorem cmpExact_code {o : Nat} {c : FullSsa.ExtCmp} (hc : BeamcProofs.SsaSym.cmpOfCode o = some c) :
    cmpExact c = decide (o ≤ 1) := by
  rcases o with _ | _ | _ | _ | _ | _ | o <;>
    simp [BeamcProofs.SsaSym.cmpOfCode] at hc <;> subst hc <;> rfl

theorem opt_ne_zero {o : Option Std.U64}
    (h : core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64) o (some 0#u64)
        = ok false) : o = some 0#u64 := Wexpand.opt_ne_false_u64 h

set_option maxHeartbeats 2000000 in
theorem term_cmp_decides {ar ar' T : BeamcCore.Opt.ssa_sym.sym.Arena} {op : Std.U16}
    {wa wb lit : Std.U32} {pol holds : Bool} {floor ep : Std.U32} {E : WEnv} {ρ : Nat → BitVec 64}
    (h : certcheck_mach.path_check.term_cmp_rule ar op wa wb lit pol holds floor ep = ok (true, ar'))
    (hov : T.overflow = false) (g : Wexpand.Grows ar' T) (hp : PathVal (wArena T) E ρ)
    (hlit : LitTrue ρ lit.val pol) {names : List String} {ps : certcheck_mach.path_check.P}
    (inEp : EpochLit ps ep lit) (run : TermCmpRun names ps floor ep T E ρ) :
    CmpOp op wb ∧ ∀ va vb, FullRepr E.view (ρ wa.val) va → FullRepr E.view (ρ wb.val) vb →
      Decides names op va vb holds := by
  have g0 : Wexpand.Grows ar T :=
    (grows_of_gtw (g := fun x => x.2) gtw_term_cmp_rule h).trans g
  unfold certcheck_mach.path_check.term_cmp_rule at h
  split at h
  · ok_inj h; exact h.1.elim
  rename_i hlo
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i, hi, h⟩ := h
  split at h
  · ok_inj h; exact h.1.elim
  rename_i hhi
  split at h
  · ok_inj h; exact h.1.elim
  rename_i hwbn
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨c, hc, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨ex, hex, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨n, hn, h⟩ := h
  have hiv : i.val = 205 := by rw [add16_val hi, opCmp_val]; rfl
  have lo : 200 ≤ op.val := by
    have := mt (UScalar.lt_equiv _ _).mpr hlo; rw [opCmp_val] at this; omega
  have hi6 : op.val < 206 := by
    have := mt (UScalar.lt_equiv _ _).mpr hhi; omega
  have hcv : c.val = op.val - 200 := by rw [sub16_val hc, opCmp_val]
  have hexv : ex.val = if op.val - 200 ≤ 1 then 1 else 0 := by
    rw [← hcv]
    split at hex
    · rename_i hle
      have hle' : c.val ≤ 1 := (UScalar.le_equiv _ _).mp hle
      rw [if_pos hle', ← Result.ok_injective hex]; rfl
    · rename_i hle
      have hle' : ¬ c.val ≤ 1 := fun e => hle ((UScalar.le_equiv _ _).mpr e)
      rw [if_neg hle', ← Result.ok_injective hex]; rfl
  cases n <;> try (simp at h; done)
  case SetCC cc p q =>
    dsimp only at h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨n1, hn1, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨o, ho, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨shape, hsh, h⟩ := h
    split at h
    swap
    · ok_inj h; exact h.1.elim
    rename_i hshape
    subst hshape
    cases o with
    | none => simp at hsh
    | some t =>
    obtain ⟨x, a, b, y, z⟩ := t
    first | simp only [uncurry_apply_pair] at hsh | dsimp only at hsh | skip
    split at hsh
    swap
    · simp at hsh
    rename_i hx
    split at hsh
    swap
    · simp at hsh
    rename_i ha
    split at hsh
    swap
    · simp at hsh
    rename_i hb
    split at hsh
    swap
    · simp at hsh
    rename_i hfl
    have hyep : y ≤ ep := of_decide_eq_true (Result.ok_injective hsh)
    subst hx ha hb
    obtain ⟨k, hkn, hk, hx2, hy2, hz2⟩ := term_cmp_of_spec ho
    rw [hkn] at hn1
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨o1, ho1, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨bz, hbz, h⟩ := h
    split at h
    · ok_inj h; exact h.1.elim
    rename_i hbz0
    have hbf : bz = false := by simpa using hbz0
    subst hbf
    have hq : ρ q.val = 0#64 := by
      rw [opt_ne_zero hbz] at ho1
      rw [imm_word_of hp g0 ho1]; rfl
    have hpn := Wexpand.word_node (BeamcProofs.CertCheck.ArenaOk.get_ok hn1) g0
      (decodeLeaf_termCmp (a := a) (b := b) (hk ▸ termCmpCode_ge))
    have hln := Wexpand.word_node (BeamcProofs.CertCheck.ArenaOk.get_ok hn) g0 rfl
    have hr1 : BeamcProofs.CertCheck.Live.Reaches (wArena T) lit.val p.val :=
      Relation.ReflTransGen.single ⟨_, hln, rfl, p, by
        simp [ofExtracted, BeamcProofs.CertCheck.EvalStable.kidsW], rfl⟩
    refine ⟨⟨lo, hi6, hwbn⟩, ?_⟩
    intro va vb ra rb
    have row := run lit p.val k _ _ y.val z.val x.val inEp hr1 hpn hk hx2 hy2 hz2
      ((UScalar.le_equiv _ _).mp hfl) ((UScalar.le_equiv _ _).mp hyep) va vb ra rb
    intro cop r hcc hr
    have flag : decide (x.val ≠ 0) = cmpExact cop := by
      rw [cmpExact_code hcc, hexv]
      by_cases hle : op.val - 200 ≤ 1
      · simp [hle]
      · simp [hle]
    rw [flag] at row
    have dec := term_cmp_sound row hr
    -- the literal's sign test of the result word
    have eqT : ∀ {cd : Std.U8} {h' : Bool}, ssa_sym.sym.cond_code beamc_core.mach.Cond.Eq = ok cd →
        certcheck_mach.path_check.lit_says ar lit pol cd p q h' = ok (true, ar') →
        (ρ p.val == 0#64) = h' := by
      intro cd h' hcd hl
      have e := lit_says_eq hcd hl hov g hp hlit
      rw [hq] at e
      cases h'
      · exact beq_eq_false_iff_ne.mpr fun q => by have := e.mp q; cases this
      · exact beq_iff_eq.mpr (e.mpr rfl)
    have ltT : ∀ {cd : Std.U8} {h' : Bool}, ssa_sym.sym.cond_code beamc_core.mach.Cond.Lt = ok cd →
        certcheck_mach.path_check.lit_says ar lit pol cd p q h' = ok (true, ar') →
        (ρ p.val).slt 0#64 = h' := by
      intro cd h' hcd hl
      have e := lit_says_lt hcd hl hov g hp hlit
      rwa [hq] at e
    have code : ∀ {m : Nat} {k : Std.U16}, k.val = m → c = k → op.val - 200 = m := by
      intro m k hkm e; rw [← hcv, e, hkm]
    split at h
    · rename_i e4
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨cd, hcd, h⟩ := h
      rw [code (m := 4) rfl e4] at hcc
      have hcc' : FullSsa.ExtCmp.lt = cop := by simpa [BeamcProofs.SsaSym.cmpOfCode] using hcc
      subst hcc'
      rw [dec]; exact ltT hcd h
    split at h
    · rename_i e5
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨cd, hcd, h⟩ := h
      rw [code (m := 5) rfl e5] at hcc
      have hcc' : FullSsa.ExtCmp.ge = cop := by simpa [BeamcProofs.SsaSym.cmpOfCode] using hcc
      subst hcc'
      rw [dec]; simp only [termCmpDecision]; rw [ltT hcd h]; cases holds <;> simp
    split at h
    · rename_i e0
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨cd, hcd, h⟩ := h
      rw [code (m := 0) rfl e0] at hcc
      have hcc' : FullSsa.ExtCmp.eqExact = cop := by simpa [BeamcProofs.SsaSym.cmpOfCode] using hcc
      subst hcc'
      rw [dec]; exact eqT hcd h
    split at h
    · rename_i e2
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨cd, hcd, h⟩ := h
      rw [code (m := 2) rfl e2] at hcc
      have hcc' : FullSsa.ExtCmp.eq = cop := by simpa [BeamcProofs.SsaSym.cmpOfCode] using hcc
      subst hcc'
      rw [dec]; exact eqT hcd h
    · rename_i n4 n5 n0 n2
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨cd, hcd, h⟩ := h
      have ne : ∀ {m : Nat} {k : Std.U16}, k.val = m → ¬ c = k → c.val ≠ m := by
        intro m k hkm hne e; exact hne (UScalar.eq_of_val_eq (by rw [e, hkm]))
      have d4 := ne (m := 4) rfl n4
      have d5 := ne (m := 5) rfl n5
      have d0 := ne (m := 0) rfl n0
      have d2 := ne (m := 2) rfl n2
      have d13 : op.val - 200 = 1 ∨ op.val - 200 = 3 := by omega
      have e := eqT hcd h
      rcases d13 with d | d
      · rw [d] at hcc
        have hcc' : FullSsa.ExtCmp.neExact = cop := by simpa [BeamcProofs.SsaSym.cmpOfCode] using hcc
        subst hcc'
        rw [dec]; simp only [termCmpDecision]; rw [e]; cases holds <;> simp
      · rw [d] at hcc
        have hcc' : FullSsa.ExtCmp.ne = cop := by simpa [BeamcProofs.SsaSym.cmpOfCode] using hcc
        subst hcc'
        rw [dec]; simp only [termCmpDecision]; rw [e]; cases holds <;> simp

/-! ## `term_eq_fast_rule` -/

/-- `Arena::alu And x k`, against the final arena. -/
theorem and_word {ar ar1 T : BeamcCore.Opt.ssa_sym.sym.Arena} {op : beamc_core.mach.AluOp}
    {a b r : Std.U32} {E : WEnv} {ρ : Nat → BitVec 64}
    (h : ssa_sym.sym.Arena.alu ar op a b = ok (r, ar1)) (hp : PathVal (wArena T) E ρ)
    (hov : T.overflow = false) (small : T.nodes.val.length ≤ 4294967295) :
    Wexpand.Grows ar ar1 ∧ (Wexpand.Grows ar1 T →
      ρ r.val = BeamcProofs.CertCheck.AddSound.aluW op (ρ a.val) (ρ b.val)) := by
  obtain ⟨g, hv⟩ := BeamcProofs.CertCheck.AddSound.alu_sound (ρ := ρ) h
  exact ⟨g, fun hg => hv T (BeamcProofs.CertCheck.PathValBridge.SumVal.ofPathVal hp small) hg.1
    (no_ovf_back hg.2 hov)⟩

/-- A rule's `||`: the first test passed, or the second did over the arena the first left. -/
theorem or_says {m : Result (Bool × BeamcCore.Opt.ssa_sym.sym.Arena)}
    {k : BeamcCore.Opt.ssa_sym.sym.Arena → Result (Bool × BeamcCore.Opt.ssa_sym.sym.Arena)}
    {ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : (do let (b, ar1) ← m; if b = true then ok (true, ar1) else k ar1) = ok (true, ar')) :
    (∃ ar1, m = ok (true, ar1) ∧ ar1 = ar') ∨ ∃ ar1, m = ok (false, ar1) ∧ k ar1 = ok (true, ar') := by
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨b, ar1⟩, hm, h⟩ := h
  first | simp only [uncurry_apply_pair] at h | dsimp only at h | skip
  cases b
  · rw [if_neg (by simp)] at h; exact .inr ⟨ar1, hm, h⟩
  · rw [if_pos rfl] at h
    exact .inl ⟨ar1, hm, congrArg Prod.snd (Result.ok_injective h)⟩

/-- `lit_a` / `lit_b`: the operand's node is a literal-pool address. -/
theorem lit_node {ar T : BeamcCore.Opt.ssa_sym.sym.Arena} {ρ : Nat → BitVec 64}
    (g : Wexpand.Grows ar T)
    (lits : ∀ (i : Nat) (n : Std.U32), (wArena T)[i]? = some (.Literal n) → ρ i &&& 3#64 ≠ 3#64)
    {w : Std.U32} {n : BeamcCore.Opt.ssa_sym.sym.Node} (hn : ssa_sym.sym.Arena.get ar w = ok n)
    (hl : ∃ k, n = .Literal k) : ρ w.val &&& 3#64 ≠ 3#64 := by
  obtain ⟨k, rfl⟩ := hl
  exact lits _ k (Wexpand.word_node (BeamcProofs.CertCheck.ArenaOk.get_ok hn) g rfl)

set_option maxHeartbeats 3000000 in
theorem term_eq_fast_decides {ar ar' T : BeamcCore.Opt.ssa_sym.sym.Arena}
    {pre : certcheck_word.Lits} {op : Std.U16}
    {wa wb lit : Std.U32} {pol holds : Bool} {E : WEnv} {ρ : Nat → BitVec 64}
    (h : certcheck_mach.path_check.term_eq_fast_rule ar pre op wa wb lit pol holds = ok (true, ar'))
    (hov : T.overflow = false) (small : T.nodes.val.length ≤ 4294967295)
    (g : Wexpand.Grows ar' T) (hp : PathVal (wArena T) E ρ)
    (hpre : LitsTrue ρ pre)
    (hlit : LitTrue ρ lit.val pol)
    (lits : ∀ (i : Nat) (n : Std.U32), (wArena T)[i]? = some (.Literal n) → ρ i &&& 3#64 ≠ 3#64)
    {names : List String} (hnd : names.Nodup) :
    CmpOp op wb ∧ ∀ va vb, FullRepr E.view (ρ wa.val) va → FullRepr E.view (ρ wb.val) vb →
      Decides names op va vb holds := by
  unfold certcheck_mach.path_check.term_eq_fast_rule at h
  split at h
  · ok_inj h; exact h.1.elim
  rename_i hlo
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i, hi, h⟩ := h
  split at h
  · ok_inj h; exact h.1.elim
  rename_i hhi
  split at h
  · ok_inj h; exact h.1.elim
  rename_i hwbn
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨c, hc, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨eqo, heqo, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨ex, hex, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨equal, hequal, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨eq, heq, h⟩ := h
  have hiv : i.val = 203 := by rw [add16_val hi, opCmp_val]; rfl
  have lo : 200 ≤ op.val := by
    have := mt (UScalar.lt_equiv _ _).mpr hlo; rw [opCmp_val] at this; omega
  have hi4 : op.val < 204 := by
    have := mt (UScalar.lt_equiv _ _).mpr hhi; omega
  have hcv : c.val = op.val - 200 := by rw [sub16_val hc, opCmp_val]
  have heqv : eqo = decide (op.val - 200 = 0 ∨ op.val - 200 = 2) := by
    rw [← hcv]
    split at heqo
    · rename_i e; rw [← Result.ok_injective heqo, e]; rfl
    · rename_i e0
      split at heqo
      · rename_i e; rw [← Result.ok_injective heqo, e]; rfl
      · rename_i e2
        rw [← Result.ok_injective heqo]
        symm; apply decide_eq_false
        rintro (e | e)
        · exact e0 (UScalar.eq_of_val_eq e)
        · exact e2 (UScalar.eq_of_val_eq e)
  have hequal' : equal = decide (eqo = holds) := by
    split at hequal
    · rename_i e; rw [← Result.ok_injective hequal]; simp [e]
    · rename_i e; rw [← Result.ok_injective hequal]; simp [e]
  -- the value of the comparison on operands known equal, or known `=:=`-different
  have eqv : ∀ {cop}, BeamcProofs.SsaSym.cmpOfCode (op.val - 200) = some cop →
      eqWordTruth cop = some eqo := by
    intro cop hcc
    rw [heqv]
    rcases (by omega : op.val - 200 = 0 ∨ op.val - 200 = 1 ∨ op.val - 200 = 2 ∨ op.val - 200 = 3)
      with d | d | d | d <;> rw [d] at hcc ⊢ <;>
      simp only [BeamcProofs.SsaSym.cmpOfCode, Option.some.injEq] at hcc <;> subst hcc <;> rfl
  have nev : ∀ {cop}, BeamcProofs.SsaSym.cmpOfCode (op.val - 200) = some cop → op.val - 200 ≤ 1 →
      exactFalseTruth cop = some (!eqo) := by
    intro cop hcc hle
    rw [heqv]
    rcases (by omega : op.val - 200 = 0 ∨ op.val - 200 = 1) with d | d <;> rw [d] at hcc ⊢ <;>
      simp only [BeamcProofs.SsaSym.cmpOfCode, Option.some.injEq] at hcc <;> subst hcc <;> rfl
  have eq0 : ∀ {ar0 ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {p q : Std.U32} {h' : Bool},
      certcheck_mach.path_check.lit_says ar0 lit pol eq p q h' = ok (true, ar1) →
      Wexpand.Grows ar1 T → ((ρ p.val = ρ q.val) ↔ h' = true) :=
    fun hl hg => lit_says_eq heq hl hov hg hp hlit
  refine ⟨⟨by omega, by omega, hwbn⟩, ?_⟩
  intro va vb ra rb cop r hcc hr
  split at h
  · -- equal words
    rename_i he
    have hh : eqo = holds := by rw [hequal'] at he; exact of_decide_eq_true he
    have same : ρ wa.val = ρ wb.val := by
      rcases or_says h with ⟨ar1, hl, rfl⟩ | ⟨ar1, -, hl⟩
      · exact (eq0 hl g).2 rfl
      · exact ((eq0 hl g).2 rfl).symm
    rw [← same] at rb
    rw [eq_word_sound ra rb (eqv hcc) hr, hh]
  · rename_i he
    have hh : (!eqo) = holds := by
      rw [hequal'] at he
      have : eqo ≠ holds := fun e => he (decide_eq_true e)
      revert this; cases eqo <;> cases holds <;> simp
    split at h
    swap
    · -- non-exact (`==` / `/=`): two distinct immediate words (`((wa & wb) & 3) = 3` and `wa ≠ wb`)
      rename_i hexact
      have hgt1 : 1 < op.val - 200 := by
        rw [← hcv]
        split at hex
        · exact absurd (Result.ok_injective hex).symm hexact
        · rename_i hnot
          have h1 : (1#u16 : Std.U16).val = 1 := rfl
          have := mt (UScalar.le_equiv _ _).mpr hnot
          omega
      have hne_truth : nonExactFalseTruth cop = some (!eqo) := by
        rw [heqv]
        rcases (by omega : op.val - 200 = 2 ∨ op.val - 200 = 3) with d | d <;>
          rw [d] at hcc ⊢ <;>
          simp only [BeamcProofs.SsaSym.cmpOfCode, Option.some.injEq] at hcc <;>
          subst hcc <;> rfl
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨three, ar1⟩, h3, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨both_ab, ar2⟩, hab, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨tag_ab, ar3⟩, htab, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨both_ba, ar4⟩, hba, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨tag_ba, ar5⟩, htba, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨bsne, hsne, h⟩ := h
      first | simp only [uncurry_apply_pair] at h3 hab htab hba htba hsne h |
        dsimp only at h3 hab htab hba htba hsne h | skip
      split at h
      swap
      · ok_inj h; exact h.1.elim
      rename_i hb_true
      have hsne' : certcheck_mach.path_check.says_ne ar5 pre wa wb = ok true := by
        rw [hsne]; congr
      have hcase : ∃ a0 a1, Wexpand.Grows ar5 a0 ∧ Wexpand.Grows a1 T ∧
          (certcheck_mach.path_check.lit_says a0 lit pol eq tag_ab three true = ok (true, a1) ∨
           certcheck_mach.path_check.lit_says a0 lit pol eq tag_ba three true = ok (true, a1)) := by
        have gl : ∀ {a0 a1 : BeamcCore.Opt.ssa_sym.sym.Arena} {p q : Std.U32} {h' b : Bool},
            certcheck_mach.path_check.lit_says a0 lit pol eq p q h' = ok (b, a1) →
            Wexpand.Grows a0 a1 := fun hl => grows_of_gtw (g := fun x => x.2) gtw_lit_says hl
        rcases or_says h with ⟨ar6, hl, rfl⟩ | ⟨ar6, hl0, hl⟩
        · exact ⟨ar5, ar6, Wexpand.Grows.refl _, g, .inl hl⟩
        · exact ⟨ar6, ar', gl hl0, g, .inr hl⟩
      obtain ⟨a0, a1, g50, g1T, hlit_either⟩ := hcase
      have gl' : ∀ {x0 x1 : BeamcCore.Opt.ssa_sym.sym.Arena} {p q : Std.U32} {h' b : Bool},
          certcheck_mach.path_check.lit_says x0 lit pol eq p q h' = ok (b, x1) →
          Wexpand.Grows x0 x1 := fun hl => grows_of_gtw (g := fun x => x.2) gtw_lit_says hl
      have g5 : Wexpand.Grows ar5 T := by
        rcases hlit_either with hl | hl
        · exact g50.trans ((gl' hl).trans g1T)
        · exact g50.trans ((gl' hl).trans g1T)
      obtain ⟨gtba, vtba⟩ := and_word htba hp hov small
      have g4 := gtba.trans g5
      obtain ⟨gba, vba⟩ := and_word hba hp hov small
      have g3 := gba.trans g4
      obtain ⟨gtab, vtab⟩ := and_word htab hp hov small
      have g2 := gtab.trans g3
      obtain ⟨gab, vab⟩ := and_word hab hp hov small
      have g1 := gab.trans g2
      obtain ⟨-, v3⟩ := Wexpand.imm_val hp hov h3
      have e3 : ρ three.val = 3#64 := v3 g1
      have hne_w : ρ wa.val ≠ ρ wb.val := (Wexpand.says_ne_sound hp g5 hpre hsne').1
      have hi_both : (ρ wa.val &&& ρ wb.val) &&& 3#64 = 3#64 := by
        rcases hlit_either with hl | hl
        · have heq_tag := (eq0 hl g1T).2 rfl
          have hvt := vtab g3
          have hva := vab g2
          simp only [BeamcProofs.CertCheck.AddSound.aluW] at hvt hva
          rw [e3] at hvt heq_tag
          rw [← hva, ← hvt, heq_tag]
        · have heq_tag := (eq0 hl g1T).2 rfl
          have hvt := vtba g5
          have hva := vba g4
          simp only [BeamcProofs.CertCheck.AddSound.aluW] at hvt hva
          rw [e3] at hvt heq_tag
          rw [BitVec.and_comm (ρ wa.val) (ρ wb.val), ← hva, ← hvt, heq_tag]
      rw [← hh]
      exact imm_ne_sound ra rb hi_both hne_w hnd hne_truth hr
    rename_i hexact
    have hle : op.val - 200 ≤ 1 := by
      rw [← hcv]
      split at hex
      · rename_i hle; exact (UScalar.le_equiv _ _).mp hle
      · rw [← Result.ok_injective hex] at hexact; cases hexact
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨three, ar1⟩, h3, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨zero, ar2⟩, h0, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨x, ar3⟩, hx, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨tags, ar4⟩, ht, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨ta, ar5⟩, hta, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨tb, ar6⟩, htb, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨n, hn, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨lit_a, hla, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨n1, hn1, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨lit_b, hlb, h⟩ := h
    first | simp only [uncurry_apply_pair] at h3 h0 hx ht hta htb hn hla hn1 hlb h | dsimp only at h3 h0 hx ht hta htb hn hla hn1 hlb h | skip
    have la' : lit_a = true → ∃ k, n = .Literal k := by
      rintro rfl; cases n <;> simp at hla; exact ⟨_, rfl⟩
    have lb' : lit_b = true → ∃ k, n1 = .Literal k := by
      rintro rfl; cases n1 <;> simp at hlb; exact ⟨_, rfl⟩
    -- the three ways in
    have cases3 : Wexpand.Grows ar6 T ∧
        ((∃ a0 a1, certcheck_mach.path_check.lit_says a0 lit pol eq tags zero false = ok (true, a1) ∧
            Wexpand.Grows a1 T) ∨
         (lit_b = true ∧ ∃ a0 a1, certcheck_mach.path_check.lit_says a0 lit pol eq ta three true =
            ok (true, a1) ∧ Wexpand.Grows a1 T) ∨
         (lit_a = true ∧ ∃ a0 a1, certcheck_mach.path_check.lit_says a0 lit pol eq tb three true =
            ok (true, a1) ∧ Wexpand.Grows a1 T)) := by
      have gl : ∀ {a0 a1 : BeamcCore.Opt.ssa_sym.sym.Arena} {p q : Std.U32} {h' b : Bool},
          certcheck_mach.path_check.lit_says a0 lit pol eq p q h' = ok (b, a1) →
          Wexpand.Grows a0 a1 := fun hl => grows_of_gtw (g := fun x => x.2) gtw_lit_says hl
      rcases or_says h with ⟨ar7, hl, rfl⟩ | ⟨ar7, hl0, h⟩
      · exact ⟨(gl hl).trans g, .inl ⟨_, _, hl, g⟩⟩
      split at h
      · rename_i hb
        rcases or_says h with ⟨ar8, hl, rfl⟩ | ⟨ar8, hl1, h⟩
        · exact ⟨(gl hl0).trans ((gl hl).trans g), .inr (.inl ⟨hb, _, _, hl, g⟩)⟩
        split at h
        · rename_i ha
          exact ⟨(gl hl0).trans ((gl hl1).trans ((gl h).trans g)), .inr (.inr ⟨ha, _, _, h, g⟩)⟩
        · ok_inj h; exact h.1.elim
      · split at h
        · rename_i ha
          exact ⟨(gl hl0).trans ((gl h).trans g), .inr (.inr ⟨ha, _, _, h, g⟩)⟩
        · ok_inj h; exact h.1.elim
    obtain ⟨g6, three_ways⟩ := cases3
    obtain ⟨gb, vtb⟩ := and_word htb hp hov small
    have g5 := gb.trans g6
    obtain ⟨ga, vta⟩ := and_word hta hp hov small
    have g4 := ga.trans g5
    obtain ⟨gt, vtags⟩ := and_word ht hp hov small
    have g3 := gt.trans g4
    obtain ⟨gx, vx⟩ := and_word hx hp hov small
    have g2 := gx.trans g3
    obtain ⟨gz, vz⟩ := Wexpand.imm_val hp hov h0
    have g1 := gz.trans g2
    obtain ⟨-, v3⟩ := Wexpand.imm_val hp hov h3
    have e3 : ρ three.val = 3#64 := v3 g1
    have e0 : ρ zero.val = 0#64 := vz g2
    have ex := vx g3
    have etags := vtags g4
    have eta := vta g5
    have etb := vtb g6
    simp only [BeamcProofs.CertCheck.AddSound.aluW] at ex etags eta etb
    rw [ex, e3] at etags
    rw [e3] at eta etb
    rw [← hh]
    rcases three_ways with ⟨_, _, hl, hg⟩ | ⟨hb, _, _, hl, hg⟩ | ⟨ha, _, _, hl, hg⟩
    · have ne : (ρ wa.val ^^^ ρ wb.val) &&& 3#64 ≠ 0#64 := by
        intro e
        have := (eq0 hl hg).1 (by rw [etags, e0, e])
        cases this
      exact tags_ne_sound ra rb ne (nev hcc hle) hr
    · have imm : ρ wa.val &&& 3#64 = 3#64 := by
        rw [← eta, (eq0 hl hg).2 rfl, e3]
      exact imm_lit_sound ra rb imm (lit_node g6 lits hn1 (lb' hb)) (nev hcc hle) hr
    · have imm : ρ wb.val &&& 3#64 = 3#64 := by
        rw [← etb, (eq0 hl hg).2 rfl, e3]
      exact lit_imm_sound ra rb (lit_node g6 lits hn (la' ha)) imm (nev hcc hle) hr

/-! ## The two rules -/

/-- A rule's `||` in `word_rule`, with the work counter. -/
theorem or_rule {m : Result (Bool × BeamcCore.Opt.ssa_sym.sym.Arena)}
    {k : BeamcCore.Opt.ssa_sym.sym.Arena → Result (Bool × BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64)}
    {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {w w' : Std.U64}
    (h : (do let (b, ar1) ← m; if b = true then ok (true, ar1, w) else k ar1) = ok (true, ar', w')) :
    m = ok (true, ar') ∨ ∃ ar1, m = ok (false, ar1) ∧ k ar1 = ok (true, ar', w') := by
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨b, ar1⟩, hm, h⟩ := h
  first | simp only [uncurry_apply_pair] at h | dsimp only at h | skip
  cases b
  · rw [if_neg (by simp)] at h; exact .inr ⟨ar1, hm, h⟩
  · rw [if_pos rfl] at h
    have e := congrArg (fun x => x.2.1) (Result.ok_injective h)
    dsimp only at e
    subst e
    exact .inl hm

/-- An operation code with the `Fails` bit is no comparison. -/
theorem cmpOp_fails {op : Std.U16} {wb : Std.U32} (h : CmpOp (op ||| 32768#u16) wb) : False :=
  or_hi_ne (x := op) (k := op ||| 32768#u16) (by have := h.2.1; omega) rfl

/-- **An accepted comparison rule decides the condition**: the expanded words represent the operands'
values (`opnd_repr`), on which the comparison can only give `holds`. -/
theorem cmp_cond {Side : SideT} (hwx : WexpandSoundThm Side) {f : BeamcCore.Opt.ssa.SsaFunction}
    {V : BeamcProofs.SsaSym.Env} {E : WEnv} {ρ : Nat → BitVec 64}
    {ar ar1 ar2 T : BeamcCore.Opt.ssa_sym.sym.Arena} {now : certcheck_word.Lits}
    {alive : Slice Std.U32} {cond a b wa wb ep : Std.U32} {op : Std.U16} {holds : Bool}
    {work work1 : Std.U64}
    (hget : ar.nodes.val[cond.val]? = some (.Op op a b))
    (hwa : certcheck_word.wexpand ar now alive a ep work = ok (wa, ar1, work1))
    (hb2 : (b = ssa_sym.sym.NONE ∧ ar2 = ar1 ∧ wb = ssa_sym.sym.NONE) ∨
      (b ≠ ssa_sym.sym.NONE ∧ ∃ w3, certcheck_word.wexpand ar1 now alive b ep work1 = ok (wb, ar2, w3)))
    (hwa0 : wa ≠ ssa_sym.sym.NONE) (g2 : Wexpand.Grows ar2 T)
    (hov : T.overflow = false) (hp : PathVal (wArena T) E ρ) (hep : E.epoch = ep.val)
    (vs : ValSem f V T E) (hl : LitsTrue ρ now) (hsome : (E.valNode cond.val).isSome)
    (hawf : ArenaWF T) (side : Side f V E ρ T now alive ep) (live : ∀ u ∈ alive.val, E.live u.val)
    (dec : CmpOp op wb ∧ ∀ va vb, FullRepr E.view (ρ wa.val) va → FullRepr E.view (ρ wb.val) vb →
      Decides V.names op va vb holds) : CondIs E cond.val holds := by
  obtain ⟨⟨lo, hi, hwbn⟩, dec⟩ := dec
  obtain ⟨hbne, w3, hwb⟩ := hb2.resolve_left (fun hh => hwbn hh.2.2)
  have g1 : Wexpand.Grows ar1 T := Wexpand.Grows.trans (Wexpand.wexpandFrameThm _ _ _ _ _ _ _ _ _ hwb) g2
  have g0 : Wexpand.Grows ar T := Wexpand.Grows.trans (Wexpand.wexpandFrameThm _ _ _ _ _ _ _ _ _ hwa) g1
  obtain ⟨va, vb, v, hva, hvb, he, hcv, fa, fb⟩ :=
    cond_op2 vs (prefix_get g0.1 hget) (by omega) (opSig_cmp lo (by omega)) hbne hsome
  have ra := opnd_repr hwx hov hp hep vs hl hawf side live hwa hwa0 g1 fa hva
  have rb := opnd_repr hwx hov hp hep vs hl hawf side live hwb hwbn g2 fb hvb
  obtain ⟨c, r, hcc, hr, rfl⟩ := evalOpX_cmp lo (by omega) he
  exact condIs_of hcv (by rw [dec va vb ra rb c r hcc hr])

theorem codes11 :
    ((11#u16 = 1#u16) = False) ∧ ((11#u16 = 6#u16) = False) ∧ ((11#u16 = 18#u16) = False) ∧
    ((11#u16 = 20#u16) = False) ∧ ((11#u16 = 23#u16) = False) ∧ ((11#u16 = 26#u16) = False) ∧
    ((11#u16 = 27#u16) = False) ∧ ((11#u16 = 28#u16) = False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact eq_false (by decide)

theorem codes28 :
    ((28#u16 = 1#u16) = False) ∧ ((28#u16 = 6#u16) = False) ∧ ((28#u16 = 11#u16) = False) ∧
    ((28#u16 = 18#u16) = False) ∧ ((28#u16 = 20#u16) = False) ∧ ((28#u16 = 23#u16) = False) ∧
    ((28#u16 = 26#u16) = False) ∧ ((28#u16 = 27#u16) = False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact eq_false (by decide)

set_option maxHeartbeats 2000000 in
/-- **`W_EXACT_EQ_IMM`**: `=:=` / `=/=` against an immediate word is word equality. -/
theorem rule_sound_W_EXACT_EQ_IMM {Side : SideT} (hwx : WexpandSoundThm Side) :
    RuleSoundRun Side certcheck_word.W_EXACT_EQ_IMM RunFacts := by
  intro ar ps pre cond lit holds pol ep work ar' work' f V E ρ h hov hin hp hep vs hpre hlits hlit
    hsome hll hpl hsl hawf hsP hsQ facts
  obtain ⟨c1, c6, c11, c18, c20, c23, c26, c27, c28⟩ := W_codes
  have c30 : certcheck_word.W_PRIM_BOOL = 30#u16 := by unfold certcheck_word.W_PRIM_BOOL; rfl
  obtain ⟨n1, n6, n18, n20, n23, n26, n27, n28⟩ := codes11
  rw [c11] at h
  unfold certcheck_mach.path_check.word_rule at h
  simp only [c1, c6, c11, c18, c20, c23, c26, c27, c28, c30, n1, n6, n18, n20, n23, n26, n27, n28,
    W_LIT_SAME_eq, (eq_false (by decide) : ((11#u16 : Std.U16) = 29#u16) = False),
    (eq_false (by decide) : ((11#u16 : Std.U16) = 30#u16) = False),
    ite_false, ↓reduceIte] at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨n, hn, h⟩ := h
  have hget := BeamcProofs.CertCheck.ArenaOk.get_ok hn
  cases n with
  | Op op a b =>
    simp only at h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨alv, halv, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨now, hnow, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨wa, ar1, work1⟩, hwa, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨ar2, work2, wb⟩, hwb, h⟩ := h
    obtain ⟨hwa0, -, h⟩ := rule_gate h
    have hr := rule_ret h
    have g2 : Wexpand.Grows ar2 ar' := grows_of_gtw (g := fun x => x.2) gtw_exact_eq_imm_rule hr
    exact cmp_cond hwx hget hwa (second_opnd hwb) hwa0 g2 hov hp hep vs (hlits now hnow) hsome hawf
      (hsP alv halv now hnow) (alive_deref (facts.alive alv halv))
      (exact_eq_imm_decides hr hov (Wexpand.Grows.refl _) hp hlit V.names)
  | Fails op a b =>
    simp only at h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨op1, hop1, h⟩ := h
    simp only [lift] at hop1; ok_inj hop1; subst hop1
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨alv, halv, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨now, hnow, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨wa, ar1, work1⟩, hwa, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨ar2, work2, wb⟩, hwb, h⟩ := h
    obtain ⟨hwa0, -, h⟩ := rule_gate h
    exact (cmpOp_fails
      (exact_eq_imm_decides (rule_ret h) hov (Wexpand.Grows.refl _) hp hlit V.names).1).elim
  | _ => simp at h

/-- `lit_cmp_epoch` names an epoch of a comparison, or none. -/
theorem carried_epoch {b floor y ep : Std.U32} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {w w' : Std.U64}
    {body : Result (Bool × BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64)}
    (h : (if b = ssa_sym.sym.NONE then ok (false, ar, w) else if y < floor then ok (false, ar, w)
      else if y >= ep then ok (false, ar, w) else body) = ok (true, ar', w')) :
    b ≠ ssa_sym.sym.NONE ∧ floor.val ≤ y.val ∧ y.val ≤ ep.val ∧ body = ok (true, ar', w') := by
  by_cases h1 : b = ssa_sym.sym.NONE
  · rw [if_pos h1] at h; ok_inj h; exact h.1.elim
  rw [if_neg h1] at h
  by_cases h2 : y < floor
  · rw [if_pos h2] at h; ok_inj h; exact h.1.elim
  rw [if_neg h2] at h
  by_cases h3 : y >= ep
  · rw [if_pos h3] at h; ok_inj h; exact h.1.elim
  rw [if_neg h3] at h
  have e2 : ¬ y.val < floor.val := fun e => h2 ((UScalar.lt_equiv _ _).mpr e)
  have e3 : ¬ ep.val ≤ y.val := fun e => h3 ((UScalar.le_equiv _ _).mpr e)
  exact ⟨h1, by omega, by omega, h⟩

/-- **A comparison made in an earlier epoch since the last collection** (`term_cmp_carried`) decides the condition:
the operands' words are expanded over that epoch's loads, whose memory holds the epoch's view (`RunFacts.carry`). -/
theorem term_cmp_carried_cond {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {op : Std.U16} {a b cond lit ep : Std.U32} {pol holds : Bool} {work work' : Std.U64}
    {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env} {E : WEnv} {ρ : Nat → BitVec 64}
    (h : certcheck_mach.path_check.term_cmp_carried ar ps op a b lit pol holds ep work = ok (true, ar', work'))
    (hget : ar.nodes.val[cond.val]? = some (.Op op a b) ∨
      ∃ o : Std.U16, op = o ||| 32768#u16)
    (hov : ar'.overflow = false) (hin : EpochLit ps ep lit) (hp : PathVal (wArena ar') E ρ)
    (vs : ValSem f V ar' E)
    (hlits : ∀ now, certcheck_mach.path_check.lits_at ps ep = ok now → LitsTrue ρ now)
    (hlit : LitTrue ρ lit.val pol) (hsome : (E.valNode cond.val).isSome) (hawf : ArenaWF ar')
    (facts : RunFacts V ps ep ar' E ρ) : CondIs E cond.val holds := by
  unfold certcheck_mach.path_check.term_cmp_carried at h
  dsimp only at h
  obtain ⟨floor, hfl, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨y, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hb, lo, hi, h⟩ := carried_epoch h
  obtain ⟨alv, halv, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨now, hnow, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨wa, ar1, work1⟩, hwa, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨wb, ar2, work2⟩, hwb, h⟩ := (bind_eq_ok _ _ _).mp h
  first | simp only [uncurry_apply_pair] at h | dsimp only at h | skip
  by_cases ha0 : wa = ssa_sym.sym.NONE
  · rw [if_pos ha0] at h; ok_inj h; exact h.1.elim
  rw [if_neg ha0] at h
  by_cases hb0 : wb = ssa_sym.sym.NONE
  · rw [if_pos hb0] at h; ok_inj h; exact h.1.elim
  rw [if_neg hb0] at h
  obtain ⟨k, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases k
  · rw [if_neg (by simp)] at h; ok_inj h; exact h.1.elim
  rw [if_pos rfl] at h
  have hr := rule_ret h
  have g2 : Wexpand.Grows ar2 ar' := grows_of_gtw (g := fun x => x.2) gtw_term_cmp_rule hr
  have dec := term_cmp_decides hr hov (Wexpand.Grows.refl _) hp hlit hin (facts.cmp floor hfl)
  rcases hget with hget | ⟨o, rfl⟩
  · exact cmp_cond (E := { E with epoch := y.val }) Wexpand.wexpandSoundThm hget hwa (.inr ⟨hb, _, hwb⟩) ha0 g2 hov
      (pathVal_epoch hp _) rfl ⟨vs.sem, vs.typed, vs.denoteTyped⟩ (hlits now hnow) hsome hawf
      (facts.carry floor hfl y lo hi now hnow f _) (alive_deref (facts.alive alv halv)) dec
  · exact (cmpOp_fails dec.1).elim

/-- What `W_TERM_CMP`'s four tries give, against the arena they leave; or the carried comparison is taken. -/
theorem term_cmp_any {ar2 ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pre : certcheck_word.Lits}
    {op : Std.U16} {a b wa wb lit ep : Std.U32} {pol holds : Bool} {work2 work' : Std.U64}
    {V : BeamcProofs.SsaSym.Env} {ps : certcheck_mach.path_check.P} {E : WEnv} {ρ : Nat → BitVec 64}
    (h : (do
      let i ← certcheck_mach.path_check.gc_floor (alloc.vec.Vec.deref ps.gc_epochs) ep
      let (b2, ar3) ← certcheck_mach.path_check.term_cmp_rule ar2 op wa wb lit pol holds i ep
      if b2 = true then ok (true, ar3, work2)
      else do
        let (b3, ar4) ← certcheck_mach.path_check.term_order_rule ar3 pre op wa wb lit pol holds
        if b3 = true then ok (true, ar4, work2)
        else do
          let (b4, ar5) ← certcheck_mach.path_check.exact_eq_imm_rule ar4 op wa wb lit pol holds
          if b4 = true then ok (true, ar5, work2)
          else do
            let (b5, ar6) ← certcheck_mach.path_check.term_eq_fast_rule ar5 pre op wa wb lit pol holds
            if b5 = true then ok (true, ar6, work2)
            else certcheck_mach.path_check.term_cmp_carried ar6 ps op a b lit pol holds ep work2) =
        ok (true, ar', work'))
    (hwa0 : wa ≠ ssa_sym.sym.NONE) (hov : ar'.overflow = false) (hin : EpochLit ps ep lit)
    (hp : PathVal (wArena ar') E ρ) (hpre : LitsTrue ρ pre) (hlit : LitTrue ρ lit.val pol)
    (hawf : ArenaWF ar') (facts : RunFacts V ps ep ar' E ρ) :
    (Wexpand.Grows ar2 ar' ∧ CmpOp op wb ∧
      ∀ va vb, FullRepr E.view (ρ wa.val) va → FullRepr E.view (ρ wb.val) vb →
        Decides V.names op va vb holds) ∨
    ∃ ar6, Wexpand.Grows ar2 ar6 ∧
      certcheck_mach.path_check.term_cmp_carried ar6 ps op a b lit pol holds ep work2 = ok (true, ar', work') := by
  have gr := Wexpand.Grows.refl ar'
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i, hi, h⟩ := h
  rcases or_rule h with h | ⟨ar3, h3, h⟩
  · exact .inl ⟨grows_of_gtw (g := fun x => x.2) gtw_term_cmp_rule h,
      term_cmp_decides h hov gr hp hlit hin (facts.cmp i hi)⟩
  have g3 : Wexpand.Grows ar2 ar3 := grows_of_gtw (g := fun x => x.2) gtw_term_cmp_rule h3
  rcases or_rule h with h | ⟨ar4, h4, h⟩
  · exact .inl ⟨g3.trans (grows_of_gtw (g := fun x => x.2) gtw_term_order_rule h),
      term_order_decides h hwa0 hov gr hp hpre hlit V.names⟩
  have g4 : Wexpand.Grows ar3 ar4 := grows_of_gtw (g := fun x => x.2) gtw_term_order_rule h4
  rcases or_rule h with h | ⟨ar5, h5, h⟩
  · exact .inl ⟨g3.trans (g4.trans (grows_of_gtw (g := fun x => x.2) gtw_exact_eq_imm_rule h)),
      exact_eq_imm_decides h hov gr hp hlit V.names⟩
  have g5 : Wexpand.Grows ar4 ar5 := grows_of_gtw (g := fun x => x.2) gtw_exact_eq_imm_rule h5
  rcases or_rule h with h | ⟨ar6, h6, h⟩
  · exact .inl ⟨g3.trans (g4.trans (g5.trans (grows_of_gtw (g := fun x => x.2) gtw_term_eq_fast_rule h))),
      term_eq_fast_decides h hov hawf.2 gr hp hpre hlit facts.lit facts.litTuples.1⟩
  · exact .inr ⟨ar6, g3.trans (g4.trans (g5.trans (grows_of_gtw (g := fun x => x.2) gtw_term_eq_fast_rule h6))), h⟩

/-! ## `exact_eq_lit_tuple_rule` -/

/-- `lit_operand`: one operand is a `LitC` node and the other is returned. -/
theorem lit_operand_sound {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {a b litId other : Std.U32}
    (h : certcheck_mach.path_check.lit_operand ar a b = ok (some (litId, other))) :
    (ar.nodes.val[a.val]? = some (.LitC litId) ∧ other = b) ∨
    (ar.nodes.val[b.val]? = some (.LitC litId) ∧ other = a) := by
  unfold certcheck_mach.path_check.lit_operand at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨n, hn, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨n1, hn1, h⟩ := h
  have ga := BeamcProofs.CertCheck.ArenaOk.get_ok hn
  have gb := BeamcProofs.CertCheck.ArenaOk.get_ok hn1
  cases n with
  | LitC id =>
    cases n1 <;> simp at h
    all_goals
      try (rcases h with ⟨rfl, rfl⟩; exact .inl ⟨ga, rfl⟩)
      try (rcases h with ⟨rfl, rfl⟩; exact .inr ⟨gb, rfl⟩)
  | _ =>
    cases n1 <;> simp at h
    rcases h with ⟨rfl, rfl⟩
    exact .inr ⟨gb, rfl⟩

/-- `find_lit_tuple`: a hit index is in bounds and matches `litId`. -/
theorem find_lit_tuple_sound {s : Slice (Std.U32 × alloc.vec.Vec Std.U64)} {litId : Std.U32}
    {found : Std.Usize}
    (h : certcheck_mach.path_check.find_lit_tuple s litId = ok found)
    (hne : found ≠ Slice.len s) :
    ∃ (hlt : found.val < s.val.length), (s.val[found.val]).1 = litId := by
  unfold certcheck_mach.path_check.find_lit_tuple certcheck_mach.path_check.find_lit_tuple_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : Std.Usize × Std.Usize) =>
      st.1 ≠ Slice.len s → ∃ (hlt : st.1.val < s.val.length), (s.val[st.1.val]).1 = litId)
    (fun r => r ≠ Slice.len s → ∃ (hlt : r.val < s.val.length), (s.val[r.val]).1 = litId)
    ?_ ?_ _ _ (fun hc => (hc rfl).elim) h hne
  · rintro ⟨fd, li⟩ ⟨fd', li'⟩ hI hb
    unfold certcheck_mach.path_check.find_lit_tuple_loop.body at hb
    dsimp only at hb hI
    split at hb
    · replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨⟨id, _⟩, hid, hb⟩ := hb
      replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨fd1, hfd1, hb⟩ := hb
      replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨li1, -, hb⟩ := hb
      ok_inj hb; obtain ⟨rfl, -⟩ := hb
      obtain ⟨hlt, hget⟩ := BeamcProofs.CertCheck.Samples.sidx_ok hid
      split at hfd1
      · rename_i heq; obtain rfl := Result.ok_injective hfd1
        intro _
        exact ⟨hlt, by rw [← hget]; exact heq⟩
      · obtain rfl := Result.ok_injective hfd1; exact hI
    · have e := Result.ok_injective hb; cases e
  · rintro ⟨fd, li⟩ r hI hb
    unfold certcheck_mach.path_check.find_lit_tuple_loop.body at hb
    dsimp only at hb hI
    split at hb
    · replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨⟨i1, _⟩, -, hb⟩ := hb
      replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨fd1, -, hb⟩ := hb
      replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨li1, -, hb⟩ := hb
      have e := Result.ok_injective hb; cases e
    · have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e; exact hI

/-- `elems_ok_for_cmp`: non-empty slice of immediate words, none a small int when `exact = false`. -/
theorem elems_ok_for_cmp_sound {elems : Slice Std.U64} {exact : Bool}
    (h : certcheck_mach.path_check.elems_ok_for_cmp elems exact = ok true) :
    elems.val ≠ [] ∧ ∀ w ∈ elems.val,
      (w.val &&& 3 = 3) ∧ (exact = false → w.val &&& 15 ≠ 15) := by
  unfold certcheck_mach.path_check.elems_ok_for_cmp certcheck_mach.path_check.elems_ok_for_cmp_loop at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨empty, hempty, h⟩ := h
  have hne : empty = false → elems.val ≠ [] := by
    intro he hnil
    simp [core.slice.Slice.is_empty, hnil] at hempty
    rw [he] at hempty; cases hempty
  have hinv0 : (¬ empty = true → elems.val ≠ []) ∧
      (∀ j, j < (0#usize).val → ¬ empty = true → ∀ (hj : j < elems.val.length),
        (elems.val[j].val &&& 3 = 3) ∧ (exact = false → elems.val[j].val &&& 15 ≠ 15)) :=
    ⟨fun he => hne (by simpa using he), fun j hj => by simp at hj⟩
  have hres := BeamcProofs.Opt.Escape.loop_success _
    (fun (st : Bool × Std.Usize) =>
      (st.1 = true → elems.val ≠ []) ∧
      (∀ j, j < st.2.val → st.1 = true → ∀ (hj : j < elems.val.length),
        (elems.val[j].val &&& 3 = 3) ∧ (exact = false → elems.val[j].val &&& 15 ≠ 15)))
    (fun r => r = true → elems.val ≠ [] ∧
      ∀ w ∈ elems.val, (w.val &&& 3 = 3) ∧ (exact = false → w.val &&& 15 ≠ 15))
    ?_ ?_ _ _ (by simpa using hinv0) h rfl
  · exact hres
  · rintro ⟨ok1, k⟩ ⟨ok2, k1⟩ ⟨hne1, hall⟩ hb
    unfold certcheck_mach.path_check.elems_ok_for_cmp_loop.body at hb
    dsimp only at hb
    split at hb
    · rename_i hklt
      replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨ew, hew, hb⟩ := hb
      replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨bi, hbi, hb⟩ := hb
      replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨ok', hok', hb⟩ := hb
      replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨k', hk', hb⟩ := hb
      ok_inj hb; obtain ⟨rfl, rfl⟩ := hb
      have hk1v : k'.val = k.val + 1 := by
        have := UScalar.add_equiv k 1#usize; rw [hk'] at this; simp at this; omega
      obtain ⟨hkl, hget⟩ := BeamcProofs.CertCheck.Samples.sidx_ok hew
      have ⟨hok1_of, hew_ok⟩ : (ok' = true → ok1 = true) ∧
          (ok' = true → (ew.val &&& 3 = 3) ∧ (exact = false → ew.val &&& 15 ≠ 15)) := by
        cases bi
        · simp at hok'; subst hok'; simp
        · simp only [↓reduceIte] at hok'
          have himm : ew.val &&& 3 = 3 := by
            unfold certcheck_mach.path_check.is_immed_word at hbi
            replace hbi := (bind_eq_ok _ _ _).mp hbi; obtain ⟨i, hi, hbi⟩ := hbi
            simp only [lift] at hi
            have hi' := Result.ok_injective hi
            have hbi' := Result.ok_injective hbi
            simp [abi.TAG_PRIMARY_MASK, abi.TAG_PRIMARY_IMMED] at hi' hbi'
            have hiv : i.val = 3 := by
              have := congrArg (fun x : Std.U64 => x.val) hbi'; simpa using this
            have := congrArg (fun x : Std.U64 => x.val) hi'
            simpa [hiv] using this.symm
          cases exact
          · simp only [Bool.false_eq_true, ↓reduceIte] at hok'
            replace hok' := (bind_eq_ok _ _ _).mp hok'; obtain ⟨bs, hbs, hok'⟩ := hok'
            cases bs
            · simp at hok'; subst hok'
              have hnsmall : ew.val &&& 15 ≠ 15 := by
                unfold certcheck_mach.path_check.is_small_word at hbs
                replace hbs := (bind_eq_ok _ _ _).mp hbs; obtain ⟨i, hi, hbs⟩ := hbs
                simp only [lift] at hi
                have hi' := Result.ok_injective hi
                have hbs' := Result.ok_injective hbs
                simp [abi.TAG_SMALL_MASK, abi.TAG_SMALL] at hi' hbs'
                intro e
                have hiv : i.val = 15 := by
                  have := congrArg (fun x : Std.U64 => x.val) hi'; simpa [e] using this.symm
                have hi15 : i = 15#u64 := UScalar.eq_of_val_eq hiv
                rw [hi15] at hbs'; simp at hbs'
              exact ⟨id, fun _ => ⟨himm, fun _ => hnsmall⟩⟩
            · simp at hok'; subst hok'; simp
          · simp at hok'; subst hok'
            exact ⟨id, fun _ => ⟨himm, fun h => by cases h⟩⟩
      refine ⟨fun h => hne1 (hok1_of h), fun j hj hok hjlt => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by show j < k.val + 1; rw [← hk1v]; exact hj)) with hlt | hje
      · exact hall j hlt (hok1_of hok) hjlt
      · subst hje; rw [← hget]; exact hew_ok hok
    · have e := Result.ok_injective hb; cases e
  · rintro ⟨ok1, k⟩ r ⟨hne1, hall⟩ hb
    unfold certcheck_mach.path_check.elems_ok_for_cmp_loop.body at hb
    dsimp only at hb
    split at hb
    · replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
      replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
      replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
      replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
      have e := Result.ok_injective hb; cases e
    · rename_i hge
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      intro hok
      refine ⟨hne1 hok, fun w hw => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      have hge' : elems.val.length ≤ k.val := by
        have hlt : ¬ k.val < elems.val.length := fun hc => hge ((UScalar.lt_equiv _ _).mpr hc)
        omega
      exact hall j (Nat.lt_of_lt_of_le hj hge') hok hj

/-- `lits_with` keeps every literal in `pre` true and adds `(lit, pol)`. -/
theorem lits_with_sound {pre all : certcheck_word.Lits} {lit : Std.U32} {pol : Bool}
    {ρ : Nat → BitVec 64}
    (h : certcheck_mach.path_check.lits_with pre lit pol = ok all)
    (hp : LitsTrue ρ pre) (hl : LitTrue ρ lit.val pol) : LitsTrue ρ all := by
  unfold certcheck_mach.path_check.lits_with certcheck_mach.path_check.lits_with_loop at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨a0, ha0, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨a1, ha1, h⟩ := h
  have ha0' : LitsTrue ρ a0 := by
    intro p hm
    simp [certcheck_word.Lits.new] at ha0
    rw [← ha0] at hm; simp at hm
  have ha1' : LitsTrue ρ a1 :=
    BeamcProofs.Opt.Escape.loop_success _
      (fun (st : certcheck_word.Lits × Std.Usize) => LitsTrue ρ st.1)
      (fun r => LitsTrue ρ r)
      (by
        rintro ⟨ac, ii⟩ ⟨ac', ii'⟩ hac hb
        unfold certcheck_mach.path_check.lits_with_loop.body at hb
        dsimp only at hb
        split at hb
        · replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨⟨n, b⟩, hnb, hb⟩ := hb
          replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨ac1, hac1, hb⟩ := hb
          replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
          ok_inj hb; obtain ⟨rfl, -⟩ := hb
          obtain ⟨hlt, hget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hnb
          intro p hm
          simp only [certcheck_word.Lits.push] at hac1
          replace hac1 := (bind_eq_ok _ _ _).mp hac1; obtain ⟨v1, hv1, hac1⟩ := hac1
          obtain rfl := Result.ok_injective hac1
          simp only [alloc.vec.Vec.push] at hv1
          have hv1' : v1.val = ac.v.val ++ [(n, b)] := by
            split at hv1 <;> simp at hv1
            rw [← hv1]; simp
          rw [hv1'] at hm
          simp only [List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | rfl
          · exact hac p hm
          · exact hp _ (hget ▸ List.getElem_mem hlt)
        · have e := Result.ok_injective hb; cases e)
      (by
        rintro ⟨ac, ii⟩ r hac hb
        unfold certcheck_mach.path_check.lits_with_loop.body at hb
        dsimp only at hb
        split at hb
        · replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨⟨_, _⟩, -, hb⟩ := hb
          replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
          replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
          have e := Result.ok_injective hb; cases e
        · have e := Result.ok_injective hb
          simp only [ControlFlow.done.injEq] at e
          subst e; exact hac)
      _ _ ha0' ha1
  intro p hm
  simp only [certcheck_word.Lits.push] at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨v1, hv1, h⟩ := h
  obtain rfl := Result.ok_injective h
  simp only [alloc.vec.Vec.push] at hv1
  have hv1' : v1.val = a1.v.val ++ [(lit, pol)] := by
    split at hv1 <;> simp at hv1
    rw [← hv1]; simp
  rw [hv1'] at hm
  simp only [List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | rfl
  · exact ha1' p hm
  · exact hl

/-- `lit_cmp_word_imm`: when it returns `true`, some `SetCC` literal equates or separates `imm`
from a `word_at` load of `(w, off, ep)`. -/
theorem lit_cmp_word_imm_sound {ar T : BeamcCore.Opt.ssa_sym.sym.Arena}
    {all : certcheck_word.Lits} {w ep imm : Std.U32} {off : Std.I64} {want_eq : Bool}
    {E : WEnv} {ρ : Nat → BitVec 64}
    (h : certcheck_mach.path_check.lit_cmp_word_imm ar all w off ep imm want_eq = ok true)
    (hp : PathVal (wArena T) E ρ) (g : Wexpand.Grows ar T) (hl : LitsTrue ρ all) :
    ∃ x : Std.U32, certcheck_mach.path_check.word_at ar x w off ep = ok true ∧
      (if want_eq then ρ x.val = ρ imm.val else ρ x.val ≠ ρ imm.val) := by
  unfold certcheck_mach.path_check.lit_cmp_word_imm certcheck_mach.path_check.lit_cmp_word_imm_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : Bool × Std.Usize) => st.1 = true →
      ∃ x : Std.U32, certcheck_mach.path_check.word_at ar x w off ep = ok true ∧
        (if want_eq then ρ x.val = ρ imm.val else ρ x.val ≠ ρ imm.val))
    (fun r => r = true →
      ∃ x : Std.U32, certcheck_mach.path_check.word_at ar x w off ep = ok true ∧
        (if want_eq then ρ x.val = ρ imm.val else ρ x.val ≠ ρ imm.val))
    ?_ ?_ _ _ (by intro e; cases e) h rfl
  · rintro ⟨fd, t⟩ ⟨fd', t'⟩ hI hb
    unfold certcheck_mach.path_check.lit_cmp_word_imm_loop.body at hb
    dsimp only at hb hI
    split at hb
    · split at hb
      · simp at hb
      · rename_i hfd0
        have hfd' : fd = false := by simpa using hfd0
        subst hfd'
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨⟨n, polt⟩, hget, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨n1, hn1, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨fd1, hfd1, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        ok_inj hb; obtain ⟨rfl, -⟩ := hb
        intro hf1; subst hf1
        cases n1 <;> try (simp at hfd1; done)
        case SetCC c p q =>
          obtain ⟨hlt, hmem⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hget
          have hlitT : LitTrue ρ n.val polt := hl (n, polt) (hmem ▸ List.getElem_mem hlt)
          have hset_node : (wArena T)[n.val]? = some (.SetCC c p q) :=
            Wexpand.word_node (BeamcProofs.CertCheck.ArenaOk.get_ok hn1) g rfl
          replace hfd1 := (bind_eq_ok _ _ _).mp hfd1; obtain ⟨m0, hm0, hfd1⟩ := hfd1
          replace hfd1 := (bind_eq_ok _ _ _).mp hfd1; obtain ⟨m1, hm1, hfd1⟩ := hfd1
          have hm0' : m0 = !polt := by
            cases polt <;> simp at hm0 <;> exact hm0
          subst hm0'
          have hrel : m1 = true → (if want_eq then ρ p.val = ρ q.val else ρ p.val ≠ ρ q.val) := by
            intro hm1t
            cases want_eq
            · replace hm1 := (bind_eq_ok _ _ _).mp hm1; obtain ⟨c1, hc1, hm1⟩ := hm1
              split at hm1
              · rename_i hc_eq1; subst hc_eq1
                cases polt
                · simp only [Bool.false_eq_true, ↓reduceIte] at hm1
                  replace hm1 := (bind_eq_ok _ _ _).mp hm1; obtain ⟨c2, hc2, hm1⟩ := hm1
                  split at hm1
                  · rename_i hc_eq2; subst hc_eq2; simp [ssa_sym.sym.cond_code] at hc1 hc2
                    exact absurd (hc1.trans hc2.symm) (by decide)
                  · obtain rfl := Result.ok_injective hm1; cases hm1t
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  have hco : BeamcProofs.SsaSym.W.condOfCode c.val = some .Ne := by
                    have : c = 1#u8 := (by simpa [ssa_sym.sym.cond_code] using hc1 : 1#u8 = c).symm
                    rw [this]; rfl
                  have hw := hp.setCC _ _ _ _ _ _ hset_node hco rfl
                  simp only [u] at hw
                  rw [hlitT] at hw
                  have := BeamcProofs.RouteB.Cut.Word.boolWord_inj hw
                  exact of_decide_eq_true this.symm
              · replace hm1 := (bind_eq_ok _ _ _).mp hm1; obtain ⟨c2, hc2, hm1⟩ := hm1
                split at hm1
                · rename_i hc_eq2; subst hc_eq2
                  obtain rfl := Result.ok_injective hm1
                  cases polt
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    have hco : BeamcProofs.SsaSym.W.condOfCode c.val = some .Eq := by
                      have : c = 0#u8 := (by simpa [ssa_sym.sym.cond_code] using hc2 : 0#u8 = c).symm
                      rw [this]; rfl
                    have hw := hp.setCC _ _ _ _ _ _ hset_node hco rfl
                    simp only [u] at hw
                    rw [hlitT] at hw
                    have := BeamcProofs.RouteB.Cut.Word.boolWord_inj hw
                    exact of_decide_eq_false this.symm
                  · simp at hm1t
                · obtain rfl := Result.ok_injective hm1; cases hm1t
            · replace hm1 := (bind_eq_ok _ _ _).mp hm1; obtain ⟨c1, hc1, hm1⟩ := hm1
              split at hm1
              · rename_i hc_eq1; subst hc_eq1
                cases polt
                · simp only [Bool.false_eq_true, ↓reduceIte] at hm1
                  replace hm1 := (bind_eq_ok _ _ _).mp hm1; obtain ⟨c2, hc2, hm1⟩ := hm1
                  split at hm1
                  · rename_i hc_eq2; subst hc_eq2; simp [ssa_sym.sym.cond_code] at hc1 hc2
                    exact absurd (hc1.trans hc2.symm) (by decide)
                  · obtain rfl := Result.ok_injective hm1; cases hm1t
                · simp only [↓reduceIte]
                  have hco : BeamcProofs.SsaSym.W.condOfCode c.val = some .Eq := by
                    have : c = 0#u8 := (by simpa [ssa_sym.sym.cond_code] using hc1 : 0#u8 = c).symm
                    rw [this]; rfl
                  have hw := hp.setCC _ _ _ _ _ _ hset_node hco rfl
                  simp only [u] at hw
                  rw [hlitT] at hw
                  have := BeamcProofs.RouteB.Cut.Word.boolWord_inj hw
                  exact of_decide_eq_true this.symm
              · replace hm1 := (bind_eq_ok _ _ _).mp hm1; obtain ⟨c2, hc2, hm1⟩ := hm1
                split at hm1
                · rename_i hc_eq2; subst hc_eq2
                  obtain rfl := Result.ok_injective hm1
                  cases polt
                  · simp only [↓reduceIte]
                    have hco : BeamcProofs.SsaSym.W.condOfCode c.val = some .Ne := by
                      have : c = 1#u8 := (by simpa [ssa_sym.sym.cond_code] using hc2 : 1#u8 = c).symm
                      rw [this]; rfl
                    have hw := hp.setCC _ _ _ _ _ _ hset_node hco rfl
                    simp only [u] at hw
                    rw [hlitT] at hw
                    have := BeamcProofs.RouteB.Cut.Word.boolWord_inj hw
                    exact not_not.mp (of_decide_eq_false this.symm)
                  · simp at hm1t
                · obtain rfl := Result.ok_injective hm1; cases hm1t
          split at hfd1
          · rename_i hm1t
            have hr := hrel hm1t
            split at hfd1
            · rename_i hp_eq
              replace hfd1 := (bind_eq_ok _ _ _).mp hfd1; obtain ⟨bw, hbw, hfd1⟩ := hfd1
              split at hfd1
              · rename_i hbt; subst hbt
                refine ⟨q, hbw, ?_⟩
                cases want_eq <;> simp at hr ⊢
                · intro e; exact hr (by rw [hp_eq, e])
                · rw [hp_eq] at hr; exact hr.symm
              · split at hfd1
                · rename_i hq_eq
                  replace hfd1 := (bind_eq_ok _ _ _).mp hfd1; obtain ⟨bw1, hbw1, hfd1⟩ := hfd1
                  split at hfd1
                  · rename_i hbt1; subst hbt1
                    refine ⟨p, hbw1, ?_⟩
                    cases want_eq <;> simp at hr ⊢
                    · intro e; exact hr (by rw [hq_eq, e])
                    · rw [hq_eq] at hr; exact hr
                  · simp at hfd1
                · simp at hfd1
            · split at hfd1
              · rename_i hq_eq
                replace hfd1 := (bind_eq_ok _ _ _).mp hfd1; obtain ⟨bw, hbw, hfd1⟩ := hfd1
                split at hfd1
                · rename_i hbt; subst hbt
                  refine ⟨p, hbw, ?_⟩
                  cases want_eq <;> simp at hr ⊢
                  · intro e; exact hr (by rw [hq_eq, e])
                  · rw [hq_eq] at hr; exact hr
                · simp at hfd1
              · simp at hfd1
          · simp at hfd1
    · simp at hb
  · rintro ⟨fd, t⟩ r hI hb
    unfold certcheck_mach.path_check.lit_cmp_word_imm_loop.body at hb
    dsimp only at hb hI
    split at hb
    · split at hb
      · have e := Result.ok_injective hb
        simp only [ControlFlow.done.injEq] at e
        subst e; exact hI
      · replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨⟨_, _⟩, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        have e := Result.ok_injective hb; cases e
    · have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e; exact hI

/-- Local copy of `word_at_sound`: a `true` answer is a `Load` of the current epoch at `w + off`. -/
private theorem word_at_load {ar T : BeamcCore.Opt.ssa_sym.sym.Arena} {E : WEnv}
    {ρ : Nat → BitVec 64} (hp : PathVal (wArena T) E ρ) (hg : Wexpand.Grows ar T)
    {x w ep : Std.U32} {off : Std.I64}
    (h : certcheck_mach.path_check.word_at ar x w off ep = ok true) :
    ∃ a : Std.U32, (wArena T)[x.val]? = some (.Load a ep) ∧ ρ a.val = ρ w.val + off.bv := by
  have hav : BeamcProofs.CertCheck.MemReadSem.AddrVal (fun i : Std.U32 => ρ i.val) ar :=
    { add := fun i b k c hi hk => by
        show ρ i.val = ρ b.val + c.bv
        rw [hp.add _ _ _ (Wexpand.word_node hi hg rfl)]
        simp only [u]
        rw [hp.imm _ _ (Wexpand.word_node hk hg rfl)]
        simp [BitVec.ofNat_toNat]
      sub := fun i b k c hi hk => by
        show ρ i.val = ρ b.val - c.bv
        rw [hp.sub _ _ _ (Wexpand.word_node hi hg rfl)]
        simp only [u]
        rw [hp.imm _ _ (Wexpand.word_node hk hg rfl)]
        simp [BitVec.ofNat_toNat] }
  unfold certcheck_mach.path_check.word_at at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hgn := BeamcProofs.CertCheck.ArenaOk.get_ok hn
  cases n <;> try (simp at h)
  case Load a e =>
    by_cases he : e = ep
    · subst he
      rw [if_pos rfl] at h
      obtain ⟨pr, hpr, h⟩ := (bind_eq_ok _ _ _).mp h
      have hpq := BeamcProofs.CertCheck.MemReadSem.pair_eq_true h
      subst hpq
      exact ⟨a, Wexpand.word_node hgn hg rfl,
        BeamcProofs.CertCheck.MemReadSem.base_off_sound hav hpr⟩
    · rw [ite_eq_right he] at h; simp at h

private theorem gtw_elems_match_imm_loop {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {all : certcheck_word.Lits} {elems : Slice Std.U64} {w ep : Std.U32} {want_eq ok1 : Bool}
    {i : Std.Usize} :
    GTW ar (certcheck_mach.path_check.elems_match_imm_loop ar all elems w ep want_eq ok1 i)
      (fun x => x.2) := by
  have jw0 := @gtw_imm
  unfold certcheck_mach.path_check.elems_match_imm_loop
  refine gtw_loop (ga := fun (x : BeamcCore.Opt.ssa_sym.sym.Arena × Bool × Std.Usize) => x.1)
    (gb := fun (y : Bool × BeamcCore.Opt.ssa_sym.sym.Arena) => y.2) _ ?_ (ar, ok1, i)
  rintro ⟨ar1, b1, i1⟩
  dsimp only
  unfold certcheck_mach.path_check.elems_match_imm_loop.body
  wcrawl

/-- Helper for `elems_match_imm_sound`: by recursion on the remaining elements `elems.len - i`. -/
private theorem elems_match_imm_loop_sound {T : BeamcCore.Opt.ssa_sym.sym.Arena}
    {all : certcheck_word.Lits} {elems : Slice Std.U64} {w ep : Std.U32} {want_eq : Bool}
    {E : WEnv} {ρ : Nat → BitVec 64}
    (hp : PathVal (wArena T) E ρ) (hov : T.overflow = false) (hl : LitsTrue ρ all) :
    ∀ (rem : Nat) (ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena) (ok0 : Bool) (i0 : Std.Usize),
      elems.val.length - i0.val ≤ rem →
      certcheck_mach.path_check.elems_match_imm_loop ar all elems w ep want_eq ok0 i0 = ok (true, ar') →
      Wexpand.Grows ar' T →
      (want_eq = true → ok0 = true ∧ ∀ (k : Nat) (hk : k < elems.val.length), i0.val ≤ k →
        ∃ (x a : Std.U32), (wArena T)[x.val]? = some (.Load a ep) ∧
          ρ a.val = ρ w.val + BitVec.ofInt 64 (8 * (k + 1) - 2) ∧
          ρ x.val = BitVec.ofNat 64 elems.val[k].val) ∧
      (want_eq = false → ok0 = true ∨ ∃ (k : Nat) (hk : k < elems.val.length), i0.val ≤ k ∧
        ∃ (x a : Std.U32), (wArena T)[x.val]? = some (.Load a ep) ∧
          ρ a.val = ρ w.val + BitVec.ofInt 64 (8 * (k + 1) - 2) ∧
          ρ x.val ≠ BitVec.ofNat 64 elems.val[k].val) := by
  intro rem
  induction rem with
  | zero =>
    intro ar ar' ok0 i0 hrem h g
    unfold certcheck_mach.path_check.elems_match_imm_loop at h
    rw [loop] at h
    unfold certcheck_mach.path_check.elems_match_imm_loop.body at h
    dsimp only at h
    have hge : ¬ i0 < elems.len := fun hc => by
      have := (UScalar.lt_equiv i0 elems.len).mp hc
      have : elems.len.val = elems.val.length := rfl
      omega
    rw [ite_eq_right hge] at h
    obtain ⟨hok, -⟩ : ok0 = true ∧ ar = ar' := by simpa using h
    subst hok
    exact ⟨fun _ => ⟨rfl, fun k hk hle => by omega⟩, fun _ => .inl rfl⟩
  | succ rem ih =>
    intro ar ar' ok0 i0 hrem h g
    unfold certcheck_mach.path_check.elems_match_imm_loop at h
    rw [loop] at h
    unfold certcheck_mach.path_check.elems_match_imm_loop.body at h
    dsimp only at h
    by_cases hilt : i0 < elems.len
    · replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨cf, hcf, h⟩ := h
      rw [ite_eq_left hilt] at hcf
      replace hcf := (bind_eq_ok _ _ _).mp hcf; obtain ⟨i2, hi2, hcf⟩ := hcf
      replace hcf := (bind_eq_ok _ _ _).mp hcf; obtain ⟨i3, hi3, hcf⟩ := hcf
      replace hcf := (bind_eq_ok _ _ _).mp hcf; obtain ⟨i4, hi4, hcf⟩ := hcf
      replace hcf := (bind_eq_ok _ _ _).mp hcf; obtain ⟨i5, hi5, hcf⟩ := hcf
      replace hcf := (bind_eq_ok _ _ _).mp hcf; obtain ⟨off, hoff, hcf⟩ := hcf
      replace hcf := (bind_eq_ok _ _ _).mp hcf; obtain ⟨ew, hew, hcf⟩ := hcf
      replace hcf := (bind_eq_ok _ _ _).mp hcf; obtain ⟨⟨ev, ar_ev⟩, hev, hcf⟩ := hcf
      replace hcf := (bind_eq_ok _ _ _).mp hcf; obtain ⟨m, hm, hcf⟩ := hcf
      replace hcf := (bind_eq_ok _ _ _).mp hcf; obtain ⟨ok', hok', hcf⟩ := hcf
      obtain rfl := Result.ok_injective hcf
      have h_rest : certcheck_mach.path_check.elems_match_imm_loop ar_ev all elems w ep want_eq ok' i2 =
          ok (true, ar') := by
        unfold certcheck_mach.path_check.elems_match_imm_loop
        exact h
      have hg_ev : Wexpand.Grows ar_ev T :=
        (grows_of_gtw (g := fun x => x.2) gtw_elems_match_imm_loop h_rest).trans g
      obtain ⟨-, hev_val⟩ := Wexpand.imm_val hp hov hev
      obtain ⟨hkl, hget⟩ := BeamcProofs.CertCheck.Samples.sidx_ok hew
      have hi2v : i2.val = i0.val + 1 := by
        have := UScalar.add_equiv i0 1#usize; rw [hi2] at this; simp at this; omega
      have hoff_bv : off.bv = BitVec.ofInt 64 (8 * (i0.val + 1) - 2) := by
        simp only [lift] at hi3 hi5
        have hi3' := Result.ok_injective hi3
        have hi5' := Result.ok_injective hi5
        have hnb : IScalarTy.I64.numBits = 64 := rfl
        have hi4_val : i4.val = i3.val * 8 := by
          have := IScalar.mul_equiv i3 8#i64
          rw [show i3 * 8#i64 = IScalar.mul i3 8#i64 from rfl] at hi4
          rw [hi4] at this; exact this.2.2.1
        have hoff_val : off.val = i4.val - i5.val := by
          have := IScalar.sub_equiv i4 i5
          rw [hoff] at this; exact this.2.1
        have hi3_bv : i3.bv = BitVec.ofNat 64 i2.val := by
          apply BitVec.eq_of_toInt_eq
          show i3.val = (BitVec.ofNat 64 i2.val).toInt
          rw [← hi3', UScalar.hcast_val_eq, hnb]
          have hlt2 : i2.val < 2 ^ 64 := by
            have := i2.hmax
            have h64 : UScalarTy.Usize.numBits ≤ 64 := by
              change System.Platform.numBits ≤ 64
              rcases System.Platform.numBits_eq with h | h <;> omega
            exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) h64)
          simp only [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2]
        have hi5_bv : i5.bv = 2#64 := by
          rw [← hi5']
          apply BitVec.eq_of_toInt_eq
          show (UScalar.hcast IScalarTy.I64 abi.TAG_PRIMARY_BOXED).val = (2#64 : BitVec 64).toInt
          rw [UScalar.hcast_val_eq]
          unfold abi.TAG_PRIMARY_BOXED
          rfl
        have hi4_bv : i4.bv = i3.bv * (8 : BitVec IScalarTy.I64.numBits) := by
          apply BitVec.eq_of_toInt_eq
          show i4.val = (i3.bv * (8 : BitVec IScalarTy.I64.numBits)).toInt
          rw [hi4_val, BitVec.toInt_mul]
          have h8 : ((8 : BitVec IScalarTy.I64.numBits)).toInt = 8 := rfl
          rw [h8]
          have hmin : -(2 ^ 63 : Int) ≤ i4.val := by have := i4.hmin; simp [IScalar.min, hnb] at this; omega
          have hmax : i4.val < 2 ^ 63 := by have := i4.hmax; simp [IScalar.max, hnb] at this; omega
          change i3.val * 8 = (i3.val * 8).bmod (2 ^ IScalarTy.I64.numBits)
          rw [hnb, ← hi4_val]
          exact (Int.bmod_eq_of_le hmin hmax).symm
        have hoff_bv' : off.bv = i4.bv - i5.bv := by
          apply BitVec.eq_of_toInt_eq
          show off.val = (i4.bv - i5.bv).toInt
          rw [hoff_val, BitVec.toInt_sub]
          have hmin : -(2 ^ 63 : Int) ≤ off.val := by have := off.hmin; simp [IScalar.min, hnb] at this; omega
          have hmax : off.val < 2 ^ 63 := by have := off.hmax; simp [IScalar.max, hnb] at this; omega
          change i4.val - i5.val = (i4.val - i5.val).bmod (2 ^ IScalarTy.I64.numBits)
          rw [hnb, ← hoff_val]
          exact (Int.bmod_eq_of_le hmin hmax).symm
        rw [hoff_bv', hi4_bv, hi3_bv, hi5_bv, hi2v]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
        omega
      have ⟨hT, hF⟩ := ih ar_ev ar' ok' i2 (by omega) h_rest g
      constructor
      · intro hwe
        subst hwe
        obtain ⟨hok't, hall⟩ := hT rfl
        simp only [↓reduceIte] at hok'
        cases m
        · simp at hok'; subst hok'; cases hok't
        · simp at hok'; subst hok'
          refine ⟨hok't, fun k hk hle => ?_⟩
          rcases Nat.lt_or_eq_of_le hle with hlt | rfl
          · exact hall k hk (by omega)
          · obtain ⟨x, hx, hxv⟩ := lit_cmp_word_imm_sound hm hp hg_ev hl
            simp only [↓reduceIte] at hxv
            obtain ⟨a, ha_ld, ha_addr⟩ := word_at_load hp hg_ev hx
            refine ⟨x, a, ha_ld, ?_, ?_⟩
            · simpa [hoff_bv] using ha_addr
            · rw [hxv, hev_val hg_ev, hget]
      · intro hwe
        subst hwe
        simp only [Bool.false_eq_true, ↓reduceIte] at hok'
        rcases hF rfl with hok't | ⟨k, hk, hle, witness⟩
        · cases m
          · simp at hok'; subst hok'; exact .inl hok't
          · simp at hok'; subst hok'
            obtain ⟨x, hx, hxv⟩ := lit_cmp_word_imm_sound hm hp hg_ev hl
            simp only [Bool.false_eq_true, ↓reduceIte] at hxv
            obtain ⟨a, ha_ld, ha_addr⟩ := word_at_load hp hg_ev hx
            refine .inr ⟨i0.val, hkl, Nat.le_refl _, x, a, ha_ld, ?_, ?_⟩
            · simpa [hoff_bv] using ha_addr
            · rw [hev_val hg_ev, hget] at hxv; exact hxv
        · exact .inr ⟨k, hk, by omega, witness⟩
    · rw [ite_eq_right hilt] at h
      obtain ⟨hok, -⟩ : ok0 = true ∧ ar = ar' := by simpa using h
      subst hok
      have hge' : elems.val.length ≤ i0.val := by
        have hlt : ¬ i0.val < elems.val.length := fun hc => hilt ((UScalar.lt_equiv _ _).mpr hc)
        omega
      exact ⟨fun _ => ⟨rfl, fun k hk hle => by omega⟩, fun _ => .inl rfl⟩

/-- `elems_match_imm`: if `want_eq = true`, every tuple element slot loads a word equal to its
immediate word; if `want_eq = false`, some slot loads a word differing from its immediate word. -/
theorem elems_match_imm_sound {ar ar' T : BeamcCore.Opt.ssa_sym.sym.Arena}
    {all : certcheck_word.Lits} {elems : Slice Std.U64} {w ep : Std.U32} {want_eq : Bool}
    {E : WEnv} {ρ : Nat → BitVec 64}
    (h : certcheck_mach.path_check.elems_match_imm ar all elems w ep want_eq = ok (true, ar'))
    (hp : PathVal (wArena T) E ρ) (hov : T.overflow = false) (g : Wexpand.Grows ar' T)
    (hl : LitsTrue ρ all) :
    (want_eq = true → ∀ (k : Nat) (hk : k < elems.val.length),
      ∃ (x a : Std.U32), (wArena T)[x.val]? = some (.Load a ep) ∧
        ρ a.val = ρ w.val + BitVec.ofInt 64 (8 * (k + 1) - 2) ∧
        ρ x.val = BitVec.ofNat 64 elems.val[k].val) ∧
    (want_eq = false → ∃ (k : Nat) (hk : k < elems.val.length),
      ∃ (x a : Std.U32), (wArena T)[x.val]? = some (.Load a ep) ∧
        ρ a.val = ρ w.val + BitVec.ofInt 64 (8 * (k + 1) - 2) ∧
        ρ x.val ≠ BitVec.ofNat 64 elems.val[k].val) := by
  unfold certcheck_mach.path_check.elems_match_imm at h
  have ⟨hT, hF⟩ := elems_match_imm_loop_sound hp hov hl elems.val.length ar ar' want_eq 0#usize (by simp) h g
  exact ⟨fun hwe => (hT hwe).2 |> fun hall k hk => hall k hk (Nat.zero_le _),
    fun hwe => by
      rcases hF hwe with hc | ⟨k, hk, -, witness⟩
      · rw [hwe] at hc; cases hc
      · exact ⟨k, hk, witness⟩⟩

private theorem pre_header_sound_local {T : BeamcCore.Opt.ssa_sym.sym.Arena} {E : WEnv}
    {ρ : Nat → BitVec 64} (hp : PathVal (wArena T) E ρ) (hov : T.overflow = false)
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {pre : certcheck_word.Lits} (hl : LitsTrue ρ pre)
    {w ep : Std.U32} {hdr : Std.U64}
    (h : certcheck_mach.path_check.pre_header_is ar pre w hdr ep = ok (true, ar1))
    (g : Wexpand.Grows ar1 T) :
    ∃ x : Std.U32, certcheck_mach.path_check.word_at ar1 x w (-2)#i64 ep = ok true ∧
      ρ x.val = BitVec.ofNat 64 hdr.val := by
  unfold certcheck_mach.path_check.pre_header_is at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨k, ar2⟩, hk, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨fd, hfd, h⟩ := h
  ok_inj h
  obtain ⟨rfl, rfl⟩ := h
  have hkv := (Wexpand.imm_val hp hov hk).2 g
  rw [← hkv]
  unfold certcheck_mach.path_check.pre_header_is_loop at hfd
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : Bool × Usize) => st.1 = true → ∃ x : Std.U32,
      certcheck_mach.path_check.word_at ar2 x w (-2)#i64 ep = ok true ∧ ρ x.val = ρ k.val)
    (fun r => r = true → ∃ x : Std.U32,
      certcheck_mach.path_check.word_at ar2 x w (-2)#i64 ep = ok true ∧ ρ x.val = ρ k.val)
    ?_ ?_ _ _ (by intro e; cases e) hfd rfl
  · rintro ⟨fd, i⟩ ⟨fd', i'⟩ inv step
    unfold certcheck_mach.path_check.pre_header_is_loop.body at step
    first | simp only [uncurry_apply_pair] at step | dsimp only at step | skip
    split at step
    · split at step
      · simp at step
      · rename_i hfd0
        replace step := (bind_eq_ok _ _ _).mp step; obtain ⟨⟨n, pol⟩, -, step⟩ := step
        replace step := (bind_eq_ok _ _ _).mp step; obtain ⟨n1, -, step⟩ := step
        replace step := (bind_eq_ok _ _ _).mp step; obtain ⟨found1, hf1, step⟩ := step
        replace step := (bind_eq_ok _ _ _).mp step; obtain ⟨i2, -, step⟩ := step
        ok_inj step
        obtain ⟨rfl, -⟩ := step
        intro hfound
        have hfd' : fd = false := by simpa using hfd0
        subst hfd'
        have hfound' : found1 = true := hfound
        subst hfound'
        cases n1 <;> try (simp at hf1; done)
        case SetCC c x q =>
          first | simp only [uncurry_apply_pair] at hf1 | dsimp only at hf1 | skip
          split at hf1
          · rename_i hq
            subst hq
            replace hf1 := (bind_eq_ok _ _ _).mp hf1; obtain ⟨b, hb, hf1⟩ := hf1
            split at hf1
            · rename_i hbt
              subst hbt
              exact ⟨x, hb, (Wexpand.says_eq_sound hp g hl hf1).1⟩
            · simp at hf1
          · simp at hf1
    · simp at step
  · rintro ⟨fd, i⟩ y inv step
    unfold certcheck_mach.path_check.pre_header_is_loop.body at step
    first | simp only [uncurry_apply_pair] at step | dsimp only at step | skip
    split at step
    · split at step
      · simp only [Result.ok.injEq, ControlFlow.done.injEq] at step; subst step; exact inv
      · replace step := (bind_eq_ok _ _ _).mp step; obtain ⟨_, -, step⟩ := step
        replace step := (bind_eq_ok _ _ _).mp step; obtain ⟨_, -, step⟩ := step
        replace step := (bind_eq_ok _ _ _).mp step; obtain ⟨_, -, step⟩ := step
        replace step := (bind_eq_ok _ _ _).mp step; obtain ⟨_, -, step⟩ := step
        simp at step
    · simp only [Result.ok.injEq, ControlFlow.done.injEq] at step; subst step; exact inv

set_option maxHeartbeats 2000000 in
/-- **`exact_eq_lit_tuple_rule` decides `op` on the expanded non-literal operand and the literal tuple.** -/
theorem exact_eq_lit_tuple_cond {Side : SideT} (hwx : WexpandSoundThm Side)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {pre : certcheck_word.Lits} {op : Std.U16} {cond a b lit ep : Std.U32}
    {pol holds : Bool} {work work' : Std.U64}
    {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env} {E : WEnv}
    {ρ : Nat → BitVec 64}
    (h : certcheck_mach.path_check.exact_eq_lit_tuple_rule ar ps pre op a b lit pol holds ep work =
      ok (true, ar', work'))
    (hget : ar.nodes.val[cond.val]? = some (.Op op a b))
    (hov : ar'.overflow = false) (hp : PathVal (wArena ar') E ρ) (hep : E.epoch = ep.val)
    (vs : ValSem f V ar' E) (hpre : LitsTrue ρ pre)
    (hlits : ∀ now, certcheck_mach.path_check.lits_at ps ep = ok now → LitsTrue ρ now)
    (hlit : LitTrue ρ lit.val pol) (hsome : (E.valNode cond.val).isSome) (hawf : ArenaWF ar')
    (side : ∀ alv, certcheck_mach.path_check.alive_at ps ep = ok alv →
      ∀ now, certcheck_mach.path_check.lits_at ps ep = ok now →
      Side f V E ρ ar' now (alloc.vec.Vec.deref alv) ep)
    (facts : RunFacts V ps ep ar' E ρ) : CondIs E cond.val holds := by
  unfold certcheck_mach.path_check.exact_eq_lit_tuple_rule at h
  by_cases hlo : op >= ssa_sym.ssa.OP_CMP
  swap
  · rw [ite_eq_right hlo] at h; ok_inj h; exact h.1.elim
  rw [ite_eq_left hlo] at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i, hi, h⟩ := h
  by_cases hhi : op <= i
  swap
  · rw [ite_eq_right hhi] at h; ok_inj h; exact h.1.elim
  rw [ite_eq_left hhi] at h
  have lo : 200 ≤ op.val := by
    have := (UScalar.le_equiv _ _).mp hlo; rw [opCmp_val] at this; exact this
  have hi4 : op.val < 204 := by
    have hle : op.val ≤ i.val := (UScalar.le_equiv _ _).mp hhi
    have hiv : i.val = 203 := by rw [add16_val hi, opCmp_val]; rfl
    omega
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨exact, hexact, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨eq_op, heq_op, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨want_eq, hwant_eq, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨o, ho, h⟩ := h
  cases o with
  | none => ok_inj h; exact h.1.elim
  | some pair =>
    obtain ⟨lit_id, other⟩ := pair
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨found, hfound, h⟩ := h
    by_cases hfound_ne : found = alloc.vec.Vec.len ps.lit_tuples
    · rw [ite_eq_left hfound_ne] at h; ok_inj h; exact h.1.elim
    rw [ite_eq_right hfound_ne] at h
    obtain ⟨hflt, hpair_eq⟩ := find_lit_tuple_sound hfound (by simpa using hfound_ne)
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨tid, elems⟩, hte, h⟩ := h
    obtain ⟨hflt', hte_get⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hte
    have hmem_tuple : (lit_id, elems) ∈ ps.lit_tuples.val := by
      have htid : tid = lit_id := by
        have h1 : (ps.lit_tuples.val[found.val]'hflt').1 = lit_id := by simpa using hpair_eq
        rw [← hte_get] at h1; exact h1
      subst htid
      rw [hte_get]; exact List.getElem_mem hflt'
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨bok, hbok, h⟩ := h
    split at h
    swap
    · ok_inj h; exact h.1.elim
    rename_i hbokt
    obtain ⟨helems_ne, helems_ok⟩ := elems_ok_for_cmp_sound (elems := elems.deref) (by simpa [hbokt] using hbok)
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨alv, halv, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨now, hnow, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨w, ar1, work1⟩, hw, h⟩ := h
    by_cases hw0 : w = ssa_sym.sym.NONE
    · replace h : (if w = ssa_sym.sym.NONE then ok (false, ar1, work1) else _) = ok (true, ar', work') := h
      rw [ite_eq_left hw0] at h
      ok_inj h; exact h.1.elim
    replace h : (if w = ssa_sym.sym.NONE then ok (false, ar1, work1) else _) = ok (true, ar', work') := h
    rw [ite_eq_right hw0] at h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b2, hb2, h⟩ := h
    split at h
    swap
    · ok_inj h; exact h.1.elim
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨all, hall, h⟩ := h
    have hallT : LitsTrue ρ all := lits_with_sound hall hpre hlit
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨k3, ar2⟩, hk3, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨tag, ar3⟩, htag, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨boxed, ar4⟩, hboxed, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨is_boxed, his_boxed, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨not_boxed, hnot_boxed, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i3, hi3, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i4, hi4h, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨hdr, hhdr, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨hdr_ok, ar5⟩, hhdr_ok, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨hdr_imm, ar6⟩, hhdr_imm, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨hdr_ne, hhdr_ne, h⟩ := h
    have hgt6 : Wexpand.Grows ar6 ar' := by
      cases want_eq
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · ok_inj h; obtain ⟨-, rfl, -⟩ := h; exact Wexpand.Grows.refl _
        · split at h
          · split at h
            · ok_inj h; obtain ⟨-, rfl, -⟩ := h; exact Wexpand.Grows.refl _
            · split at h
              · replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨b3, ar7⟩, hb3, h⟩ := h
                obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
                exact grows_of_gtw (g := fun x => x.2) gtw_elems_match_imm hb3
              · ok_inj h; exact h.1.elim
          · ok_inj h; exact h.1.elim
      · simp only [↓reduceIte] at h
        split at h
        · split at h
          · replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨b3, ar7⟩, hb3, h⟩ := h
            obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
            exact grows_of_gtw (g := fun x => x.2) gtw_elems_match_imm hb3
          · ok_inj h; exact h.1.elim
        · ok_inj h; exact h.1.elim
    have hg5 := (grows_of_gtw (g := fun x => x.2) gtw_imm hhdr_imm).trans hgt6
    have hg4 := (grows_of_gtw (g := fun x => x.2) gtw_pre_header_is hhdr_ok).trans hg5
    have hg3 := (grows_of_gtw (g := fun x => x.2) gtw_imm hboxed).trans hg4
    have hg2 := Wexpand.Grows.trans (and_word htag hp hov hawf.2).1 hg3
    have hg1 := (grows_of_gtw (g := fun x => x.2) gtw_imm hk3).trans hg2
    have hg0 := Wexpand.Grows.trans (Wexpand.wexpandFrameThm _ _ _ _ _ _ _ _ _ hw) hg1
    have hwa_op := lit_operand_sound ho
    have hbne : b ≠ ssa_sym.sym.NONE := by
      rcases hwa_op with ⟨_, rfl⟩ | ⟨hb, rfl⟩
      · intro e; subst e
        unfold certcheck_word.wexpand at hw
        obtain ⟨s, -, hw⟩ := (bind_eq_ok _ _ _).mp hw
        unfold certcheck_word.wexpand_from at hw
        rw [ite_eq_left rfl] at hw
        exact absurd (Prod.mk.inj (Result.ok_injective hw)).1.symm hw0
      · intro e; subst e
        have hlen := (List.getElem?_eq_some_iff.mp (prefix_get hg0.1 hb)).1
        have hbd : ar'.nodes.val.length ≤ 4294967295 := hawf.2
        have hnv : ssa_sym.sym.NONE.val = 4294967295 := by unfold ssa_sym.sym.NONE; rfl
        omega
    obtain ⟨va, vb, v, hva, hvb, he, hcv, fa, fb⟩ :=
      cond_op2 vs (prefix_get hg0.1 hget) (by omega) (opSig_cmp lo (by omega)) hbne hsome
    obtain ⟨c, r, hcc, hr, rfl⟩ := evalOpX_cmp lo (by omega) he
    have ⟨_, hlt_tuples⟩ := facts.litTuples
    have hres_eq : r = holds := by
      -- First extract the tag, header, and literal tuple facts
      have hk3v : ρ k3.val = 3#64 := by
        simpa [abi.TAG_PRIMARY_MASK] using (Wexpand.imm_val hp hov hk3).2 hg2
      have htagv : ρ tag.val = ρ w.val &&& 3#64 := by
        have hv := (and_word htag hp hov hawf.2).2 hg3
        simpa [BeamcProofs.CertCheck.AddSound.aluW, hk3v] using hv
      have hboxedv : ρ boxed.val = 2#64 := by
        simpa [abi.TAG_PRIMARY_BOXED] using (Wexpand.imm_val hp hov hboxed).2 hg4
      have hhdr_immv : ρ hdr_imm.val = BitVec.ofNat 64 hdr.val := (Wexpand.imm_val hp hov hhdr_imm).2 hgt6
      have hhdr_eq : UInt64.ofNat hdr.val = makeHeader hdrTuple elems.val.length := by
        have hi3v : i3.val = elems.val.length := by
          simp only [lift] at hi3
          rw [← Result.ok_injective hi3, UScalar.cast_val_eq]
          have h1 : elems.len.val < 2 ^ UScalarTy.Usize.numBits := elems.len.hmax
          have h64 : UScalarTy.Usize.numBits ≤ 64 := by
            have := System.Platform.numBits_eq
            change System.Platform.numBits ≤ 64
            rcases this with h | h <;> omega
          exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h64))
        have hi4v : i4.val = 0 := by
          unfold abi.HDR_TUPLE at hi4h
          rw [← Result.ok_injective hi4h]; rfl
        have hhd_val : hdr.val = (elems.val.length * 64) % 2 ^ 64 := by
          unfold abi.make_header at hhdr
          obtain ⟨sh, hsh, hhdr⟩ := (bind_eq_ok _ _ _).mp hhdr
          obtain ⟨m1, hm1, hhdr⟩ := (bind_eq_ok _ _ _).mp hhdr
          obtain ⟨m2, hm2, hhdr⟩ := (bind_eq_ok _ _ _).mp hhdr
          have hsh_val : sh.val = (i3.val * 64) % 2 ^ 64 := by
            unfold abi.HDR_ARITY_SHIFT at hsh
            rw [BeamcProofs.ushl_u_ok i3 6#u32 (by decide)] at hsh
            have hsh_eq := Result.ok_injective hsh
            rw [← hsh_eq]
            show (i3.bv <<< 6).toNat = (i3.val * 64) % 2 ^ 64
            simp [BitVec.toNat_shiftLeft, UScalar.bv_toNat, Nat.shiftLeft_eq]
          have hm1_val : m1.val = 0 := by
            simp only [lift] at hm1
            rw [← Result.ok_injective hm1, UScalar.val_and, hi4v]; simp
          have hm2_val : m2.val = sh.val := by
            simp only [lift] at hm2
            rw [← Result.ok_injective hm2, UScalar.val_or, hm1_val]; simp
          have hhdr_v : hdr.val = m2.val := by
            rw [← Result.ok_injective hhdr, UScalar.val_or]; unfold abi.TAG_PRIMARY_HEADER; simp
          rw [hhdr_v, hm2_val, hsh_val, hi3v]
        exact UInt64.toNat_inj.mp (by
          unfold makeHeader hdrTuple
          rw [hhd_val]
          simp)
      have hbox_of : is_boxed = true → ρ w.val &&& 3#64 = 2#64 := fun hb => by
        have := (Wexpand.says_eq_sound hp hg4 hallT (by simpa [hb] using his_boxed)).1
        rw [htagv, hboxedv] at this; exact this
      have hnbox_of : not_boxed = true → ρ w.val &&& 3#64 ≠ 2#64 := fun nb => by
        have := (Wexpand.says_ne_sound hp hg4 hallT (by simpa [nb] using hnot_boxed)).1
        rw [htagv, hboxedv] at this; exact this
      -- Identify the literal value `vlit` and the expanded operand value `voth`
      have ⟨voth, vlit, roth, hlit_val, horder⟩ :
          ∃ voth vlit, FullRepr E.view (ρ w.val) voth ∧ V.literal lit_id.val = some vlit ∧
            ((voth = va ∧ vlit = vb) ∨ (vlit = va ∧ voth = vb)) := by
        rcases hwa_op with ⟨ha_lit, rfl⟩ | ⟨hb_lit, rfl⟩
        · have hlA := prefix_get hg0.1 ha_lit
          have hlit_v : V.literal lit_id.val = some va := by
            rw [BeamcProofs.SsaSym.denote] at hva
            simp only [BeamcProofs.SsaSym.Ext.absArena, List.getElem?_map, hlA, Option.map_some] at hva
            exact hva
          have ro := opnd_repr hwx hov hp hep vs (hlits now hnow) hawf (side alv halv now hnow)
            (alive_deref (facts.alive alv halv)) hw hw0 hg1 fb hvb
          exact ⟨vb, va, ro, hlit_v, .inr ⟨rfl, rfl⟩⟩
        · have hlB := prefix_get hg0.1 hb_lit
          have hlit_v : V.literal lit_id.val = some vb := by
            rw [BeamcProofs.SsaSym.denote] at hvb
            simp only [BeamcProofs.SsaSym.Ext.absArena, List.getElem?_map, hlB, Option.map_some] at hvb
            exact hvb
          have ro := opnd_repr hwx hov hp hep vs (hlits now hnow) hawf (side alv halv now hnow)
            (alive_deref (facts.alive alv halv)) hw hw0 hg1 fa hva
          exact ⟨va, vb, ro, hlit_v, .inl ⟨rfl, rfl⟩⟩
      obtain ⟨esLit, hvlit, hesLit_len, hle58, hesLit⟩ := hlt_tuples lit_id elems hmem_tuple vlit hlit_val
      have hwant_spec : want_eq = decide (eq_op = holds) := by
        cases eq_op <;> cases holds <;> simp at hwant_eq ⊢ <;> exact hwant_eq
      have hop_cases : op = 200#u16 ∨ op = 201#u16 ∨ op = 202#u16 ∨ op = 203#u16 := by
        rcases (by omega : op.val = 200 ∨ op.val = 201 ∨ op.val = 202 ∨ op.val = 203)
          with d | d | d | d
        · exact .inl (UScalar.eq_of_val_eq d)
        · exact .inr (.inl (UScalar.eq_of_val_eq d))
        · exact .inr (.inr (.inl (UScalar.eq_of_val_eq d)))
        · exact .inr (.inr (.inr (UScalar.eq_of_val_eq d)))
      have heq_op_spec : eq_op = decide (op.val - 200 = 0 ∨ op.val - 200 = 2) := by
        have h2 : (200#u16 + 2#u16 : Result Std.U16) = ok 202#u16 := rfl
        rcases hop_cases with rfl | rfl | rfl | rfl <;>
          simp [ssa_sym.ssa.OP_CMP, h2] at heq_op ⊢ <;>
          exact heq_op
      have hexact_spec : exact = decide (op.val - 200 ≤ 1) := by
        have h1 : (200#u16 + 1#u16 : Result Std.U16) = ok 201#u16 := rfl
        rcases hop_cases with rfl | rfl | rfl | rfl <;>
          simp [ssa_sym.ssa.OP_CMP, h1] at hexact ⊢ <;>
          exact hexact
      have h_elems_repr_at : ∀ (k : Nat) {h : HeapView} {base : Nat} {ws : List FullVal},
          FullReprElems h base ws → (hk : k < ws.length) →
          ∃ y : UInt64, h.stable (base + 8 * k) = some y ∧ FullRepr h (BitVec.ofNat 64 y.toNat) (ws[k]'hk) := by
        intro k
        induction k with
        | zero =>
          intro h base ws hre hk
          cases hre with
          | nil => simp at hk
          | cons hs hr _ => exact ⟨_, by simpa using hs, hr⟩
        | succ k' ih =>
          intro h base ws hre hk
          cases hre with
          | nil => simp at hk
          | cons _ _ hrest =>
            obtain ⟨y, hy, hry⟩ := ih hrest (by simpa using hk)
            have haddr : base + 8 + 8 * k' = base + 8 * (k' + 1) := by omega
            exact ⟨y, by simpa [haddr] using hy, by simpa using hry⟩
      have h_elems_eq : ∀ (ws : List FullVal) {h : HeapView} {base : Nat} {vs : List FullVal} {ew : List Std.U64},
          FullReprElems h base ws → (hwl : ws.length = ew.length) → (hvl : vs.length = ew.length) →
          (∀ (k : Nat) (hk : k < ew.length),
            (∃ y : UInt64, h.stable (base + 8 * k) = some y ∧ y.toNat = ew[k].val) ∧
            FullRepr h (BitVec.ofNat 64 ew[k].val) (vs[k]'(by omega))) →
          ws = vs := by
        intro ws
        induction ws with
        | nil =>
          intro h base vs ew _ hwl hvl _
          have hew : ew.length = 0 := hwl.symm
          exact (List.eq_nil_of_length_eq_zero (by omega)).symm
        | cons w0 ws' ih =>
          intro h base vs ew hre hwl hvl hall
          cases hre with
          | cons hs hr hrest =>
            cases ew with
            | nil => simp at hwl
            | cons e0 ew' =>
              cases vs with
              | nil => simp at hvl
              | cons v0 vs' =>
                obtain ⟨⟨y, hy, hyval⟩, hrv⟩ := hall 0 (by simp)
                simp only [Nat.mul_zero, Nat.add_zero] at hy
                rw [hs] at hy
                have hye := Option.some.inj hy
                have hbv : BitVec.ofNat 64 y.toNat = BitVec.ofNat 64 e0.val := by
                  apply BitVec.eq_of_toNat_eq; simp [hyval]
                have he0 : w0 = v0 := FullRepr.functional (by rw [hye] at hr; exact hbv ▸ hr) hrv
                subst he0
                apply congrArg (List.cons w0)
                refine ih hrest (by simpa using hwl) (by simpa using hvl) fun k hk => ?_
                have hk' := hall (k + 1) (by simpa using hk)
                have haddr : base + 8 + 8 * k = base + 8 * (k + 1) := by omega
                simpa [haddr] using hk'
      have h_word_at_eq : ∀ {x a : Std.U32} {off : Std.I64},
          (wArena ar')[x.val]? = some (.Load a ep) → ρ a.val = ρ w.val + off.bv →
          ∀ {y : UInt64}, E.view.stable (ρ w.val + off.bv).toNat = some y →
            (ρ x.val).toNat = y.toNat := by
        intro x a off hx ha y hs
        obtain ⟨lo, top, hyo, hol⟩ := facts.view
        obtain ⟨m, hm, hagr⟩ := BeamcProofs.RouteB.Cut.Wexpand.viewAgreesAll_of hyo hol
        have hm' : E.memAt ep.val = some m := by rw [← hep]; exact hm
        have hl := hp.load _ _ _ _ hx hm'
        have hw' := hagr (ρ a.val).toNat y (by rw [ha]; exact hs)
        unfold Memory.words at hw'
        split at hw'
        · simp only [Option.some.injEq] at hw'
          have hrx : ρ x.val = BitVec.ofNat 64 y.toNat := by
            have hb : BitVec.ofNat 64 (ρ a.val).toNat = ρ a.val := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_ofNat]
              exact Nat.mod_eq_of_lt (ρ a.val).isLt
            rw [hl, ← hw', hb]
            have hsz : (m.read64 (ρ a.val)).toNat < 2 ^ 64 := (m.read64 (ρ a.val)).isLt
            have hbv_eq : (UInt64.ofNat (m.read64 (ρ a.val)).toNat).toNat =
                (m.read64 (ρ a.val)).toNat := by
              change (m.read64 (ρ a.val)).toNat % 2 ^ 64 = (m.read64 (ρ a.val)).toNat
              exact Nat.mod_eq_of_lt hsz
            rw [hbv_eq]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ofNat]
            exact (Nat.mod_eq_of_lt hsz).symm
          rw [hrx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt y.toNat_lt]
        · cases hw'
      have h_stable_lt : ∀ {n : Nat} {y : UInt64}, E.view.stable n = some y → n < 2 ^ 64 := by
        intro n y hs
        obtain ⟨lo, top, hyo, hol⟩ := facts.view
        obtain ⟨m, -, hagr⟩ := BeamcProofs.RouteB.Cut.Wexpand.viewAgreesAll_of hyo hol
        have hw := hagr _ _ hs
        unfold Memory.words at hw
        split at hw
        · rename_i hc; exact hc.2
        · cases hw
      have h_exact_eq_list_false : ∀ {ws vs : List FullVal} {k : Nat}
          (hlen : ws.length = vs.length) (hk : k < ws.length),
          (ws[k]'hk).exactEq (vs[k]'(by omega)) = false →
          FullVal.exactEqList ws vs = false := by
        intro ws vs k hlen hk hne
        induction ws generalizing vs k with
        | nil => simp at hk
        | cons w0 ws' ih =>
          cases vs with
          | nil => simp at hlen
          | cons v0 vs' =>
            unfold FullVal.exactEqList
            cases k with
            | zero => simp at hne; simp [hne]
            | succ k' =>
              have h' := ih (by simpa using hlen) (by simpa using hk) (by simpa using hne)
              simp [h']
      have h_box_tag : ∀ {x : BitVec 64} {p : Nat},
          x = BitVec.ofNat 64 (p + 2) → p % 8 = 0 → p < 2 ^ 64 →
          x.toNat = p + 2 ∧ (x - 2#64).toNat = p := by
        intro x p hx hp8 hlt
        subst hx
        have hlt2 : p + 2 < 2 ^ 64 := by omega
        refine ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2], ?_⟩
        rw [BitVec.toNat_sub]
        have h2 : (2#64 : BitVec 64).toNat = 2 := rfl
        have hp2 : (BitVec.ofNat 64 (p + 2)).toNat = p + 2 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2]
        rw [hp2, h2]
        omega
      have h_not_boxed_ne : ∀ {w0 : BitVec 64} {u : FullVal} {vs : List FullVal},
          FullRepr E.view w0 u → w0 &&& 3#64 ≠ 2#64 →
          u.exactEq (.tuple vs) = false ∧
            (FullVal.tuple vs).exactEq u = false ∧
            (∀ o, u.compareTerm V.names (.tuple vs) = some o → o ≠ .eq) ∧
            (∀ o, FullVal.compareTerm V.names (.tuple vs) u = some o → o ≠ .eq) := by
        intro w0 u vs ru hnb
        have hnt : ∀ ws, u ≠ .tuple ws := by
          rintro ws rfl
          cases ru with
          | legacy _ hcell => simp [isCell] at hcell
          | entity _ _ hent => cases hent
          | @tuple p _ hp8 hlt _ _ =>
            apply hnb
            apply BitVec.eq_of_toNat_eq
            have hlt2 : p + 2 < 2 ^ 64 := by omega
            change (BitVec.ofNat 64 (p + 2)).toNat &&& 3 = 2
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2,
              show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
            omega
        have ⟨hc1, hc2⟩ := FullVal.compareTerm_not_tuple_ne_eq V.names (vs := vs) hnt
        refine ⟨?_, ?_, hc1, hc2⟩
        · unfold FullVal.exactEq; cases u <;> first | rfl | exact (hnt _ rfl).elim
        · unfold FullVal.exactEq; cases u <;> first | rfl | exact (hnt _ rfl).elim
      have h_cmp_tuple_len_ne : ∀ {ws vs : List FullVal},
          ws.length ≠ vs.length →
          (FullVal.tuple ws).exactEq (.tuple vs) = false ∧
            (∀ o, (FullVal.tuple ws).compareTerm V.names (.tuple vs) = some o → o ≠ .eq) := by
        intro ws vs hne
        constructor
        · unfold FullVal.exactEq
          induction ws generalizing vs with
          | nil => cases vs <;> simp [FullVal.exactEqList] at hne ⊢
          | cons w0 ws' ih =>
            cases vs with
            | nil => simp [FullVal.exactEqList]
            | cons v0 vs' =>
              unfold FullVal.exactEqList
              have := ih (vs := vs') (by simpa using hne)
              simp [this]
        · intro o ho
          exact FullVal.compareTerm_tuple_len_ne V.names hne ho
      have h_cmp_of_code : ∀ {op0 : Std.U16} {cop : FullSsa.ExtCmp},
          200 ≤ op0.val → op0.val < 204 → BeamcProofs.SsaSym.cmpOfCode (op0.val - 200) = some cop →
          (cop = .eqExact ∨ cop = .neExact ∨ cop = .eq ∨ cop = .ne) := by
        intro op0 cop h1 h2 hc
        rcases (by omega : op0.val = 200 ∨ op0.val = 201 ∨ op0.val = 202 ∨ op0.val = 203)
          with d | d | d | d <;> rw [d] at hc <;> simp [BeamcProofs.SsaSym.cmpOfCode] at hc <;> subst hc <;> simp
      have h_decide_ne : ∀ {u1 u2 : FullVal} {cop : FullSsa.ExtCmp} {rr : Bool},
          (if exact then u1.exactEq u2 = false else
            (∀ o, u1.compareTerm V.names u2 = some o → o ≠ .eq)) →
          BeamcProofs.SsaSym.cmpOfCode (op.val - 200) = some cop →
          FullSsa.ExtCmp.result V.names u1 u2 cop = some rr →
          rr = !eq_op := by
        intro u1 u2 cop rr hne hcc hr
        rcases hop_cases with rfl | rfl | rfl | rfl
        · simp [BeamcProofs.SsaSym.cmpOfCode] at hcc; subst hcc
          have hex : exact = true := by simpa using hexact_spec
          have heq : eq_op = true := by simpa using heq_op_spec
          simp [hex] at hne; simp [FullSsa.ExtCmp.result] at hr
          rw [← hr, hne, heq]; rfl
        · simp [BeamcProofs.SsaSym.cmpOfCode] at hcc; subst hcc
          have hex : exact = true := by simpa using hexact_spec
          have heq : eq_op = false := by simpa using heq_op_spec
          simp [hex] at hne; simp [FullSsa.ExtCmp.result, Comparison.test] at hr
          rw [hne] at hr; cases rr <;> simp at hr; rw [heq]; rfl
        · simp [BeamcProofs.SsaSym.cmpOfCode] at hcc; subst hcc
          have hex : exact = false := by simpa using hexact_spec
          have heq : eq_op = true := by simpa using heq_op_spec
          simp [hex] at hne; simp [FullSsa.ExtCmp.result, Comparison.test] at hr
          cases hc : u1.compareTerm V.names u2 with
          | none => simp [hc] at hr
          | some o =>
            have ho := hne o hc
            simp [hc] at hr; rw [← hr, heq]
            cases o <;> simp_all
        · simp [BeamcProofs.SsaSym.cmpOfCode] at hcc; subst hcc
          have hex : exact = false := by simpa using hexact_spec
          have heq : eq_op = false := by simpa using heq_op_spec
          simp [hex] at hne; simp [FullSsa.ExtCmp.result, Comparison.test] at hr
          cases hc : u1.compareTerm V.names u2 with
          | none => simp [hc] at hr
          | some o =>
            have ho := hne o hc
            simp [hc] at hr; rw [← hr, heq]
            cases o <;> first | exact absurd rfl ho | rfl
      have h_tuple_eq_false_of_hdr_ne : ∀ {w0 : BitVec 64} {u : FullVal},
          FullRepr E.view w0 u → w0 &&& 3#64 = 2#64 →
          (∀ y : UInt64, E.view.stable (w0 - 2#64).toNat = some y →
            y ≠ makeHeader hdrTuple elems.val.length) →
          ∀ vs, vs.length = elems.val.length →
            u.exactEq (.tuple vs) = false ∧
              (FullVal.tuple vs).exactEq u = false ∧
              (∀ o, u.compareTerm V.names (.tuple vs) = some o → o ≠ .eq) ∧
              (∀ o, FullVal.compareTerm V.names (.tuple vs) u = some o → o ≠ .eq) := by
        intro w0 u ru hbox hne vs hlen
        match ru with
        | .tuple (p := p) (es := ws) hp8 hlt hlen_ws hst hre =>
          have ⟨_, hp_eq⟩ := h_box_tag rfl hp8 hlt
          rw [hp_eq] at hne
          have hbad := hne _ hst
          have hwl : ws.length ≠ vs.length := by
            intro e; apply hbad; rw [e, hlen]
          have ⟨hex, hcmp⟩ := h_cmp_tuple_len_ne hwl
          have ⟨hex2, hcmp2⟩ := h_cmp_tuple_len_ne hwl.symm
          exact ⟨hex, hex2, hcmp, hcmp2⟩
        | .legacy (v := v0) _ hcell =>
          have hnt : ∀ ws, v0 ≠ FullVal.tuple ws := fun _ e => by rw [e] at hcell; simp [isCell] at hcell
          have ⟨hc1, hc2⟩ := FullVal.compareTerm_not_tuple_ne_eq V.names (vs := vs) hnt
          exact ⟨by unfold FullVal.exactEq; cases v0 <;> first | rfl | (exact (hnt _ rfl).elim),
            by unfold FullVal.exactEq; cases v0 <;> first | rfl | (exact (hnt _ rfl).elim), hc1, hc2⟩
        | .entity (v := v0) _ _ hent =>
          have hnt : ∀ ws, v0 ≠ FullVal.tuple ws := fun _ e => by subst e; cases hent
          have ⟨hc1, hc2⟩ := FullVal.compareTerm_not_tuple_ne_eq V.names (vs := vs) hnt
          exact ⟨by unfold FullVal.exactEq; cases v0 <;> first | rfl | (exact (hnt _ rfl).elim),
            by unfold FullVal.exactEq; cases v0 <;> first | rfl | (exact (hnt _ rfl).elim), hc1, hc2⟩
        | .binary .. | .subBinary .. | .cons .. | .closure .. | .exportFun .. | .port .. | .flatMap .. | .hamtMap .. =>
          exact ⟨by unfold FullVal.exactEq; rfl, by unfold FullVal.exactEq; rfl,
            FullVal.compareTerm_not_tuple_ne_eq V.names (vs := vs) (fun _ e => by cases e)⟩
      have h_hdr_tuple : ∀ {wval : BitVec 64} {u : FullVal},
          FullRepr E.view wval u → wval.toNat % 4 = 2 →
          ∃ y, E.view.stable (wval - 2#64).toNat = some y ∧
            (y.toNat % 64 = 0 → ∃ es, u = .tuple es) := by
        intro wval u ru hb
        rcases BeamcProofs.Sim.ReprRules.TypeShape.classify ru with
          ⟨_, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, e⟩ |
          ⟨_, st, ar, har, hd, hk⟩ | ⟨_, _, _, _, e⟩
        · omega
        · omega
        · omega
        · omega
        · omega
        · refine ⟨_, hd, fun hz => ?_⟩
          have ⟨hst, h0⟩ : st < 64 ∧ (st = 0 → ∃ es, u = .tuple es) := by
            simp only [BeamcProofs.Sim.ReprRules.TypeShape.BoxedKind, hdrTuple, hdrFloat,
              hdrBignumPos, hdrBignumNeg, hdrRefcBin, hdrHeapBin, hdrSubBin, hdrFun, hdrExport,
              hdrMap, hdrRef, hdrResourceBin, hdrExtRef, hdrExtPid, hdrExtPort] at hk
            rcases hk with h | h | h | h | h | h | h | h | h
            · exact ⟨by have := h.1; omega, fun _ => h.2⟩
            all_goals
              have h1 := h.1
              exact ⟨by omega, fun e => absurd e (by omega)⟩
          have hmh : (makeHeader st ar).toNat = ar * 64 + st := by
            unfold makeHeader
            exact Nat.mod_eq_of_lt (by omega)
          rw [hmh] at hz
          exact h0 (by omega)
        · omega
      have hbox_mod_of : ρ w.val &&& 3#64 = 2#64 → (ρ w.val).toNat % 4 = 2 := fun hb => by
        have := congrArg BitVec.toNat hb
        change (ρ w.val).toNat &&& 3 = 2 at this
        have h3 : (3 : Nat) = 2 ^ 2 - 1 := rfl
        rw [h3, Nat.and_two_pow_sub_one_eq_mod] at this
        exact this
      have h_tuple_from_pre_hdr :
          ρ w.val &&& 3#64 = 2#64 →
          ∀ {xh : Std.U32}, certcheck_mach.path_check.word_at ar5 xh w (-2)#i64 ep = ok true →
            ρ xh.val = BitVec.ofNat 64 hdr.val →
            ∃ (p : Nat) (ws : List FullVal),
              ρ w.val = BitVec.ofNat 64 (p + 2) ∧ p % 8 = 0 ∧ p < 2 ^ 64 ∧
              ws.length < 2 ^ 58 ∧ E.view.stable p = some (makeHeader hdrTuple ws.length) ∧
              FullReprElems E.view (p + 8) ws ∧ voth = .tuple ws ∧ ws.length = elems.val.length := by
        intro hbox xh hxh hxhv
        obtain ⟨yh, hyh, hzero⟩ := h_hdr_tuple roth (hbox_mod_of hbox)
        obtain ⟨ah, hah, hah_addr⟩ := word_at_load hp hg5 hxh
        have hhv : (ρ xh.val).toNat = yh.toNat :=
          h_word_at_eq hah hah_addr (by
            have ha2 : (ρ w.val + I64.bv (-2)#i64).toNat = (ρ w.val - 2#64).toNat := by
              apply congrArg BitVec.toNat
              rw [BitVec.sub_eq_add_neg]; rfl
            rw [ha2]; exact hyh)
        have hyh_eq : yh.toNat = (makeHeader hdrTuple elems.val.length).toNat := by
          have h1 := congrArg BitVec.toNat hxhv
          rw [hhv] at h1
          rw [h1, BitVec.toNat_ofNat]
          have h2 := congrArg UInt64.toNat hhdr_eq
          simpa [UInt64.toNat_ofNat] using h2
        have hyh_mod : yh.toNat % 64 = 0 := by
          rw [hyh_eq]
          unfold makeHeader hdrTuple
          simp [UInt64.toNat_ofNat]
        obtain ⟨ws, hvt⟩ := hzero hyh_mod
        rw [hvt] at roth
        generalize hρw : ρ w.val = wval at roth
        cases roth with
        | legacy _ hcell => simp [isCell] at hcell
        | entity _ _ hent => cases hent
        | @tuple p _ hp8 hlt hlen_ws hst hre =>
          have ⟨_, hbase⟩ := h_box_tag hρw hp8 hlt
          rw [hbase] at hyh
          rw [hyh] at hst
          have hst_eq := Option.some.inj hst
          have heq_hdr : makeHeader hdrTuple ws.length = makeHeader hdrTuple elems.val.length :=
            UInt64.toNat_inj.mp (by rw [← hst_eq]; exact hyh_eq)
          have hlen_eq : ws.length = elems.val.length :=
            (makeHeader_injective (by decide) (by decide) hlen_ws hle58 heq_hdr).2
          exact ⟨p, ws, rfl, hp8, hlt, hlen_ws, by rwa [hst_eq] at hyh, hre, hvt, hlen_eq⟩
      cases want_eq with
      | true =>
        simp only [↓reduceIte] at h
        split at h
        swap
        · ok_inj h; exact h.1.elim
        rename_i hisb
        split at h
        swap
        · ok_inj h; exact h.1.elim
        rename_i hhdro
        replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨b3, ar7⟩, hb3, h⟩ := h
        obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
        have hbox := hbox_of hisb
        obtain ⟨xh, hxh, hxhv⟩ := pre_header_sound_local hp hov hallT (by simpa [hhdro] using hhdr_ok) hg5
        have helems := (elems_match_imm_sound hb3 hp hov (Wexpand.Grows.refl _) hallT).1 rfl
        have hvoth_eq : voth = vlit := by
          rw [hvlit]
          obtain ⟨p, ws, hρw, hp8, hlt, -, -, hre, hv_eq, hlen_eq⟩ :=
            h_tuple_from_pre_hdr hbox hxh hxhv
          rw [hv_eq]
          apply congrArg FullVal.tuple
          refine h_elems_eq ws hre hlen_eq hesLit_len fun k hk => ?_
          obtain ⟨xk, ak, hxk, hak_addr, hxkv⟩ := helems k (by simpa using hk)
          obtain ⟨yk, hyk, -⟩ := h_elems_repr_at k hre (by omega : k < ws.length)
          have hlt_slot : p + 8 + 8 * k < 2 ^ 64 := h_stable_lt hyk
          have hslot_addr : (ρ w.val + BitVec.ofInt 64 (8 * (Int.ofNat k + 1) - 2)).toNat = p + 8 + 8 * k := by
            have hpt2 : (ρ w.val).toNat = p + 2 := (h_box_tag hρw hp8 hlt).1
            rw [BitVec.toNat_add, hpt2]
            have hof : (BitVec.ofInt 64 (8 * (Int.ofNat k + 1) - 2)).toNat = 8 * (k + 1) - 2 := by
              have hof_nat : (8 * (Int.ofNat k + 1) - 2 : Int) = Int.ofNat (8 * (k + 1) - 2) := by
                have hge : 2 ≤ 8 * (k + 1) := by omega
                simp only [Int.ofNat_eq_coe]
                rw [Int.ofNat_sub hge]
                push_cast; rfl
              rw [hof_nat]
              show (BitVec.ofNat 64 (8 * (k + 1) - 2)).toNat = 8 * (k + 1) - 2
              rw [BitVec.toNat_ofNat]
              exact Nat.mod_eq_of_lt (by omega)
            rw [hof]; omega
          have hval := h_word_at_eq (off := ⟨BitVec.ofInt 64 (8 * (Int.ofNat k + 1) - 2)⟩) hxk hak_addr
            (by rw [hslot_addr]; exact hyk)
          have hxkn := congrArg BitVec.toNat hxkv
          rw [hval] at hxkn
          exact ⟨⟨yk, hyk, by simpa using hxkn⟩, (hesLit k hk).1 E.view⟩
        subst hvoth_eq
        rcases horder with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · have heq : r = eq_op := eq_word_sound roth roth (show eqWordTruth c = some eq_op by
            rcases hop_cases with rfl | rfl | rfl | rfl <;>
              simp [BeamcProofs.SsaSym.cmpOfCode] at hcc <;> subst hcc <;>
              simp [heq_op_spec, eqWordTruth]) hr
          rw [heq]
          cases eq_op <;> cases holds <;> simp at hwant_spec ⊢
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hwe_false : eq_op ≠ holds := by
          cases eq_op <;> cases holds <;> simp at hwant_spec ⊢
        have h_want_eq_op : (!eq_op) = holds := by
          cases eq_op <;> cases holds <;> simp at hwe_false ⊢
        rw [← h_want_eq_op]
        have hpair_ne : (if exact then va.exactEq vb = false else
            (∀ o, va.compareTerm V.names vb = some o → o ≠ .eq)) := by
          -- Split on the three arms of `want_eq = false`: `not_boxed`, `is_boxed && hdr_ne`, `is_boxed && hdr_ok && elems_match_imm false`.
          split at h
          · rename_i hnb
            have hnb' := hnbox_of hnb
            have ⟨hex, hex2, hc1, hc2⟩ := h_not_boxed_ne roth hnb' (vs := esLit)
            rw [hvlit] at horder
            rcases horder with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · cases exact <;> [exact hc1; exact hex]
            · cases exact <;> [exact hc2; exact hex2]
          · split at h
            swap
            · ok_inj h; exact h.1.elim
            rename_i hisb
            have hbox := hbox_of hisb
            split at h
            · rename_i hhn
              obtain ⟨xh, hxh, hxhv⟩ := lit_cmp_word_imm_sound
                (w := w) (off := (-2)#i64) (ep := ep) (imm := hdr_imm) (want_eq := false)
                (by simpa [hhn] using hhdr_ne) hp hgt6 hallT
              simp only [Bool.false_eq_true, ↓reduceIte] at hxhv
              obtain ⟨ah, hah, hah_addr⟩ := word_at_load hp hgt6 hxh
              have hne_hdr : ∀ y : UInt64, E.view.stable (ρ w.val - 2#64).toNat = some y →
                  y ≠ makeHeader hdrTuple elems.val.length := by
                intro y hy e
                have ha2 : (ρ w.val + I64.bv (-2)#i64).toNat = (ρ w.val - 2#64).toNat := by
                  apply congrArg BitVec.toNat; rw [BitVec.sub_eq_add_neg]; rfl
                have hv := h_word_at_eq hah hah_addr (by rw [ha2]; exact hy)
                apply hxhv
                rw [hhdr_immv]
                apply BitVec.eq_of_toNat_eq
                have h2 := congrArg UInt64.toNat hhdr_eq
                rw [hv, e, BitVec.toNat_ofNat]
                simpa [UInt64.toNat_ofNat] using h2.symm
              have ⟨hex, hex2, hc1, hc2⟩ := h_tuple_eq_false_of_hdr_ne roth hbox hne_hdr esLit hesLit_len
              rw [hvlit] at horder
              rcases horder with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · cases exact <;> [exact hc1; exact hex]
              · cases exact <;> [exact hc2; exact hex2]
            · split at h
              swap
              · ok_inj h; exact h.1.elim
              rename_i hho
              replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨b3, ar7⟩, hb3, h⟩ := h
              obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
              obtain ⟨k, hk, xk, ak, hxk, hak_addr, hxkv⟩ :=
                (elems_match_imm_sound hb3 hp hov (Wexpand.Grows.refl _) hallT).2 rfl
              have hk' : k < elems.val.length := by simpa using hk
              have ⟨himm_k, hnsmall_k⟩ := helems_ok _ (List.getElem_mem hk)
              obtain ⟨xh, hxh, hxhv⟩ := pre_header_sound_local hp hov hallT (by simpa [hho] using hhdr_ok) hg5
              obtain ⟨p, ws, hρw, hp8, hlt, -, -, hre, hv_eq, hlen_eq⟩ :=
                h_tuple_from_pre_hdr hbox hxh hxhv
              obtain ⟨yk, hyk, hrk⟩ := h_elems_repr_at k hre (by omega : k < ws.length)
              have hlt_slot : p + 8 + 8 * k < 2 ^ 64 := h_stable_lt hyk
              have hslot_addr : (ρ w.val + BitVec.ofInt 64 (8 * (Int.ofNat k + 1) - 2)).toNat = p + 8 + 8 * k := by
                have hpt2 : (ρ w.val).toNat = p + 2 := (h_box_tag hρw hp8 hlt).1
                rw [BitVec.toNat_add, hpt2]
                have hof : (BitVec.ofInt 64 (8 * (Int.ofNat k + 1) - 2)).toNat = 8 * (k + 1) - 2 := by
                  have hof_nat : (8 * (Int.ofNat k + 1) - 2 : Int) = Int.ofNat (8 * (k + 1) - 2) := by
                    have hge : 2 ≤ 8 * (k + 1) := by omega
                    simp only [Int.ofNat_eq_coe]
                    rw [Int.ofNat_sub hge]
                    push_cast; rfl
                  rw [hof_nat]
                  show (BitVec.ofNat 64 (8 * (k + 1) - 2)).toNat = 8 * (k + 1) - 2
                  rw [BitVec.toNat_ofNat]
                  exact Nat.mod_eq_of_lt (by omega)
                rw [hof]; omega
              have hval := h_word_at_eq (off := ⟨BitVec.ofInt 64 (8 * (Int.ofNat k + 1) - 2)⟩) hxk hak_addr
                (by rw [hslot_addr]; exact hyk)
              have hword_ne : BitVec.ofNat 64 yk.toNat ≠ BitVec.ofNat 64 elems.val[k].val := by
                intro e
                apply hxkv
                apply BitVec.eq_of_toNat_eq
                rw [hval]
                simpa using congrArg BitVec.toNat e
              have hel_ex_ne : (ws[k]'(by omega)).exactEq (esLit[k]'(by omega)) = false := by
                by_contra he
                have htrue : (ws[k]'(by omega)).exactEq (esLit[k]'(by omega)) = true := by
                  revert he; cases (ws[k]'(by omega)).exactEq (esLit[k]'(by omega)) <;> simp
                have hiff := imm_exactEq_iff hrk ((hesLit k hk').1 E.view) (.inr (by
                  apply BitVec.eq_of_toNat_eq; simpa using himm_k))
                exact hword_ne (hiff.mp htrue)
              have hel_ex_ne2 : (esLit[k]'(by omega)).exactEq (ws[k]'(by omega)) = false := by
                by_contra he
                have htrue : (esLit[k]'(by omega)).exactEq (ws[k]'(by omega)) = true := by
                  revert he; cases (esLit[k]'(by omega)).exactEq (ws[k]'(by omega)) <;> simp
                have hiff := imm_exactEq_iff ((hesLit k hk').1 E.view) hrk (.inl (by
                  apply BitVec.eq_of_toNat_eq; simpa using himm_k))
                exact hword_ne (hiff.mp htrue).symm
              have hex_false : (FullVal.tuple ws).exactEq (.tuple esLit) = false := by
                unfold FullVal.exactEq; exact h_exact_eq_list_false (by omega) (by omega) hel_ex_ne
              have hex_false2 : (FullVal.tuple esLit).exactEq (.tuple ws) = false := by
                unfold FullVal.exactEq; exact h_exact_eq_list_false (by omega) (by omega) hel_ex_ne2
              rw [hv_eq, hvlit] at horder
              rcases horder with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · cases exact
                · intro o ho
                  have himm_el := (hesLit k hk').2 (by simpa using hnsmall_k rfl)
                  have hel_ne : ws[k]'(by omega) ≠ esLit[k]'(by omega) := by
                    intro e
                    rcases himm_el with ⟨id, hid⟩ | hnil
                    · rw [e, hid] at hel_ex_ne; simp [FullVal.exactEq] at hel_ex_ne
                    · rw [e, hnil] at hel_ex_ne; simp [FullVal.exactEq] at hel_ex_ne
                  exact FullVal.compareTerm_tuple_elem_imm_ne_eq facts.litTuples.1
                    (by omega) (by omega) (.inl himm_el) hel_ne ho
                · exact hex_false
              · cases exact
                · intro o ho
                  have himm_el := (hesLit k hk').2 (by simpa using hnsmall_k rfl)
                  have hel_ne : ws[k]'(by omega) ≠ esLit[k]'(by omega) := by
                    intro e
                    rcases himm_el with ⟨id, hid⟩ | hnil
                    · rw [e, hid] at hel_ex_ne; simp [FullVal.exactEq] at hel_ex_ne
                    · rw [e, hnil] at hel_ex_ne; simp [FullVal.exactEq] at hel_ex_ne
                  exact FullVal.compareTerm_tuple_elem_imm_ne_eq facts.litTuples.1
                    (by omega) (by omega) (.inr himm_el) hel_ne.symm ho
                · exact hex_false2
        exact h_decide_ne hpair_ne hcc hr
    exact condIs_of hcv (by rw [hres_eq])

set_option maxHeartbeats 2000000 in
/-- **`W_TERM_CMP`**: a term comparison from the exact literal-tuple rule, the resolved runtime
compare, two smalls' order, an immediate operand, the inline equality tests, or a runtime compare of
an earlier epoch since the last collection. -/
theorem rule_sound_W_TERM_CMP : RuleSoundRun Wexpand.WexpandSideAt certcheck_word.W_TERM_CMP RunFacts := by
  intro ar ps pre cond lit holds pol ep work ar' work' f V E ρ h hov hin hp hep vs hpre hlits hlit
    hsome hll hpl hsl hawf hsP hsQ facts
  obtain ⟨c1, c6, c11, c18, c20, c23, c26, c27, c28⟩ := W_codes
  have c30 : certcheck_word.W_PRIM_BOOL = 30#u16 := by unfold certcheck_word.W_PRIM_BOOL; rfl
  obtain ⟨n1, n6, n11, n18, n20, n23, n26, n27⟩ := codes28
  rw [c28] at h
  unfold certcheck_mach.path_check.word_rule at h
  simp only [c1, c6, c11, c18, c20, c23, c26, c27, c28, c30, n1, n6, n11, n18, n20, n23, n26, n27,
    W_LIT_SAME_eq, (eq_false (by decide) : ((28#u16 : Std.U16) = 29#u16) = False),
    (eq_false (by decide) : ((28#u16 : Std.U16) = 30#u16) = False),
    ite_false, ↓reduceIte] at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨n, hn, h⟩ := h
  have hget := BeamcProofs.CertCheck.ArenaOk.get_ok hn
  cases n with
  | Op op a b =>
    simp only at h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨bl, ar0, w0⟩, hlt_rule, h⟩ := h
    cases bl
    · simp only [uncurry_apply_pair, Bool.false_eq_true, ite_false] at h
      have g_lt : Wexpand.Grows ar ar0 := grows_of_gtw (g := fun x => x.2.1) gtw_exact_eq_lit_tuple_rule hlt_rule
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨alv, halv, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨now, hnow, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨wa, ar1, work1⟩, hwa, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨ar2, work2, wb⟩, hwb, h⟩ := h
      obtain ⟨hwa0, -, h⟩ := rule_gate h
      rcases term_cmp_any h hwa0 hov hin hp hpre hlit hawf facts with ⟨g2, dec⟩ | ⟨ar6, g6, h⟩
      swap
      · have g1 := second_grows (second_opnd hwb)
        have g0 := Wexpand.wexpandFrameThm _ _ _ _ _ _ _ _ _ hwa
        exact term_cmp_carried_cond h (.inl (prefix_get (g_lt.1.trans (g0.1.trans (g1.1.trans g6.1))) hget))
          hov hin hp vs hlits hlit hsome hawf facts
      exact cmp_cond Wexpand.wexpandSoundThm (prefix_get g_lt.1 hget) hwa (second_opnd hwb) hwa0 g2 hov hp hep vs
        (hlits now hnow) hsome hawf (hsP alv halv now hnow) (alive_deref (facts.alive alv halv)) dec
    · simp only [uncurry_apply_pair, ite_true] at h
      ok_inj h; obtain ⟨-, rfl, rfl⟩ := h
      exact exact_eq_lit_tuple_cond Wexpand.wexpandSoundThm hlt_rule hget hov hp hep vs hpre hlits hlit
        hsome hawf hsP facts
  | Fails op a b =>
    simp only at h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨op1, hop1, h⟩ := h
    simp only [lift] at hop1; ok_inj hop1; subst hop1
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨bl, ar0, w0⟩, hlt_rule, h⟩ := h
    cases bl
    · simp only [uncurry_apply_pair, Bool.false_eq_true, ite_false] at h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨alv, halv, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨now, hnow, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨wa, ar1, work1⟩, hwa, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨ar2, work2, wb⟩, hwb, h⟩ := h
      obtain ⟨hwa0, -, h⟩ := rule_gate h
      rcases term_cmp_any h hwa0 hov hin hp hpre hlit hawf facts with ⟨-, dec⟩ | ⟨ar6, -, h⟩
      · exact (cmpOp_fails dec.1).elim
      · exact term_cmp_carried_cond h (.inr ⟨op, rfl⟩) hov hin hp vs hlits hlit hsome hawf facts
    · simp only [uncurry_apply_pair, ite_true] at h
      ok_inj h; obtain ⟨-, rfl, rfl⟩ := h
      -- `op ||| 32768#u16` has bit 15 set, so `exact_eq_lit_tuple_rule` cannot return `true`
      unfold certcheck_mach.path_check.exact_eq_lit_tuple_rule at hlt_rule
      by_cases hlo : (op ||| 32768#u16) >= ssa_sym.ssa.OP_CMP
      swap
      · rw [ite_eq_right hlo] at hlt_rule; ok_inj hlt_rule; cases hlt_rule.1
      rw [ite_eq_left hlo] at hlt_rule
      replace hlt_rule := (bind_eq_ok _ _ _).mp hlt_rule; obtain ⟨i, hi, hlt_rule⟩ := hlt_rule
      by_cases hhi : (op ||| 32768#u16) <= i
      swap
      · rw [ite_eq_right hhi] at hlt_rule; ok_inj hlt_rule; cases hlt_rule.1
      rw [ite_eq_left hhi] at hlt_rule
      have hle : (op ||| 32768#u16).val ≤ i.val := (UScalar.le_equiv _ _).mp hhi
      have hiv : i.val = 203 := by rw [add16_val hi, opCmp_val]; rfl
      have hhi' : (op ||| 32768#u16).val ≥ 32768 := by
        by_contra hlt
        have hlt' : (op.bv ||| 32768#16).toNat < 2 ^ 15 := by
          have : (op ||| 32768#u16).val = (op.bv ||| 32768#16).toNat := rfl
          omega
        have hbit : (op.bv ||| 32768#16).toNat.testBit 15 = false :=
          Nat.testBit_eq_false_of_lt hlt'
        have htrue : (op.bv ||| 32768#16).toNat.testBit 15 = true := by
          rw [BitVec.toNat_or, Nat.testBit_or]
          exact Bool.or_eq_true_iff.mpr (.inr (by decide))
        rw [htrue] at hbit; cases hbit
      omega
  | _ => simp at h

end BeamcProofs.RouteB.Cut.Word
