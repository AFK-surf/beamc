import BeamcProofs.RouteB.Checker.WordOpnds
import BeamcProofs.RouteB.Checker.WordRuleHdr
import BeamcProofs.RouteB.Checker.WordSays
import BeamcProofs.RouteB.Checker.SideOf

/-!
# `W_FUN_ARITY` and `W_PRIM_BOOL` (DECIDE-SOUND (a); V1b)

* `W_FUN_ARITY` (`fun_arity_rule`): decides `is_function(fun, arity)` on a local closure (`HDR_FUN`).
  Premises say `w_fun` is boxed (`w_fun & 3 == 2`) with header subtag `HDR_FUN` in epoch `ep`, and
  the literal tests the 4-byte entry arity at `Load(w_fun + 6, ep) + 24` equal to the unboxed
  small integer `w_arity >>> 4` (with `w_arity & 0xF == 0xF`).
* `W_PRIM_BOOL` (`prim_bool_rule`): decides a `Node.Val` produced by an admitted `PrimResult::Query`
  `B_PRIM` barrier (whose value lane is `.Bool`, `0` or `1`) and still alive in epoch `ep`.
-/

namespace BeamcProofs.RouteB.Cut.Word

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.Checker.JustifiesFrame
open BeamcProofs.Sim.ReprRules.TypeShape (BoxedKind classify and3_iff sub2_toNat)

/-! ## Memory & representation helpers -/

/-- A little-endian 32-bit zero-extended load equals the low 32 bits of the 64-bit load at the
same address. -/
theorem read32_eq_ofNat_read64_mod (m : Memory) (p : BitVec 64) :
    m.read32 p = BitVec.ofNat 64 ((m.read64 p).toNat % 2 ^ 32) := by
  unfold Memory.read32 Memory.read64
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, BitVec.getLsbD_append,
    Nat.testBit_mod_two_pow, BitVec.testBit_toNat, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp only [h32, decide_true, Bool.true_and]
    simp only [show ∀ x : Nat, x - 8 - 8 = x - 16 by intros; omega,
      show ∀ x : Nat, x - 16 - 8 = x - 24 by intros; omega,
      show ∀ x : Nat, x - 24 - 8 = x - 32 by intros; omega]
    split_ifs <;> first | rfl | omega
  · simp only [h32, decide_false, Bool.false_and]
    simp only [show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega,
      show ¬(i - 8 - 8 < 8) by omega, ↓reduceIte]
    exact BitVec.getLsbD_of_ge (m (p + 3#64)) (i - 8 - 8 - 8) (by omega)

/-- The subtag of a `HDR_FUN` header uniquely identifies a function value. -/
theorem boxedKind_fun {st : Nat} {v : FullVal} (h : BoxedKind st v) (hst : st = hdrFun) :
    ∃ fr caps, v = .fn fr caps := by
  simp only [BoxedKind, hdrTuple, hdrFloat, hdrBignumPos, hdrBignumNeg, hdrRefcBin, hdrHeapBin,
    hdrSubBin, hdrFun, hdrExport, hdrMap, hdrRef, hdrResourceBin, hdrExtRef, hdrExtPid,
    hdrExtPort] at h hst
  subst hst
  rcases h with h | h | h | h | h | h | h | h | h
  · exact absurd h.1 (by omega)
  · exact absurd h.1 (by omega)
  · exact absurd h.1 (by omega)
  · exact absurd h.1 (by omega)
  · exact h.2
  · exact absurd h.1 (by omega)
  · exact absurd h.1 (by omega)
  · exact absurd h.1 (by omega)
  · exact absurd h.1 (by omega)

/-- `and` with `60` (`0x3C`) ignores the upper bits `ar * 64`. -/
private theorem and60_add_mul64 (ar st : Nat) : (ar * 64 + st) &&& 60 = st &&& 60 := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_and]
  by_cases hk : k < 6
  · have hmod : (ar * 64 + st) % 64 = st % 64 := by omega
    have hd : ∀ x : Nat, (x / 2 ^ k) % 2 = ((x % 64) / 2 ^ k) % 2 := fun x => by
      interval_cases k <;> omega
    simp only [Nat.testBit_eq_decide_div_mod_eq]
    rw [hd (ar * 64 + st), hd st, hmod]
  · have h0 : Nat.testBit 60 k = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have : 60 / 2 ^ k = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le (by decide : 60 < 2 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
    simp [h0]

/-- Helper: a `FullRepr` of `.fn fr caps` with a `HDR_FUN` header is a local closure. -/
private theorem closure_of_fn_hdr {h : HeapView} {w : BitVec 64} {fr : FunRef} {caps : List FullVal}
    {ar : Nat} (r : FullRepr h w (.fn fr caps))
    (lt : ∀ n y, h.stable n = some y → n < 2 ^ 64)
    (har : ar < 2 ^ 58)
    (hd0 : h.stable (w - 2#64).toNat = some (makeHeader hdrFun ar)) :
    ∃ m index arity fe caps_len,
      fr = .local m index arity ∧
      arity < 2 ^ 32 ∧
      fe < 2 ^ 64 ∧
      h.stable (w + 6#64).toNat = some (UInt64.ofNat fe) ∧
      h.stable (fe + funEntryArityOffset) = some (UInt64.ofNat (arity + caps_len * 2 ^ 32)) := by
  suffices aux : ∀ {w0 : BitVec 64} {v0 : FullVal}, FullRepr h w0 v0 →
      w0 = w → v0 = .fn fr caps →
      ∃ m index arity fe caps_len,
        fr = .local m index arity ∧
        arity < 2 ^ 32 ∧
        fe < 2 ^ 64 ∧
        h.stable (w + 6#64).toNat = some (UInt64.ofNat fe) ∧
        h.stable (fe + funEntryArityOffset) = some (UInt64.ofNat (arity + caps_len * 2 ^ 32)) from
    aux r rfl rfl
  intro w0 v0 r0 hw0 hv
  cases r0
  case legacy =>
    rename_i hc r_leg
    clear hc
    rw [hv] at r_leg
    unfold RefinesLegacyWord at r_leg
    obtain ⟨old, hrv, heq⟩ := r_leg
    cases old <;> simp [FullVal.ofVal] at heq
    generalize wordU w0 = uw at hrv
    cases hrv
  case entity _ _ e =>
    cases e <;> cases hv
  case binary => cases hv
  case subBinary => cases hv
  case cons => cases hv
  case tuple => cases hv
  case port => cases hv
  case flatMap => cases hv
  case hamtMap => cases hv
  case exportFun p _ _ _ _ hplt hd _ _ _ _ _ _ =>
    have hw : (BitVec.ofNat 64 (p + 2)).toNat = p + 2 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hp_eq' : (BitVec.ofNat 64 (p + 2) - 2#64).toNat = p := by
      rw [BitVec.toNat_sub, show (2#64 : BitVec 64).toNat = 2 from rfl, hw]
      omega
    have hd0' : h.stable p = some (makeHeader hdrFun ar) := by
      rw [← hw0] at hd0
      rwa [hp_eq'] at hd0
    rw [hd] at hd0'
    simp only [Option.some.injEq] at hd0'
    have hst_lt : hdrExport < 64 := by unfold hdrExport; decide
    have h1 : (makeHeader hdrExport 3).toNat = 3 * 64 + hdrExport :=
      makeHeader_toNat hdrExport 3 hst_lt (by decide)
    have hsub' := congrArg (fun x : UInt64 => x.toNat &&& 60) hd0'
    rw [h1, and60_add_mul64] at hsub'
    have hst_fun : hdrFun < 64 := by unfold hdrFun; decide
    have h2 : (makeHeader hdrFun ar).toNat = ar * 64 + hdrFun :=
      makeHeader_toNat hdrFun ar hst_fun har
    rw [h2, and60_add_mul64] at hsub'
    simp [hdrExport, hdrFun] at hsub'
  case closure p fe m index arity hi code caps0 hp hplt hclen _ hfe hstfe _ _ harity hst_ar _ _ _ _ _ _ =>
    cases hv
    have hw : (BitVec.ofNat 64 (p + 2)).toNat = p + 2 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hp8_lt : p + 8 < 2 ^ 64 := lt _ _ hstfe
    have hst_fe : h.stable (w + 6#64).toNat = some (UInt64.ofNat fe) := by
      have haddr : (BitVec.ofNat 64 (p + 2) + 6#64).toNat = p + 8 := by
        have e6 : (6#64 : BitVec 64).toNat = 6 := rfl
        rw [BitVec.toNat_add, hw, e6, Nat.mod_eq_of_lt (by omega)]
      rw [← hw0, haddr]
      exact hstfe
    exact ⟨m, index, arity, fe, caps.length, rfl, harity, hfe, hst_fe, hst_ar⟩

/-- A boxed word whose header subtag is `HDR_FUN` represents a local closure whose `FunEntry`
pointer is at `w + 6` and whose 32-bit arity field is at `fe + 24`. -/
theorem closure_of_header_fun {h : HeapView} {w : BitVec 64} {v : FullVal} (r : FullRepr h w v)
    (lt : ∀ n y, h.stable n = some y → n < 2 ^ 64) (hb : w.toNat % 4 = 2)
    {y : UInt64} (hy : h.stable (w - 2#64).toNat = some y) (hsub : y.toNat &&& 60 = hdrFun) :
    ∃ m index arity caps fe caps_len,
      v = .fn (.local m index arity) caps ∧
      arity < 2 ^ 32 ∧
      fe < 2 ^ 64 ∧
      h.stable (w + 6#64).toNat = some (UInt64.ofNat fe) ∧
      h.stable (fe + funEntryArityOffset) = some (UInt64.ofNat (arity + caps_len * 2 ^ 32)) := by
  rcases classify r with ⟨_, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, e⟩ |
    ⟨_, st, ar, har, hd, hk⟩ | ⟨_, _, _, _, e⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [hd] at hy
    cases hy
    have hst_lt : st < 64 := by
      simp only [BoxedKind, hdrTuple, hdrFloat, hdrBignumPos, hdrBignumNeg, hdrRefcBin, hdrHeapBin,
        hdrSubBin, hdrFun, hdrExport, hdrMap, hdrRef, hdrResourceBin, hdrExtRef, hdrExtPid,
        hdrExtPort] at hk
      rcases hk with h | h | h | h | h | h | h | h | h <;> (have := h.1; omega)
    rw [makeHeader_toNat _ _ hst_lt har, and60_add_mul64] at hsub
    have hst : st = hdrFun := by
      simp only [BoxedKind, hdrTuple, hdrFloat, hdrBignumPos, hdrBignumNeg, hdrRefcBin, hdrHeapBin,
        hdrSubBin, hdrFun, hdrExport, hdrMap, hdrRef, hdrResourceBin, hdrExtRef, hdrExtPid,
        hdrExtPort] at hk hsub
      rcases hk with h | h | h | h | h | h | h | h | h
      · have := h.1; subst this; simp at hsub
      · have := h.1; subst this; simp at hsub
      · rcases h.1 with e | e <;> (subst e; simp at hsub)
      · rcases h.1 with e | e | e <;> (subst e; simp at hsub)
      · rcases h.1 with e | e
        · exact e
        · subst e; simp at hsub
      · have := h.1; subst this; simp at hsub
      · rcases h.1 with e | e | e <;> (subst e; simp at hsub)
      · have := h.1; subst this; simp at hsub
      · have := h.1; subst this; simp at hsub
    subst hst
    obtain ⟨fr, caps, rfl⟩ := boxedKind_fun hk rfl
    obtain ⟨m, index, arity, fe, caps_len, rfl, harity, hfe, hstfe, hst_ar⟩ :=
      closure_of_fn_hdr r lt har hd
    exact ⟨m, index, arity, caps, fe, caps_len, rfl, harity, hfe, hstfe, hst_ar⟩
  · omega

/-- For any represented small integer (`w & 0xF = 0xF`), logical right shift by 4 matches
equality against an unsigned 32-bit arity: negative small ints have bit 63 set, so `w >>> 4`
is `≥ 2^59 > 2^32 > arity`, matching `(n : Int) ≠ (arity : Int)`. -/
theorem small_shr_eq_arity {h : HeapView} {w : BitVec 64} {v : FullVal} {arity : Nat}
    (r : FullRepr h w v) (hsm : w &&& 15#64 = 15#64) (har : arity < 2 ^ 32) :
    ∃ n : Int, v = .int n ∧ ((BitVec.ofNat 64 arity = w >>> 4) ↔ n = (arity : Int)) := by
  have hmod : w.toNat % 16 = 15 := by
    have := congrArg BitVec.toNat hsm
    rw [BitVec.toNat_and] at this
    change w.toNat &&& 15 = 15 at this
    rwa [Nat.and_two_pow_sub_one_eq_mod (n := 4)] at this
  have hof : (BitVec.ofNat 64 arity).toNat = arity := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hshr : (w >>> 4).toNat = w.toNat / 16 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hv_int : ∃ n : Int, v = .int n := by
    rcases classify r with ⟨n, hv, _⟩ | ⟨_, _, _, e⟩ | ⟨_, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, e⟩ |
      ⟨e, _, _, _, _, _⟩ | ⟨_, _, _, _, e⟩
    · exact ⟨n, hv⟩
    all_goals omega
  obtain ⟨n, rfl⟩ := hv_int
  cases r with
  | @legacy w _ hr hc =>
    obtain ⟨old, ro, heq⟩ := hr
    have hw := BeamcProofs.Sim.ReprRules.TypeShape.toNat_wordU' w
    generalize wordU w = u at ro hw
    cases ro with
    | @small n' hn =>
      have hn_eq : n' = n := by
        simp [FullVal.ofVal] at heq
        exact heq
      subst hn_eq
      refine ⟨n', rfl, ?_⟩
      have hwn : w.toNat = (encodeSmall n').toNat := hw.symm
      have henc : (encodeSmall n').toNat = ((n' * 16 + 15) % (2 ^ 64 : Int)).toNat := by
        unfold encodeSmall UInt64.ofInt
        rw [UInt64.toNat_ofNat']
        omega
      by_cases hn0 : 0 ≤ n'
      · have hlt : (n' * 16 + 15 : Int) < 2 ^ 64 := by
          unfold IsFixnum fixMin fixMax at hn; omega
        have hw_eq : w.toNat = n'.toNat * 16 + 15 := by
          rw [hwn, henc]; omega
        constructor
        · intro eq
          have hnt : w.toNat / 16 = arity := by
            have := congrArg BitVec.toNat eq; rw [hof, hshr] at this; exact this.symm
          omega
        · intro eq
          apply BitVec.eq_of_toNat_eq; rw [hof, hshr]; omega
      · have hge : 2 ^ 63 ≤ w.toNat := by
          unfold IsFixnum fixMin fixMax at hn; rw [hwn, henc]; omega
        constructor
        · intro eq
          have hnt : w.toNat / 16 = arity := by
            have := congrArg BitVec.toNat eq; rw [hof, hshr] at this; exact this.symm
          omega
        · intro eq; omega
    | @bignum p _ _ al lt _ _ _ _ _ =>
      exfalso
      have hp : w.toNat = p + 2 := by rw [← hw, ptr_toNat al lt (by decide)]
      omega
    | atom _ | nil | pid _ | cons | tuple | float _ _ _ _ =>
      simp [FullVal.ofVal] at heq
  | entity _ _ e => cases e

/-- `TypeTest.check .functionArity` on a local closure and an integer. -/
theorem check_functionArity_local {m index arity : Nat} {caps : List FullVal} {n : Int} :
    TypeTest.check .functionArity [.fn (.local m index arity) caps, .int n] =
      some (n == (arity : Int)) := by
  show TypeTest.check .functionArity [.fn (.local m index arity) caps, .int n] =
    some (n == (arity : Int))
  simp only [TypeTest.check, FullVal.typeTestOperand, Bool.and_self, ↓reduceIte]
  rfl

/-! ## Soundness of `fun_arity_rule`'s helpers -/

section FunArityHelpers

variable {T : BeamcCore.Opt.ssa_sym.sym.Arena} {E : WEnv} {ρ : Nat → BitVec 64}

/-- `fun_arity_rule_loop`: some premise in `pre` says the header subtag of `w_fun` equals `HDR_FUN`. -/
theorem fun_arity_loop_sound (hp : PathVal (wArena T) E ρ) (hov : T.overflow = false)
    (hva : Wexpand.ViewAgreesAll E)
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {pre : certcheck_word.Lits} (hl : LitsTrue ρ pre)
    {w_fun ep hdr_fun : Std.U32} {v : alloc.vec.Vec (Std.U32 × Bool)}
    (hep : E.epoch = ep.val)
    (h : certcheck_mach.path_check.fun_arity_rule_loop ar pre w_fun ep hdr_fun false 0#usize
      = ok (ar1, v, true))
    (g : Wexpand.Grows ar1 T)
    (hhdr : ρ hdr_fun.val = BitVec.ofNat 64 hdrFun) :
    ∀ {y : UInt64}, E.view.stable (ρ w_fun.val - 2#64).toNat = some y → y.toNat &&& 60 = hdrFun := by
  unfold certcheck_mach.path_check.fun_arity_rule_loop at h
  have hgoal : (∃ n np sub a0 a1 a3 eqc,
      (n, np) ∈ pre.v.val ∧
      certcheck_mach.path_check.header_subtag_of a0 n w_fun ep = ok (some sub, a1) ∧
      ssa_sym.sym.cond_code beamc_core.mach.Cond.Eq = ok eqc ∧
      certcheck_mach.path_check.lit_says a1 n np eqc sub hdr_fun true = ok (true, a3) ∧
      Wexpand.Grows a0 a1 ∧ Wexpand.Grows a3 ar1) := by
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun (st : BeamcCore.Opt.ssa_sym.sym.Arena × Bool × Usize) =>
        st.2.1 = true → ∃ n np sub a0 a1 a3 eqc,
          (n, np) ∈ pre.v.val ∧
          certcheck_mach.path_check.header_subtag_of a0 n w_fun ep = ok (some sub, a1) ∧
          ssa_sym.sym.cond_code beamc_core.mach.Cond.Eq = ok eqc ∧
          certcheck_mach.path_check.lit_says a1 n np eqc sub hdr_fun true = ok (true, a3) ∧
          Wexpand.Grows a0 a1 ∧ Wexpand.Grows a3 st.1)
      (fun r => r.2.2 = true → ∃ n np sub a0 a1 a3 eqc,
        (n, np) ∈ pre.v.val ∧
        certcheck_mach.path_check.header_subtag_of a0 n w_fun ep = ok (some sub, a1) ∧
        ssa_sym.sym.cond_code beamc_core.mach.Cond.Eq = ok eqc ∧
        certcheck_mach.path_check.lit_says a1 n np eqc sub hdr_fun true = ok (true, a3) ∧
        Wexpand.Grows a0 a1 ∧ Wexpand.Grows a3 r.1)
      ?_ ?_ _ _ (by intro e; cases e) h rfl
    · rintro ⟨a0, fp, i⟩ ⟨a', fp', i'⟩ inv step
      unfold certcheck_mach.path_check.fun_arity_rule_loop.body at step
      dsimp only at step
      split at step
      · split at step
        · simp at step
        · replace step := (bind_eq_ok _ _ _).mp step; obtain ⟨⟨n, np⟩, hidx, step⟩ := step
          replace step := (bind_eq_ok _ _ _).mp step; obtain ⟨⟨o, a1⟩, ho, step⟩ := step
          have ga01 : Wexpand.Grows a0 a1 := (gtw_header_subtag_of (o, a1) ho).1
          replace step := (bind_eq_ok _ _ _).mp step; obtain ⟨⟨a2, fp1⟩, hmatch, step⟩ := step
          replace step := (bind_eq_ok _ _ _).mp step; obtain ⟨i2, -, step⟩ := step
          ok_inj step
          obtain ⟨rfl, rfl, -⟩ := step
          intro hfp1
          cases o with
          | none =>
            simp only at hmatch
            ok_inj hmatch
            obtain ⟨rfl, rfl⟩ := hmatch
            obtain ⟨n0, np0, sub0, aa, ab, ac, ec, hm, hsub, hec, hls, g01, g3⟩ := inv hfp1
            exact ⟨n0, np0, sub0, aa, ab, ac, ec, hm, hsub, hec, hls, g01, g3.trans ga01⟩
          | some sub =>
            simp only at hmatch
            replace hmatch := (bind_eq_ok _ _ _).mp hmatch; obtain ⟨eqc, heqc, hmatch⟩ := hmatch
            replace hmatch := (bind_eq_ok _ _ _).mp hmatch; obtain ⟨⟨b, a3⟩, hls, hmatch⟩ := hmatch
            replace hmatch := (bind_eq_ok _ _ _).mp hmatch; obtain ⟨b1, hb1, hmatch⟩ := hmatch
            ok_inj hmatch
            obtain ⟨rfl, rfl⟩ := hmatch
            have g13 : Wexpand.Grows a1 a3 := (gtw_lit_says (b, a3) hls).1
            by_cases hb : b = true
            · subst hb
              have hn_mem : (n, np) ∈ pre.v.val := by
                obtain ⟨hlt, he⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
                exact he ▸ List.getElem_mem hlt
              exact ⟨n, np, sub, a0, a1, a3, eqc, hn_mem, ho, heqc, hls, ga01, Wexpand.Grows.refl _⟩
            · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hb1
              ok_inj hb1
              subst hb1
              obtain ⟨n0, np0, sub0, aa, ab, ac, ec, hm, hsub, hec, hls0, g01, g3⟩ := inv hfp1
              exact ⟨n0, np0, sub0, aa, ab, ac, ec, hm, hsub, hec, hls0, g01, (g3.trans ga01).trans g13⟩
      · simp at step
    · rintro ⟨a0, fp, i⟩ y inv step
      unfold certcheck_mach.path_check.fun_arity_rule_loop.body at step
      dsimp only at step
      split at step
      · split at step
        · ok_inj step; subst step; exact inv
        · replace step := (bind_eq_ok _ _ _).mp step; obtain ⟨_, -, step⟩ := step
          replace step := (bind_eq_ok _ _ _).mp step; obtain ⟨_, -, step⟩ := step
          replace step := (bind_eq_ok _ _ _).mp step; obtain ⟨_, -, step⟩ := step
          replace step := (bind_eq_ok _ _ _).mp step; obtain ⟨_, -, step⟩ := step
          simp at step
      · ok_inj step; subst step; exact inv
  obtain ⟨n, np, sub, a0, a1, a3, eqc, hn_mem, ho, heqc, hls, ga01, g3r⟩ := hgoal
  have g3 : Wexpand.Grows a3 T := g3r.trans g
  have g13 : Wexpand.Grows a1 a3 := (gtw_lit_says (true, a3) hls).1
  have hlit_n : LitTrue ρ n.val np := hl (n, np) hn_mem
  have heq := (lit_says_eq heqc hls hov g3 hp hlit_n).mpr rfl
  have hsub_ex := Wexpand.header_subtag_of_sound hp (ga01.trans (g13.trans g3)) ho
  obtain ⟨-, x, a1x, hload, ha1x, hsub⟩ := hsub_ex
  intro y hy
  have hx_val : (ρ x.val).toNat = y.toNat := by
    rw [Wexpand.load_view hp hva hload hep (by rw [ha1x]; exact hy),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt y.toNat_lt]
  have hsub_nat := congrArg BitVec.toNat (hsub.symm.trans (heq.trans hhdr))
  rw [BitVec.toNat_and, show (60#64 : BitVec 64).toNat = 60 from rfl, BitVec.toNat_ofNat] at hsub_nat
  have h20 : hdrFun % 18446744073709551616 = hdrFun := by unfold hdrFun; decide
  rw [h20] at hsub_nat
  rwa [hx_val] at hsub_nat

/-- `fun_arity_rule_loop` returns `pre.v` unchanged. -/
theorem fun_arity_loop_v {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {pre : certcheck_word.Lits} {w_fun ep hdr_fun : Std.U32}
    {v : alloc.vec.Vec (Std.U32 × Bool)} {fp0 fp1 : Bool} {i0 : Std.Usize}
    (h : certcheck_mach.path_check.fun_arity_rule_loop ar pre w_fun ep hdr_fun fp0 i0
      = ok (ar1, v, fp1)) :
    v = pre.v := by
  unfold certcheck_mach.path_check.fun_arity_rule_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun _ => True) (fun r => r.2.1 = pre.v)
    (fun _ _ _ _ => trivial) ?_ _ _ trivial h
  rintro ⟨a0, fp, i⟩ y _ step
  unfold certcheck_mach.path_check.fun_arity_rule_loop.body at step
  dsimp only at step
  split at step
  · split at step
    · ok_inj step; subst step; rfl
    · replace step := (bind_eq_ok _ _ _).mp step; obtain ⟨_, -, step⟩ := step
      replace step := (bind_eq_ok _ _ _).mp step; obtain ⟨_, -, step⟩ := step
      replace step := (bind_eq_ok _ _ _).mp step; obtain ⟨_, -, step⟩ := step
      replace step := (bind_eq_ok _ _ _).mp step; obtain ⟨_, -, step⟩ := step
      simp at step
  · ok_inj step; subst step; rfl

/-- `fun_arity_rule`'s closure 0: `x` is a 4-byte narrow load at `Load(w_fun + 6, ep) + 24`. -/
theorem fun_arity_closure_sound (hp : PathVal (wArena T) E ρ) (hva : Wexpand.ViewAgreesAll E)
    (small : T.nodes.val.length ≤ 4294967295)
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} (g : Wexpand.Grows ar T)
    {ep w_fun x : Std.U32} {arity_off entry_off : Std.I64}
    (hep : E.epoch = ep.val)
    (hent : entry_off = 6#i64) (har_off : arity_off = 24#i64)
    (h : certcheck_mach.path_check.fun_arity_rule.closure.Insts.CoreOpsFunctionFnPairShared6ArenaU32Bool.call
      (ep, arity_off, w_fun, entry_off) (ar, x) = ok true)
    {fe : Nat} (_hfe_lt : fe < 2 ^ 64)
    (hfe : E.view.stable (ρ w_fun.val + 6#64).toNat = some (UInt64.ofNat fe))
    {arity caps_len : Nat} (harity : arity < 2 ^ 32)
    (hst_ar : E.view.stable (fe + funEntryArityOffset) = some (UInt64.ofNat (arity + caps_len * 2 ^ 32))) :
    ρ x.val = BitVec.ofNat 64 arity := by
  unfold certcheck_mach.path_check.fun_arity_rule.closure.Insts.CoreOpsFunctionFnPairShared6ArenaU32Bool.call at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨n, hn, h⟩ := h
  have hget := BeamcProofs.CertCheck.ArenaOk.get_ok hn
  cases n <;> try (simp at h; done)
  case Opaque k addr e =>
    dsimp only at h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i4, hi4, h⟩ := h
    have hk4 : i4 = 279773188#u32 := by
      unfold certcheck_mach.OPQ_LOAD_NARROW at hi4
      have e := UScalar.add_equiv (279773184#u32) (4#u32)
      simp only [hi4] at e
      exact UScalar.eq_of_val_eq e.2.1
    split at h
    swap; · simp at h
    rename_i hk
    subst hk; subst hk4
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨o, ho, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i5, hi5, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b, hb, h⟩ := h
    split at h
    swap; · simp at h
    rename_i hb_t
    have ho_eq : o = some i5 := Wexpand.eq_some_true_u64 hb hb_t
    have hci5 : (UScalar.cast .U64 ep) = i5 := by simpa [lift] using Result.ok_injective hi5
    have hi5_val : i5.val = ep.val := by
      rw [← hci5]
      simp [UScalar.cast_val_eq]
      show ep.val < 2 ^ 64
      exact Nat.lt_trans ep.bv.isLt (by decide)
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨base, off⟩, hbo, h⟩ := h
    change (if off = arity_off then _ else _) = ok true at h
    split at h
    swap; · simp at h
    rename_i hoff
    subst hoff; subst hent; subst har_off
    have hwa := word_at_view hp hva g hep h (by simpa using hfe)
    have hfe_w : ρ base.val = BitVec.ofNat 64 fe := by
      apply BitVec.eq_of_toNat_eq
      rw [hwa]
      simp only [BitVec.toNat_ofNat]
      rfl
    have hbo' : ρ addr.val = ρ base.val + 24#64 := by
      have av := BeamcProofs.RouteB.Checker.AllocAt.addrVal_of_sumVal
        (BeamcProofs.CertCheck.PathValBridge.SumVal.ofPathVal hp small) g.1
      simpa using BeamcProofs.CertCheck.MemReadSem.base_off_sound av hbo
    have haddr : ρ addr.val = BitVec.ofNat 64 (fe + 24) := by
      rw [hbo', hfe_w]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hnode : (wArena T)[x.val]? = some (.Opaque 279773188#u32 addr e) := by
      have hg' := prefix_get g.1 hget
      simp [wArena, List.getElem?_map, hg', BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf,
        BeamcProofs.RouteB.Checker.MachInv.decodeLeaf, ofExtracted]
    have he_imm : (wArena T)[e.val]? = some (.Imm i5) := by
      rw [ho_eq] at ho
      exact Wexpand.word_node (Wexpand.imm_of_some ho) g rfl
    obtain ⟨m, hm, hwords⟩ := hva
    have hmem : E.memAt ep.val = some m := by rwa [hep] at hm
    have hln := hp.loadNarrow x.val 279773188#u32 addr e i5 m hnode (by decide) (by decide)
      he_imm (by rwa [hi5_val])
    have hk_sub : (279773188#u32 : Std.U32).val - 279773184 = 4 := by decide
    rw [hk_sub, Memory.readSized, read32_eq_ofNat_read64_mod] at hln
    rw [show u addr = addr.val from rfl, haddr] at hln
    have h64 : m.read64 (BitVec.ofNat 64 (fe + 24)) =
        BitVec.ofNat 64 (UInt64.ofNat (arity + caps_len * 2 ^ 32)).toNat := by
      have hw := hwords (fe + 24) (UInt64.ofNat (arity + caps_len * 2 ^ 32)) hst_ar
      exact (Wexpand.read64_of_words hw).2
    rw [hln, h64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hu : (UInt64.ofNat (arity + caps_len * 2 ^ 32)).toNat = (arity + caps_len * 2 ^ 32) % 2 ^ 64 :=
      UInt64.toNat_ofNat'
    rw [hu, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
    omega

/-- `fun_arity_rule`'s closure 1: `y` is the unboxed arity `w_arity >>> 4` and `w_arity` is a
small integer (`w_arity & 0xF = 0xF`). -/
theorem fun_arity_closure1_sound (hp : PathVal (wArena T) E ρ) (hov : T.overflow = false)
    (small : T.nodes.val.length ≤ 4294967295)
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {pre : certcheck_word.Lits} (hl : LitsTrue ρ pre)
    {w_arity y : Std.U32}
    (h : certcheck_mach.path_check.fun_arity_rule.closure_1.Insts.CoreOpsFunctionFnPairMut4ArenaU32Bool.call
      (w_arity, pre) (ar, y) = ok (true, ar1))
    (g : Wexpand.Grows ar1 T) :
    ρ w_arity.val &&& 15#64 = 15#64 ∧ ρ y.val = ρ w_arity.val >>> 4 := by
  unfold certcheck_mach.path_check.fun_arity_rule.closure_1.Insts.CoreOpsFunctionFnPairMut4ArenaU32Bool.call at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨o, ho, h⟩ := h
  cases o with
  | some k =>
    dsimp only at h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨o1, ho1, h⟩ := h
    cases o1 with
    | none => simp at h
    | some bits =>
      dsimp only at h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i1, hi1, h⟩ := h
      split at h
      swap; · simp at h
      rename_i htag
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i2, hi2, h⟩ := h
      ok_inj h
      obtain ⟨heq, rfl⟩ := h
      have hwa := imm_word_of hp g ho1
      have hy := imm_word_of hp g ho
      have hsm_bv : bits.bv &&& 15#64 = 15#64 := by
        have := congrArg UScalar.bv (Result.ok_injective hi1)
        change bits.bv &&& abi.TAG_SMALL_MASK.bv = i1.bv at this
        simpa [abi.TAG_SMALL_MASK, abi.TAG_SMALL, htag] using this
      have hshr_bv : bits.bv >>> 4 = k.bv := by
        have h4 : abi.SMALL_SHIFT = 4#u32 := by unfold abi.SMALL_SHIFT; rfl
        rw [h4, ushr_u_ok bits 4#u32 (by decide)] at hi2
        have h2 := congrArg UScalar.bv (Result.ok_injective hi2)
        have heq' : i2 = k := by simpa using heq
        have h3 := congrArg UScalar.bv heq'
        simpa using h2.trans h3
      exact ⟨by rw [hwa]; exact hsm_bv, by rw [hy, hwa]; exact hshr_bv.symm⟩
  | none =>
    dsimp only at h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨n, hn, h⟩ := h
    have hget := BeamcProofs.CertCheck.ArenaOk.get_ok hn
    cases n <;> try (simp at h; done)
    case Shift sc src amt =>
      dsimp only at h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i1, hi1, h⟩ := h
      split at h
      swap; · simp at h
      rename_i hsc
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i2, hi2, h⟩ := h
      split at h
      swap; · simp at h
      rename_i hamt
      split at h
      swap; · simp at h
      rename_i hsrc
      subst hsrc
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨sm_mask, ar1'⟩, h1, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨atag, ar2'⟩, h2, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨sm, ar3'⟩, h3, h⟩ := h
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b, hb, h⟩ := h
      ok_inj h
      obtain ⟨rfl, rfl⟩ := h
      have g3 := g
      have g2 := Wexpand.Grows.trans (gtw_imm (sm, ar3') h3).1 g3
      have g1 := Wexpand.Grows.trans (gtw_alu (atag, ar2') h2).1 g2
      have hmask := (Wexpand.imm_val hp hov h1).2 g1
      have hsm := (Wexpand.imm_val hp hov h3).2 g3
      have hatag : ρ atag.val = ρ src.val &&& ρ sm_mask.val := by
        simpa [BeamcProofs.CertCheck.AddSound.aluW] using
          (and_word h2 hp hov small).2 g2
      have hsaid := (Wexpand.says_eq_sound hp g3 hl hb).1
      have hsmall : ρ src.val &&& 15#64 = 15#64 := by
        rw [hatag, hmask, hsm] at hsaid
        simpa [abi.TAG_SMALL_MASK, abi.TAG_SMALL] using hsaid
      have hsc_shr : shiftOfCode sc.val = some .Shr := by
        unfold ssa_sym.sym.shift_code at hi1
        have := Result.ok_injective hi1
        rw [hsc, ← this]
        simp [shiftOfCode]
      have hamt_val : amt.val = 4 := by
        have hci : UScalar.cast .U32 amt = i2 := by simpa [lift] using Result.ok_injective hi2
        have : i2.val = amt.val := by
          rw [← hci]
          simp [UScalar.cast_val_eq]
          show amt.val < 2 ^ 32
          exact Nat.lt_trans amt.bv.isLt (by decide)
        rw [← this, hamt]; unfold abi.SMALL_SHIFT; rfl
      have hnode : (wArena T)[y.val]? = some (.Shift sc src amt) := by
        have hg' := prefix_get (Wexpand.Grows.trans (gtw_imm (sm_mask, ar1') h1).1 g1).1 hget
        simp [wArena, List.getElem?_map, hg', BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf,
          BeamcProofs.RouteB.Checker.MachInv.decodeLeaf, ofExtracted]
      have hsh := hp.shift y.val sc src amt .Shr hnode hsc_shr
      rw [hamt_val] at hsh
      exact ⟨hsmall, hsh⟩

end FunArityHelpers

/-! ## `W_PRIM_BOOL` -/

/-- **`W_PRIM_BOOL`**: a live `Node.Val` produced by an admitted `PrimResult::Query` `B_PRIM`
barrier holds `0` (false) or `1` (true). -/
theorem rule_sound_W_PRIM_BOOL {Side : SideT} :
    RuleSoundRun Side certcheck_word.W_PRIM_BOOL RunFacts := by
  intro ar ps pre cond lit holds pol ep work ar' work' f V E ρ h hov _ hp hep _ _ _ hlit
    _ _ _ _ _ _ _ facts
  have c30 : certcheck_word.W_PRIM_BOOL = 30#u16 := by unfold certcheck_word.W_PRIM_BOOL; rfl
  obtain ⟨c1, c6, c11, c18, c20, c23, c26, c27, c28⟩ := W_codes
  rw [c30] at h
  unfold certcheck_mach.path_check.word_rule at h
  simp only [c30, W_LIT_SAME_eq, (eq_false (by decide) : ((30#u16 : Std.U16) = 29#u16) = False),
    ↓reduceIte] at h
  have hpbr := rule_ret h
  unfold certcheck_mach.path_check.prim_bool_rule at hpbr
  replace hpbr := (bind_eq_ok _ _ _).mp hpbr; obtain ⟨n, hn, hpbr⟩ := hpbr
  have hget := BeamcProofs.CertCheck.ArenaOk.get_ok hn
  replace hpbr := (bind_eq_ok _ _ _).mp hpbr; obtain ⟨is_val, his, hpbr⟩ := hpbr
  split at hpbr
  swap; · simp at hpbr
  rename_i hiv
  subst hiv
  cases n <;> try (simp at his; done)
  case Val v =>
    replace hpbr := (bind_eq_ok _ _ _).mp hpbr; obtain ⟨alv, halv, hpbr⟩ := hpbr
    replace hpbr := (bind_eq_ok _ _ _).mp hpbr; obtain ⟨idx, hidx, hpbr⟩ := hpbr
    split at hpbr
    · simp at hpbr
    rename_i hne_none
    replace hpbr := (bind_eq_ok _ _ _).mp hpbr; obtain ⟨isq, hisq, hpbr⟩ := hpbr
    split at hpbr
    swap; · simp at hpbr
    rename_i hq_true
    subst hq_true
    have hlive : E.live cond.val := by
      have hm := Wexpand.alive_leaf_mem hidx hne_none
      exact alive_deref (facts.alive alv halv) cond hm
    replace hpbr := (bind_eq_ok _ _ _).mp hpbr; obtain ⟨⟨zero, ar1⟩, hz, hpbr⟩ := hpbr
    replace hpbr := (bind_eq_ok _ _ _).mp hpbr; obtain ⟨⟨one, ar2⟩, ho, hpbr⟩ := hpbr
    replace hpbr := (bind_eq_ok _ _ _).mp hpbr; obtain ⟨eqc, heqc, hpbr⟩ := hpbr
    have h01 := (gtw_imm (one, ar2) ho).1
    have g2 : Wexpand.Grows ar2 ar' := by
      replace hpbr := (bind_eq_ok _ _ _).mp hpbr; obtain ⟨⟨b1, ar3⟩, hb1, hpbr⟩ := hpbr
      have g23 := (gtw_lit_says (b1, ar3) hb1).1
      cases b1 with
      | true =>
        change ok (true, ar3) = ok (true, ar') at hpbr
        ok_inj hpbr; obtain ⟨-, rfl⟩ := hpbr; exact g23
      | false =>
        change (do let (b2, ar4) ← certcheck_mach.path_check.lit_says ar3 lit pol eqc zero cond (¬holds); if b2 then ok (true, ar4) else do let (b3, ar5) ← certcheck_mach.path_check.lit_says ar4 lit pol eqc cond one holds; if b3 then ok (true, ar5) else certcheck_mach.path_check.lit_says ar5 lit pol eqc one cond holds) = ok (true, ar') at hpbr
        replace hpbr := (bind_eq_ok _ _ _).mp hpbr; obtain ⟨⟨b2, ar4⟩, hb2, hpbr⟩ := hpbr
        have g34 := (gtw_lit_says (b2, ar4) hb2).1
        cases b2 with
        | true =>
          change ok (true, ar4) = ok (true, ar') at hpbr
          ok_inj hpbr; obtain ⟨-, rfl⟩ := hpbr; exact g23.trans g34
        | false =>
          change (do let (b3, ar5) ← certcheck_mach.path_check.lit_says ar4 lit pol eqc cond one holds; if b3 then ok (true, ar5) else certcheck_mach.path_check.lit_says ar5 lit pol eqc one cond holds) = ok (true, ar') at hpbr
          replace hpbr := (bind_eq_ok _ _ _).mp hpbr; obtain ⟨⟨b3, ar5⟩, hb3, hpbr⟩ := hpbr
          have g45 := (gtw_lit_says (b3, ar5) hb3).1
          cases b3 with
          | true =>
            change ok (true, ar5) = ok (true, ar') at hpbr
            ok_inj hpbr; obtain ⟨-, rfl⟩ := hpbr; exact g23.trans (g34.trans g45)
          | false =>
            change certcheck_mach.path_check.lit_says ar5 lit pol eqc one cond holds = ok (true, ar') at hpbr
            exact g23.trans (g34.trans (g45.trans (gtw_lit_says (true, ar') hpbr).1))
    have hget' : ar'.nodes.val[cond.val]? = some (.Val v) :=
      prefix_get (((gtw_imm (zero, ar1) hz).1.trans h01).trans g2).1 hget
    have hvnode : (wArena ar')[cond.val]? = some (.Val v) := by
      simp [wArena, List.getElem?_map, hget', BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf,
        BeamcProofs.RouteB.Checker.MachInv.decodeLeaf, ofExtracted]
    obtain ⟨t, w, hvn, hrepr⟩ := hp.value cond.val hlive (by simp [hvnode, isValueNode])
    have ht : t = .Bool := facts.primBool cond v hget' hlive hisq t w hvn
    subst ht
    simp only [LaneRepr] at hrepr
    have hzero : ρ zero.val = 0#64 := (Wexpand.imm_val hp hov hz).2 (h01.trans g2)
    have hone : ρ one.val = 1#64 := (Wexpand.imm_val hp hov ho).2 g2
    have close_zero (heq : (ρ cond.val = 0#64) ↔ (!holds) = true) : CondIs E cond.val holds := by
      rcases hrepr with ⟨hw0, rfl⟩ | ⟨hw1, rfl⟩
      · have : (!holds) = true := heq.mp hw0
        have : holds = false := by cases holds <;> simp at this ⊢
        subst this; exact hvn
      · have hne : ρ cond.val ≠ 0#64 := by rw [hw1]; decide
        have : (!holds) ≠ true := fun e => hne (heq.mpr e)
        have : holds = true := by cases holds <;> simp at this ⊢
        subst this; exact hvn
    have close_one (heq : (ρ cond.val = 1#64) ↔ holds = true) : CondIs E cond.val holds := by
      rcases hrepr with ⟨hw0, rfl⟩ | ⟨hw1, rfl⟩
      · have hne : ρ cond.val ≠ 1#64 := by rw [hw0]; decide
        have : holds ≠ true := fun e => hne (heq.mpr e)
        have : holds = false := by cases holds <;> simp at this ⊢
        subst this; exact hvn
      · have : holds = true := heq.mp hw1
        subst this; exact hvn
    replace hpbr := (bind_eq_ok _ _ _).mp hpbr; obtain ⟨⟨b1, ar3⟩, hb1, hpbr⟩ := hpbr
    cases b1 with
    | true =>
      change ok (true, ar3) = ok (true, ar') at hpbr
      ok_inj hpbr; obtain ⟨-, rfl⟩ := hpbr
      have := lit_says_eq heqc hb1 hov (Wexpand.Grows.refl _) hp hlit
      rw [hzero] at this; exact close_zero this
    | false =>
      change (do let (b2, ar4) ← certcheck_mach.path_check.lit_says ar3 lit pol eqc zero cond (¬holds); if b2 then ok (true, ar4) else do let (b3, ar5) ← certcheck_mach.path_check.lit_says ar4 lit pol eqc cond one holds; if b3 then ok (true, ar5) else certcheck_mach.path_check.lit_says ar5 lit pol eqc one cond holds) = ok (true, ar') at hpbr
      replace hpbr := (bind_eq_ok _ _ _).mp hpbr; obtain ⟨⟨b2, ar4⟩, hb2, hpbr⟩ := hpbr
      have g23 := (gtw_lit_says (false, ar3) hb1).1
      cases b2 with
      | true =>
        change ok (true, ar4) = ok (true, ar') at hpbr
        ok_inj hpbr; obtain ⟨-, rfl⟩ := hpbr
        have g34 := (gtw_lit_says (true, ar4) hb2).1
        have hzero : ρ zero.val = 0#64 := (Wexpand.imm_val hp hov hz).2 (h01.trans (g23.trans g34))
        have := lit_says_eq heqc hb2 hov (Wexpand.Grows.refl _) hp hlit
        rw [hzero] at this; exact close_zero (by rw [eq_comm]; exact this)
      | false =>
        change (do let (b3, ar5) ← certcheck_mach.path_check.lit_says ar4 lit pol eqc cond one holds; if b3 then ok (true, ar5) else certcheck_mach.path_check.lit_says ar5 lit pol eqc one cond holds) = ok (true, ar') at hpbr
        replace hpbr := (bind_eq_ok _ _ _).mp hpbr; obtain ⟨⟨b3, ar5⟩, hb3, hpbr⟩ := hpbr
        have g34 := (gtw_lit_says (false, ar4) hb2).1
        cases b3 with
        | true =>
          change ok (true, ar5) = ok (true, ar') at hpbr
          ok_inj hpbr; obtain ⟨-, rfl⟩ := hpbr
          have g45 := (gtw_lit_says (true, ar5) hb3).1
          have hone : ρ one.val = 1#64 := (Wexpand.imm_val hp hov ho).2 (g23.trans (g34.trans g45))
          have := lit_says_eq heqc hb3 hov (Wexpand.Grows.refl _) hp hlit
          rw [hone] at this; exact close_one this
        | false =>
          change certcheck_mach.path_check.lit_says ar5 lit pol eqc one cond holds = ok (true, ar') at hpbr
          have g45 := (gtw_lit_says (false, ar5) hb3).1
          have g56 := (gtw_lit_says (true, ar') hpbr).1
          have hone : ρ one.val = 1#64 :=
            (Wexpand.imm_val hp hov ho).2 (g23.trans (g34.trans (g45.trans g56)))
          have := lit_says_eq heqc hpbr hov (Wexpand.Grows.refl _) hp hlit
          rw [hone] at this; exact close_one (by rw [eq_comm]; exact this)

/-! ## `W_FUN_ARITY` -/

theorem codes31 :
    ((31#u16 = 1#u16) = False) ∧ ((31#u16 = 6#u16) = False) ∧ ((31#u16 = 11#u16) = False) ∧
    ((31#u16 = 18#u16) = False) ∧ ((31#u16 = 20#u16) = False) ∧ ((31#u16 = 23#u16) = False) ∧
    ((31#u16 = 26#u16) = False) ∧ ((31#u16 = 27#u16) = False) ∧ ((31#u16 = 28#u16) = False) ∧
    ((31#u16 = 29#u16) = False) ∧ ((31#u16 = 30#u16) = False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact eq_false (by decide)

set_option maxHeartbeats 2000000 in
/-- **`fun_arity_rule` soundness**: when `fun_arity_rule` accepts, `TypeTest.check .functionArity`
on any represented `(va, vb)` equals `holds`. -/
theorem fun_arity_rule_decides {T : BeamcCore.Opt.ssa_sym.sym.Arena} {E : WEnv}
    {ρ : Nat → BitVec 64} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {pre : certcheck_word.Lits} {w_fun w_arity lit ep : Std.U32} {holds pol : Bool}
    (h : certcheck_mach.path_check.fun_arity_rule ar pre w_fun w_arity holds lit pol ep
      = ok (true, ar'))
    (hov : T.overflow = false) (small : T.nodes.val.length ≤ 4294967295) (g : Wexpand.Grows ar' T)
    (hp : PathVal (wArena T) E ρ) (hep : E.epoch = ep.val)
    (hva : Wexpand.ViewAgreesAll E) (hpre : LitsTrue ρ pre) (hlit : LitTrue ρ lit.val pol)
    {va vb : FullVal} (ra : FullRepr E.view (ρ w_fun.val) va)
    (rb : FullRepr E.view (ρ w_arity.val) vb) :
    TypeTest.check .functionArity [va, vb] = some holds := by
  unfold certcheck_mach.path_check.fun_arity_rule at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨k3, ar1⟩, hk3, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨tag, ar2⟩, htag, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨boxed, ar3⟩, hbox, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b, hb, h⟩ := h
  split at h
  swap; · simp at h
  rename_i hbt; subst hbt
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i, hi, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨hdr_fun_n, ar4⟩, hhdr_n, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨ar5, v, fun_pre⟩, hloop, h⟩ := h
  cases fun_pre with
  | false => simp at h
  | true =>
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨n, hn, h⟩ := h
  cases n <;> try (simp at h; done)
  case SetCC _ a b1 =>
    dsimp only at h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i1, hi1, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i2, hi2, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i3, hi3, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨entry_off, hent, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨arity_off, har_off, h⟩ := h
    have hent_eq : entry_off = 6#i64 := by
      have e1 : i1.val = 1 := by
        unfold abi_names.term_layout.LOCAL_FUN_ENTRY at hi1
        have h1 := Result.ok_injective (by simpa [lift] using hi1)
        rw [← h1]; simp [UScalar.hcast_val_eq]
      have e2 : i2.val = 8 := by
        have e := IScalar.mul_equiv i1 8#i64
        change IScalar.mul i1 8#i64 = ok i2 at hi2
        rw [hi2] at e; simp at e; omega
      have e3 : i3.val = 2 := by
        unfold abi.TAG_PRIMARY_BOXED at hi3
        have h3 := Result.ok_injective (by simpa [lift] using hi3)
        rw [← h3]; simp [UScalar.hcast_val_eq]
      have e4 : entry_off.val = 6 := by
        have e := IScalar.sub_equiv i2 i3
        rw [hent] at e; simp at e; omega
      exact IScalar.eq_of_val_eq e4
    have har_eq : arity_off = 24#i64 := by
      unfold abi_names.term_layout.FUN_ENTRY_ARITY_OFFSET at har_off
      have h4 := Result.ok_injective (by simpa [lift] using har_off)
      exact IScalar.eq_of_val_eq (by rw [← h4]; simp [IScalar.cast_val_eq])
    have g5 : Wexpand.Grows ar5 ar' := by
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b2, -, h⟩ := h
      cases b2 with
      | true =>
        replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨b3, ar6⟩, hb3, h⟩ := h
        have g56 := (gtw_fun_arity_closure1 (b3, ar6) hb3).1
        cases b3 with
        | true =>
          replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
          exact g56.trans (gtw_lit_says (true, ar') h).1
        | false =>
          replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b4, -, h⟩ := h
          cases b4 with
          | true =>
            replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨b5, ar7⟩, hb5, h⟩ := h
            have g67 := (gtw_fun_arity_closure1 (b5, ar7) hb5).1
            cases b5 with
            | true =>
              replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
              exact g56.trans (g67.trans (gtw_lit_says (true, ar') h).1)
            | false => simp at h
          | false => simp at h
      | false =>
        replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b3, -, h⟩ := h
        cases b3 with
        | true =>
          replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨b4, ar6⟩, hb4, h⟩ := h
          have g56 := (gtw_fun_arity_closure1 (b4, ar6) hb4).1
          cases b4 with
          | true =>
            replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
            exact g56.trans (gtw_lit_says (true, ar') h).1
          | false => simp at h
        | false => simp at h
    have g45 := (gtw_fun_arity_rule_loop (ar5, v, true) hloop).1
    have g34 := (gtw_imm (hdr_fun_n, ar4) hhdr_n).1
    have g23 := (gtw_imm (boxed, ar3) hbox).1
    have g12 := (gtw_alu (tag, ar2) htag).1
    have g3 := g34.trans (g45.trans (g5.trans g))
    have g2 := g23.trans g3
    have g1 := g12.trans g2
    have htag_val : ρ tag.val = ρ w_fun.val &&& ρ k3.val := by
      simpa [BeamcProofs.CertCheck.AddSound.aluW] using
        (and_word htag hp hov small).2 g2
    have hk3_val := (Wexpand.imm_val hp hov hk3).2 g1
    have hbox_val := (Wexpand.imm_val hp hov hbox).2 g3
    have hboxed_eq : ρ w_fun.val &&& 3#64 = 2#64 := by
      have hs := (Wexpand.says_eq_sound hp g3 hpre hb).1
      rw [htag_val, hk3_val, hbox_val] at hs
      simpa [abi.TAG_PRIMARY_MASK, abi.TAG_PRIMARY_BOXED] using hs
    have hw_mod : (ρ w_fun.val).toNat % 4 = 2 := by
      have := congrArg BitVec.toNat hboxed_eq
      rw [BitVec.toNat_and] at this
      change (ρ w_fun.val).toNat &&& 3 = 2 at this
      rwa [Nat.and_two_pow_sub_one_eq_mod (n := 2)] at this
    have hi_val : i.val = hdrFun := by
      unfold abi.HDR_FUN at hi
      rw [ushl_lit (5#u64) 2 _ (by decide) (by decide)] at hi
      have := Result.ok_injective hi; rw [← this]; simp [hdrFun]; decide
    have hhdr_val : ρ hdr_fun_n.val = BitVec.ofNat 64 hdrFun := by
      rw [(Wexpand.imm_val hp hov hhdr_n).2 (g45.trans (g5.trans g)), hi_val]
    have hsub := fun {y : UInt64} (hy : E.view.stable (ρ w_fun.val - 2#64).toNat = some y) =>
      fun_arity_loop_sound hp hov hva hpre hep hloop (g5.trans g) hhdr_val hy
    have hlt_stable : ∀ n y, E.view.stable n = some y → n < 2 ^ 64 :=
      fun _ _ => Wexpand.stable_lt hva
    obtain ⟨y, hy, -⟩ := tuple_of_header ra hlt_stable hw_mod
    have hsub_y := hsub hy
    obtain ⟨m, index, arity, caps, fe, caps_len, rfl, harity, hfe_lt, hfe, hst_ar⟩ :=
      closure_of_header_fun ra hlt_stable hw_mod hy hsub_y
    have hpre_v : LitsTrue ρ { v } := by
      rw [fun_arity_loop_v hloop]; exact hpre
    have close_pair {x y_n : Std.U32} {ar_x ar_y ar_f : BeamcCore.Opt.ssa_sym.sym.Arena} {eqc : Std.U8}
        (gx : Wexpand.Grows ar_x T) (gy : Wexpand.Grows ar_y T) (gf : Wexpand.Grows ar_f T)
        (hcl0 : certcheck_mach.path_check.fun_arity_rule.closure.Insts.CoreOpsFunctionFnPairShared6ArenaU32Bool.call
          (ep, arity_off, w_fun, entry_off) (ar_x, x) = ok true)
        (hcl1 : certcheck_mach.path_check.fun_arity_rule.closure_1.Insts.CoreOpsFunctionFnPairMut4ArenaU32Bool.call
          (w_arity, { v }) (ar_x, y_n) = ok (true, ar_y))
        (heqc : ssa_sym.sym.cond_code beamc_core.mach.Cond.Eq = ok eqc)
        (hls : certcheck_mach.path_check.lit_says ar_y lit pol eqc x y_n holds = ok (true, ar_f)) :
        TypeTest.check .functionArity [.fn (.local m index arity) caps, vb] = some holds := by
      have hx_ar := fun_arity_closure_sound hp hva small gx hep hent_eq har_eq hcl0 hfe_lt hfe harity hst_ar
      have ⟨hsm, hy_sh⟩ := fun_arity_closure1_sound hp hov small hpre_v hcl1 gy
      obtain ⟨nv, rfl, hiff⟩ := small_shr_eq_arity rb hsm harity
      have heq_iff := lit_says_eq heqc hls hov gf hp hlit
      rw [hx_ar, hy_sh] at heq_iff
      rw [check_functionArity_local]
      have hbeq : (nv == (arity : Int)) = holds := by
        cases holds with
        | true => simp only [beq_iff_eq]; exact hiff.mp (heq_iff.mpr rfl)
        | false => simp only [beq_eq_false_iff_ne]
                   exact fun e => Bool.false_ne_true (heq_iff.mp (hiff.mpr e))
      rw [hbeq]
    -- dispatch on the 3 symmetric arms of fun_arity_rule
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b2, hb2, h⟩ := h
    cases b2 with
    | true =>
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨b3, ar6⟩, hb3, h⟩ := h
      cases b3 with
      | true =>
        replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨eqc, heqc, h⟩ := h
        have g6 := (gtw_lit_says (true, ar') h).1
        exact close_pair (g5.trans g) (g6.trans g) g hb2 hb3 heqc h
      | false =>
        replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b4, hb4, h⟩ := h
        cases b4 with
        | true =>
          replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨b5, ar7⟩, hb5, h⟩ := h
          cases b5 with
          | true =>
            replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨eqc, heqc, h⟩ := h
            have g7 := (gtw_lit_says (true, ar') h).1
            have g67 := (gtw_fun_arity_closure1 (true, ar7) hb5).1
            have g56 := (gtw_fun_arity_closure1 (false, ar6) hb3).1
            exact close_pair (g67.trans (g7.trans g)) (g7.trans g) g hb4 hb5 heqc h
          | false => simp at h
        | false => simp at h
    | false =>
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b3, hb3, h⟩ := h
      cases b3 with
      | true =>
        replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨b4, ar6⟩, hb4, h⟩ := h
        cases b4 with
        | true =>
          replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨eqc, heqc, h⟩ := h
          have g6 := (gtw_lit_says (true, ar') h).1
          have g56 := (gtw_fun_arity_closure1 (true, ar6) hb4).1
          exact close_pair (g56.trans (g6.trans g)) (g6.trans g) g hb3 hb4 heqc h
        | false => simp at h
      | false => simp at h

set_option maxHeartbeats 2000000 in
/-- **`W_FUN_ARITY`**: `is_function/2` on a local closure (`HDR_FUN`). -/
theorem rule_sound_W_FUN_ARITY {Side : SideT} (hwx : WexpandSoundThm Side) :
    RuleSoundRun Side certcheck_word.W_FUN_ARITY RunFacts := by
  intro ar ps pre cond lit holds pol ep work ar' work' f V E ρ h hov hin hp hep vs hpre hlits hlit
    hsome hll hpl hsl hawf hsP hsQ facts
  obtain ⟨lo, top, hyo, hol⟩ := facts.view
  have hva := Wexpand.viewAgreesAll_of hyo hol
  obtain ⟨c1, c6, c11, c18, c20, c23, c26, c27, c28⟩ := W_codes
  have c31 : certcheck_word.W_FUN_ARITY = 31#u16 := by unfold certcheck_word.W_FUN_ARITY; rfl
  obtain ⟨n1, n6, n11, n18, n20, n23, n26, n27, n28, n29, n30⟩ := codes31
  rw [c31] at h
  unfold certcheck_mach.path_check.word_rule at h
  have c30 : certcheck_word.W_PRIM_BOOL = 30#u16 := by unfold certcheck_word.W_PRIM_BOOL; rfl
  simp only [c1, c6, c11, c18, c20, c23, c26, c27, c28, c30, c31, n1, n6, n11, n18, n20, n23, n26, n27,
    n28, n29, n30, W_LIT_SAME_eq, ↓reduceIte] at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨n, hn, h⟩ := h
  have hget := BeamcProofs.CertCheck.ArenaOk.get_ok hn
  cases n <;> try (simp at h; done)
  case Op op a b =>
    simp only at h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨alv, halv, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨now, hnow, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨wa, ar1, work1⟩, hwa, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨ar2, work2, wb⟩, hwb, h⟩ := h
    obtain ⟨hwa0, hb_nonnone, h⟩ := rule_gate h
    split at h
    swap; · simp at h
    rename_i hop
    have hr := rule_ret h
    have g2 : Wexpand.Grows ar2 ar' := grows_of_gtw (g := fun x => x.2) gtw_fun_arity_rule hr
    have g1 : Wexpand.Grows ar1 ar' :=
      Wexpand.Grows.trans (second_grows (second_opnd hwb)) g2
    have g0 : Wexpand.Grows ar ar' :=
      Wexpand.Grows.trans (Wexpand.wexpandFrameThm _ _ _ _ _ _ _ _ _ hwa) g1
    have hget' := prefix_get g0.1 hget
    have hop_val : op.val = 28673 := by
      rw [hop]; unfold certcheck_mach.OP_IS_FUN_ARITY; rfl
    have hsig : BeamcProofs.SsaSym.opSig op.val = some ([some .Term, some .Term], .Bool) := by
      rw [hop_val]; rfl
    have hbne : b ≠ ssa_sym.sym.NONE := by
      intro hb0
      have hwb' := second_opnd hwb
      rw [hb0] at hwb'
      rcases hwb' with ⟨-, -, hwb_n⟩ | ⟨f, -⟩
      · have cl1_none : ∀ {arx ary : BeamcCore.Opt.ssa_sym.sym.Arena} {y : Std.U32}
            {v : certcheck_word.Lits},
            Wexpand.Grows ary ar' →
            certcheck_mach.path_check.fun_arity_rule.closure_1.Insts.CoreOpsFunctionFnPairMut4ArenaU32Bool.call
              (ssa_sym.sym.NONE, v) (arx, y) = ok (true, ary) → False := by
          intro arx ary y v gary hc
          have hlen_none : ∀ {a : BeamcCore.Opt.ssa_sym.sym.Arena} {n},
              Wexpand.Grows a ar' →
              ssa_sym.sym.Arena.get a ssa_sym.sym.NONE = ok n → False := by
            intro a n ga hg
            have hgetn := BeamcProofs.CertCheck.ArenaOk.get_ok hg
            have hl1 := (List.getElem?_eq_some_iff.mp hgetn).1
            have hl2 := List.IsPrefix.length_le ga.1
            have hnone : (ssa_sym.sym.NONE : Std.U32).val = 4294967295 := by
              unfold ssa_sym.sym.NONE; rfl
            have := hawf.2
            omega
          unfold certcheck_mach.path_check.fun_arity_rule.closure_1.Insts.CoreOpsFunctionFnPairMut4ArenaU32Bool.call at hc
          replace hc := (bind_eq_ok _ _ _).mp hc; obtain ⟨o, -, hc⟩ := hc
          cases o with
          | some k =>
            dsimp only at hc
            replace hc := (bind_eq_ok _ _ _).mp hc; obtain ⟨o1, ho1, hc⟩ := hc
            cases o1 with
            | none => simp at hc
            | some bits =>
              dsimp only at hc
              replace hc := (bind_eq_ok _ _ _).mp hc; obtain ⟨i1, -, hc1⟩ := hc
              split at hc1; swap; · simp at hc1
              replace hc1 := (bind_eq_ok _ _ _).mp hc1; obtain ⟨i2, -, hc2⟩ := hc1
              ok_inj hc2; obtain ⟨-, rfl⟩ := hc2
              unfold ssa_sym.sym.Arena.imm_of at ho1
              replace ho1 := (bind_eq_ok _ _ _).mp ho1; obtain ⟨n, hn, -⟩ := ho1
              exact hlen_none gary hn
          | none =>
            dsimp only at hc
            replace hc := (bind_eq_ok _ _ _).mp hc; obtain ⟨ny, -, hc⟩ := hc
            cases ny <;> try (simp at hc; done)
            case Shift sc src amt =>
              dsimp only at hc
              replace hc := (bind_eq_ok _ _ _).mp hc; obtain ⟨i1, -, hc1⟩ := hc
              split at hc1; swap; · simp at hc1
              replace hc1 := (bind_eq_ok _ _ _).mp hc1; obtain ⟨i2, -, hc2⟩ := hc1
              split at hc2; swap; · simp at hc2
              split at hc2; swap; · simp at hc2
              rename_i hsrc; subst hsrc
              replace hc2 := (bind_eq_ok _ _ _).mp hc2; obtain ⟨⟨sm_mask, ar1'⟩, -, hc3⟩ := hc2
              replace hc3 := (bind_eq_ok _ _ _).mp hc3; obtain ⟨⟨atag, ar2'⟩, halu, hc4⟩ := hc3
              replace hc4 := (bind_eq_ok _ _ _).mp hc4; obtain ⟨⟨sm, ar3'⟩, himm, hc5⟩ := hc4
              have g2 := Wexpand.Grows.trans (gtw_imm (sm, ar3') himm).1
                (Wexpand.Grows.trans (by
                  replace hc5 := (bind_eq_ok _ _ _).mp hc5; obtain ⟨b0, -, hc6⟩ := hc5
                  ok_inj hc6; obtain ⟨-, rfl⟩ := hc6; exact Wexpand.Grows.refl _) gary)
              have g1 := Wexpand.Grows.trans (gtw_alu (atag, ar2') halu).1 g2
              unfold ssa_sym.sym.Arena.alu at halu
              replace halu := (bind_eq_ok _ _ _).mp halu; obtain ⟨ca, hca, -⟩ := halu
              unfold ssa_sym.sym.Arena.imm_of at hca
              replace hca := (bind_eq_ok _ _ _).mp hca; obtain ⟨n, hn, -⟩ := hca
              exact hlen_none g1 hn
        subst hwb_n
        unfold certcheck_mach.path_check.fun_arity_rule at hr
        rcases (bind_eq_ok _ _ _).mp hr with ⟨x1, _, hr1⟩
        rcases (bind_eq_ok _ _ _).mp hr1 with ⟨x2, _, hr2⟩
        rcases (bind_eq_ok _ _ _).mp hr2 with ⟨x3, _, hr3⟩
        rcases (bind_eq_ok _ _ _).mp hr3 with ⟨x4, _, hr4⟩
        split at hr4; swap; · simp at hr4
        rcases (bind_eq_ok _ _ _).mp hr4 with ⟨x5, _, hr5⟩
        rcases (bind_eq_ok _ _ _).mp hr5 with ⟨x6, _, hr6⟩
        rcases (bind_eq_ok _ _ _).mp hr6 with ⟨⟨ar5, v, fun_pre⟩, _, hr7⟩
        cases fun_pre; · simp at hr7
        rcases (bind_eq_ok _ _ _).mp hr7 with ⟨n, _, hr8⟩
        cases n <;> try (simp at hr8; done)
        case SetCC _ a b1 =>
          rcases (bind_eq_ok _ _ _).mp hr8 with ⟨x9, _, hr9⟩
          rcases (bind_eq_ok _ _ _).mp hr9 with ⟨x10, _, hr10⟩
          rcases (bind_eq_ok _ _ _).mp hr10 with ⟨x11, _, hr11⟩
          rcases (bind_eq_ok _ _ _).mp hr11 with ⟨x12, _, hr12⟩
          rcases (bind_eq_ok _ _ _).mp hr12 with ⟨x13, _, hr13⟩
          rcases (bind_eq_ok _ _ _).mp hr13 with ⟨b2, _, hr14⟩
          split at hr14
          · rcases (bind_eq_ok _ _ _).mp hr14 with ⟨⟨b3, ar6⟩, hb3, hr15⟩
            cases b3 with
            | true =>
              rcases (bind_eq_ok _ _ _).mp hr15 with ⟨_, _, hr16⟩
              exact cl1_none (gtw_lit_says (true, ar') hr16).1 (by simpa using hb3)
            | false =>
              rcases (bind_eq_ok _ _ _).mp hr15 with ⟨b4, _, hr16⟩
              split at hr16
              · rcases (bind_eq_ok _ _ _).mp hr16 with ⟨⟨b5, ar7⟩, hb5, hr17⟩
                cases b5 with
                | true =>
                  rcases (bind_eq_ok _ _ _).mp hr17 with ⟨_, _, hr18⟩
                  exact cl1_none (gtw_lit_says (true, ar') hr18).1 (by simpa using hb5)
                | false => simp at hr17
              · simp at hr16
          · rcases (bind_eq_ok _ _ _).mp hr14 with ⟨b3, _, hr15⟩
            split at hr15
            · rcases (bind_eq_ok _ _ _).mp hr15 with ⟨⟨b4, ar6⟩, hb4, hr16⟩
              cases b4 with
              | true =>
                rcases (bind_eq_ok _ _ _).mp hr16 with ⟨_, _, hr17⟩
                exact cl1_none (gtw_lit_says (true, ar') hr17).1 (by simpa using hb4)
              | false => simp at hr16
            · simp at hr15
      · exact f rfl
    have hop_ne14 : op.val ≠ 14 := by omega
    obtain ⟨va, vb, v, hva_d, hvb_d, hev, hcv, fa, fb⟩ :=
      cond_op2 vs hget' hop_ne14 hsig hbne hsome
    have hwb_ok := hb_nonnone hbne
    have hwb_call : ∃ work3, certcheck_word.wexpand ar1 now (alloc.vec.Vec.deref alv) b ep work1 =
        ok (wb, ar2, work3) := by
      rcases second_opnd hwb with ⟨hb0, -⟩ | ⟨-, ex⟩
      · exact absurd hb0 hbne
      · exact ex
    obtain ⟨work3, hwb_eq⟩ := hwb_call
    have ra := opnd_repr hwx hov hp hep vs (hlits now hnow) hawf (hsP alv halv now hnow)
      (alive_deref (facts.alive alv halv)) hwa hwa0 g1 fa hva_d
    have rb := opnd_repr hwx hov hp hep vs (hlits now hnow) hawf (hsP alv halv now hnow)
      (alive_deref (facts.alive alv halv)) hwb_eq hwb_ok g2 fb hvb_d
    rw [hop_val, BeamcProofs.SsaSym.evalOpX] at hev
    simp only [BeamcProofs.SsaSym.extEval, show ¬(100 ≤ 28673 ∧ 28673 < 200) by omega,
      show ¬(200 ≤ 28673 ∧ 28673 < 300) by omega,
      BeamcProofs.SsaSym.opRow_none_of_ge (by omega : 22 ≤ 28673), ite_false] at hev
    have hdec := fun_arity_rule_decides hr hov hawf.2 (Wexpand.Grows.refl _) hp hep hva hpre hlit ra rb
    rw [hdec] at hev
    simp only [Option.map_some, Option.some.injEq] at hev
    exact condIs_of hcv hev.symm
  case Fails op a b =>
    simp only at h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨op1, hop1, h⟩ := h
    simp only [lift] at hop1; ok_inj hop1; subst hop1
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨alv, -, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨now, -, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨wa, ar1, work1⟩, -, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨ar2, work2, wb⟩, -, h⟩ := h
    obtain ⟨-, -, h⟩ := rule_gate h
    split at h
    · rename_i hop
      have hlt : (op ||| 32768#u16).val < 32768 := by
        rw [hop]; unfold certcheck_mach.OP_IS_FUN_ARITY; decide
      exact (or_hi_ne (x := op) (k := op ||| 32768#u16) hlt rfl).elim
    · simp at h

end BeamcProofs.RouteB.Cut.Word
