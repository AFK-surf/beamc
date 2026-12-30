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
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b, hb, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨im, him, h⟩ := h
  have hiv : i.val = 201 := by rw [add16_val hi, opCmp_val]; rfl
  have himm : im = true → ρ wa.val &&& 3#64 = 3#64 ∨ ρ wb.val &&& 3#64 = 3#64 := by
    rintro rfl
    by_cases hbt : b = true
    · subst hbt; exact .inl (immediate_imm_word hp g0 hb)
    · rw [if_neg hbt] at him
      split at him
      · exact .inr (immediate_imm_word hp g0 him)
      · simp at him
  -- the literal's word equality, as the exact comparison
  have fin : ∀ {c : Std.U8} {h' : Bool}, im = true →
      ssa_sym.sym.cond_code beamc_core.mach.Cond.Eq = ok c →
      certcheck_mach.path_check.lit_says ar lit pol c wa wb h' = ok (true, ar') →
      ∀ va vb, FullRepr E.view (ρ wa.val) va → FullRepr E.view (ρ wb.val) vb →
        va.exactEq vb = h' := by
    intro c h' hi1 hc hl va vb ra rb
    have e1 := lit_says_eq hc hl hov g hp hlit
    have e2 := imm_exactEq_iff ra rb (himm hi1)
    cases h' <;> cases hx : va.exactEq vb <;> simp_all
  split at h
  · rename_i hop
    have hov2 : op.val = 200 := by rw [hop, opCmp_val]
    split at h
    · rename_i hi1
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨c, hc, h⟩ := h
      refine ⟨⟨by omega, by omega, lit_says_ne h⟩, fun va vb ra rb c r hcc hr => ?_⟩
      have e := fin hi1 hc h va vb ra rb
      rw [hov2] at hcc
      simp only [BeamcProofs.SsaSym.cmpOfCode, Nat.sub_self, Option.some.injEq] at hcc
      subst hcc
      simp only [FullSsa.ExtCmp.result, Option.some.injEq] at hr
      rw [← hr, e]
    · ok_inj h; exact h.1.elim
  · rename_i hop
    split at h
    · rename_i hop1
      have hov2 : op.val = 201 := by rw [hop1, hiv]
      split at h
      · rename_i hi1
        replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨c, hc, h⟩ := h
        refine ⟨⟨by omega, by omega, lit_says_ne h⟩, fun va vb ra rb c r hcc hr => ?_⟩
        have e := fin hi1 hc h va vb ra rb
        rw [hov2] at hcc
        have hcc' : FullSsa.ExtCmp.neExact = c := by simpa [BeamcProofs.SsaSym.cmpOfCode] using hcc
        subst hcc'
        simp only [FullSsa.ExtCmp.result, Comparison.test, Option.some.injEq] at hr
        rw [← hr, e]; cases holds <;> simp
      · ok_inj h; exact h.1.elim
    · ok_inj h; exact h.1.elim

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
theorem term_eq_fast_decides {ar ar' T : BeamcCore.Opt.ssa_sym.sym.Arena} {op : Std.U16}
    {wa wb lit : Std.U32} {pol holds : Bool} {E : WEnv} {ρ : Nat → BitVec 64}
    (h : certcheck_mach.path_check.term_eq_fast_rule ar op wa wb lit pol holds = ok (true, ar'))
    (hov : T.overflow = false) (small : T.nodes.val.length ≤ 4294967295)
    (g : Wexpand.Grows ar' T) (hp : PathVal (wArena T) E ρ)
    (hlit : LitTrue ρ lit.val pol)
    (lits : ∀ (i : Nat) (n : Std.U32), (wArena T)[i]? = some (.Literal n) → ρ i &&& 3#64 ≠ 3#64)
    (names : List String) :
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
    · ok_inj h; exact h.1.elim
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
            let (b5, ar6) ← certcheck_mach.path_check.term_eq_fast_rule ar5 op wa wb lit pol holds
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
      term_eq_fast_decides h hov hawf.2 gr hp hlit facts.lit V.names⟩
  · exact .inr ⟨ar6, g3.trans (g4.trans (g5.trans (grows_of_gtw (g := fun x => x.2) gtw_term_eq_fast_rule h6))), h⟩

set_option maxHeartbeats 2000000 in
/-- **`W_TERM_CMP`**: a term comparison from the resolved runtime compare, two smalls' order, an
immediate operand, the inline equality tests, or a runtime compare of an earlier epoch since the last collection. -/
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
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨alv, halv, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨now, hnow, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨wa, ar1, work1⟩, hwa, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨ar2, work2, wb⟩, hwb, h⟩ := h
    obtain ⟨hwa0, -, h⟩ := rule_gate h
    rcases term_cmp_any h hwa0 hov hin hp hpre hlit hawf facts with ⟨g2, dec⟩ | ⟨ar6, g6, h⟩
    swap
    · have g1 := second_grows (second_opnd hwb)
      have g0 := Wexpand.wexpandFrameThm _ _ _ _ _ _ _ _ _ hwa
      exact term_cmp_carried_cond h (.inl (prefix_get (g0.1.trans (g1.1.trans g6.1)) hget)) hov hin hp vs hlits hlit
        hsome hawf facts
    exact cmp_cond Wexpand.wexpandSoundThm hget hwa (second_opnd hwb) hwa0 g2 hov hp hep vs (hlits now hnow) hsome hawf
      (hsP alv halv now hnow) (alive_deref (facts.alive alv halv)) dec
  | Fails op a b =>
    simp only at h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨op1, hop1, h⟩ := h
    simp only [lift] at hop1; ok_inj hop1; subst hop1
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨alv, halv, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨now, hnow, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨wa, ar1, work1⟩, hwa, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨ar2, work2, wb⟩, hwb, h⟩ := h
    obtain ⟨hwa0, -, h⟩ := rule_gate h
    rcases term_cmp_any h hwa0 hov hin hp hpre hlit hawf facts with ⟨-, dec⟩ | ⟨ar6, -, h⟩
    · exact (cmpOp_fails dec.1).elim
    · exact term_cmp_carried_cond h (.inr ⟨op, rfl⟩) hov hin hp vs hlits hlit hsome hawf facts
  | _ => simp at h

end BeamcProofs.RouteB.Cut.Word
