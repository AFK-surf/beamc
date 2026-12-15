import BeamcProofs.RouteB.Checker.HdrArityRule

/-! # `W_EXACT_EQ_IMM` (rule 9, B3)

`exact_eq_imm_rule`: `=:=` / `=/=` with an immediate constant (`Imm c`, `c & 3 == 3`, V1b #1665) on
either side is word equality, by `imm_exactEq_iff` (L1, `Sim/ReprRules/TermCmp.lean`; taken here as
`ImmExact` until it lands).
-/

namespace BeamcProofs.RouteB.Cut.Wexpand

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf decodeLeaf PathVal)
open BeamcProofs.Ssa (bind_eq_ok)

section ExactImm

variable {T : Arena} {E : WEnv} {ρ : Nat → BitVec 64}

/-- `immediate_imm`: the node is `Imm c` with `c & 3 == 3`, so its word has tag `3`. -/
theorem immediate_imm_sound (hp : PathVal (wArena T) E ρ) {ar : Arena} (hg : Grows ar T) {w : U32}
    (h : certcheck_mach.path_check.immediate_imm ar w = ok true) : ρ w.val &&& 3#64 = 3#64 := by
  unfold certcheck_mach.path_check.immediate_imm at h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none => simp at h
  | some c =>
    dsimp only at h
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [lift] at hi; ok_inj hi
    ok_inj h
    have hc : c &&& 3#u64 = 3#u64 := by
      have e := of_decide_eq_true h
      first | (rw [hi, e]) | (rw [← hi, e]) | (rw [← e]; exact hi) | (rw [← e]; exact hi.symm) | simp_all
    have hwT : (wArena T)[w.val]? = some (.Imm c) := by
      rw [wArena_get, node_in_T (imm_of_some ho) hg]; rfl
    rw [hp.imm _ _ hwT, ofNat_val_u64]
    have := congrArg UScalar.bv hc
    simpa using this

set_option maxHeartbeats 4000000 in
/-- **`exact_eq_imm_rule`, the word level.** -/
theorem exact_eq_imm_words (hp : PathVal (wArena T) E ρ) (hovT : T.overflow = false)
    {ar ar' : Arena} {op : U16} {wa wb lit : U32} {pol holds : Bool}
    (hlit : BeamcProofs.RouteB.Cut.Word.LitTrue ρ lit.val pol)
    (h : certcheck_mach.path_check.exact_eq_imm_rule ar op wa wb lit pol holds = ok (true, ar'))
    (hg : Grows ar' T) :
    Grows ar ar' ∧ (op.val = 200 ∨ op.val = 201) ∧
      (ρ wa.val &&& 3#64 = 3#64 ∨ ρ wb.val &&& 3#64 = 3#64) ∧
      (ρ wa.val = ρ wb.val ↔ (if op.val = 200 then holds else !holds) = true) ∧
      (BeamcProofs.RouteB.Cut.Word.LiveSub E T lit →
        BeamcProofs.RouteB.Cut.Word.LiveSub E T wa ∧ BeamcProofs.RouteB.Cut.Word.LiveSub E T wb) := by
  have c200 : (ssa_sym.ssa.OP_CMP : U16).val = 200 := by unfold ssa_sym.ssa.OP_CMP; rfl
  have e201 : (ssa_sym.ssa.OP_CMP + 1#u16 : Result U16) = ok 201#u16 := by
    unfold ssa_sym.ssa.OP_CMP; rfl
  unfold certcheck_mach.path_check.exact_eq_imm_rule at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [e201] at hi; ok_inj hi; subst hi
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨imm, himm, h⟩ := (bind_eq_ok _ _ _).mp h
  -- an accepted path read an immediate
  have himm' : imm = true → (b = true ∨ certcheck_mach.path_check.immediate_imm ar wb = ok true) := by
    intro e; subst e
    by_cases hbt : b = true
    · exact .inl hbt
    · rw [if_neg hbt] at himm
      split at himm
      · exact .inr himm
      · ok_inj himm; try cases himm
  -- the literal: `wa == wb` is `hv`
  have saysh : ∀ hv : Bool, certcheck_mach.path_check.lit_says ar lit pol 0#u8 wa wb hv = ok (true, ar') →
      Grows ar ar' ∧ (ρ wa.val = ρ wb.val ↔ hv = true) ∧
      (BeamcProofs.RouteB.Cut.Word.LiveSub E T lit →
        BeamcProofs.RouteB.Cut.Word.LiveSub E T wa ∧ BeamcProofs.RouteB.Cut.Word.LiveSub E T wb) := by
    intro hv hls
    have hov := not_overflow_of_grows hg hovT
    obtain ⟨hcmp, g', -⟩ := says_x (E := E) hp hovT hls hg hlit
    obtain ⟨-, c', hn, -⟩ := BeamcProofs.RouteB.Cut.Word.lit_says_spec hls hov
    have hnT : (wArena T)[lit.val]? = some (.SetCC c' wa wb) := by
      rw [wArena_get, prefix_get hg.1 hn]; rfl
    refine ⟨g', cmp_eq_iff hcmp, fun hl => ⟨?_, ?_⟩⟩
    · exact BeamcProofs.RouteB.Cut.Word.LiveSub.kid (c := wa) hl hnT rfl (by show _ ∈ [_, _]; simp)
    · exact BeamcProofs.RouteB.Cut.Word.LiveSub.kid (c := wb) hl hnT rfl (by show _ ∈ [_, _]; simp)
  have immw : imm = true → Grows ar T → ρ wa.val &&& 3#64 = 3#64 ∨ ρ wb.val &&& 3#64 = 3#64 := by
    intro e gT
    rcases himm' e with hbt | hwb
    · subst hbt; exact .inl (immediate_imm_sound hp gT hb)
    · exact .inr (immediate_imm_sound hp gT hwb)
  by_cases h200 : op = ssa_sym.ssa.OP_CMP
  · rw [if_pos h200] at h
    have hv200 : op.val = 200 := by rw [h200, c200]
    by_cases ht : imm = true
    · rw [if_pos ht] at h
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      have e0 : i1 = 0#u8 := by simp only [ssa_sym.sym.cond_code] at hi1; ok_inj hi1; exact hi1.symm
      subst e0
      rw [if_pos h200] at h
      obtain ⟨g', hiff, lv⟩ := saysh holds h
      refine ⟨g', .inl hv200, immw ht (g'.trans hg), ?_, lv⟩
      rw [if_pos hv200]; exact hiff
    · rw [if_neg ht] at h; ok_inj h; exact h.1.elim
  · rw [if_neg h200] at h
    by_cases h201 : op = 201#u16
    · rw [if_pos h201] at h
      have hv201 : op.val = 201 := by rw [h201]; rfl
      by_cases ht : imm = true
      · rw [if_pos ht] at h
        obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
        have e0 : i1 = 0#u8 := by simp only [ssa_sym.sym.cond_code] at hi1; ok_inj hi1; exact hi1.symm
        subst e0
        rw [if_neg h200] at h
        obtain ⟨g', hiff, lv⟩ := saysh _ h
        refine ⟨g', .inr hv201, immw ht (g'.trans hg), ?_, lv⟩
        rw [if_neg (by omega), hiff]
        cases holds <;> simp
      · rw [if_neg ht] at h; ok_inj h; exact h.1.elim
    · rw [if_neg h201] at h; ok_inj h; exact h.1.elim

end ExactImm

end BeamcProofs.RouteB.Cut.Wexpand

namespace BeamcProofs.RouteB.Cut.Word
open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf decodeLeaf PathVal)
open BeamcProofs.Ssa (bind_eq_ok)

/-- `imm_exactEq_iff` (L1, E 12-15 14:00): with an immediate word on either side, `=:=` is word
equality. Taken as a hypothesis until it lands; then this is the theorem itself. -/
def ImmExact : Prop :=
  ∀ {h : HeapView} {w1 w2 : BitVec 64} {v1 v2 : FullVal}, FullRepr h w1 v1 → FullRepr h w2 v2 →
    (w1 &&& 3#64 = 3#64 ∨ w2 &&& 3#64 = 3#64) → (v1.exactEq v2 = true ↔ w1 = w2)

theorem codes11 :
    ((11#u16 = 1#u16) = False) ∧ ((11#u16 = 6#u16) = False) ∧ ((11#u16 = 18#u16) = False) ∧
    ((11#u16 = 20#u16) = False) ∧ ((11#u16 = 23#u16) = False) ∧ ((11#u16 = 26#u16) = False) ∧
    ((11#u16 = 27#u16) = False) ∧ ((11#u16 = 28#u16) = False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact eq_false (by decide)

theorem ev_exact {names : List String} {o : Nat} (ho : o = 200 ∨ o = 201) {va : FullVal}
    {x : Option FullVal} {v : FullVal} (h : BeamcProofs.SsaSym.evalOpX names o va x = some v) :
    ∃ vb, x = some vb ∧ v = .bool (if o = 200 then va.exactEq vb else !va.exactEq vb) := by
  unfold BeamcProofs.SsaSym.evalOpX at h
  have e : BeamcProofs.SsaSym.opRow o va x = none := by
    rcases ho with rfl | rfl <;> cases x <;> rfl
  rw [e] at h
  dsimp only at h
  unfold BeamcProofs.SsaSym.extEval at h
  rw [if_neg (by omega), if_pos (by omega)] at h
  cases x with
  | none => simp at h
  | some vb =>
    refine ⟨vb, rfl, ?_⟩
    rcases ho with rfl | rfl
    · simp only [show (200 : Nat) - 200 = 0 from rfl, BeamcProofs.SsaSym.cmpOfCode,
        FullSsa.ExtCmp.result, Option.map_some, Option.some.injEq] at h
      simp [← h]
    · simp only [show (201 : Nat) - 200 = 1 from rfl, BeamcProofs.SsaSym.cmpOfCode,
        FullSsa.ExtCmp.result, Comparison.test] at h
      cases hb : va.exactEq vb <;> simp_all

set_option maxHeartbeats 16000000 in
/-- **`W_EXACT_EQ_IMM`**: `=:=` / `=/=` with an immediate side is the literal's word equality. -/
theorem rule_sound_W_EXACT_EQ_IMM (hprem : Wexpand.WexpandPremises) (hvl : VlkLive)
    (himm : ImmExact) : RuleSound certcheck_word.W_EXACT_EQ_IMM := by
  intro ar ps pre cond lit holds pol ep work ar' work' f V E ρ h hov hp hep vs hpre hlits hlit hsome hll hpl hsl hawf
  have hwx := Wexpand.wexpandSoundThm_of hprem
  obtain ⟨c1, c6, c11, c18, c20, c23, c26, c27, c28⟩ := W_codes
  obtain ⟨n1, n6, n18, n20, n23, n26, n27, n28⟩ := codes11
  rw [c11] at h
  unfold certcheck_mach.path_check.word_rule at h
  simp only [c1, c6, c11, c18, c20, c23, c26, c27, c28, n1, n6, n18, n20, n23, n26, n27, n28,
    if_false, ite_false, ↓reduceIte, if_true] at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hget := BeamcProofs.CertCheck.ArenaOk.get_ok hn
  have hfr := Wexpand.wexpandFrameThm
  cases n with
  | Op op a b =>
    simp only at h
    obtain ⟨⟨wa, ar1, work1⟩, hwa, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ar2, work2, wb⟩, hwb, h⟩ := (bind_eq_ok _ _ _).mp h
    have hb2 := second_opnd hwb
    have g12 := second_grows hb2
    have p1 := hfr _ _ _ _ _ _ _ _ hwa
    change (if _ then _ else _) = _ at h
    split at h
    · ok_inj h; exact h.1.elim
    rename_i hwa0
    have key : certcheck_mach.path_check.value_leaves_kept ar2 a b wa wb = ok true ∧
        certcheck_mach.path_check.exact_eq_imm_rule ar2 op wa wb lit pol holds = ok (true, ar') ∧
        (wb = ssa_sym.sym.NONE → b = ssa_sym.sym.NONE) := by
      split at h
      all_goals first
        | (rename_i hcond
           exact ⟨vk_true h, hdr_fin (vk_ok h), fun _ => by
             first | exact UScalar.eq_of_val_eq hcond | simpa using hcond |
               (by_contra hbn; apply hcond; simpa using hbn)⟩)
        | (split at h
           · ok_inj h; exact h.1.elim
           · rename_i hwbn
             exact ⟨vk_true h, hdr_fin (vk_ok h), fun e => absurd e hwbn⟩)
    obtain ⟨hvk, hr, hwbb⟩ := key
    obtain ⟨g2, hop2, himmw, hiff, hlive⟩ :=
      Wexpand.exact_eq_imm_words (E := E) hp hov hlit hr (Wexpand.Grows.refl _)
    have hget' := prefix_get (p1.1.trans (g12.1.trans g2.1)) hget
    have h14 : op.val ≠ 14 := by omega
    have hT := absArena_op hget' h14
    obtain ⟨⟨t, v⟩, hv⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨ht, -, hden⟩ := vs.sem _ _ _ hv
    have hd := hden (by rintro ⟨o, a', b', e⟩; rw [hget'] at e; cases e)
    obtain ⟨va, hva, hcase⟩ := denote_op_some hT hd
    obtain ⟨ins, out, hsig, hm⟩ := vs.typed cond.val op.val a.val b.val (.inl hT)
    have hsig' : BeamcProofs.SsaSym.opSig op.val = some ([some .Term, some .Term], .Bool) := by
      unfold BeamcProofs.SsaSym.opSig; rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩]
    rw [hsig'] at hsig
    simp only [Option.some.injEq, Prod.mk.injEq] at hsig
    obtain ⟨rfl, rfl⟩ := hsig
    obtain ⟨fa, fb⟩ := hm
    rcases hcase with ⟨-, he⟩ | ⟨hbn, vb, hvb, he⟩
    · obtain ⟨_, e, -⟩ := ev_exact hop2 he; cases e
    obtain ⟨vb', e, rfl⟩ := ev_exact hop2 he
    simp only [Option.some.injEq] at e
    subst e
    have hbne : b ≠ ssa_sym.sym.NONE := by
      intro e; apply hbn; rw [e, BeamcProofs.SsaSym.Ext.none_val]
    obtain ⟨-, w3, hwbx⟩ := hb2.resolve_left (fun hh => hbne hh.1)
    obtain ⟨lwa, lwb⟩ := hlive hll
    have o2 := no_ovf_back g2.2 hov
    have o1 := no_ovf_back g12.2 o2
    have WX := hwx f V E ρ ar' ps.lits ep hov hp hep vs hlits
    have lv := hvl E ar' ar2 a b wa wb cond.val hvk g2.1 hawf (vkid_op hget (p1.1.trans g12.1)).1 (vkid_op hget (p1.1.trans g12.1)).2 lwa (fun _ => lwb)
    have hwbn : wb ≠ ssa_sym.sym.NONE := fun e => hbne (hwbb e)
    have la := lane_of vs fa hva
    have lb := lane_of vs (fb.resolve_left hbn) hvb
    have ra := WX ar a work wa ar1 work1 hwa hwa0 (g12.1.trans g2.1) o1 lv.1 _ hva
    have rb := WX ar1 b work1 wb ar2 w3 hwbx hwbn g2.1 o2 lv.2 _ hvb
    rw [la] at ra; rw [lb] at rb
    simp only [LaneRepr] at ra rb
    have hex := himm ra rb himmw
    have hbb : (if op.val = 200 then va.exactEq vb else !va.exactEq vb) = holds := by
      apply bool_of_iff
      by_cases h2 : op.val = 200
      · rw [if_pos h2] at hiff ⊢; rw [hex, hiff]
      · rw [if_neg h2] at hiff ⊢
        have hx := hex.trans hiff
        cases holds <;> cases hq : va.exactEq vb <;> simp_all
    rw [hbb] at hv
    simp only [BeamcProofs.SsaSym.valLane] at ht
    subst ht
    exact hv
  | Fails op a b =>
    simp only at h
    obtain ⟨op1, hop1, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [lift] at hop1; ok_inj hop1
    obtain ⟨⟨wa, ar1, work1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ar2, work2, wb⟩, hwb, h⟩ := (bind_eq_ok _ _ _).mp h
    have hbig : 300 ≤ op1.val := by
      rw [← hop1, UScalar.val_or]
      have : (32768#u16).val = 32768 := rfl
      rw [this]
      have t1 : Nat.testBit (op.val ||| 32768) 15 = true := by
        rw [Nat.testBit_or]; exact Bool.or_eq_true_iff.mpr (.inr (by decide))
      exact le_trans (by decide) (Nat.ge_two_pow_of_testBit t1)
    change (if _ then _ else _) = _ at h
    split at h
    · ok_inj h; exact h.1.elim
    have hr : certcheck_mach.path_check.exact_eq_imm_rule ar2 op1 wa wb lit pol holds = ok (true, ar') := by
      split at h
      all_goals first
        | exact hdr_fin (vk_ok h)
        | (split at h <;> first | (ok_inj h; exact h.1.elim) | exact hdr_fin (vk_ok h))
    obtain ⟨-, hop2, -⟩ := Wexpand.exact_eq_imm_words (E := E) hp hov hlit hr (Wexpand.Grows.refl _)
    omega
  | _ => simp at h

end BeamcProofs.RouteB.Cut.Word
