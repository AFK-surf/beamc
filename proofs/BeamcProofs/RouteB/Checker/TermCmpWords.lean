import BeamcProofs.RouteB.Checker.ExactEqImm
import BeamcProofs.Sim.ReprRules.TermCmp

/-! # `W_TERM_CMP`'s word level (rule 9, B3)

`W_TERM_CMP` tries `term_cmp_rule` (the runtime compare's result word), `term_order_rule`,
`exact_eq_imm_rule` and `term_eq_fast_rule` (the inline fast paths) in turn. This file states what
each accepting sub-rule says about the operand words, and the arena frame of each (a rejecting
sub-rule still grows the arena the next one reads).
-/

namespace BeamcProofs.RouteB.Cut.Wexpand

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf decodeLeaf PathVal)
open BeamcProofs.Ssa (bind_eq_ok)

section TermCmp

variable {T : Arena} {E : WEnv} {ρ : Nat → BitVec 64}

/-- `lit_says … Eq x y hv`, both operands. -/
theorem says_xy (hp : PathVal (wArena T) E ρ) (hovT : T.overflow = false) {arA arB : Arena}
    {lit x y : U32} {pol hv : Bool}
    (h : certcheck_mach.path_check.lit_says arA lit pol 0#u8 x y hv = ok (true, arB))
    (hgB : Grows arB T) (hlit : BeamcProofs.RouteB.Cut.Word.LitTrue ρ lit.val pol) :
    (ρ x.val = ρ y.val ↔ hv = true) ∧ Grows arA arB ∧
      (BeamcProofs.RouteB.Cut.Word.LiveSub E T lit →
        BeamcProofs.RouteB.Cut.Word.LiveSub E T x ∧ BeamcProofs.RouteB.Cut.Word.LiveSub E T y) := by
  obtain ⟨hc, g, -⟩ := says_x (E := E) hp hovT h hgB hlit
  have hov := not_overflow_of_grows hgB hovT
  obtain ⟨-, c', hn, -⟩ := BeamcProofs.RouteB.Cut.Word.lit_says_spec h hov
  have hnT : (wArena T)[lit.val]? = some (.SetCC c' x y) := by
    rw [wArena_get, prefix_get hgB.1 hn]; rfl
  exact ⟨cmp_eq_iff hc, g, fun hl =>
    ⟨BeamcProofs.RouteB.Cut.Word.LiveSub.kid (c := x) hl hnT rfl (by show _ ∈ [_, _]; simp),
     BeamcProofs.RouteB.Cut.Word.LiveSub.kid (c := y) hl hnT rfl (by show _ ∈ [_, _]; simp)⟩⟩

/-- `LiveSub` passes from `Arena::alu Xor a b` (`a ≠ b`) to both operands. -/
theorem alu_xor_live (hovT : T.overflow = false) {ar ar' : Arena} {a b r : U32}
    (h : ssa_sym.sym.Arena.alu ar .Xor a b = ok (r, ar')) (hab : a ≠ b) (hg : Grows ar' T)
    (hl : BeamcProofs.RouteB.Cut.Word.LiveSub E T r) :
    BeamcProofs.RouteB.Cut.Word.LiveSub E T a ∧ BeamcProofs.RouteB.Cut.Word.LiveSub E T b := by
  have g1 : Grows ar ar' := (BeamcProofs.CertCheck.AddSound.alu_sound (ρ := fun _ => 0#64) h).1
  unfold ssa_sym.sym.Arena.alu at h
  obtain ⟨ca, hca, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cb, hcb, h⟩ := (bind_eq_ok _ _ _).mp h
  have immL : ∀ (z : U32) (c : U64), ssa_sym.sym.Arena.imm_of ar z = ok (some c) →
      BeamcProofs.RouteB.Cut.Word.LiveSub E T z := fun z c hz =>
    BeamcProofs.RouteB.Cut.Word.LiveSub.leaf
      (by rw [wArena_get, node_in_T (imm_of_some hz) (g1.trans hg)]; rfl) rfl rfl
  have tail : ∀ x y : U32, ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
      ssa_sym.sym.Arena.intern ar (.Xor x y) = ok (r, ar') →
      BeamcProofs.RouteB.Cut.Word.LiveSub E T a ∧ BeamcProofs.RouteB.Cut.Word.LiveSub E T b := by
    intro x y hxy h
    obtain ⟨-, gr, -⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok h
    have hr : ar'.nodes.val[r.val]? = some (.Xor x y) := by
      rcases gr with g | g
      · rw [not_overflow_of_grows hg hovT] at g; cases g
      · exact g
    have hrT : (wArena T)[r.val]? = some (.Xor x y) := by rw [wArena_get, node_in_T hr hg]; rfl
    exact ⟨BeamcProofs.RouteB.Cut.Word.LiveSub.kid (c := a) hl hrT rfl
        (by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [BeamcProofs.CertCheck.EvalStable.kidsW]),
      BeamcProofs.RouteB.Cut.Word.LiveSub.kid (c := b) hl hrT rfl
        (by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [BeamcProofs.CertCheck.EvalStable.kidsW])⟩
  have ord : ∀ x y : U32, (if a <= b then ok (a, b) else ok (b, a) : Result (U32 × U32)) = ok (x, y) →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    intro x y e
    split at e
    · ok_inj e; exact .inl ⟨e.1.symm, e.2.symm⟩
    · ok_inj e; exact .inr ⟨e.1.symm, e.2.symm⟩
  cases ca with
  | none =>
    dsimp only at h
    rw [if_neg hab] at h
    obtain ⟨⟨x, y⟩, hxy, h⟩ := (bind_eq_ok _ _ _).mp h
    exact tail x y (ord x y hxy) h
  | some c =>
    cases cb with
    | none =>
      dsimp only at h
      rw [if_neg hab] at h
      obtain ⟨⟨x, y⟩, hxy, h⟩ := (bind_eq_ok _ _ _).mp h
      exact tail x y (ord x y hxy) h
    | some d => exact ⟨immL a c hca, immL b d hcb⟩

/-- A `Literal` node has a vacuous `LiveSub` and, under `LitNonImm`, a non-immediate word. -/
theorem literal_word (hp : PathVal (wArena T) E ρ) (hlni : BeamcProofs.Sim.ReprRules.LitNonImm E)
    {w n : U32} (hn : T.nodes.val[w.val]? = some (.Literal n)) :
    BeamcProofs.RouteB.Cut.Word.LiveSub E T w ∧ ρ w.val &&& 3#64 ≠ 3#64 := by
  have hw : (wArena T)[w.val]? = some (.Literal n) := by rw [wArena_get, hn]; rfl
  exact ⟨BeamcProofs.RouteB.Cut.Word.LiveSub.leaf hw rfl rfl, hlni _ _ (hp.literal _ _ hw)⟩

/-- The three ways `term_eq_fast_rule` shows `=:=` false. -/
def ExactDiff (x y : BitVec 64) : Prop :=
  (x ^^^ y) &&& 3#64 ≠ 0#64 ∨ (x &&& 3#64 = 3#64 ∧ y &&& 3#64 ≠ 3#64) ∨
    (x &&& 3#64 ≠ 3#64 ∧ y &&& 3#64 = 3#64)

theorem lit_flag {nd : BeamcCore.Opt.ssa_sym.sym.Node} {b : Bool}
    (h : (match nd with
      | .Literal _ => ok true
      | _ => ok false : Result Bool) = ok b) (hb : b = true) : ∃ n, nd = .Literal n := by
  subst hb
  cases nd <;> first | exact ⟨_, rfl⟩ | (simp at h)

set_option maxHeartbeats 8000000 in
/-- **`term_eq_fast_rule`'s accepting tail** (after the code checks): equal words, or (an exact
compare) one of the `ExactDiff` facts; both operand words are live when the literal is. -/
theorem tef_tail (hp : PathVal (wArena T) E ρ) (hovT : T.overflow = false)
    (small : T.nodes.val.length ≤ 4294967295) (hlni : BeamcProofs.Sim.ReprRules.LitNonImm E)
    {ar ar' : Arena} {wa wb lit : U32} {pol equal exa : Bool}
    (hlit : BeamcProofs.RouteB.Cut.Word.LitTrue ρ lit.val pol)
    (h : (do
      let eq ← ssa_sym.sym.cond_code beamc_core.mach.Cond.Eq
      if equal then do
        let (b, ar1) ← certcheck_mach.path_check.lit_says ar lit pol eq wa wb true
        if b then ok (true, ar1) else certcheck_mach.path_check.lit_says ar1 lit pol eq wb wa true
      else if exa then do
        let (three, ar1) ← ssa_sym.sym.Arena.imm ar 3#u64
        let (zero, ar2) ← ssa_sym.sym.Arena.imm ar1 0#u64
        let (x, ar3) ← ssa_sym.sym.Arena.alu ar2 beamc_core.mach.AluOp.Xor wa wb
        let (tags, ar4) ← ssa_sym.sym.Arena.alu ar3 beamc_core.mach.AluOp.And x three
        let (ta, ar5) ← ssa_sym.sym.Arena.alu ar4 beamc_core.mach.AluOp.And wa three
        let (tb, ar6) ← ssa_sym.sym.Arena.alu ar5 beamc_core.mach.AluOp.And wb three
        let n ← ssa_sym.sym.Arena.get ar6 wa
        let lit_a ← (match n with
          | .Literal _ => ok true
          | _ => ok false : Result Bool)
        let n1 ← ssa_sym.sym.Arena.get ar6 wb
        let lit_b ← (match n1 with
          | .Literal _ => ok true
          | _ => ok false : Result Bool)
        let (b, ar7) ← certcheck_mach.path_check.lit_says ar6 lit pol eq tags zero false
        if b then ok (true, ar7)
        else if lit_b then do
          let (b1, ar8) ← certcheck_mach.path_check.lit_says ar7 lit pol eq ta three true
          if b1 then ok (true, ar8)
          else if lit_a then certcheck_mach.path_check.lit_says ar8 lit pol eq tb three true
          else ok (false, ar8)
        else if lit_a then certcheck_mach.path_check.lit_says ar7 lit pol eq tb three true
        else ok (false, ar7)
      else ok (false, ar) : Result (Bool × Arena)) = ok (true, ar'))
    (hg : Grows ar' T) :
    Grows ar ar' ∧ (BeamcProofs.RouteB.Cut.Word.LiveSub E T lit →
        BeamcProofs.RouteB.Cut.Word.LiveSub E T wa ∧ BeamcProofs.RouteB.Cut.Word.LiveSub E T wb) ∧
      ((equal = true ∧ ρ wa.val = ρ wb.val) ∨
        (equal = false ∧ exa = true ∧ ExactDiff (ρ wa.val) (ρ wb.val))) := by
  obtain ⟨eq, heq, h⟩ := (bind_eq_ok _ _ _).mp h
  have e0 : eq = 0#u8 := by simp only [ssa_sym.sym.cond_code] at heq; ok_inj heq; exact heq.symm
  subst e0
  have sv := BeamcProofs.CertCheck.PathValBridge.SumVal.ofPathVal hp small
  cases equal
  · rw [if_neg (by simp)] at h
    cases exa
    · rw [if_neg (by simp)] at h; ok_inj h; exact h.1.elim
    rw [if_pos rfl] at h
    obtain ⟨⟨three, ar1⟩, h3, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨zero, ar2⟩, h0, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨x, ar3⟩, hx, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨tags, ar4⟩, htg, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨ta, ar5⟩, hta, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨tb, ar6⟩, htb, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨na, hna, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨lit_a, hla, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨nb, hnb, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨lit_b, hlb, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨b7, ar7⟩, h7, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨g01, v3⟩ := imm_val hp hovT h3
    obtain ⟨g12, v0⟩ := imm_val hp hovT h0
    obtain ⟨g23', vx⟩ := BeamcProofs.CertCheck.AddSound.alu_sound (ρ := ρ) hx
    obtain ⟨g34', vtg⟩ := BeamcProofs.CertCheck.AddSound.alu_sound (ρ := ρ) htg
    obtain ⟨g45', vta⟩ := BeamcProofs.CertCheck.AddSound.alu_sound (ρ := ρ) hta
    obtain ⟨g56', vtb⟩ := BeamcProofs.CertCheck.AddSound.alu_sound (ρ := ρ) htb
    have g23 : Grows ar2 ar3 := g23'
    have g34 : Grows ar3 ar4 := g34'
    have g45 : Grows ar4 ar5 := g45'
    have g56 : Grows ar5 ar6 := g56'
    have g67 := lit_says_grows h7
    -- every later arena is below `T`
    have fin : ∀ {A : Arena}, Grows ar6 A → Grows A T →
        ρ three.val = 3#64 ∧ ρ zero.val = 0#64 ∧
        ρ tags.val = (ρ wa.val ^^^ ρ wb.val) &&& 3#64 ∧ ρ ta.val = ρ wa.val &&& 3#64 ∧
        ρ tb.val = ρ wb.val &&& 3#64 := by
      intro A g6A gAT
      have g6 := g6A.trans gAT
      have t3 : ρ three.val = 3#64 := by
        rw [v3 (g12.trans (g23.trans (g34.trans (g45.trans (g56.trans g6))))), ofNat_val_u64]; rfl
      have t0 : ρ zero.val = 0#64 := by
        rw [v0 (g23.trans (g34.trans (g45.trans (g56.trans g6)))), ofNat_val_u64]; rfl
      have g3T := g34.trans (g45.trans (g56.trans g6))
      have g4T := g45.trans (g56.trans g6)
      have g5T := g56.trans g6
      have tx := vx T sv g3T.1 (not_overflow_of_grows g3T hovT)
      have ttg := vtg T sv g4T.1 (not_overflow_of_grows g4T hovT)
      have tta := vta T sv g5T.1 (not_overflow_of_grows g5T hovT)
      have ttb := vtb T sv g6.1 (not_overflow_of_grows g6 hovT)
      simp only [BeamcProofs.CertCheck.AddSound.aluW] at tx ttg tta ttb
      refine ⟨t3, t0, ?_, ?_, ?_⟩
      · rw [ttg, tx, t3]
      · rw [tta, t3]
      · rw [ttb, t3]
    -- the operands' `Literal` nodes
    have la : lit_a = true → ∀ {A : Arena}, Grows ar6 A → Grows A T →
        BeamcProofs.RouteB.Cut.Word.LiveSub E T wa ∧ ρ wa.val &&& 3#64 ≠ 3#64 := by
      intro e A g6A gAT
      obtain ⟨n, rfl⟩ := lit_flag hla e
      exact literal_word hp hlni (node_in_T (BeamcProofs.CertCheck.ArenaOk.get_ok hna) (g6A.trans gAT))
    have lb : lit_b = true → ∀ {A : Arena}, Grows ar6 A → Grows A T →
        BeamcProofs.RouteB.Cut.Word.LiveSub E T wb ∧ ρ wb.val &&& 3#64 ≠ 3#64 := by
      intro e A g6A gAT
      obtain ⟨n, rfl⟩ := lit_flag hlb e
      exact literal_word hp hlni (node_in_T (BeamcProofs.CertCheck.ArenaOk.get_ok hnb) (g6A.trans gAT))
    have g06 : Grows ar ar6 := g01.trans (g12.trans (g23.trans (g34.trans (g45.trans g56))))
    -- `ta == three` (`wa` an immediate; `wb` a literal)
    have pathA : ∀ {A B : Arena}, Grows ar6 A →
        certcheck_mach.path_check.lit_says A lit pol 0#u8 ta three true = ok (true, B) → Grows B T →
        lit_b = true →
        Grows A B ∧ (BeamcProofs.RouteB.Cut.Word.LiveSub E T lit →
          BeamcProofs.RouteB.Cut.Word.LiveSub E T wa ∧ BeamcProofs.RouteB.Cut.Word.LiveSub E T wb) ∧
          ExactDiff (ρ wa.val) (ρ wb.val) := by
      intro A B g6A hs gBT hlb'
      obtain ⟨hiff, gAB, lv⟩ := says_xy (E := E) hp hovT hs gBT hlit
      obtain ⟨-, -, -, eta, -⟩ := fin g6A (gAB.trans gBT)
      obtain ⟨lwb, nb'⟩ := lb hlb' g6A (gAB.trans gBT)
      obtain ⟨t3, -⟩ := fin g6A (gAB.trans gBT)
      refine ⟨gAB, fun hl => ⟨?_, lwb⟩, .inr (.inl ⟨?_, nb'⟩)⟩
      · exact alu_and_live hovT hta (g56.trans (g6A.trans (gAB.trans gBT))) (lv hl).1
      · rw [← eta, hiff.mpr rfl, t3]
    -- `tb == three` (`wb` an immediate; `wa` a literal)
    have pathB : ∀ {A B : Arena}, Grows ar6 A →
        certcheck_mach.path_check.lit_says A lit pol 0#u8 tb three true = ok (true, B) → Grows B T →
        lit_a = true →
        Grows A B ∧ (BeamcProofs.RouteB.Cut.Word.LiveSub E T lit →
          BeamcProofs.RouteB.Cut.Word.LiveSub E T wa ∧ BeamcProofs.RouteB.Cut.Word.LiveSub E T wb) ∧
          ExactDiff (ρ wa.val) (ρ wb.val) := by
      intro A B g6A hs gBT hla'
      obtain ⟨hiff, gAB, lv⟩ := says_xy (E := E) hp hovT hs gBT hlit
      obtain ⟨t3, -, -, -, etb⟩ := fin g6A (gAB.trans gBT)
      obtain ⟨lwa, na'⟩ := la hla' g6A (gAB.trans gBT)
      refine ⟨gAB, fun hl => ⟨lwa, ?_⟩, .inr (.inr ⟨na', ?_⟩)⟩
      · exact alu_and_live hovT htb (g6A.trans (gAB.trans gBT)) (lv hl).1
      · rw [← etb, hiff.mpr rfl, t3]
    cases b7
    · rw [if_neg (by simp)] at h
      cases lit_b
      · rw [if_neg (by simp)] at h
        cases lit_a
        · rw [if_neg (by simp)] at h; ok_inj h; exact h.1.elim
        · rw [if_pos rfl] at h
          obtain ⟨gAB, lv, d⟩ := pathB g67 h hg rfl
          exact ⟨g06.trans (g67.trans gAB), lv, .inr ⟨rfl, rfl, d⟩⟩
      · rw [if_pos rfl] at h
        obtain ⟨⟨b1, ar8⟩, h8, h⟩ := (bind_eq_ok _ _ _).mp h
        try dsimp only at h
        cases b1
        · rw [if_neg (by simp)] at h
          have g78 := lit_says_grows h8
          cases lit_a
          · rw [if_neg (by simp)] at h; ok_inj h; exact h.1.elim
          · rw [if_pos rfl] at h
            obtain ⟨gAB, lv, d⟩ := pathB (g67.trans g78) h hg rfl
            exact ⟨g06.trans (g67.trans (g78.trans gAB)), lv, .inr ⟨rfl, rfl, d⟩⟩
        · rw [if_pos rfl] at h; have e := (Prod.mk.inj (Result.ok_injective h)).2; subst e
          obtain ⟨gAB, lv, d⟩ := pathA g67 h8 hg rfl
          exact ⟨g06.trans (g67.trans gAB), lv, .inr ⟨rfl, rfl, d⟩⟩
    · rw [if_pos rfl] at h; have e := (Prod.mk.inj (Result.ok_injective h)).2; subst e
      obtain ⟨hiff, -, lv⟩ := says_xy (E := E) hp hovT h7 hg hlit
      obtain ⟨-, t0, etg, -, -⟩ := fin g67 hg
      have d : (ρ wa.val ^^^ ρ wb.val) &&& 3#64 ≠ 0#64 := by
        intro e
        have := hiff.mpr (by rw [etg, t0, e])
        exact absurd this (by simp)
      refine ⟨g06.trans g67, fun hl => ?_, .inr ⟨rfl, rfl, .inl d⟩⟩
      have lx := alu_and_live hovT htg (g45.trans (g56.trans (g67.trans hg))) (lv hl).1
      by_cases hab : wa = wb
      · subst hab; exfalso; apply d; simp
      · exact alu_xor_live hovT hx hab (g34.trans (g45.trans (g56.trans (g67.trans hg)))) lx
  · rw [if_pos rfl] at h
    obtain ⟨⟨b, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    cases b
    · rw [if_neg (by simp)] at h
      have g1 := lit_says_grows h1
      obtain ⟨hiff, gAB, lv⟩ := says_xy (E := E) hp hovT h hg hlit
      exact ⟨g1.trans gAB, fun hl => ⟨(lv hl).2, (lv hl).1⟩, .inl ⟨rfl, (hiff.mpr rfl).symm⟩⟩
    · rw [if_pos rfl] at h; have e := (Prod.mk.inj (Result.ok_injective h)).2; subst e
      obtain ⟨hiff, gAB, lv⟩ := says_xy (E := E) hp hovT h1 hg hlit
      exact ⟨gAB, lv, .inl ⟨rfl, hiff.mpr rfl⟩⟩

theorem ite_bool_ok {p : Prop} [Decidable p] {x : Bool}
    (h : (if p then ok true else ok false : Result Bool) = ok x) : x = decide p := by
  split at h <;> (ok_inj h; subst h; simp_all)

theorem cmp3 : (ssa_sym.ssa.OP_CMP + 3#u16 : Result U16) = ok 203#u16 := by
  unfold ssa_sym.ssa.OP_CMP; rfl

set_option maxHeartbeats 8000000 in
/-- **`term_eq_fast_rule`, the word level.** The compare is `=:=` / `=/=` / `==` / `/=`
(`OP_CMP + c`, `c ≤ 3`); the literal shows equal words and `holds` is the equality's truth, or (an
exact compare) `ExactDiff` and `holds` is `=/=`. -/
theorem term_eq_fast_words (hp : PathVal (wArena T) E ρ) (hovT : T.overflow = false)
    (small : T.nodes.val.length ≤ 4294967295) (hlni : BeamcProofs.Sim.ReprRules.LitNonImm E)
    {ar ar' : Arena} {op : U16} {wa wb lit : U32} {pol holds : Bool}
    (hlit : BeamcProofs.RouteB.Cut.Word.LitTrue ρ lit.val pol)
    (h : certcheck_mach.path_check.term_eq_fast_rule ar op wa wb lit pol holds = ok (true, ar'))
    (hg : Grows ar' T) :
    Grows ar ar' ∧ ∃ c : Nat, c ≤ 3 ∧ op.val = 200 + c ∧
      (BeamcProofs.RouteB.Cut.Word.LiveSub E T lit →
        BeamcProofs.RouteB.Cut.Word.LiveSub E T wa ∧ BeamcProofs.RouteB.Cut.Word.LiveSub E T wb) ∧
      ((ρ wa.val = ρ wb.val ∧ holds = decide (c = 0 ∨ c = 2)) ∨
        (c ≤ 1 ∧ holds = decide (c = 1) ∧ ExactDiff (ρ wa.val) (ρ wb.val))) := by
  have c200 : (ssa_sym.ssa.OP_CMP : U16).val = 200 := by unfold ssa_sym.ssa.OP_CMP; rfl
  unfold certcheck_mach.path_check.term_eq_fast_rule at h
  split at h
  · ok_inj h; exact h.1.elim
  rename_i hge
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [cmp3] at hi; ok_inj hi; subst hi
  split at h
  · ok_inj h; exact h.1.elim
  rename_i hle
  split at h
  · ok_inj h; exact h.1.elim
  obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨eq_op, heo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨exa, hex, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨equal, heql, h⟩ := (bind_eq_ok _ _ _).mp h
  have hge' : 200 ≤ op.val := by
    have := hge; simp only [UScalar.lt_equiv, c200, not_lt] at this; omega
  have hle' : op.val ≤ 203 := by
    have := hle; simp only [gt_iff_lt, UScalar.lt_equiv, not_lt] at this
    first | omega | (simp at this; omega)
  have hcv : c.val = op.val - 200 := by
    have hs := UScalar.sub_equiv op ssa_sym.ssa.OP_CMP
    rw [hc] at hs
    simp only [c200] at hs
    first | omega | (simp at hs; omega) | (obtain ⟨-, hs⟩ := hs; omega)
  have heov : eq_op = true ↔ (c.val = 0 ∨ c.val = 2) := by
    by_cases h0 : c = 0#u16
    · rw [if_pos h0] at heo; ok_inj heo; subst heo
      have : c.val = 0 := by rw [h0]; rfl
      simp [this]
    · rw [if_neg h0] at heo
      have n0 : c.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      by_cases h2 : c = 2#u16
      · rw [if_pos h2] at heo; ok_inj heo; subst heo
        have : c.val = 2 := by rw [h2]; rfl
        simp [this]
      · rw [if_neg h2] at heo; ok_inj heo; subst heo
        have n2 : c.val ≠ 2 := fun e => h2 (UScalar.eq_of_val_eq (by rw [e]; rfl))
        simp [n0, n2]
  have hexv := ite_bool_ok hex
  have heqlv := ite_bool_ok heql
  obtain ⟨g, lv, hcase⟩ := tef_tail hp hovT small hlni hlit h hg
  refine ⟨g, c.val, by omega, by omega, lv, ?_⟩
  rcases hcase with ⟨he, hρ⟩ | ⟨he, hx, hd⟩
  · left
    refine ⟨hρ, ?_⟩
    rw [heqlv] at he
    have e := of_decide_eq_true he
    rw [← e]
    cases eq_op <;> simp_all
  · right
    rw [hexv] at hx
    have c1 : c.val ≤ 1 := by
      have := of_decide_eq_true hx
      have := (UScalar.le_equiv _ _).mp this
      first | omega | (simp at this; omega)
    rw [heqlv] at he
    have hne := of_decide_eq_false he
    refine ⟨c1, ?_, hd⟩
    rcases (by omega : c.val = 0 ∨ c.val = 1) with e | e
    · have : eq_op = true := heov.mpr (.inl e)
      subst this
      cases holds
      · simp [e]
      · exact absurd rfl hne
    · have : eq_op = false := by
        cases eq_op
        · rfl
        · have := heov.mp rfl; omega
      subst this
      cases holds
      · exact absurd rfl hne
      · simp [e]

/-- `lit_says … cc x y hv`, any compare code: the compare, the frame, the first operand's liveness. -/
theorem says_gen (hp : PathVal (wArena T) E ρ) (hovT : T.overflow = false) {arA arB : Arena}
    {lit x y : U32} {pol hv : Bool} {cc : U8} {cond : beamc_core.mach.Cond}
    (h : certcheck_mach.path_check.lit_says arA lit pol cc x y hv = ok (true, arB))
    (hgB : Grows arB T) (hck : cc.val ≤ 11) (hc : condOfCode cc.val = some cond)
    (hlit : BeamcProofs.RouteB.Cut.Word.LitTrue ρ lit.val pol) :
    cmpCond cond (ρ x.val) (ρ y.val) = some hv ∧ Grows arA arB ∧
      (BeamcProofs.RouteB.Cut.Word.LiveSub E T lit → BeamcProofs.RouteB.Cut.Word.LiveSub E T x) := by
  have hov := not_overflow_of_grows hgB hovT
  obtain ⟨-, c', hn, -⟩ := BeamcProofs.RouteB.Cut.Word.lit_says_spec h hov
  refine ⟨BeamcProofs.RouteB.Cut.Word.lit_says_true h hov hgB.1 hp hck hc hlit,
    lit_says_grows h, fun hl => ?_⟩
  have hnT : (wArena T)[lit.val]? = some (.SetCC c' x y) := by
    rw [wArena_get, prefix_get hgB.1 hn]; rfl
  exact BeamcProofs.RouteB.Cut.Word.LiveSub.kid (c := x) hl hnT rfl (by show _ ∈ [_, _]; simp)

/-- `term_cmp_of` recognises only the runtime compare's result nodes `Opaque(k, a, b)`,
`k ≥ OPQ_TERM_CMP`. -/
theorem term_cmp_of_some {nd : BeamcCore.Opt.ssa_sym.sym.Node} {t : U32 × U32 × U32 × U32 × U32}
    (h : certcheck_mach.term_cmp_of nd = ok (some t)) :
    ∃ k : U32, 2097152000 ≤ k.val ∧ nd = .Opaque k t.2.1 t.2.2.1 := by
  unfold certcheck_mach.term_cmp_of at h
  cases nd
  all_goals first | (simp at h; done) | skip
  rename_i k a b
  split at h
  · rename_i hk
    obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨y, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i3, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i4, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i5, -, h⟩ := (bind_eq_ok _ _ _).mp h
      ok_inj h
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨k, ?_, rfl⟩
      have := hk
      have c : (certcheck_mach.OPQ_TERM_CMP : U32).val = 2097152000 := by
        unfold certcheck_mach.OPQ_TERM_CMP; rfl
      simp only [ge_iff_le, UScalar.le_equiv, c] at this
      omega
    · ok_inj h
  · ok_inj h

/-- The runtime compare's result node is not a decoded read leaf. -/
theorem opaque_cmp_leaf {k a b : U32} (hk : 2097152000 ≤ k.val) :
    ofExtractedLeaf (.Opaque k a b) = .Opaque k a b := by
  simp only [ofExtractedLeaf, decodeLeaf]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rfl

theorem cmp5 : (ssa_sym.ssa.OP_CMP + 5#u16 : Result U16) = ok 205#u16 := by
  unfold ssa_sym.ssa.OP_CMP; rfl

set_option maxHeartbeats 8000000 in
/-- **`term_cmp_rule`, the word level.** The literal compares the runtime compare's result word
`ρ p` (node `p = Opaque(k, wa, wb)`, `term_cmp_of`) against `0` as the source compare `cmp`
(`OP_CMP + c`) decides (`termCmpDecision`), with `exact` as `cmpExact cmp`. -/
theorem term_cmp_words (hp : PathVal (wArena T) E ρ) (hovT : T.overflow = false)
    {ar ar' : Arena} {op : U16} {wa wb lit : U32} {pol holds : Bool}
    (hlit : BeamcProofs.RouteB.Cut.Word.LitTrue ρ lit.val pol)
    (h : certcheck_mach.path_check.term_cmp_rule ar op wa wb lit pol holds = ok (true, ar'))
    (hg : Grows ar' T) :
    Grows ar ar' ∧ ∃ (c : Nat) (cmp : FullSsa.ExtCmp) (p k x e n : U32), c ≤ 5 ∧ op.val = 200 + c ∧
      BeamcProofs.Sim.ReprRules.extCmpOfCode c = some cmp ∧
      T.nodes.val[p.val]? = some (.Opaque k wa wb) ∧
      certcheck_mach.term_cmp_of (.Opaque k wa wb) = ok (some (x, wa, wb, e, n)) ∧
      (x.val = 1 ↔ BeamcProofs.Sim.ReprRules.cmpExact cmp = true) ∧
      holds = BeamcProofs.Sim.ReprRules.termCmpDecision cmp (ρ p.val) ∧
      (BeamcProofs.RouteB.Cut.Word.LiveSub E T lit →
        BeamcProofs.RouteB.Cut.Word.LiveSub E T wa ∧ BeamcProofs.RouteB.Cut.Word.LiveSub E T wb) := by
  have c200 : (ssa_sym.ssa.OP_CMP : U16).val = 200 := by unfold ssa_sym.ssa.OP_CMP; rfl
  unfold certcheck_mach.path_check.term_cmp_rule at h
  split at h
  · ok_inj h; exact h.1.elim
  rename_i hge
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [cmp5] at hi; ok_inj hi; subst hi
  split at h
  · ok_inj h; exact h.1.elim
  rename_i hle
  split at h
  · ok_inj h; exact h.1.elim
  obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨exa, hex, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨nl, hnl, h⟩ := (bind_eq_ok _ _ _).mp h
  have hge' : 200 ≤ op.val := by
    have := hge; simp only [UScalar.lt_equiv, c200, not_lt] at this; omega
  have hle' : op.val ≤ 205 := by
    have := hle; simp only [gt_iff_lt, UScalar.lt_equiv, not_lt] at this
    first | omega | (simp at this; omega)
  have hcv : c.val = op.val - 200 := by
    have hs := UScalar.sub_equiv op ssa_sym.ssa.OP_CMP
    rw [hc] at hs
    simp only [c200] at hs
    first | omega | (simp at hs; omega) | (obtain ⟨-, hs⟩ := hs; omega)
  have hexv : exa.val = (if c.val ≤ 1 then 1 else 0) := by
    split at hex
    · rename_i h1
      ok_inj hex; subst hex
      have : c.val ≤ 1 := by
        have := (UScalar.le_equiv _ _).mp h1
        first | omega | (simp at this; omega)
      rw [if_pos this]; rfl
    · rename_i h1
      ok_inj hex; subst hex
      have : ¬ c.val ≤ 1 := fun e => h1 ((UScalar.le_equiv _ _).mpr (by simpa using e))
      rw [if_neg this]; rfl
  have hlitn := BeamcProofs.CertCheck.ArenaOk.get_ok hnl
  cases nl
  all_goals first | (ok_inj h; exact h.1.elim) | skip
  rename_i cc p q
  obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨shape, hsh, h⟩ := (bind_eq_ok _ _ _).mp h
  cases shape
  · rw [if_neg (by simp)] at h; ok_inj h; exact h.1.elim
  rw [if_pos rfl] at h
  cases o with
  | none => ok_inj hsh
  | some t =>
  obtain ⟨x, a, b, e, n⟩ := t
  dsimp only at hsh
  have hxa : x = exa ∧ a = wa ∧ b = wb := by
    split at hsh
    · split at hsh
      · ok_inj hsh; exact ⟨‹_›, ‹_›, of_decide_eq_true hsh.symm⟩
      · ok_inj hsh
    · ok_inj hsh
  obtain ⟨rfl, rfl, rfl⟩ := hxa
  obtain ⟨k, hk, rfl⟩ := term_cmp_of_some ho
  have hpn := BeamcProofs.CertCheck.ArenaOk.get_ok hn1
  obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨bq, hbq, h⟩ := (bind_eq_ok _ _ _).mp h
  cases bq
  swap
  · rw [if_pos rfl] at h; ok_inj h; exact h.1.elim
  rw [if_neg (by simp)] at h
  have hq0 := opt_ne_false_u64 hbq
  subst hq0
  -- the compare on the result word
  have fin : ∀ (cc' : U8) (cond : beamc_core.mach.Cond) (hv : Bool), cc'.val ≤ 11 →
      condOfCode cc'.val = some cond →
      certcheck_mach.path_check.lit_says ar lit pol cc' p q hv = ok (true, ar') →
      Grows ar ar' ∧ cmpCond cond (ρ p.val) 0#64 = some hv ∧
        (BeamcProofs.RouteB.Cut.Word.LiveSub E T lit →
          BeamcProofs.RouteB.Cut.Word.LiveSub E T a ∧ BeamcProofs.RouteB.Cut.Word.LiveSub E T b) := by
    intro cc' cond hv hck hcc hs
    obtain ⟨hcmp, g, lv⟩ := says_gen (E := E) hp hovT hs hg hck hcc hlit
    have hqT : (wArena T)[q.val]? = some (.Imm 0#u64) := by
      rw [wArena_get, node_in_T (imm_of_some ho1) (g.trans hg)]; rfl
    have hq : ρ q.val = 0#64 := by rw [hp.imm _ _ hqT]; rfl
    rw [hq] at hcmp
    refine ⟨g, hcmp, fun hl => ?_⟩
    have hpT : (wArena T)[p.val]? = some (.Opaque k a b) := by
      rw [wArena_get, node_in_T hpn (g.trans hg)]; exact congrArg some (opaque_cmp_leaf hk)
    exact ⟨BeamcProofs.RouteB.Cut.Word.LiveSub.kid (c := a) (lv hl) hpT rfl (by show _ ∈ [_, _]; simp),
      BeamcProofs.RouteB.Cut.Word.LiveSub.kid (c := b) (lv hl) hpT rfl (by show _ ∈ [_, _]; simp)⟩
  have lt2 : condOfCode (2#u8).val = some .Lt := rfl
  have eq0 : condOfCode (0#u8).val = some .Eq := rfl
  have hpT' := fun (g : Grows ar ar') => node_in_T hpn (g.trans hg)
  have common : ∀ (cmp : FullSsa.ExtCmp), BeamcProofs.Sim.ReprRules.extCmpOfCode c.val = some cmp →
      Grows ar ar' → holds = BeamcProofs.Sim.ReprRules.termCmpDecision cmp (ρ p.val) →
      (BeamcProofs.RouteB.Cut.Word.LiveSub E T lit →
        BeamcProofs.RouteB.Cut.Word.LiveSub E T a ∧ BeamcProofs.RouteB.Cut.Word.LiveSub E T b) →
      Grows ar ar' ∧ ∃ (c : Nat) (cmp : FullSsa.ExtCmp) (p' k' x' e' n' : U32), c ≤ 5 ∧ op.val = 200 + c ∧
        BeamcProofs.Sim.ReprRules.extCmpOfCode c = some cmp ∧
        T.nodes.val[p'.val]? = some (.Opaque k' a b) ∧
        certcheck_mach.term_cmp_of (.Opaque k' a b) = ok (some (x', a, b, e', n')) ∧
        (x'.val = 1 ↔ BeamcProofs.Sim.ReprRules.cmpExact cmp = true) ∧
        holds = BeamcProofs.Sim.ReprRules.termCmpDecision cmp (ρ p'.val) ∧
        (BeamcProofs.RouteB.Cut.Word.LiveSub E T lit →
          BeamcProofs.RouteB.Cut.Word.LiveSub E T a ∧ BeamcProofs.RouteB.Cut.Word.LiveSub E T b) := by
    intro cmp hcmp g hd lv
    refine ⟨g, c.val, cmp, p, k, x, e, n, by omega, by omega, hcmp, hpT' g, ho, ?_, hd, lv⟩
    rw [hexv]
    have : c.val ≤ 5 := by omega
    rcases (by omega : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 ∨ c.val = 3 ∨ c.val = 4 ∨ c.val = 5) with
      e' | e' | e' | e' | e' | e' <;>
      rw [e'] at hcmp ⊢ <;> simp only [BeamcProofs.Sim.ReprRules.extCmpOfCode, Option.some.injEq] at hcmp <;>
      subst hcmp <;> simp [BeamcProofs.Sim.ReprRules.cmpExact]
  by_cases h4 : c = 4#u16
  · rw [if_pos h4] at h
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e2 : i1 = 2#u8 := by simp only [ssa_sym.sym.cond_code] at hi1; ok_inj hi1; exact hi1.symm
    subst e2
    obtain ⟨g, hcmp, lv⟩ := fin _ _ _ (by decide) lt2 h
    have c4 : c.val = 4 := by rw [h4]; rfl
    refine common .lt (by rw [c4]; rfl) g ?_ lv
    simp only [cmpCond, Option.some.injEq] at hcmp
    simp [BeamcProofs.Sim.ReprRules.termCmpDecision, hcmp]
  rw [if_neg h4] at h
  by_cases h5 : c = 5#u16
  · rw [if_pos h5] at h
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e2 : i1 = 2#u8 := by simp only [ssa_sym.sym.cond_code] at hi1; ok_inj hi1; exact hi1.symm
    subst e2
    obtain ⟨g, hcmp, lv⟩ := fin _ _ _ (by decide) lt2 h
    have c5 : c.val = 5 := by rw [h5]; rfl
    refine common .ge (by rw [c5]; rfl) g ?_ lv
    simp only [cmpCond, Option.some.injEq] at hcmp
    simp only [BeamcProofs.Sim.ReprRules.termCmpDecision, hcmp]
    cases holds <;> simp
  rw [if_neg h5] at h
  have n4 : c.val ≠ 4 := fun e => h4 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  have n5 : c.val ≠ 5 := fun e => h5 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  by_cases h0 : c = 0#u16
  · rw [if_pos h0] at h
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e2 : i1 = 0#u8 := by simp only [ssa_sym.sym.cond_code] at hi1; ok_inj hi1; exact hi1.symm
    subst e2
    obtain ⟨g, hcmp, lv⟩ := fin _ _ _ (by decide) eq0 h
    have c0 : c.val = 0 := by rw [h0]; rfl
    refine common .eqExact (by rw [c0]; rfl) g ?_ lv
    simp only [cmpCond, Option.some.injEq] at hcmp
    simp [BeamcProofs.Sim.ReprRules.termCmpDecision, ← hcmp]
  rw [if_neg h0] at h
  have n0 : c.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  by_cases h2 : c = 2#u16
  · rw [if_pos h2] at h
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e2 : i1 = 0#u8 := by simp only [ssa_sym.sym.cond_code] at hi1; ok_inj hi1; exact hi1.symm
    subst e2
    obtain ⟨g, hcmp, lv⟩ := fin _ _ _ (by decide) eq0 h
    have c2 : c.val = 2 := by rw [h2]; rfl
    refine common .eq (by rw [c2]; rfl) g ?_ lv
    simp only [cmpCond, Option.some.injEq] at hcmp
    simp [BeamcProofs.Sim.ReprRules.termCmpDecision, ← hcmp]
  rw [if_neg h2] at h
  have n2 : c.val ≠ 2 := fun e => h2 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  have e2 : i1 = 0#u8 := by simp only [ssa_sym.sym.cond_code] at hi1; ok_inj hi1; exact hi1.symm
  subst e2
  obtain ⟨g, hcmp, lv⟩ := fin _ _ _ (by decide) eq0 h
  simp only [cmpCond, Option.some.injEq] at hcmp
  rcases (by omega : c.val = 1 ∨ c.val = 3) with c1 | c3
  · refine common .neExact (by rw [c1]; rfl) g ?_ lv
    simp only [BeamcProofs.Sim.ReprRules.termCmpDecision]
    cases holds <;> simp_all
  · refine common .ne (by rw [c3]; rfl) g ?_ lv
    simp only [BeamcProofs.Sim.ReprRules.termCmpDecision]
    cases holds <;> simp_all

/-- `term_order_rule` grows the arena (any result). -/
theorem term_order_grows {ar ar' : Arena} {pre : certcheck_word.Lits} {op : U16} {wa wb lit : U32}
    {pol holds r : Bool}
    (h : certcheck_mach.path_check.term_order_rule ar pre op wa wb lit pol holds = ok (r, ar')) :
    Grows ar ar' := by
  unfold certcheck_mach.path_check.term_order_rule at h
  repeat' (first
    | (ok_inj h; obtain ⟨-, rfl⟩ := h; exact Grows.refl _)
    | exact lit_says_grows h
    | (obtain ⟨⟨_, _⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
       refine (is_small_grows h1).trans ?_
       try change (if _ then _ else _) = _ at h)
    | (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h)
    | (split at h))

/-- `exact_eq_imm_rule` grows the arena (any result). -/
theorem exact_eq_imm_grows {ar ar' : Arena} {op : U16} {wa wb lit : U32} {pol holds r : Bool}
    (h : certcheck_mach.path_check.exact_eq_imm_rule ar op wa wb lit pol holds = ok (r, ar')) :
    Grows ar ar' := by
  unfold certcheck_mach.path_check.exact_eq_imm_rule at h
  repeat' (first
    | (ok_inj h; obtain ⟨-, rfl⟩ := h; exact Grows.refl _)
    | exact lit_says_grows h
    | (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h)
    | (split at h))

/-- An accepted `lit_says` makes the literal `SetCC(_, x, y)`: both operands inherit its `LiveSub`. -/
theorem says_live2 (hovT : T.overflow = false) {arA arB : Arena} {lit x y : U32} {pol hv : Bool}
    {cc : U8} (h : certcheck_mach.path_check.lit_says arA lit pol cc x y hv = ok (true, arB))
    (hgB : Grows arB T) (hl : BeamcProofs.RouteB.Cut.Word.LiveSub E T lit) :
    BeamcProofs.RouteB.Cut.Word.LiveSub E T x ∧ BeamcProofs.RouteB.Cut.Word.LiveSub E T y := by
  have hov := not_overflow_of_grows hgB hovT
  obtain ⟨-, c', hn, -⟩ := BeamcProofs.RouteB.Cut.Word.lit_says_spec h hov
  have hnT : (wArena T)[lit.val]? = some (.SetCC c' x y) := by
    rw [wArena_get, prefix_get hgB.1 hn]; rfl
  exact ⟨BeamcProofs.RouteB.Cut.Word.LiveSub.kid (c := x) hl hnT rfl (by show _ ∈ [_, _]; simp),
    BeamcProofs.RouteB.Cut.Word.LiveSub.kid (c := y) hl hnT rfl (by show _ ∈ [_, _]; simp)⟩

set_option maxHeartbeats 4000000 in
/-- **`term_order_rule`, the value level** (`W_TERM_ORDER`'s argument for any final arena `T`):
the term `<` / `>=` of two smalls is the literal's signed word `Lt`. -/
theorem term_order_value (hp : PathVal (wArena T) E ρ) (hovT : T.overflow = false)
    {ar ar' : Arena} {pre : certcheck_word.Lits} {op : U16} {wa wb lit : U32} {pol holds : Bool}
    (h : certcheck_mach.path_check.term_order_rule ar pre op wa wb lit pol holds = ok (true, ar'))
    (hg : Grows ar' T) (hpre : BeamcProofs.RouteB.Cut.Word.LitsTrue ρ pre)
    (hlit : BeamcProofs.RouteB.Cut.Word.LitTrue ρ lit.val pol) (hwa0 : wa ≠ ssa_sym.sym.NONE) :
    (op.val = 204 ∨ op.val = 205) ∧ wb ≠ ssa_sym.sym.NONE ∧
    (BeamcProofs.RouteB.Cut.Word.LiveSub E T lit →
        BeamcProofs.RouteB.Cut.Word.LiveSub E T wa ∧ BeamcProofs.RouteB.Cut.Word.LiveSub E T wb) ∧
    ∀ {va vb : FullVal} {names : List String} {v : FullVal},
      FullRepr E.view (ρ wa.val) va → FullRepr E.view (ρ wb.val) vb →
      BeamcProofs.SsaSym.evalOpX names op.val va (some vb) = some v → v = .bool holds := by
  obtain ⟨hwbn, ar3, ar4, h', hcase, hs1, hs2, hls⟩ := BeamcProofs.RouteB.Cut.Word.term_order_spec h
  have g3 := is_small_grows hs1
  have g4 := is_small_grows hs2
  have g5 := lit_says_grows hls
  have hopv : op.val = 204 ∨ op.val = 205 := by
    rcases hcase with ⟨e, -⟩ | ⟨e, -⟩
    · exact .inl e
    · exact .inr e
  refine ⟨hopv, hwbn, fun hl => says_live2 hovT hls hg hl, ?_⟩
  intro va vb names v ra rb he
  have ta := ((is_small_sound hp hovT hs1).2 rfl (g4.trans (g5.trans hg)) hwa0 hpre).1
  have tb := ((is_small_sound hp hovT hs2).2 rfl (g5.trans hg) hwbn hpre).1
  obtain ⟨x, rfl, fx⟩ := fullRepr_tag15 ra (tag15_toNat ta)
  obtain ⟨y, rfl, fy⟩ := fullRepr_tag15 rb (tag15_toNat tb)
  have wa_eq := fullRepr_int_small ra fx
  have wb_eq := fullRepr_int_small rb fy
  have clt : condOfCode (2#u8).val = some .Lt := rfl
  have hcmp := BeamcProofs.RouteB.Cut.Word.lit_says_true hls (not_overflow_of_grows hg hovT)
    hg.1 hp (by decide) clt hlit
  simp only [cmpCond, Option.some.injEq] at hcmp
  rw [wa_eq, wb_eq, BeamcProofs.Sim.ReprRules.rule_term_order fx fy] at hcmp
  rcases hcase with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · rw [e, (BeamcProofs.RouteB.Cut.Word.evalOpX_term_order _ x y).1] at he
    simp only [Option.some.injEq] at he
    rw [← he, hcmp]
  · rw [e, (BeamcProofs.RouteB.Cut.Word.evalOpX_term_order _ x y).2] at he
    simp only [Option.some.injEq] at he
    rw [← he, hcmp, Bool.not_not]

set_option maxHeartbeats 4000000 in
/-- **`exact_eq_imm_rule`, the value level** (`W_EXACT_EQ_IMM`'s argument for any final arena
`T`): `=:=` / `=/=` with an immediate side is the literal's word equality (`ImmExact`). -/
theorem exact_eq_imm_value (hp : PathVal (wArena T) E ρ) (hovT : T.overflow = false)
    (himm : BeamcProofs.RouteB.Cut.Word.ImmExact)
    {ar ar' : Arena} {op : U16} {wa wb lit : U32} {pol holds : Bool}
    (h : certcheck_mach.path_check.exact_eq_imm_rule ar op wa wb lit pol holds = ok (true, ar'))
    (hg : Grows ar' T) (hlit : BeamcProofs.RouteB.Cut.Word.LitTrue ρ lit.val pol) :
    (op.val = 200 ∨ op.val = 201) ∧
    (BeamcProofs.RouteB.Cut.Word.LiveSub E T lit →
        BeamcProofs.RouteB.Cut.Word.LiveSub E T wa ∧ BeamcProofs.RouteB.Cut.Word.LiveSub E T wb) ∧
    ∀ {va vb : FullVal} {names : List String} {v : FullVal},
      FullRepr E.view (ρ wa.val) va → FullRepr E.view (ρ wb.val) vb →
      BeamcProofs.SsaSym.evalOpX names op.val va (some vb) = some v → v = .bool holds := by
  obtain ⟨-, hop2, himmw, hiff, hlive⟩ := exact_eq_imm_words (E := E) hp hovT hlit h hg
  refine ⟨hop2, hlive, ?_⟩
  intro va vb names v ra rb he
  obtain ⟨vb', e, rfl⟩ := BeamcProofs.RouteB.Cut.Word.ev_exact hop2 he
  simp only [Option.some.injEq] at e
  subst e
  have hex := himm ra rb himmw
  congr 1
  apply BeamcProofs.RouteB.Cut.Word.bool_of_iff
  by_cases h2 : op.val = 200
  · rw [if_pos h2] at hiff ⊢; rw [hex, hiff]
  · rw [if_neg h2] at hiff ⊢
    have hx := hex.trans hiff
    cases holds <;> cases hq : va.exactEq vb <;> simp_all

/-- The value of a term compare `Cmp(OP_CMP + c)`. -/
theorem ev_cmp {names : List String} {c : Nat} (hc : c ≤ 5) {va vb v : FullVal}
    (h : BeamcProofs.SsaSym.evalOpX names (200 + c) va (some vb) = some v) :
    ∃ cmp b, BeamcProofs.SsaSym.cmpOfCode c = some cmp ∧ cmp.result names va vb = some b ∧
      v = .bool b := by
  unfold BeamcProofs.SsaSym.evalOpX at h
  have e : BeamcProofs.SsaSym.opRow (200 + c) va (some vb) = none := by
    interval_cases c <;> rfl
  rw [e] at h
  dsimp only at h
  unfold BeamcProofs.SsaSym.extEval at h
  rw [if_neg (by omega), if_pos (by omega), show 200 + c - 200 = c by omega] at h
  cases hco : BeamcProofs.SsaSym.cmpOfCode c with
  | none => rw [hco] at h; simp at h
  | some cmp =>
    rw [hco] at h
    cases hr : cmp.result names va vb with
    | none => simp [hr] at h
    | some b =>
      simp only [hr, Option.map_some, Option.some.injEq] at h
      exact ⟨cmp, b, rfl, rfl, h.symm⟩

set_option maxHeartbeats 4000000 in
/-- **`term_eq_fast_rule`, the value level**: equal words decide the equalities (`eq_word_sound`),
`ExactDiff` decides `=:=` false (`tags_ne_sound` / `imm_lit_sound` / `lit_imm_sound`, L1). -/
theorem term_eq_fast_value (hp : PathVal (wArena T) E ρ) (hovT : T.overflow = false)
    (small : T.nodes.val.length ≤ 4294967295) (hlni : BeamcProofs.Sim.ReprRules.LitNonImm E)
    {ar ar' : Arena} {op : U16} {wa wb lit : U32} {pol holds : Bool}
    (hlit : BeamcProofs.RouteB.Cut.Word.LitTrue ρ lit.val pol)
    (h : certcheck_mach.path_check.term_eq_fast_rule ar op wa wb lit pol holds = ok (true, ar'))
    (hg : Grows ar' T) :
    (200 ≤ op.val ∧ op.val ≤ 203) ∧
    (BeamcProofs.RouteB.Cut.Word.LiveSub E T lit →
        BeamcProofs.RouteB.Cut.Word.LiveSub E T wa ∧ BeamcProofs.RouteB.Cut.Word.LiveSub E T wb) ∧
    ∀ {va vb : FullVal} {names : List String} {v : FullVal},
      FullRepr E.view (ρ wa.val) va → FullRepr E.view (ρ wb.val) vb →
      BeamcProofs.SsaSym.evalOpX names op.val va (some vb) = some v → v = .bool holds := by
  obtain ⟨-, c, hc3, hopc, lv, hcase⟩ := term_eq_fast_words hp hovT small hlni hlit h hg
  refine ⟨by omega, lv, ?_⟩
  intro va vb names v ra rb he
  rw [hopc] at he
  obtain ⟨cmp, b, hco, hr, rfl⟩ := ev_cmp (by omega) he
  congr 1
  rcases hcase with ⟨hρ, hh⟩ | ⟨c1, hh, hd⟩
  · rw [hρ] at ra
    have ht : BeamcProofs.Sim.ReprRules.eqWordTruth cmp = some (decide (c = 0 ∨ c = 2)) := by
      interval_cases c <;> simp [BeamcProofs.SsaSym.cmpOfCode] at hco <;> subst hco <;>
        first | rfl | simp [BeamcProofs.Sim.ReprRules.eqWordTruth] | decide
    rw [hh]
    exact BeamcProofs.Sim.ReprRules.eq_word_sound ra rb ht hr
  · have ht : BeamcProofs.Sim.ReprRules.exactFalseTruth cmp = some (decide (c = 1)) := by
      interval_cases c <;> simp [BeamcProofs.SsaSym.cmpOfCode] at hco <;> subst hco <;>
        first | rfl | simp [BeamcProofs.Sim.ReprRules.exactFalseTruth] | decide
    rw [hh]
    rcases hd with d | ⟨i1, i2⟩ | ⟨i1, i2⟩
    · exact BeamcProofs.Sim.ReprRules.tags_ne_sound ra rb d ht hr
    · exact BeamcProofs.Sim.ReprRules.imm_lit_sound ra rb i1 i2 ht hr
    · exact BeamcProofs.Sim.ReprRules.lit_imm_sound ra rb i1 i2 ht hr

end TermCmp

end BeamcProofs.RouteB.Cut.Wexpand
