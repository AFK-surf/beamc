import BeamcProofs.RouteB.Checker.WordRules

/-! # `says_eq` / `says_ne` (rule 9, B3)

A true answer of the literal scans `says_eq` / `says_ne` makes the two words equal / different
over the path valuation: some literal of the set is a true `Eq` (or false `Ne`) / true `Ne` (or
false `Eq`) `SetCC` of the two nodes, in either order.
-/

namespace BeamcProofs.RouteB.Cut.Wexpand

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf decodeLeaf PathVal)
open BeamcProofs.Ssa (bind_eq_ok)

section Says

variable {T : Arena} {E : WEnv} {ρ : Nat → BitVec 64}

/-- The operand match of the scans. -/
theorem pair_match {a b p q : U32} {r : Bool}
    (h : (if a = p then (if b = q then ok true else if a = q then ok (decide (b = p)) else ok false)
      else if a = q then ok (decide (b = p)) else ok false : Result Bool) = ok r) (hr : r = true) :
    (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
  subst hr
  by_cases hap : a = p
  · rw [if_pos hap] at h
    by_cases hbq : b = q
    · exact .inl ⟨hap, hbq⟩
    · rw [if_neg hbq] at h
      by_cases haq : a = q
      · rw [if_pos haq] at h; ok_inj h; exact .inr ⟨haq, of_decide_eq_true h⟩
      · rw [if_neg haq] at h; ok_inj h
  · rw [if_neg hap] at h
    by_cases haq : a = q
    · rw [if_pos haq] at h; ok_inj h; exact .inr ⟨haq, of_decide_eq_true h⟩
    · rw [if_neg haq] at h; ok_inj h

/-- A true `Ne` literal (or a false `Eq` one) makes its operands different. -/
theorem ne_of_lit {n p q : U32} {c : U8} {pol : Bool}
    (hp : PathVal (wArena T) E ρ) (hn : (wArena T)[n.val]? = some (.SetCC c p q))
    (hl : BeamcProofs.RouteB.Cut.Word.LitTrue ρ n.val pol)
    (hc : (c.val = 1 ∧ pol = true) ∨ (c.val = 0 ∧ pol = false)) :
    ρ p.val ≠ ρ q.val := by
  unfold BeamcProofs.RouteB.Cut.Word.LitTrue at hl
  rcases hc with ⟨hc, rfl⟩ | ⟨hc, rfl⟩
  · have hco : condOfCode c.val = some .Ne := by rw [hc]; rfl
    have hw := hp.setCC _ _ _ _ _ _ hn hco rfl
    simp only [u] at hw
    rw [hl] at hw
    have := BeamcProofs.RouteB.Cut.Word.boolWord_inj hw
    exact of_decide_eq_true this.symm
  · have hco : condOfCode c.val = some .Eq := by rw [hc]; rfl
    have hw := hp.setCC _ _ _ _ _ _ hn hco rfl
    simp only [u] at hw
    rw [hl] at hw
    have := BeamcProofs.RouteB.Cut.Word.boolWord_inj hw
    exact of_decide_eq_false this.symm

/-- The `ne` test of `says_ne`'s scan. -/
theorem holds_ne_true {c : U8} {pol : Bool} {he : Bool}
    (hhe : (if c = 1#u8 then (if pol = true then ok true else do
        let i3 ← ssa_sym.sym.cond_code beamc_core.mach.Cond.Eq
        if c = i3 then ok (decide ¬ pol = true) else ok false)
      else do
        let i3 ← ssa_sym.sym.cond_code beamc_core.mach.Cond.Eq
        if c = i3 then ok (decide ¬ pol = true) else ok false : Result Bool) = ok he)
    (het : he = true) : (c.val = 1 ∧ pol = true) ∨ (c.val = 0 ∧ pol = false) := by
  subst het
  by_cases h1 : c = 1#u8
  · rw [if_pos h1] at hhe
    by_cases hpol : pol = true
    · left; exact ⟨by rw [h1]; rfl, hpol⟩
    · rw [if_neg hpol] at hhe
      obtain ⟨i3, hi3, hhe⟩ := (bind_eq_ok _ _ _).mp hhe
      have e0 : i3 = 0#u8 := by simp only [ssa_sym.sym.cond_code] at hi3; ok_inj hi3; exact hi3.symm
      subst e0
      by_cases h0 : c = 0#u8
      · rw [h1] at h0; cases h0
      · rw [if_neg h0] at hhe; simp at hhe
  · rw [if_neg h1] at hhe
    obtain ⟨i3, hi3, hhe⟩ := (bind_eq_ok _ _ _).mp hhe
    have e0 : i3 = 0#u8 := by simp only [ssa_sym.sym.cond_code] at hi3; ok_inj hi3; exact hi3.symm
    subst e0
    by_cases h0 : c = 0#u8
    · rw [if_pos h0] at hhe; ok_inj hhe
      right; exact ⟨by rw [h0]; rfl, by simpa using hhe⟩
    · rw [if_neg h0] at hhe; simp at hhe

set_option maxHeartbeats 1000000 in
/-- **`says_eq` is sound**: a `true` answer makes the two words equal. -/
theorem says_eq_sound (hp : PathVal (wArena T) E ρ) {ar : Arena} (hg : Grows ar T)
    {lits : certcheck_word.Lits} (hl : BeamcProofs.RouteB.Cut.Word.LitsTrue ρ lits)
    {p q : U32} (h : certcheck_word.says_eq ar lits p q = ok true) : ρ p.val = ρ q.val := by
  unfold certcheck_word.says_eq certcheck_word.says_eq_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : Bool × Usize) => st.1 = true → ρ p.val = ρ q.val)
    (fun r => r = true → ρ p.val = ρ q.val) ?_ ?_ _ _ (by intro e; cases e) h rfl
  · rintro ⟨fd, i⟩ ⟨fd', i'⟩ inv step
    unfold certcheck_word.says_eq_loop.body at step
    dsimp only at step
    split at step
    · split at step
      · simp at step
      · rename_i hfd
        obtain ⟨⟨n, pol⟩, hidx, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨n1, hn1, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨found1, hf1, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i2, -, step⟩ := (bind_eq_ok _ _ _).mp step
        ok_inj step
        obtain ⟨rfl, -⟩ := step
        intro hfound
        have hfd' : fd = false := by simpa using hfd
        subst hfd'
        obtain ⟨hlt, hnp⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
        have hmem : (n, pol) ∈ lits.v.val := hnp ▸ List.getElem_mem hlt
        have hlit : BeamcProofs.RouteB.Cut.Word.LitTrue ρ n.val pol := hl _ hmem
        have hgn := BeamcProofs.CertCheck.ArenaOk.get_ok hn1
        cases n1 <;> try (dsimp only at hf1; simp only [Result.ok.injEq] at hf1; subst hf1; cases hfound)
        case SetCC c a b =>
          dsimp only at hf1
          obtain ⟨k0, hk0, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
          have e0 : k0 = 0#u8 := by simp only [ssa_sym.sym.cond_code] at hk0; ok_inj hk0; exact hk0.symm
          subst e0
          obtain ⟨he, hhe, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
          split at hf1
          · rename_i het
            have hc := holds_eq_true hhe het
            have hab := pair_match hf1 hfound
            have heq := eq_of_lit hp (word_node hgn hg rfl) hlit hc
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact heq
            · exact heq.symm
          · simp only [Result.ok.injEq] at hf1; subst hf1; cases hfound
    · simp at step
  · rintro ⟨fd, i⟩ y inv step
    unfold certcheck_word.says_eq_loop.body at step
    dsimp only at step
    split at step
    · split at step
      · simp only [Result.ok.injEq, ControlFlow.done.injEq] at step; subst step; exact inv
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        simp at step
    · simp only [Result.ok.injEq, ControlFlow.done.injEq] at step; subst step; exact inv

set_option maxHeartbeats 1000000 in
/-- **`says_ne` is sound**: a `true` answer makes the two words different. -/
theorem says_ne_sound (hp : PathVal (wArena T) E ρ) {ar : Arena} (hg : Grows ar T)
    {lits : certcheck_word.Lits} (hl : BeamcProofs.RouteB.Cut.Word.LitsTrue ρ lits)
    {p q : U32} (h : certcheck_mach.path_check.says_ne ar lits p q = ok true) :
    ρ p.val ≠ ρ q.val := by
  unfold certcheck_mach.path_check.says_ne certcheck_mach.path_check.says_ne_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : Bool × Usize) => st.1 = true → ρ p.val ≠ ρ q.val)
    (fun r => r = true → ρ p.val ≠ ρ q.val) ?_ ?_ _ _ (by intro e; cases e) h rfl
  · rintro ⟨fd, i⟩ ⟨fd', i'⟩ inv step
    unfold certcheck_mach.path_check.says_ne_loop.body at step
    dsimp only at step
    split at step
    · split at step
      · simp at step
      · rename_i hfd
        obtain ⟨⟨n, pol⟩, hidx, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨n1, hn1, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨found1, hf1, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i2, -, step⟩ := (bind_eq_ok _ _ _).mp step
        ok_inj step
        obtain ⟨rfl, -⟩ := step
        intro hfound
        have hfd' : fd = false := by simpa using hfd
        subst hfd'
        obtain ⟨hlt, hnp⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
        have hmem : (n, pol) ∈ lits.v.val := hnp ▸ List.getElem_mem hlt
        have hlit : BeamcProofs.RouteB.Cut.Word.LitTrue ρ n.val pol := hl _ hmem
        have hgn := BeamcProofs.CertCheck.ArenaOk.get_ok hn1
        cases n1 <;> try (dsimp only at hf1; simp only [Result.ok.injEq] at hf1; subst hf1; cases hfound)
        case SetCC c a b =>
          dsimp only at hf1
          obtain ⟨k1, hk1, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
          have e1 : k1 = 1#u8 := by simp only [ssa_sym.sym.cond_code] at hk1; ok_inj hk1; exact hk1.symm
          subst e1
          obtain ⟨he, hhe, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
          split at hf1
          · rename_i het
            have hc := holds_ne_true hhe het
            have hab := pair_match hf1 hfound
            have hne := ne_of_lit hp (word_node hgn hg rfl) hlit hc
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hne
            · exact fun e => hne e.symm
          · simp only [Result.ok.injEq] at hf1; subst hf1; cases hfound
    · simp at step
  · rintro ⟨fd, i⟩ y inv step
    unfold certcheck_mach.path_check.says_ne_loop.body at step
    dsimp only at step
    split at step
    · split at step
      · simp only [Result.ok.injEq, ControlFlow.done.injEq] at step; subst step; exact inv
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        simp at step
    · simp only [Result.ok.injEq, ControlFlow.done.injEq] at step; subst step; exact inv

end Says

end BeamcProofs.RouteB.Cut.Wexpand
