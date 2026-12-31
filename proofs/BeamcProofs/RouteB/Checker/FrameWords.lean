import BeamcProofs.CertCheck.MemRead
import Mathlib.Tactic.IntervalCases


/-!
# Rewriting a run of 8-byte words with a target memory's words (LV 12-14, E2 T5)

`FrameEnter`'s segment step writes every word of the new frame (the saved CSRs to their slots, the
other words `NONE`); `StepEffect.mem` asks that writing those words, in order, onto the memory
before the step gives the memory after it. With the words' values taken from the memory after
the step (`vs[k] := M'.read64 (base + 8k)`, which is what each `NONE` may be chosen as and what
each saved slot holds), this is `foldl_write_words`: writing `n` consecutive words read from `M'`
onto `M` gives `M'`, when `M'` and `M` agree outside the `8n` bytes.
-/

namespace BeamcProofs.RouteB.Checker.FrameWords

open BeamcProofs.Sim

theorem extract_read64 (M : Memory) (p : BitVec 64) (i : Nat) (hi : i < 8) :
    (M.read64 p).extractLsb' (8 * i) 8 = M (p + BitVec.ofNat 64 i) := by
  have key : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 8),
      (a7 ++ a6 ++ a5 ++ a4 ++ a3 ++ a2 ++ a1 ++ a0).extractLsb' 0 8 = a0 ∧
      (a7 ++ a6 ++ a5 ++ a4 ++ a3 ++ a2 ++ a1 ++ a0).extractLsb' 8 8 = a1 ∧
      (a7 ++ a6 ++ a5 ++ a4 ++ a3 ++ a2 ++ a1 ++ a0).extractLsb' 16 8 = a2 ∧
      (a7 ++ a6 ++ a5 ++ a4 ++ a3 ++ a2 ++ a1 ++ a0).extractLsb' 24 8 = a3 ∧
      (a7 ++ a6 ++ a5 ++ a4 ++ a3 ++ a2 ++ a1 ++ a0).extractLsb' 32 8 = a4 ∧
      (a7 ++ a6 ++ a5 ++ a4 ++ a3 ++ a2 ++ a1 ++ a0).extractLsb' 40 8 = a5 ∧
      (a7 ++ a6 ++ a5 ++ a4 ++ a3 ++ a2 ++ a1 ++ a0).extractLsb' 48 8 = a6 ∧
      (a7 ++ a6 ++ a5 ++ a4 ++ a3 ++ a2 ++ a1 ++ a0).extractLsb' 56 8 = a7 := by
    intros
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · apply BitVec.eq_of_getLsbD_eq; intro j hj
      interval_cases j <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := key (M p) (M (p + 1)) (M (p + 2)) (M (p + 3))
    (M (p + 4)) (M (p + 5)) (M (p + 6)) (M (p + 7))
  unfold Memory.read64
  interval_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2
  · simpa using h3
  · simpa using h4
  · simpa using h5
  · simpa using h6
  · simpa using h7

/-- Writing back the word `M'` holds at `p`: the eight bytes at `p` are `M'`'s. -/
theorem write64_read64_in (X M' : Memory) (p : BitVec 64) (i : Nat) (hi : i < 8) :
    (X.write64 p (M'.read64 p)) (p + BitVec.ofNat 64 i) = M' (p + BitVec.ofNat 64 i) := by
  rw [← extract_read64 M' p i hi]
  unfold Memory.write64
  generalize M'.read64 p = v
  interval_cases i <;>
    simp [List.range, List.range.loop, Function.update_apply, BitVec.ofNat_eq_ofNat]

theorem toNat_sub_add (base : BitVec 64) (k : Nat) (hk : k < 2 ^ 64) :
    (base + BitVec.ofNat 64 k - base).toNat = k := by
  rw [add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

/-- The bytes `n` consecutive words read back from `M'` give: `M'` on the first `8n` bytes from
`base`, `M` elsewhere. -/
theorem foldl_write_words_apply (M M' : Memory) (base : BitVec 64) :
    ∀ n, 8 * n ≤ 2 ^ 64 → ∀ a,
      ((List.range n).foldl (fun X k => X.write64 (base + BitVec.ofNat 64 (8 * k))
          (M'.read64 (base + BitVec.ofNat 64 (8 * k)))) M) a =
        if (a - base).toNat < 8 * n then M' a else M a := by
  intro n
  induction n with
  | zero => intro _ a; simp
  | succ n ih =>
    intro hn a
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ha : a = base + BitVec.ofNat 64 (a - base).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; abel
    by_cases hin : 8 * n ≤ (a - base).toNat ∧ (a - base).toNat < 8 * n + 8
    · -- inside the new word: byte `j` of the word at `base + 8n`
      obtain ⟨j, hj, hj'⟩ : ∃ j, j < 8 ∧ (a - base).toNat = 8 * n + j :=
        ⟨(a - base).toNat - 8 * n, by omega, by omega⟩
      have e : a = (base + BitVec.ofNat 64 (8 * n)) + BitVec.ofNat 64 j := by
        rw [ha, hj', BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [if_pos (by omega), e, write64_read64_in _ _ _ _ hj]
    · rw [BeamcProofs.CertCheck.MemRead.write64_apply_of_ne, ih (by omega)]
      · by_cases h : (a - base).toNat < 8 * n
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
      · intro j hj he
        apply hin
        have : (a - base).toNat = 8 * n + j := by
          rw [he, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_sub_add _ _ (by omega)]
        omega

/-- **Writing `n` words read from `M'` onto `M` gives `M'`** when the two agree outside them. -/
theorem foldl_write_words (M M' : Memory) (base : BitVec 64) (n : Nat) (hn : 8 * n ≤ 2 ^ 64)
    (hout : ∀ a, 8 * n ≤ (a - base).toNat → M' a = M a) :
    (List.range n).foldl (fun X k => X.write64 (base + BitVec.ofNat 64 (8 * k))
        (M'.read64 (base + BitVec.ofNat 64 (8 * k)))) M = M' := by
  funext a
  rw [foldl_write_words_apply M M' base n hn a]
  split
  · rfl
  · exact (hout a (by omega)).symm

end BeamcProofs.RouteB.Checker.FrameWords
