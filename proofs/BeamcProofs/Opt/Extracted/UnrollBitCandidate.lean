import BeamcProofs.Opt.Extracted.UnrollCounted
import BeamcProofs.Opt.Extracted.SpecretLayout

namespace BeamcProofs.Opt.Extracted.UnrollBitGuard

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Specret (read_row)

private theorem accepts_left {α : Type} {p : Prop} [Decidable p]
    {next : Result (Option α)} {c : α}
    (run : (if p then next else ok none) = ok (some c)) :
    p ∧ next = ok (some c) := by
  by_cases holds : p
  · rw [ite_eq_left holds] at run
    exact ⟨holds, run⟩
  · rw [ite_eq_right holds] at run
    cases Result.ok_injective run

private theorem accepts_right {α : Type} {p : Prop} [Decidable p]
    {next : Result (Option α)} {c : α}
    (run : (if p then ok none else next) = ok (some c)) :
    ¬p ∧ next = ok (some c) := by
  by_cases holds : p
  · rw [ite_eq_left holds] at run
    cases Result.ok_injective run
  · rw [ite_eq_right holds] at run
    exact ⟨holds, run⟩

set_option maxHeartbeats 1600000 in
/-- The production recognizer records the original guard and establishes
the positive, unit-aligned stride required by the grouped guard. -/
theorem recognized {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {body : opt.util.BitSet} {h : Usize} {c : opt.spec.Counted}
    (run : opt.spec.bs_loop f defs body h = ok (some c)) :
    c.h = h ∧ c.bs_ctx ≠ core.num.Usize.MAX ∧ 0 < c.bs_unit.val ∧
    0 < c.bs_step.val ∧ c.bs_bits.val ≤ c.bs_step.val ∧
    max 1 c.bs_unit.val ∣ c.bs_step.val ∧
    ∃ block i dsts args,
      f.blocks.val[h.val]? = some block ∧
      block.instrs.val[i]? = some (.Prim dsts (.BsEnsureAtLeast c.bs_bits c.bs_unit) args none) ∧
      i + 1 = block.instrs.val.length := by
  unfold opt.spec.bs_loop at run
  obtain ⟨optionCost, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases optionCost with
  | none => cases Result.ok_injective run
  | some cost =>
    obtain ⟨header, headerAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨index, lastIndex, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨last, lastAt, run⟩ := (bind_eq_ok _ _ _).mp run
    cases last <;> simp (config := { maxSteps := 1000000 }) only at run <;> try cases Result.ok_injective run
    rename_i dsts prim args fail
    cases prim <;> simp (config := { maxSteps := 1000000 }) only at run <;> try cases Result.ok_injective run
    rename_i bits unit
    cases fail <;> simp (config := { maxSteps := 1000000 }) only at run <;> try cases Result.ok_injective run
    obtain ⟨_, run⟩ := accepts_right run
    obtain ⟨_, run⟩ := accepts_right run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases headerTerm : header.term <;> simp only [headerTerm] at run <;>
      try cases Result.ok_injective run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, run⟩ := accepts_right run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, run⟩ := accepts_left run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, run⟩ := accepts_right run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, run⟩ := accepts_left run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, run⟩ := accepts_right run
    obtain ⟨worker, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, run⟩ := accepts_left run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, run⟩ := accepts_right run
    obtain ⟨unitNonzero, run⟩ := accepts_right run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨slotFound, run⟩ := accepts_right run
    cases workerTerm : worker.term <;> simp only [workerTerm] at run <;>
      try cases Result.ok_injective run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, run⟩ := accepts_right run
    obtain ⟨_, run⟩ := accepts_right run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, run⟩ := accepts_right run
    obtain ⟨⟨_, stride, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, run⟩ := accepts_left run
    obtain ⟨strideNonzero, run⟩ := accepts_right run
    obtain ⟨unit64, converted, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, divisible, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨yes, run⟩ := accepts_left run
    obtain ⟨width, run⟩ := accepts_right run
    obtain ⟨_, run⟩ := accepts_right run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, run⟩ := accepts_left run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, run⟩ := accepts_left run
    cases Result.ok_injective run
    have unitPositive : 0 < unit.val := by
      apply Nat.pos_of_ne_zero
      intro zero
      exact unitNonzero (UScalar.eq_of_val_eq (by exact zero))
    have stepPositive : 0 < stride.val := by
      apply Nat.pos_of_ne_zero
      intro zero
      exact strideNonzero (UScalar.eq_of_val_eq (by exact zero))
    have unitCast : unit64 = UScalar.cast .U64 unit :=
      (Result.ok_injective (by simpa only [lift] using converted)).symm
    have castValue : unit64.val = unit.val := by
      rw [unitCast]
      scalar_tac
    have modZero : stride.val % unit64.val = 0 := by
      change ok (stride.val % unit64.val == 0) = _ at divisible
      exact beq_iff_eq.mp ((Result.ok_injective divisible).trans yes)
    have lower : bits.val ≤ stride.val := Nat.le_of_not_gt width
    have lastNumber := UScalar.sub_equiv header.instrs.len 1#usize
    rw [lastIndex] at lastNumber
    have located := read_row lastAt
    refine ⟨rfl, slotFound, unitPositive, stepPositive, lower, ?_,
      header, index.val, dsts, args, read_row headerAt, located, ?_⟩
    · rw [max_eq_right (show 1 ≤ unit.val from unitPositive), ← castValue]
      exact Nat.dvd_of_mod_eq_zero modZero
    · exact lastNumber.2.1.symm

end BeamcProofs.Opt.Extracted.UnrollBitGuard
