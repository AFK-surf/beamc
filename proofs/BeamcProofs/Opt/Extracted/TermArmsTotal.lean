import BeamcProofs.EmitCommon
import BeamcProofs.Opt.Extracted.RewriteSubst
import BeamcProofs.Opt.Extracted.RewriteSubstTotal
/-
  `opt.ir.term_arms` returns a value on every terminator whose arms a `u32` numbers: a `Switch` of at most
  `2^32 - 4` cases (case `k` is arm `ARM_CASE0 + k`), and every other terminator. The checker's
  `path_check.arms_fit` accepts exactly these (RULES.md, ARMS-U32).
-/

namespace BeamcProofs.Opt.Extracted.TermArmsTotal

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Opt.Extracted.RewriteSubst (loop_total_with)

/-- The arms of `term` are numbered by a `u32`. -/
def ArmsFit : ssa.SsaTerm → Prop
  | .Switch _ _ cases _ _ => cases.val.length + 4 ≤ 2 ^ 32
  | _ => True

private theorem push_total {α} (v : alloc.vec.Vec α) (x : α) (room : v.val.length + 1 ≤ U32.max) :
    ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val.length = v.val.length + 1 :=
  ⟨_, BeamcProofs.push_ok v x room, by simp⟩

private theorem next_usize (k : Usize) (room : k.val + 1 ≤ Usize.max) :
    ∃ next : Usize, k + 1#usize = ok next ∧ next.val = k.val + 1 := by
  have := UScalar.add_equiv k 1#usize
  cases h : k + 1#usize <;> simp_all; scalar_tac

private theorem case_arm (k : Usize) (room : k.val + 4 < 2 ^ 32) :
    ∃ arm : U32, opt.ir.ARM_CASE0 + UScalar.cast .U32 k = ok arm := by
  have base : opt.ir.ARM_CASE0.val = 4 := by unfold opt.ir.ARM_CASE0; rfl
  have low : (UScalar.cast .U32 k).val = k.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  have sum := UScalar.add_equiv opt.ir.ARM_CASE0 (UScalar.cast .U32 k)
  cases h : opt.ir.ARM_CASE0 + UScalar.cast .U32 k with
  | ok arm => exact ⟨arm, rfl⟩
  | fail e =>
    rw [h] at sum
    simp only [UScalar.inBounds, base, low, UScalarTy.numBits] at sum
    omega
  | div => rw [h] at sum; exact absurd sum (by simp)

private theorem cases_total (cases : alloc.vec.Vec ssa.SwitchCase) (fits : cases.val.length + 4 ≤ 2 ^ 32) :
    ∃ out, opt.ir.term_arms_loop cases (alloc.vec.Vec.new _) 0#usize = ok out ∧
      out.val.length = cases.val.length := by
  have max32 := BeamcProofs.u32_max_eq
  unfold opt.ir.term_arms_loop
  refine loop_total_with _ (fun s : alloc.vec.Vec (U32 × ssa.BlockId) × Usize => cases.val.length - s.2.val)
    (fun s => s.2.val ≤ cases.val.length ∧ s.1.val.length = s.2.val)
    (fun out => out.val.length = cases.val.length) ?_ _ (by simp)
  rintro ⟨out, k⟩ ⟨bound, size⟩
  dsimp only at bound size ⊢
  simp only [opt.ir.term_arms_loop.body]
  by_cases inside : k.val < cases.val.length
  · right
    have guard : k < alloc.vec.Vec.len cases := by simpa [alloc.vec.Vec.len] using inside
    obtain ⟨arm, numbered⟩ := case_arm k (by omega)
    obtain ⟨out', pushed, size'⟩ := push_total out (arm, (cases.val[k.val]).target) (by omega)
    obtain ⟨k', moved, at_⟩ := next_usize k (by have := cases.property; omega)
    have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SwitchCase) cases k =
        ok cases.val[k.val] := by
      rw [alloc.vec.Vec.index_slice_index]
      simp [alloc.vec.Vec.index_usize, List.getElem?_eq_getElem inside]
    refine ⟨(out', k'), ?_, ⟨by omega, by omega⟩, by omega⟩
    rw [if_pos guard]
    simp only [lift, bind_ok, numbered, read, pushed, moved]
  · left
    have guard : ¬ k < alloc.vec.Vec.len cases := by simpa [alloc.vec.Vec.len] using inside
    exact ⟨out, by rw [if_neg guard], by omega⟩

/-- **`term_arms` returns on a terminator whose arms fit.** -/
theorem term_arms_total {term : ssa.SsaTerm} (fits : ArmsFit term) :
    ∃ arms, opt.ir.term_arms term (alloc.vec.Vec.new _) = ok arms := by
  have max32 := BeamcProofs.u32_max_eq
  cases term
  case Jump target args =>
    obtain ⟨w, pushed, -⟩ := push_total (alloc.vec.Vec.new (U32 × ssa.BlockId)) (opt.ir.ARM_JUMP, target)
      (by simp; omega)
    exact ⟨w, by simp only [opt.ir.term_arms, pushed]⟩
  case Branch cond yes ys no ns =>
    obtain ⟨w, pushed, size⟩ := push_total (alloc.vec.Vec.new (U32 × ssa.BlockId)) (opt.ir.ARM_THEN, yes)
      (by simp; omega)
    obtain ⟨w', pushed', -⟩ := push_total w (opt.ir.ARM_ELSE, no) (by rw [size]; simp; omega)
    exact ⟨w', by simp only [opt.ir.term_arms, pushed, bind_ok, pushed']⟩
  case Switch v ty cases default args =>
    have fits' : cases.val.length + 4 ≤ 2 ^ 32 := fits
    obtain ⟨w, scanned, size⟩ := cases_total cases fits'
    obtain ⟨w', pushed, -⟩ := push_total w (opt.ir.ARM_DEFAULT, default) (by omega)
    exact ⟨w', by simp only [opt.ir.term_arms, scanned, bind_ok, pushed]⟩
  all_goals exact ⟨_, rfl⟩

end BeamcProofs.Opt.Extracted.TermArmsTotal
