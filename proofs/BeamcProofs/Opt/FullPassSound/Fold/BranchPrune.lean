import BeamcProofs.Opt.FullPassSound.Fold.PruneScan
import BeamcProofs.Opt.Extracted.CoreToFullSsa

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open Spec FullSsa
open Extracted.CoreToFullSsa

/-- The index found by the extracted search identifies a genuinely feasible arm. -/
theorem first_feasible_arm {flags : alloc.vec.Vec Bool} {start found : Usize}
    (run : opt.fold.prune_term_loop1 flags start = ok found) :
    flags.val[found.val]? = some true := by
  unfold opt.fold.prune_term_loop1 at run
  refine Extracted.loop_partial _ (fun _ => True) (fun index => flags.val[index.val]? = some true)
    ?_ _ trivial _ run
  intro index _
  constructor
  · intro result step
    change opt.fold.prune_term_loop1.body flags index = ok (.done result) at step
    unfold opt.fold.prune_term_loop1.body at step
    rw [bind_eq_ok] at step
    obtain ⟨flag, read, step⟩ := step
    cases flag
    · simp [bind_eq_ok] at step
    · cases Result.ok_injective step
      exact vector_index.mp read
  · intro _ _
    trivial

private theorem branch_arms {cond yes no : U32} {yesArgs noArgs : alloc.vec.Vec ssa.ValId}
    {arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    (run : opt.ir.term_arms (.Branch cond yes yesArgs no noArgs) (alloc.vec.Vec.new _) = ok arms) :
    arms.val = [(opt.ir.ARM_THEN, yes), (opt.ir.ARM_ELSE, no)] := by
  simp only [opt.ir.term_arms] at run
  rw [bind_eq_ok] at run
  obtain ⟨first, pushed, added⟩ := run
  have initial := push_ok _ _ _ pushed
  have final := push_ok _ _ _ added
  rw [initial] at final
  rw [opt.ir.ARM_THEN, opt.ir.ARM_ELSE]
  exact final

private theorem branch_then_arguments (cond yes no : U32) (yesArgs noArgs : alloc.vec.Vec ssa.ValId) :
    opt.fold.arm_arguments (.Branch cond yes yesArgs no noArgs) opt.ir.ARM_THEN = ok yesArgs := by
  simp only [opt.fold.arm_arguments, opt.ir.arm_args, ite_true, bind_ok]
  exact clone_vector ssa.ValId.Insts.CoreCloneClone (fun _ => rfl) yesArgs

private theorem branch_else_arguments (cond yes no : U32) (yesArgs noArgs : alloc.vec.Vec ssa.ValId) :
    opt.fold.arm_arguments (.Branch cond yes yesArgs no noArgs) opt.ir.ARM_ELSE = ok noArgs := by
  have different : opt.ir.ARM_ELSE ≠ opt.ir.ARM_THEN := by
    unfold opt.ir.ARM_ELSE opt.ir.ARM_THEN ssa.TERM_ARM_ELSE ssa.TERM_ARM_THEN
    decide
  simp only [opt.fold.arm_arguments, opt.ir.arm_args, ite_eq_right different, ite_true, bind_ok]
  exact clone_vector ssa.ValId.Insts.CoreCloneClone (fun _ => rfl) noArgs

private theorem flags_of_width_two {flags : List Bool} (length : flags.length = 2) :
    ∃ yes no, flags = [yes, no] := by
  cases flags with
  | nil => simp at length
  | cons yes rest =>
    cases rest with
    | nil => simp at length
    | cons no rest =>
      cases rest with
      | nil => exact ⟨yes, no, rfl⟩
      | cons extra rest => simp at length

/-- The production pruner keeps the branch, clears both infeasible
successors, or jumps to precisely the arm that survived. -/
inductive BranchPruning (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite)
    (facts : Slice witness.ValFact) (cond yes no : U32) (yesArgs noArgs : alloc.vec.Vec ssa.ValId) :
    Option ssa.SsaTerm → Prop where
  | unchanged : BranchPruning f defs facts cond yes no yesArgs noArgs none
  | zero {pos neg} :
      opt.facts.refine_arm f defs facts (.Branch cond yes yesArgs no noArgs) opt.ir.ARM_THEN = ok pos →
      opt.facts.refine_arm f defs facts (.Branch cond yes yesArgs no noArgs) opt.ir.ARM_ELSE = ok neg →
      pos.feasible = false → neg.feasible = false →
      BranchPruning f defs facts cond yes no yesArgs noArgs (some .Unreachable)
  | one {pos neg} (value : Bool) :
      opt.facts.refine_arm f defs facts (.Branch cond yes yesArgs no noArgs) opt.ir.ARM_THEN = ok pos →
      opt.facts.refine_arm f defs facts (.Branch cond yes yesArgs no noArgs) opt.ir.ARM_ELSE = ok neg →
      pos.feasible = value → neg.feasible = !value →
      BranchPruning f defs facts cond yes no yesArgs noArgs
        (some (if value then .Jump yes yesArgs else .Jump no noArgs))

theorem prune_branch {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {facts : Slice witness.ValFact} {cond yes no : U32} {yesArgs noArgs : alloc.vec.Vec ssa.ValId}
    {result : Option ssa.SsaTerm}
    (run : opt.fold.prune_term f defs facts (.Branch cond yes yesArgs no noArgs) = ok result) :
    BranchPruning f defs facts cond yes no yesArgs noArgs result := by
  unfold opt.fold.prune_term at run
  rw [bind_eq_ok] at run
  obtain ⟨arms, listed, run⟩ := run
  have ordered := branch_arms listed
  have size : arms.len = 2#usize := by
    apply UScalar.eq_of_val_eq
    change arms.val.length = 2
    rw [ordered]
    rfl
  dsimp only at run
  rw [size, ite_eq_right (show ¬ (2#usize : Usize) < 2#usize by decide)] at run
  rw [bind_eq_ok] at run
  obtain ⟨⟨flags, count⟩, tested, run⟩ := run
  change (if count = 2#usize then ok none else
    if count = 0#usize then ok (some ssa.SsaTerm.Unreachable) else
    if count = 1#usize then do
      let index ← opt.fold.prune_term_loop1 flags 0#usize
      let (arm, destination) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) arms index
      let arguments ← opt.fold.arm_arguments (.Branch cond yes yesArgs no noArgs) arm
      ok (some (.Jump destination arguments))
    else ok none) = ok result at run
  have actualTest : opt.fold.prune_term_loop0 f defs facts (.Branch cond yes yesArgs no noArgs)
      arms (alloc.vec.Vec.with_capacity Bool arms.len) 0#usize 0#usize = ok (flags, count) := by
    rw [size]
    exact tested
  obtain ⟨scan, length⟩ := prune_arm_scan actualTest
  have two : flags.val.length = 2 := by rw [length, ordered]; rfl
  obtain ⟨pos, neg, results⟩ := flags_of_width_two two
  have atPos : flags.val[0]? = some pos := by simp [results]
  have atNeg : flags.val[1]? = some neg := by simp [results]
  obtain ⟨pa, pd, yesRef, armYes, yesChecked, yesFeasible⟩ := scan.refined atPos
  obtain ⟨na, nd, noRef, armNo, noChecked, noFeasible⟩ := scan.refined atNeg
  have matchYes : (pa, pd) = (opt.ir.ARM_THEN, yes) := by simpa [ordered] using armYes.symm
  have matchNo : (na, nd) = (opt.ir.ARM_ELSE, no) := by simpa [ordered] using armNo.symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj matchYes
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj matchNo
  have total := scan.count_matches
  rw [results] at total
  cases pos <;> cases neg
  · have countEq : count = 0#usize := UScalar.eq_of_val_eq (by simpa using total)
    simp [countEq] at run
    subst result
    exact .zero yesChecked noChecked yesFeasible noFeasible
  · have countEq : count = 1#usize := UScalar.eq_of_val_eq (by simpa using total)
    rw [countEq] at run
    have differs : (1#usize : Usize) ≠ 2#usize := by decide
    have positive : (1#usize : Usize) ≠ 0#usize := by decide
    rw [ite_eq_right differs, ite_eq_right positive, ite_eq_left (rfl : (1#usize : Usize) = 1#usize), bind_eq_ok] at run
    obtain ⟨index, found, run⟩ := run
    have flag := first_feasible_arm found
    have selected : index = 1#usize := by
      apply UScalar.eq_of_val_eq
      have bound := (List.getElem?_eq_some_iff.mp flag).1
      rw [results] at flag bound
      simp only [List.length_cons, List.length_nil] at bound
      have choices : index.val = 0 ∨ index.val = 1 := by omega
      rcases choices with zero | one <;> simp_all
    subst index
    have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) arms 1#usize =
        ok (opt.ir.ARM_ELSE, nd) := vector_index.mpr (by simp [ordered])
    rw [read, bind_ok] at run
    change Std.bind (opt.fold.arm_arguments _ opt.ir.ARM_ELSE) _ = _ at run
    rw [branch_else_arguments, bind_ok] at run
    cases Result.ok_injective run
    exact .one false yesChecked noChecked yesFeasible noFeasible
  · have countEq : count = 1#usize := UScalar.eq_of_val_eq (by simpa using total)
    rw [countEq] at run
    have differs : (1#usize : Usize) ≠ 2#usize := by decide
    have positive : (1#usize : Usize) ≠ 0#usize := by decide
    rw [ite_eq_right differs, ite_eq_right positive, ite_eq_left (rfl : (1#usize : Usize) = 1#usize), bind_eq_ok] at run
    obtain ⟨index, found, run⟩ := run
    have flag := first_feasible_arm found
    have selected : index = 0#usize := by
      apply UScalar.eq_of_val_eq
      have bound := (List.getElem?_eq_some_iff.mp flag).1
      rw [results] at flag bound
      simp only [List.length_cons, List.length_nil] at bound
      have choices : index.val = 0 ∨ index.val = 1 := by omega
      rcases choices with zero | one <;> simp_all
    subst index
    have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) arms 0#usize =
        ok (opt.ir.ARM_THEN, pd) := vector_index.mpr (by simp [ordered])
    rw [read, bind_ok] at run
    change Std.bind (opt.fold.arm_arguments _ opt.ir.ARM_THEN) _ = _ at run
    rw [branch_then_arguments, bind_ok] at run
    cases Result.ok_injective run
    exact .one true yesChecked noChecked yesFeasible noFeasible
  · have countEq : count = 2#usize := UScalar.eq_of_val_eq (by simpa using total)
    rw [countEq, ite_eq_left (rfl : (2#usize : Usize) = 2#usize)] at run
    cases Result.ok_injective run
    exact .unchanged

end BeamcProofs.Opt.FullPassSound.Fold
