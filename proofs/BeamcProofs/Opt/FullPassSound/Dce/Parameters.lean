import BeamcProofs.Opt.FullPassSound.Dce.IncomingEdges

namespace BeamcProofs.Opt.FullPassSound.Dce

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Extracted.InstDce (filter_arguments selectArguments)

/-- Remove the vectors that a normal-edge sweep may change. -/
def termShape : ssa.SsaTerm → ssa.SsaTerm
  | .Jump target _ => .Jump target (alloc.vec.Vec.new _)
  | .Branch cond yes _ no _ =>
    .Branch cond yes (alloc.vec.Vec.new _) no (alloc.vec.Vec.new _)
  | term => term

def armArguments (term : ssa.SsaTerm) (arm : U32) : Option (List ssa.ValId) :=
  match term with
  | .Jump _ values => if arm = opt.ir.ARM_JUMP then some values.val else none
  | .Branch _ _ ys _ ns =>
    if arm = opt.ir.ARM_THEN then some ys.val
    else if arm = opt.ir.ARM_ELSE then some ns.val else none
  | _ => none

private theorem filter_result {before after : ssa.SsaTerm} {selected : U32} {mask : Slice Bool}
    {args : alloc.vec.Vec ssa.ValId} {write : Option (alloc.vec.Vec ssa.ValId) → ssa.SsaTerm}
    (read : opt.ir.arm_args_mut before selected = ok (some args, write))
    (run : opt.rewrite.filter_edge_args before selected mask = ok after) :
    ∃ kept : alloc.vec.Vec ssa.ValId, after = write (some kept) ∧
      kept.val = selectArguments args.val mask.val args.val.length := by
  simp only [opt.rewrite.filter_edge_args, read, bind_ok] at run
  change Std.bind (opt.rewrite.filter args.deref mask) _ = _ at run
  rw [bind_eq_ok] at run
  obtain ⟨kept, selected, result⟩ := run
  refine ⟨kept, (Result.ok_injective result).symm, ?_⟩
  simpa only [BeamcProofs.Ssa.deref_val] using filter_arguments (args := args.deref) selected

private theorem no_arguments_to_filter {before after : ssa.SsaTerm} {selected : U32}
    {mask : Slice Bool} (missing : opt.ir.arm_args_mut before selected = ok (none, fun _ => before))
    (run : opt.rewrite.filter_edge_args before selected mask = ok after) : after = before := by
  simp only [opt.rewrite.filter_edge_args, missing, bind_ok] at run
  exact (Result.ok_injective run).symm

private theorem yes_ne_no : opt.ir.ARM_THEN ≠ opt.ir.ARM_ELSE := by
  simp [opt.ir.ARM_THEN, opt.ir.ARM_ELSE, ssa.TERM_ARM_THEN, ssa.TERM_ARM_ELSE]

/-- Rewriting one reference arm preserves the terminator and every other
arm. The selected argument vector is exactly the production filter output. -/
theorem filter_reference_arm {before after : ssa.SsaTerm} (supported : noSwitch before)
    {selected : U32} {mask : Slice Bool}
    (run : opt.rewrite.filter_edge_args before selected mask = ok after) :
    termShape after = termShape before ∧ ∀ queried,
      armArguments after queried = (armArguments before queried).map
        (fun args => if queried = selected then selectArguments args mask.val args.length else args) := by
  cases before
  case Jump target args =>
    by_cases selectedJump : selected = opt.ir.ARM_JUMP
    · subst selected
      obtain ⟨kept, rfl, retained⟩ := filter_result (args := args)
        (write := fun replacement => .Jump target (match replacement with
          | some value => value
          | none => args))
        (by
          simp only [opt.ir.arm_args_mut, eq_self, ite_true, Result.ok.injEq, Prod.mk.injEq, true_and]
          funext input
          cases input <;> rfl) run
      refine ⟨rfl, ?_⟩
      intro queried
      by_cases here : queried = opt.ir.ARM_JUMP <;> simp [armArguments, here, retained]
    · have same := no_arguments_to_filter (by simp [opt.ir.arm_args_mut, selectedJump]) run
      subst after
      refine ⟨rfl, ?_⟩
      intro queried
      by_cases here : queried = opt.ir.ARM_JUMP
      · subst queried
        simp [armArguments, Ne.symm selectedJump]
      · simp [armArguments, here]
  case Branch cond yes ys no ns =>
    by_cases selectedYes : selected = opt.ir.ARM_THEN
    · subst selected
      obtain ⟨kept, rfl, retained⟩ := filter_result (args := ys)
        (write := fun replacement => .Branch cond yes (match replacement with
          | some value => value
          | none => ys) no ns)
        (by
          simp only [opt.ir.arm_args_mut, eq_self, ite_true, Result.ok.injEq, Prod.mk.injEq, true_and]
          funext input
          cases input <;> rfl) run
      refine ⟨rfl, ?_⟩
      intro queried
      by_cases here : queried = opt.ir.ARM_THEN <;> simp [armArguments, here, retained]
    · by_cases selectedNo : selected = opt.ir.ARM_ELSE
      · subst selected
        obtain ⟨kept, rfl, retained⟩ := filter_result (args := ns)
          (write := fun replacement => .Branch cond yes ys no (match replacement with
            | some value => value
            | none => ns))
          (by
            simp only [opt.ir.arm_args_mut, selectedYes, eq_self, ite_true, ite_false,
              Result.ok.injEq, Prod.mk.injEq, true_and]
            funext input
            cases input <;> rfl) run
        refine ⟨rfl, ?_⟩
        intro queried
        by_cases yes : queried = opt.ir.ARM_THEN
        · subst queried
          simp [armArguments, yes_ne_no]
        · by_cases no : queried = opt.ir.ARM_ELSE <;> simp [armArguments, yes, no, selectedYes, retained]
      · have same := no_arguments_to_filter
          (by simp [opt.ir.arm_args_mut, selectedYes, selectedNo]) run
        subst after
        refine ⟨rfl, ?_⟩
        intro queried
        by_cases here : queried = selected
        · simp [armArguments, here, selectedYes, selectedNo]
        · simp [here]
  case Switch => exact False.elim supported
  all_goals
    have same := no_arguments_to_filter rfl run
    subst after
    exact ⟨rfl, fun _ => rfl⟩

end BeamcProofs.Opt.FullPassSound.Dce
