import BeamcProofs.Opt.FullPassSound.Fold.InstructionPoints
import BeamcProofs.Opt.FullPassSound.Fold.Intrinsic
import BeamcProofs.Opt.Extracted.Fold

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Extracted

def IsComparison : ssa.SsaInstr → Prop
  | .CmpEq .. | .CmpLt .. | .Prim _ (.Cmp _) _ _ => True
  | _ => False

private theorem fold_does_not_create_comparison {f : ssa.SsaFunction} {fi : Usize}
    {facts : opt.facts.Facts} {old new : ssa.SsaInstr}
    (run : opt.fold.fold_instr f fi facts old = ok (some new)) :
    ¬ IsComparison new := by
  have noConstant {instruction next : ssa.SsaInstr}
      (made : opt.fold.materialize_constant f fi facts instruction = ok (some next)) :
      ¬ IsComparison next := by
    obtain ⟨_, _, _, _, built⟩ := materialize_constant_sound made
    cases next <;> first | exact fun h => h | exact False.elim built
  unfold opt.fold.fold_instr at run
  rw [bind_eq_ok] at run
  obtain ⟨cleared, before, run⟩ := run
  cases cleared with
  | none => exact noConstant run
  | some cleared =>
    change Std.bind (opt.fold.materialize_constant f fi facts cleared) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨evaluated, didFold, run⟩ := run
    cases evaluated with
    | some replacement =>
      cases Option.some.inj (Result.ok_injective run)
      exact noConstant didFold
    | none =>
      cases Option.some.inj (Result.ok_injective run)
      have produced := without_overflow_sound before
      cases produced <;> exact fun h => h

/-- A comparison still present at a Fold scan position is the original
comparison. The folder can move it out of the instruction stream by
materializing its result. Every comparison still present has the same operands. -/
theorem FoldedInstruction.comparison_unchanged {atoms : Slice String} {facts : opt.facts.Facts}
    {fi : Usize} {f : ssa.SsaFunction} {old new : ssa.SsaInstr}
    (folded : FoldedInstruction atoms facts fi f old new) (comparison : IsComparison new) :
    old = new := by
  obtain ⟨intrinsic, replacement, inlined, rewritten, produced⟩ := folded
  cases replacement with
  | some instruction =>
    have emits : new = instruction := produced
    exact False.elim (fold_does_not_create_comparison rewritten (emits ▸ comparison))
  | none =>
    cases intrinsic with
    | none => exact produced.symm
    | some instruction =>
      have emits : new = instruction := produced
      obtain ⟨_, _, _, _, _, _, _, _, _, _, form⟩ := inline_bif_shape inlined
      rw [emits, form] at comparison
      exact False.elim comparison

end BeamcProofs.Opt.FullPassSound.Fold
