import BeamcProofs.Opt.FullPassSound.Fold.Cloning
import BeamcProofs.Opt.Extracted.CoreToFullSsa
import BeamcProofs.Ssa.VerifyCommon

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Spec FullSsa
open Extracted.CoreToFullSsa

/-- The real inliner produces the matching BIF primitive and forwards the
MFA, arguments and exception destination from the original call. -/
theorem inline_bif_shape {atoms : Slice String} {instruction updated : ssa.SsaInstr}
    (run : opt.fold.inline_bif atoms instruction = ok (some updated)) :
    ∃ dst m f args failure intrinsic results,
      instruction = .CallBif dst m f args failure ∧
      opt.fold.inline_bif_of atoms m f args.len = ok (some intrinsic) ∧
      results.val = [dst] ∧
      updated = .Prim results (.Bif intrinsic m f) args failure := by
  cases instruction <;> simp only [opt.fold.inline_bif] at run <;>
    try (cases Result.ok_injective run)
  case CallBif dst m f args failure =>
    rw [bind_eq_ok] at run
    obtain ⟨candidate, decided, run⟩ := run
    cases candidate with
    | none => cases Result.ok_injective run
    | some intrinsic =>
      rw [bind_eq_ok] at run
      obtain ⟨results, wrote, run⟩ := run
      rw [clone_vector ssa.ValId.Insts.CoreCloneClone (fun _ => rfl), bind_ok] at run
      have exactResults := BeamcProofs.Ssa.push_ok _ _ _ wrote
      change results.val = [] ++ [dst] at exactResults
      cases Result.ok_injective run
      exact ⟨dst, m, f, args, failure, intrinsic, results, rfl, decided, exactResults, rfl⟩

theorem fold_instr_prim_unchanged (fn : ssa.SsaFunction) (fi : Usize) (facts : opt.facts.Facts)
    (destinations : alloc.vec.Vec ssa.ValId) (primitive : ssa.PrimOp) (args : alloc.vec.Vec ssa.ValId)
    (failure : Option ssa.BlockId) :
    opt.fold.fold_instr fn fi facts (.Prim destinations primitive args failure) = ok none := by
  simp [opt.fold.fold_instr, opt.fold.without_overflow, opt.fold.materialize_constant, bind_ok]

/-- On this version of the reference bridge, successful target lowering rules
out a materialized BIF primitive. -/
theorem inline_bif_requires_reference_support {atoms : Slice String}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {resolve : Link}
    {source target : ssa.SsaInstr}
    (run : opt.fold.inline_bif atoms source = ok (some target)) :
    instr f base entry target resolve = none := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := inline_bif_shape run
  rfl

end BeamcProofs.Opt.FullPassSound.Fold
