import BeamcProofs.Ssa.VerifyCommon

namespace BeamcProofs.Opt.Extracted.Unbox

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok cast_usize sidx_ok)

/-- The float comparison guard obtains its evidence from the syntactic
float set or from the checked fact table. -/
theorem certain_float_sound {syntactic : opt.util.BitSet} {fx : opt.facts.Facts}
    {fi : Usize} {value : ssa.ValId}
    (accepted : opt.unbox.certain_float syntactic fx fi value = ok true) :
    opt.util.BitSet.contains syntactic (UScalar.cast .Usize value) = ok true ∨
      opt.facts.Facts.val fx fi value = ok .Float := by
  simp only [opt.unbox.certain_float, lift, bind_ok] at accepted
  rw [bind_eq_ok] at accepted
  obtain ⟨known, read, accepted⟩ := accepted
  cases known
  · right
    simp only [Bool.false_eq_true, ↓reduceIte] at accepted
    rw [bind_eq_ok] at accepted
    obtain ⟨fact, lookup, same⟩ := accepted
    cases fact <;> simp_all [witness.ValFact.Insts.CoreCmpPartialEqValFact.eq,
      witness.ValFact.read_discriminant]
  · exact .inl read

/-- A value marked as profitable to unbox has a box source in the
production float-kind table. -/
theorem is_box_kind_sound {kinds : Slice opt.unbox.FKind} {value : ssa.ValId}
    (accepted : opt.unbox.is_box_kind kinds value = ok true) :
    ∃ source, kinds.val[value.val]? = some (.Box source) := by
  simp only [opt.unbox.is_box_kind, lift, bind_ok] at accepted
  split at accepted
  · rw [bind_eq_ok] at accepted
    obtain ⟨kind, read, accepted⟩ := accepted
    obtain ⟨inside, found⟩ := sidx_ok _ _ _ read
    cases kind <;> simp at accepted
    rename_i source
    exact ⟨source, by
      simpa only [cast_usize] using (List.getElem?_eq_getElem inside).trans (congrArg some found.symm)⟩
  · simp at accepted

end BeamcProofs.Opt.Extracted.Unbox
