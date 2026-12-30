import BeamcProofs.Opt.Extracted.EscapeSanitizePass
import BeamcProofs.Opt.EscapeUnique
import BeamcProofs.Opt.EscapeReadOnly

namespace BeamcProofs.Opt.Extracted.EscapeFlags

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (ReadOnlyFunction UniqueSendTree)

/-- Conditions that the production verifier checks before preserving an
allocation or ownership hint. The interpretation of live claims and
value facts is the same as in the underlying escape predicates. -/
def SafeFlag (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite) (fi : Usize)
    (fx : opt.facts.Facts) (index : ClaimIndex) (live : Slice Bool) : ssa.SsaInstr → Prop
  | .MakeTuple dst _ true =>
    ReadOnlyFunction (Array.to_slice (Std.Array.empty witness.NoEscapeParam)) index true live dst f
  | .Send _ pid msg true => pid ≠ msg ∧ UniqueSendTree f defs fx fi msg
  | _ => True

/-- For a surviving flag, the production read-only or unique-send check
proves its corresponding memory-use contract in the output function. -/
theorem guarded_flag {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite} {fi : Usize}
    {fx : opt.facts.Facts} {index : ClaimIndex} {live : Slice Bool} {instr : ssa.SsaInstr}
    (accepted : opt.escape.invalid_escape_flag f instr defs fi fx index live = ok false) :
    SafeFlag f defs fi fx index live instr := by
  cases instr <;> try trivial
  case MakeTuple dst args flag =>
    cases flag
    · trivial
    · simp only [opt.escape.invalid_escape_flag] at accepted
      obtain ⟨valid, took, accepted⟩ := (bind_eq_ok _ _ _).mp accepted
      cases valid
      · cases Result.ok_injective accepted
      · exact BeamcProofs.Opt.Escape.read_only_uses_idx_sound _ _ _ _ took
  case Send dst pid msg flag =>
    cases flag
    · trivial
    · simp only [opt.escape.invalid_escape_flag, ssa.ValId.Insts.CoreCmpPartialEqValId.eq] at accepted
      obtain ⟨same, compared, accepted⟩ := (bind_eq_ok _ _ _).mp accepted
      cases same
      · have unequal : pid ≠ msg := by
          intro equal
          subst pid
          simp at compared
        simp only [Bool.false_eq_true, ↓reduceIte] at accepted
        obtain ⟨valid, took, accepted⟩ := (bind_eq_ok _ _ _).mp accepted
        cases valid
        · cases Result.ok_injective accepted
        · exact ⟨unequal, BeamcProofs.Opt.Escape.unique_tree_sound _ _ _ _ _ took⟩
      · cases Result.ok_injective accepted

end BeamcProofs.Opt.Extracted.EscapeFlags
