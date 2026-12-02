import BeamcProofs.Ssa.VerifyCommon

namespace BeamcProofs.Opt.Extracted.EscapeApply

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)

/-- The production apply pass updates the function vector of the program.
All tables used to link calls and literals retain their original values. -/
theorem apply_updates_only_functions {p out : ssa.SsaProgram} {fx hints claims stats}
    (run : opt.escape.apply p fx hints claims = ok (stats, out)) :
    out = { p with functions := out.functions } := by
  unfold opt.escape.apply at run
  rw [bind_eq_ok] at run
  obtain ⟨live, _, run⟩ := run
  unfold opt.escape.apply_with_live at run
  rw [bind_eq_ok] at run
  obtain ⟨index, _, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨initial, _, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨⟨functions, final⟩, _, run⟩ := run
  have programEq : { p with functions } = out := (Prod.mk.inj (Result.ok_injective run)).2
  subst out
  rfl

/-- The production post-pass can change flags inside functions and preserves
the rest of the program, including its literal arena and exports. -/
theorem sanitize_flags_updates_only_functions {p out : ssa.SsaProgram} {fx claims cleared}
    (run : opt.escape.sanitize_flags p fx claims = ok (cleared, out)) :
    out = { p with functions := out.functions } := by
  unfold opt.escape.sanitize_flags at run
  rw [bind_eq_ok] at run
  obtain ⟨live, _, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨index, _, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨⟨functions, final⟩, _, run⟩ := run
  have programEq : { p with functions } = out := (Prod.mk.inj (Result.ok_injective run)).2
  subst out
  rfl

/-- A candidate Send must use the witness value as its message and must
have a different value as its destination process. -/
theorem sends_message_accepted {instr : ssa.SsaInstr} {val : ssa.ValId}
    (accepted : opt.escape.sends_message instr val = ok true) :
    ∃ dst pid flag, instr = .Send dst pid val flag ∧ pid ≠ val := by
  cases instr <;> simp only [opt.escape.sends_message] at accepted
  all_goals try { simp at accepted }
  case Send dst pid msg flag =>
    by_cases sameMessage : msg = val
    · subst msg
      have different : pid ≠ val := by
        simpa [ssa.ValId.Insts.CoreCmpPartialEqValId.eq,
          core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default] using accepted
      exact ⟨dst, pid, flag, rfl, different⟩
    · simp [ssa.ValId.Insts.CoreCmpPartialEqValId.eq, sameMessage] at accepted

/-- The sanitization guard never requests a clear for an unflagged instruction. -/
theorem invalid_escape_flag_requires_flag {f : ssa.SsaFunction} {instr : ssa.SsaInstr}
    {defs fi fx index live}
    (invalid : opt.escape.invalid_escape_flag f instr defs fi fx index live = ok true) :
    (∃ dst args, instr = .MakeTuple dst args true) ∨
      (∃ dst pid msg, instr = .Send dst pid msg true) := by
  cases instr <;> simp only [opt.escape.invalid_escape_flag] at invalid
  all_goals try { simp at invalid }
  case MakeTuple dst args flag =>
    cases flag
    · simp at invalid
    · exact Or.inl ⟨dst, args, rfl⟩
  case Send dst pid msg flag =>
    cases flag
    · simp at invalid
    · exact Or.inr ⟨dst, pid, msg, rfl⟩

end BeamcProofs.Opt.Extracted.EscapeApply
