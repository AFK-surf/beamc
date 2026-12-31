import BeamcProofs.Opt.Extracted.EscapeStable
import BeamcProofs.Opt.Extracted.EscapeClaimIndex
import BeamcProofs.Opt.Extracted.EscapeSanitizeReplay

namespace BeamcProofs.Opt.Extracted.EscapeFlags

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)

/-- Every retained hint satisfies its runtime-use contract in the final
program. The live claim vector is also computed unchanged from that
program, so the read-only checks use the same verified facts on replay. -/
theorem sanitize_flags_safe {p q : ssa.SsaProgram} {fx : opt.facts.Facts}
    {claims : Slice witness.NoEscapeParam} {count : U32}
    (run : opt.escape.sanitize_flags p fx claims = ok (count, q)) :
    ∃ live index, opt.escape.verify_noescape q claims = ok live ∧
      opt.escape.full_claim_index claims q.functions.len = ok index ∧
      (claims.val.length ≤ 2 ^ U32.numBits →
        BeamcProofs.Opt.Escape.NoEscapePostfixed q claims live.slice) ∧
      ∀ (fi : Usize) (f : ssa.SsaFunction), q.functions.val[fi.val]? = some f →
        ∃ defs, opt.cfg.def_sites f = ok defs ∧ CheckedFunction f fi fx index live.deref defs ∧
          ∀ (b : Usize) (i : Nat) (row : ssa.SsaBlock) (instr : ssa.SsaInstr), f.blocks.val[b.val]? = some row → row.instrs.val[i]? = some instr →
            SafeFlag f defs.deref fi fx index live.deref instr := by
  obtain ⟨rows, live, index, verified, _, indexed, scanned⟩ := sanitize_flags_rows run
  have verifiedOutput := verify_noescape_preserved (rows.weaken (fun _ _ h => h.1)) verified
  refine ⟨live, index, verifiedOutput, ?_, fun fits =>
    BeamcProofs.Opt.Escape.verify_noescape_sound q claims live fits verifiedOutput, ?_⟩
  · rw [← len_eq_of_rows rows.2]
    exact indexed
  · intro fi fn found
    obtain ⟨_, _, _, _, processed, _, _⟩ := scanned fi fn found
    exact sanitize_function_safe processed

theorem sanitize_function_idempotent {f stable : ssa.SsaFunction}
    {fi : Usize} {fx : opt.facts.Facts} {index : ClaimIndex} {live : Slice Bool} {count : U32}
    (run : opt.escape.sanitize_function_flags f fi fx index live = ok (count, stable)) :
    opt.escape.sanitize_function_flags stable fi fx index live = ok (0#u32, stable) := by
  obtain ⟨_, defined, checked, _⟩ := sanitize_function_safe run
  exact sanitize_function_replays defined checked

theorem sanitize_flags_idempotent {p stable : ssa.SsaProgram} {fx : opt.facts.Facts}
    {claims : Slice witness.NoEscapeParam} {count : U32}
    (run : opt.escape.sanitize_flags p fx claims = ok (count, stable)) :
    opt.escape.sanitize_flags stable fx claims = ok (0#u32, stable) := by
  obtain ⟨live, index, verified, indexed, _, checked⟩ := sanitize_flags_safe run
  unfold opt.escape.sanitize_flags
  rw [verified, bind_ok]
  let scan (index : ClaimIndex) : Result (U32 × ssa.SsaProgram) := do
    let (functions, cleared) ← opt.escape.sanitize_flags_loop stable.functions fx live index 0#u32 0#usize
    ok (cleared, { stable with functions })
  change Std.bind (opt.escape.full_claim_index claims stable.functions.len) scan = _
  rw [indexed, bind_ok]
  have replay := sanitize_table_replays (fx := fx) (live := live) (index := index)
    (functions := stable.functions) (fun i f found =>
    let ⟨defs, defined, good, _⟩ := checked i f found
    ⟨defs, defined, good⟩) 0#usize
  unfold scan
  rw [replay, bind_ok]
  rfl

end BeamcProofs.Opt.Extracted.EscapeFlags
