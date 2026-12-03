import BeamcProofs.Opt.Extracted.EscapeTree
import BeamcProofs.Opt.Extracted.EscapeFlagContracts

namespace BeamcProofs.Opt.Extracted.EscapeFlags

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)

private def restore (flag : Bool) : ssa.SsaInstr → ssa.SsaInstr
  | .MakeTuple dst elems _ => .MakeTuple dst elems flag
  | .Send dst pid msg _ => .Send dst pid msg flag
  | instr => instr

private theorem restore_clear (instr : ssa.SsaInstr) : restore (marked instr) (clear instr) = instr := by
  cases instr <;> rfl

private theorem accepts_surviving_flag {f g : ssa.SsaFunction} (rows : FunctionRows Clears f g)
    {before after : ssa.SsaInstr} (edit : Clears before after)
    {defs : Slice opt.cfg.DefSite} {fi : Usize} {fx : opt.facts.Facts}
    {index : ClaimIndex} {live : Slice Bool}
    (accepted : opt.escape.invalid_escape_flag f before defs fi fx index live = ok false) :
    opt.escape.invalid_escape_flag g after defs fi fx index live = ok false := by
  cases flag : marked after
  · exact invalid_unmarked flag
  · have same : before = after := by
      rw [← restore_clear before, ← restore_clear after, edit.1, edit.2 flag, flag]
    subst before
    cases after
    case MakeTuple dst elems flag =>
      cases flag
      simp only [opt.escape.invalid_escape_flag] at accepted ⊢
      rw [← read_only_uses_idx_same (rows.weaken (fun _ _ h => h.1))]
      exact accepted
    case Send dst pid msg flag =>
      cases flag
      simp only [opt.escape.invalid_escape_flag] at accepted ⊢
      obtain ⟨same, compared, accepted⟩ := (bind_eq_ok _ _ _).mp accepted
      rw [compared, bind_ok]
      cases same
      · simp only [Bool.false_eq_true, ↓reduceIte] at accepted ⊢
        obtain ⟨legal, checked, accepted⟩ := (bind_eq_ok _ _ _).mp accepted
        cases legal
        · cases Result.ok_injective accepted
        · rw [unique_tree_preserved rows checked, bind_ok]
          rfl
      · cases Result.ok_injective accepted
    all_goals rfl

/-- The production read-only scan depends only on the operands. Clearing
a tuple's stack hint can enlarge the set of heap ownership trees, but
preserves every tree already accepted by the unique-send check. -/
theorem checks_stable (fi : Usize) (fx : opt.facts.Facts)
    (index : ClaimIndex) (live : Slice Bool) (defs : Definitions) :
    CheckStable fi fx index live defs := by
  intro f g rows b i checked row instr atRow atInstr
  have paired := row_pair rows.2 b.val
  rw [atRow] at paired
  cases read : f.blocks.val[b.val]?
  · rw [read] at paired
    contradiction
  · rename_i other
    rw [read] at paired
    change BlockRows Clears other row at paired
    have related := row_pair paired.2 i
    rw [atInstr] at related
    cases readInstr : other.instrs.val[i]?
    · rw [readInstr] at related
      contradiction
    · rw [readInstr] at related
      exact accepts_surviving_flag rows related (checked other _ read readInstr)

theorem sanitize_function_safe {f out : ssa.SsaFunction} {fi : Usize} {fx : opt.facts.Facts}
    {index : ClaimIndex} {live : Slice Bool} {count : U32}
    (run : opt.escape.sanitize_function_flags f fi fx index live = ok (count, out)) :
    ∃ defs, opt.cfg.def_sites out = ok defs ∧ CheckedFunction out fi fx index live defs ∧
      ∀ (b : Usize) (i : Nat) (row : ssa.SsaBlock) (instr : ssa.SsaInstr), out.blocks.val[b.val]? = some row → row.instrs.val[i]? = some instr →
        SafeFlag out defs.deref fi fx index live instr := by
  obtain ⟨defs, defined, rows, checked⟩ := sanitize_function_rows run
  have good := checked (checks_stable fi fx index live defs)
  exact ⟨defs, def_sites_preserved (rows.weaken (fun _ _ h => h.1)) defined, good,
    fun b i row instr atRow atInstr => guarded_flag (good b i row instr atRow atInstr)⟩

end BeamcProofs.Opt.Extracted.EscapeFlags
