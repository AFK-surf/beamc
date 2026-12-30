import BeamcProofs.Opt.Extracted.EscapeFlags

namespace BeamcProofs.Opt.Extracted.EscapeFlags

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok)
open Specret (read_row open_row)

abbrev Definitions := alloc.vec.Vec opt.cfg.DefSite
abbrev ClaimIndex := alloc.vec.Vec (alloc.vec.Vec (U32 × U32))

theorem invalid_is_marked {f : ssa.SsaFunction} {instr : ssa.SsaInstr}
    {defs : Slice opt.cfg.DefSite} {fi : Usize} {fx : opt.facts.Facts} {index : ClaimIndex} {live : Slice Bool}
    (invalid : opt.escape.invalid_escape_flag f instr defs fi fx index live = ok true) :
    marked instr = true := by
  rcases EscapeApply.invalid_escape_flag_requires_flag invalid with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
  all_goals rfl

/-- Both cases carry the decision read from the current production function,
before the edit of this instruction. The counter advances only on a clear. -/
inductive SanitizeAction (f : ssa.SsaFunction) (fi : Usize) (fx : opt.facts.Facts)
    (index : ClaimIndex) (live : Slice Bool) (defs : Definitions) (b i : Usize)
    (row : ssa.SsaBlock) (instr : ssa.SsaInstr) (count : U32) : Specret.Blocks → U32 → Prop where
  | keep : opt.escape.invalid_escape_flag f instr defs.deref fi fx index live = ok false →
      SanitizeAction f fi fx index live defs b i row instr count f.blocks count
  | clear {next : U32} : opt.escape.invalid_escape_flag f instr defs.deref fi fx index live = ok true →
      count + 1#u32 = ok next →
      SanitizeAction f fi fx index live defs b i row instr count
        (f.blocks.set b { row with instrs := row.instrs.set i (EscapeFlags.clear instr) }) next

set_option maxHeartbeats 500000 in
theorem sanitize_instruction {f : ssa.SsaFunction} {fi : Usize} {fx : opt.facts.Facts}
    {index : ClaimIndex} {live : Slice Bool} {defs : Definitions} {b i j : Usize} {count next : U32}
    {out : Specret.Blocks}
    (run : opt.escape.sanitize_function_flags_loop0_loop0.body f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.val_types fi fx index live defs b f.blocks count i =
        ok (.cont (out, next, j))) :
    j.val = i.val + 1 ∧ ∃ row instr, f.blocks.val[b.val]? = some row ∧ row.instrs.val[i.val]? = some instr ∧
      SanitizeAction f fi fx index live defs b i row instr count out next := by
  simp only [opt.escape.sanitize_function_flags_loop0_loop0.body] at run
  obtain ⟨row, atRow, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · obtain ⟨instr, atInstr, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨bad, checked, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _⟩, edit, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    refine ⟨add1_ok _ _ inc, row, instr, read_row atRow, read_row atInstr, ?_⟩
    cases bad <;> simp only [Bool.false_eq_true, ↓reduceIte] at edit
    · cases Result.ok_injective edit
      exact .keep checked
    · obtain ⟨⟨cur, putRow⟩, openBlock, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨⟨before, putInstr⟩, openInstr, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨revised, updated, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨_, counted, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨currentRow, rowSetter⟩ := open_row openBlock
      obtain ⟨currentInstr, instrSetter⟩ := open_row openInstr
      have sameRow := Option.some.inj (currentRow.symm.trans (read_row atRow))
      subst cur
      have sameInstr := Option.some.inj (currentInstr.symm.trans (read_row atInstr))
      subst before
      have cleared : revised = clear instr := by
        cases instr <;> exact (Result.ok_injective updated).symm
      subst revised
      subst putRow
      subst putInstr
      cases Result.ok_injective edit
      exact .clear checked counted
  · cases Result.ok_injective run

theorem SanitizeAction.clears {f : ssa.SsaFunction} {fi : Usize} {fx : opt.facts.Facts}
    {index : ClaimIndex} {live : Slice Bool} {defs : Definitions} {b i : Usize} {count next : U32}
    {row : ssa.SsaBlock} {instr : ssa.SsaInstr} {out : Specret.Blocks}
    (action : SanitizeAction f fi fx index live defs b i row instr count out next)
    (atRow : f.blocks.val[b.val]? = some row) (atInstr : row.instrs.val[i.val]? = some instr) :
    FunctionRows Clears f { f with blocks := out } := by
  cases action with
  | keep => exact FunctionRows.refl (fun _ => ⟨rfl, id⟩) f
  | clear =>
    exact ⟨rfl, replace_instruction (fun _ => ⟨rfl, id⟩) atRow atInstr (clear_monotone instr)⟩

/-- The verifier predicate on a clear was true on the actual input row.
That position is unflagged in the function returned by the step. -/
theorem SanitizeAction.rejected_cleared {f : ssa.SsaFunction} {fi : Usize} {fx : opt.facts.Facts}
    {index : ClaimIndex} {live : Slice Bool} {defs : Definitions} {b i : Usize} {count next : U32}
    {row : ssa.SsaBlock} {instr : ssa.SsaInstr} {out : Specret.Blocks}
    (action : SanitizeAction f fi fx index live defs b i row instr count out next)
    (atRow : f.blocks.val[b.val]? = some row) (atInstr : row.instrs.val[i.val]? = some instr)
    (invalid : opt.escape.invalid_escape_flag f instr defs.deref fi fx index live = ok true) :
    ∃ updated current, out.val[b.val]? = some updated ∧ updated.instrs.val[i.val]? = some current ∧
      marked current = false := by
  cases action with
  | keep good => rw [good] at invalid; cases Result.ok_injective invalid
  | clear =>
    refine ⟨{ row with instrs := row.instrs.set i (EscapeFlags.clear instr) }, EscapeFlags.clear instr, ?_, ?_, clear_drops_flag _⟩
    · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp atRow).1]
    · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp atInstr).1]

end BeamcProofs.Opt.Extracted.EscapeFlags
