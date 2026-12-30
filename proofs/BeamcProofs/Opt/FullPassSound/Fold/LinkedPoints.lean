import BeamcProofs.Opt.FullPassSound.Fold.Linked
import BeamcProofs.Opt.FullPassSound.Fold.RowPoints
import BeamcProofs.Opt.FullPassSound.Gvn.ScopedExecution

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Extracted
open Extracted.CoreToFullSsa (blockPc)

variable {input output : ssa.SsaProgram} {fi : Usize}
  {initial final : opt.facts.Facts} {useExec : Bool}
  {run : FoldExecution input output fi initial final useExec} {source target : Program}

private theorem full_width {keep : Nat → Bool} (width : Nat) :
    Compaction.position keep width ≤ width ∧
    (Compaction.position keep width = width → ∀ i < width, keep i = true) := by
  induction width with
  | zero => simp [Compaction.position]
  | succ width ih =>
    rw [Compaction.position_next]
    cases selected : keep width
    · rw [ite_eq_right (show ¬ false = true by decide), Nat.add_zero]
      exact ⟨by omega, fun impossible => False.elim (by omega)⟩
    · rw [ite_eq_left (rfl : true = true)]
      refine ⟨by omega, ?_⟩
      intro equal i inside
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ inside) with before | rfl
      · exact ih.2 (by omega) i before
      · exact selected

theorem kept_of_full_width {keep : Nat → Bool} {width : Nat}
    (kept : Compaction.position keep width = width) :
    ∀ i < width, keep i = true :=
  (full_width width).2 kept

theorem LinkedFold.folded_row (lowered : LinkedFold run source target)
    {row : Usize} {old new : ssa.SsaBlock}
    (found : lowered.edit.original.blocks.val[row.val]? = some old)
    (found' : lowered.edit.updated.blocks.val[row.val]? = some new) :
    ∃ midBlk, run.mid.blocks.val[row.val]? = some midBlk ∧
      FoldedRow input.atom_table.deref fi final useExec run.definitions row run.original old midBlk ∧
      new.id = midBlk.id ∧ new.params = midBlk.params ∧ new.instrs = midBlk.instrs ∧
      DomBranchChange run.mid row midBlk.term new.term := by
  rw [lowered.original] at found
  obtain ⟨midBlk, atMidArena, classified⟩ := run.rows.row_at run.sourceAt found
  have inside := (List.getElem?_eq_some_iff.mp found).1
  change row.val < run.original.blocks.len.val at inside
  rw [ite_eq_left inside] at classified
  unfold arenaRow at atMidArena
  rw [run.midAt] at atMidArena
  change run.mid.blocks.val[row.val]? = some midBlk at atMidArena
  obtain ⟨_, _, domRows⟩ := fold_dom_branches_spec run.domBranches
  obtain ⟨finalBlk, atFinal, hId, hParams, hInstrs, domChange⟩ := domRows atMidArena
  have updatedEq : lowered.edit.updated = run.finalFn := by
    have h1 := lowered.edit.output
    have h2 := run.tables
    rw [run.outputFunctions] at h2
    have hfn : input.functions.set fi lowered.edit.updated = run.swept.set fi run.finalFn := by
      have := congrArg ssa.SsaProgram.functions (h1.symm.trans h2)
      simpa using this
    have hget1 := vector_get_set (items := input.functions) (i := fi) (item := lowered.edit.updated)
      (List.getElem?_eq_some_iff.mp lowered.edit.sourceAt).1
    have hget2 := vector_get_set (items := run.swept) (i := fi) (item := run.finalFn)
      (List.getElem?_eq_some_iff.mp run.midAt).1
    rw [hfn] at hget1
    exact Option.some.inj (hget1.symm.trans hget2)
  rw [updatedEq] at found'
  have sameFinal : finalBlk = new := Option.some.inj (atFinal.symm.trans found')
  subst sameFinal
  exact ⟨midBlk, atMidArena, classified, hId, hParams, hInstrs, domChange⟩

/-- Live rows have no omitted positions. Their translations are paired
at the exact relocated PC with the production instruction rewrite. -/
theorem LinkedFold.instructions_at (lowered : LinkedFold run source target)
    {row : Usize} {column : Nat} {block : ssa.SsaBlock} {old : ssa.SsaInstr}
    (found : lowered.edit.original.blocks.val[row.val]? = some block)
    (atInstruction : block.instrs.val[column]? = some old)
    (live : useExec = false ∨ execContains final fi row true) :
    ∃ new oldCode newCode,
      FoldedInstruction input.atom_table.deref final fi run.original old new ∧
      lowered.edit.keepPc lowered.edit.referenceBase lowered.edit.original.mod_atom.val
        (blockPc lowered.edit.original lowered.edit.referenceBase row.val + column) = true ∧
      (source.blocks lowered.edit.original.mod_atom.val)[blockPc lowered.edit.original lowered.edit.referenceBase row.val + column]? = some oldCode ∧
      (target.blocks lowered.edit.original.mod_atom.val)[lowered.edit.pcLayout lowered.edit.original.mod_atom.val
          (blockPc lowered.edit.original lowered.edit.referenceBase row.val + column)]? = some newCode ∧
      CoreToFullSsa.instr lowered.edit.original lowered.edit.referenceBase lowered.code.original.entry.params.val
        old (CoreToFullSsa.programLink (funIndex := none) input) = some oldCode ∧
      CoreToFullSsa.instr lowered.edit.updated lowered.edit.referenceBase lowered.code.original.entry.params.val
        new (CoreToFullSsa.programLink (funIndex := none) output) = some newCode := by
  obtain ⟨updated, atRow, rowWidth⟩ := lowered.edit.row_width found
  obtain ⟨midBlk, _, folded, _, _, sameInstrs, _⟩ := lowered.folded_row found atRow
  cases folded with
  | inactive usingExec masked =>
    rcases live with disabled | enabled
    · simp [usingExec] at disabled
    · obtain ⟨bits, located, test⟩ := masked
      obtain ⟨other, same, checked⟩ := enabled
      have identical := Option.some.inj (same.symm.trans located)
      subst other
      rw [test] at checked
      cases Result.ok_injective checked
  | @active staged values instructions pruned gate sameTypes table prunes keeps visit origins =>
    obtain ⟨new, atNew, rewrite⟩ := visit atInstruction
    have atNewUpdated : updated.instrs.val[column]? = some new := by
      simpa only [sameInstrs] using atNew
    have inside := (List.getElem?_eq_some_iff.mp atInstruction).1
    have retained := (full_width (keep := lowered.edit.keep _) _).2
      (rowWidth.symm.trans (by simpa only [sameInstrs] using keeps))
    have retainedPc := lowered.edit.keepPc_instruction lowered.edit.referenceBase found (Nat.le_of_lt inside)
    rw [ite_eq_left inside, retained _ inside] at retainedPc
    have relocate := lowered.edit.column_pc found (Nat.le_of_lt inside)
    rw [RowCompaction.position_all_retained _ _ (fun i bound => retained i (bound.trans inside))] at relocate
    obtain ⟨oldCode, oldAt, oldInstr⟩ := lowered.code.original.instruction_at found atInstruction
    obtain ⟨newCode, newAt, newInstr⟩ := lowered.code.updated.instruction_at atRow atNewUpdated
    have sameModule : lowered.edit.updated.mod_atom.val = lowered.edit.original.mod_atom.val :=
      congrArg (fun (value : U32) => value.val) lowered.edit.header.modAtom
    rw [sameModule, ← relocate] at newAt
    rw [lowered.code.originalLink] at oldInstr
    rw [lowered.code.updatedLink, lowered.code.entryParams] at newInstr
    exact ⟨new, oldCode, newCode, rewrite, retainedPc, oldAt, newAt, oldInstr, newInstr⟩

end BeamcProofs.Opt.FullPassSound.Fold
