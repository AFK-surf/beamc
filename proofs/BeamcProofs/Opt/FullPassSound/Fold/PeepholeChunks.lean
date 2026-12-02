import BeamcProofs.Opt.FullPassSound.Fold.PeepholeBlocks

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt

/-- Each old instruction has an entry in the actual production sweep,
including instructions which emit zero instructions. -/
theorem PeepholeRow.instruction_at {literals fi original start initial cursor final}
    (sweep : PeepholeRow literals fi original start initial cursor final)
    {column : Nat} (first : start.val ≤ column) (beforeEnd : column < cursor) :
    ∃ (i : Usize) (instruction : ssa.SsaInstr) (before after : PeepholeRowState),
      i.val = column ∧ original.val[column]? = some instruction ∧
      PeepholeRow literals fi original start initial column before ∧
      opt.fold.peephole_instr before.fn before.facts fi literals instruction before.origins before.output =
        ok (after.fn, after.facts, after.origins, after.output) ∧
      PeepholeRow literals fi original start initial (column + 1) after := by
  induction sweep with
  | start => omega
  | @next i before after instruction priorRun atColumn processed previous =>
    by_cases earlier : column < i.val
    · exact previous earlier
    · have here : column = i.val := by omega
      subst column
      exact ⟨i, instruction, before, after, rfl, atColumn, priorRun, processed,
        PeepholeRow.next priorRun atColumn processed⟩

private theorem PeepholeRow.start_le {literals fi original start initial cursor final}
    (sweep : PeepholeRow literals fi original start initial cursor final) :
    start.val ≤ cursor := by
  induction sweep with
  | start => exact Nat.le_refl _
  | next _ _ _ earlier => exact earlier.trans (Nat.le_succ _)

/-- Accumulate the concrete list emitted for each source instruction. This
uses the actual before and after output vectors at every production call. -/
theorem PeepholeRow.emitted_lists {literals fi original start initial cursor final}
    (sweep : PeepholeRow literals fi original start initial cursor final)
    (append :
      ∀ {index : Usize} {before after : PeepholeRowState} {instruction : ssa.SsaInstr},
        PeepholeRow literals fi original start initial index.val before →
        original.val[index.val]? = some instruction →
        opt.fold.peephole_instr before.fn before.facts fi literals instruction before.origins before.output =
          ok (after.fn, after.facts, after.origins, after.output) →
        ∃ code, after.output.val = before.output.val ++ code ∧ code.length ≤ 4) :
    ∃ chunks : List (List ssa.SsaInstr),
      final.output.val = initial.output.val ++ chunks.flatten ∧
      chunks.length = cursor - start.val ∧ ∀ code ∈ chunks, code.length ≤ 4 := by
  induction sweep with
  | start => exact ⟨[], by simp⟩
  | @next index before after instruction priorRun atColumn processed ih =>
    obtain ⟨chunks, length, count, bounded⟩ := ih
    obtain ⟨code, added, fits⟩ := append priorRun atColumn processed
    have startsBefore := priorRun.start_le
    refine ⟨chunks ++ [code], ?_, ?_, ?_⟩
    · rw [added, length, List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.append_assoc]
    · simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, count]
      omega
    · intro output found
      rcases List.mem_append.mp found with earlier | latest
      · exact bounded output earlier
      · have equal := List.mem_singleton.mp latest
        subst output
        exact fits

end BeamcProofs.Opt.FullPassSound.Fold
