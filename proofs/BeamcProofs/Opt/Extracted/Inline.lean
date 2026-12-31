import BeamcProofs.Ssa.VerifyCommon

namespace BeamcProofs.Opt.Extracted.Inline

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize deref_val loop_ind sidx_ok vidx_ok)

/-- A stable inlining key can resolve only to an exception-free direct call
to the chosen callee whose first destination is the witness's value. -/
theorem matches_call_sound {instr : ssa.SsaInstr} {target : ssa.FuncId} {first : ssa.ValId}
    (accepted : opt.inline.matches_call instr target first = ok true) :
    ∃ dsts args, instr = .CallDirect dsts target args none ∧
      dsts.val.head? = some first := by
  cases instr <;> simp [opt.inline.matches_call] at accepted
  rename_i dsts callee args handler
  cases handler with
  | some _ => simp at accepted
  | none =>
      simp only [ssa.FuncId.Insts.CoreCmpPartialEqFuncId.eq, bind_ok] at accepted
      split at accepted
      · rename_i calleeEq
        have sameCallee : callee = target := by simpa using calleeEq
        rw [bind_eq_ok] at accepted
        obtain ⟨empty, _, accepted⟩ := accepted
        cases empty
        · simp only [Bool.false_eq_true, ↓reduceIte] at accepted
          rw [bind_eq_ok] at accepted
          obtain ⟨dst, read, accepted⟩ := accepted
          obtain ⟨inside, found⟩ := vidx_ok dsts 0#usize dst read
          have sameDst : dst = first := by
            simpa [ssa.ValId.Insts.CoreCmpPartialEqValId.eq] using accepted
          have atHead := (List.getElem?_eq_getElem inside).trans (congrArg some found.symm)
          refine ⟨dsts, args, by simp [sameCallee], ?_⟩
          rw [List.head?_eq_getElem?]
          simpa only [show (0#usize).val = 0 from rfl, sameDst] using atHead
        · simp at accepted
      · simp at accepted

private theorem last_matching_instr_sound {instrs : Slice ssa.SsaInstr}
    {callee : ssa.FuncId} {first : ssa.ValId} {index : Usize}
    (scanned : opt.inline.last_matching_instr instrs callee first = ok index)
    (selected : index ≠ core.num.Usize.MAX) :
    ∃ instr, instrs.val[index.val]? = some instr ∧
      opt.inline.matches_call instr callee first = ok true := by
  unfold opt.inline.last_matching_instr opt.inline.last_matching_instr_loop at scanned
  let hit (found : Usize) := found ≠ core.num.Usize.MAX → ∃ instr,
    instrs.val[found.val]? = some instr ∧ opt.inline.matches_call instr callee first = ok true
  refine loop_ind _ (fun (st : Usize × Usize) => instrs.val.length - st.2.val)
    (fun st => hit st.1) hit ?_ _ _ (fun distinct => (distinct rfl).elim) scanned selected
  rintro ⟨found, i⟩ invariant
  change hit found at invariant
  constructor
  · intro result step
    simp only [opt.inline.last_matching_instr_loop.body] at step
    split at step
    · simp [bind_eq_ok] at step
    · have same := Result.ok_injective step
      injection same with same
      simpa only [← same] using invariant
  · rintro ⟨found', j⟩ step
    simp only [opt.inline.last_matching_instr_loop.body] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨instr, read, step⟩ := step
      obtain ⟨bound, readOf⟩ := sidx_ok instrs i instr read
      rw [bind_eq_ok] at step
      obtain ⟨matched, accepted, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨chosen, choose, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨inc, increment, step⟩ := step
      have same := Result.ok_injective step
      injection same with same
      rcases Prod.mk.inj same with ⟨rfl, rfl⟩
      constructor
      · change hit chosen
        cases matched
        · simp at choose
          simpa only [← choose] using invariant
        · simp at choose
          rw [← choose]
          intro _
          exact ⟨instr, (List.getElem?_eq_getElem bound).trans (congrArg some readOf.symm), accepted⟩
      · have advance := add1_ok i inc increment
        change instrs.val.length - inc.val < instrs.val.length - i.val
        omega
    · simp at step

private theorem find_call_loop_sound {f : ssa.SsaFunction} {key : opt.inline.InlineKey}
    {block index : Usize}
    (located : opt.inline.find_call_loop key.dst0 key.callee f none 0#usize =
      ok (some (block, index))) :
    ∃ row instr, f.blocks.val[block.val]? = some row ∧ row.instrs.val[index.val]? = some instr ∧
      opt.inline.matches_call instr key.callee key.dst0 = ok true := by
  unfold opt.inline.find_call_loop at located
  let witnessed (site : Option (Usize × Usize)) := ∀ b i, site = some (b, i) →
    ∃ row instr, f.blocks.val[b.val]? = some row ∧ row.instrs.val[i.val]? = some instr ∧
      opt.inline.matches_call instr key.callee key.dst0 = ok true
  refine loop_ind _ (fun (st : Option (Usize × Usize) × Usize) => f.blocks.val.length - st.2.val)
    (fun st => witnessed st.1) witnessed ?_ _ _ (by intro _ _ empty; cases empty)
    located block index rfl
  rintro ⟨site, b⟩ invariant
  change witnessed site at invariant
  constructor
  · intro result step
    simp only [opt.inline.find_call_loop.body] at step
    split at step
    · simp [bind_eq_ok] at step
    · have same := Result.ok_injective step
      injection same with same
      simpa only [← same] using invariant
  · rintro ⟨site', j⟩ step
    simp only [opt.inline.find_call_loop.body] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨row, read, step⟩ := step
      obtain ⟨bound, readOf⟩ := vidx_ok f.blocks b row read
      rw [bind_eq_ok] at step
      obtain ⟨index, scanned, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨picked, update, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨inc, increment, step⟩ := step
      have same := Result.ok_injective step
      injection same with same
      rcases Prod.mk.inj same with ⟨rfl, rfl⟩
      constructor
      · change witnessed picked
        unfold opt.inline.update_call_site at update
        split at update
        · simpa only [← Result.ok_injective update] using invariant
        · rename_i found
          obtain ⟨instr, readInstr, accepted⟩ := last_matching_instr_sound scanned found
          intro nextBlock nextIndex chosenAt
          have coordinates := Option.some.inj ((Result.ok_injective update).trans chosenAt)
          cases coordinates
          exact ⟨row, instr, (List.getElem?_eq_getElem bound).trans (congrArg some readOf.symm),
            by simpa only [deref_val] using readInstr, accepted⟩
      · have advance := add1_ok b inc increment
        change f.blocks.val.length - inc.val < f.blocks.val.length - b.val
        omega
    · simp at step

/-- A located inlining site is a direct call in the selected caller, has no
exception edge and uses the witness key's first destination. -/
theorem find_call_sound {p : ssa.SsaProgram} {key : opt.inline.InlineKey} {block index : Usize}
    (located : opt.inline.find_call p key = ok (some (block, index))) :
    ∃ f row dsts args,
      p.functions.val[key.caller.val]? = some f ∧ f.blocks.val[block.val]? = some row ∧
      row.instrs.val[index.val]? = some (.CallDirect dsts key.callee args none) ∧
      dsts.val.head? = some key.dst0 := by
  unfold opt.inline.find_call at located
  simp only [lift, bind_ok] at located
  rw [bind_eq_ok] at located
  obtain ⟨f, read, located⟩ := located
  obtain ⟨bound, readOf⟩ := vidx_ok p.functions _ _ read
  obtain ⟨row, instr, blockAt, instrAt, accepted⟩ := find_call_loop_sound located
  obtain ⟨dsts, args, shape, first⟩ := matches_call_sound accepted
  refine ⟨f, row, dsts, args, ?_, blockAt, shape ▸ instrAt, first⟩
  simpa only [cast_usize] using (List.getElem?_eq_getElem bound).trans (congrArg some readOf.symm)

end BeamcProofs.Opt.Extracted.Inline
