import BeamcProofs.Opt.FullPassSound.Fold.PeepholeInstructionFrame
import BeamcProofs.Opt.FullPassSound.Shared.FunctionEdit

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt

theorem PeepholeRow.instruction_frame {literals fi original start initial cursor final}
    (sweep : PeepholeRow literals fi original start initial cursor final) :
    PeepholeInstructionFrame fi initial.fn final.fn initial.facts final.facts initial.output final.output := by
  induction sweep with
  | start => exact .refl _ _ _
  | next _ _ run earlier => exact earlier.trans (peephole_instruction_frame run)

theorem PeepholeBlockChange.frame {literals fi row initial final}
    (changed : PeepholeBlockChange literals fi row initial final) :
    { final.fn with blocks := initial.fn.blocks, val_types := initial.fn.val_types } = initial.fn ∧
    initial.fn.val_types.val <+: final.fn.val_types.val ∧
    ∃ old new, initial.fn.blocks.val[row.val]? = some old ∧
      final.fn.blocks = initial.fn.blocks.set row new ∧ new.id = old.id ∧ new.params = old.params := by
  cases changed with
  | @change old restored processed term located scan restoredAt substituted =>
    have frame := scan.instruction_frame
    have blocks := congrArg ssa.SsaFunction.blocks frame.fields
    change processed.fn.blocks = initial.fn.blocks.set row { old with instrs := alloc.vec.Vec.new _ } at blocks
    have clearedAt : processed.fn.blocks.val[row.val]? =
        some { old with instrs := alloc.vec.Vec.new _ } := by
      rw [blocks, alloc.vec.Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp located).1]
    have same := Option.some.inj (restoredAt.symm.trans clearedAt)
    subst restored
    have fields := congrArg (fun (fn : ssa.SsaFunction) => { fn with blocks := initial.fn.blocks }) frame.fields
    refine ⟨fields, frame.types, old, { old with instrs := processed.output, term := term },
      located, ?_, rfl, rfl⟩
    change processed.fn.blocks.set row _ = _
    rw [blocks]
    exact vector_set_twice _ _ _ _

theorem PeepholeBlockChange.value_facts_extend {literals fi row initial final}
    (changed : PeepholeBlockChange literals fi row initial final) :
    PeepholeFactRowsExtend initial.facts final.facts := by
  cases changed with
  | change _ scan _ _ => exact scan.instruction_frame.valueFacts

theorem PeepholeBlocks.value_facts_extend {lits fi cfg start initial cursor final}
    (scan : PeepholeBlocks lits fi cfg start initial cursor final) :
    PeepholeFactRowsExtend initial.facts final.facts := by
  induction scan with
  | start => exact PeepholeFactRowsExtend.refl _
  | next _ _ changed prior =>
    exact PeepholeFactRowsExtend.trans prior changed.value_facts_extend

theorem PeepholeBlockChange.matched_fact_width {literals fi row initial final}
    (changed : PeepholeBlockChange literals fi row initial final)
    (matched : PeepholeFactRowMatches initial.fn initial.facts fi) :
    PeepholeFactRowMatches final.fn final.facts fi := by
  cases changed with
  | change _ scan _ _ =>
    exact scan.instruction_frame.matchedWidth matched

theorem PeepholeBlocks.matched_fact_width {lits fi cfg start initial cursor final}
    (scan : PeepholeBlocks lits fi cfg start initial cursor final)
    (matched : PeepholeFactRowMatches initial.fn initial.facts fi) :
    PeepholeFactRowMatches final.fn final.facts fi := by
  induction scan with
  | start => exact matched
  | next _ _ changed ih => exact changed.matched_fact_width ih

/-- A scan may extend original value slots and change instructions and
terminators. It keeps function fields, block positions, and parameters. -/
theorem PeepholeBlocks.function_frame {lits fi cfg start initial cursor final}
    (scan : PeepholeBlocks lits fi cfg start initial cursor final) :
    { final.fn with blocks := initial.fn.blocks, val_types := initial.fn.val_types } = initial.fn ∧
    initial.fn.val_types.val <+: final.fn.val_types.val ∧
    final.fn.blocks.val.length = initial.fn.blocks.val.length ∧
    ∀ {row : Nat} {block : ssa.SsaBlock}, initial.fn.blocks.val[row]? = some block →
      ∃ updated, final.fn.blocks.val[row]? = some updated ∧ updated.id = block.id ∧ updated.params = block.params := by
  induction scan with
  | start =>
    exact ⟨rfl, List.prefix_refl _, rfl, fun found => ⟨_, found, rfl, rfl⟩⟩
  | @next _ row before after _ _ changed ih =>
    obtain ⟨fields, types, rowCount, rows⟩ := ih
    obtain ⟨fields', types', old, new, sourceAt, blocks, identity, parameters⟩ := changed.frame
    have header := congrArg (fun (fn : ssa.SsaFunction) =>
      { fn with blocks := initial.fn.blocks, val_types := initial.fn.val_types }) fields'
    refine ⟨header.trans fields, types.trans types', ?_, ?_⟩
    · rw [blocks, alloc.vec.Vec.set_val_eq, List.length_set, rowCount]
    · intro index original found
      obtain ⟨previous, previousAt, previousId, previousParams⟩ := rows found
      by_cases adjusted : index = (UScalar.cast .Usize row).val
      · subst index
        cases Option.some.inj (sourceAt.symm.trans previousAt)
        refine ⟨new, ?_, identity.trans previousId, parameters.trans previousParams⟩
        rw [blocks, alloc.vec.Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp sourceAt).1]
      · refine ⟨previous, ?_, previousId, previousParams⟩
        rw [blocks, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm adjusted)]
        exact previousAt

/-- The scanned and resolved production functions have the same row headers
and original value-slot types. -/
theorem PeepholeExecution.function_frame {input output fi initial final}
    (run : PeepholeExecution input output fi initial final) :
    SameFunctionHeader run.original run.updated ∧
    run.original.val_types.val <+: run.updated.val_types.val ∧
    run.updated.blocks.val.length = run.original.blocks.val.length ∧
    ∀ {row : Nat} {block : ssa.SsaBlock}, run.original.blocks.val[row]? = some block →
      ∃ updated, run.updated.blocks.val[row]? = some updated ∧ updated.id = block.id ∧ updated.params = block.params := by
  obtain ⟨origins, scanned⟩ := peephole_blocks (initial := ⟨initial, run.original, run.initialState⟩)
    (by simp) run.rows
  obtain ⟨fields, types, rowCount, rows⟩ := scanned.function_frame
  obtain ⟨_, substituted, finalRows⟩ := Gvn.production_substitution_frame run.applied
  have typeEq := congrArg ssa.SsaFunction.val_types substituted
  have whole := (congrArg (fun (fn : ssa.SsaFunction) =>
    { fn with blocks := run.original.blocks, val_types := run.original.val_types }) substituted).trans fields
  have id := congrArg ssa.SsaFunction.id whole
  have modAtom := congrArg ssa.SsaFunction.mod_atom whole
  have funAtom := congrArg ssa.SsaFunction.fun_atom whole
  have conv := congrArg ssa.SsaFunction.conv whole
  have params := congrArg ssa.SsaFunction.param_types whole
  have results := congrArg ssa.SsaFunction.ret_types whole
  refine ⟨⟨id, modAtom, funAtom, conv, params, results⟩,
    typeEq.symm ▸ types, finalRows.1.trans rowCount, ?_⟩
  intro row block found
  obtain ⟨staged, atStage, sameId, sameParams⟩ := rows found
  obtain ⟨updated, atTarget, retained⟩ := finalRows.2 row staged atStage
  exact ⟨updated, atTarget, retained.id.trans sameId, retained.params.trans sameParams⟩

/-- The production output supplies the actual function-arena replacement
used to link the reference code before and after Peephole. -/
def PeepholeExecution.replacement {input output fi initial final}
    (run : PeepholeExecution input output fi initial final) : FunctionReplacement input output fi :=
  ⟨run.original, run.updated, run.originalAt, run.outputIs, run.function_frame.1⟩

end BeamcProofs.Opt.FullPassSound.Fold
