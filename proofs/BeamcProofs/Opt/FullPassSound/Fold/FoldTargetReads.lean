import BeamcProofs.Opt.FullPassSound.Fold.ReplayFacts
import BeamcProofs.Opt.FullPassSound.Fold.ScopedReadOrigin
import BeamcProofs.Opt.FullPassSound.Licm.ReferenceUnblocked

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn

variable {input output : ssa.SsaProgram} {fi : Usize}
  {initial final : opt.facts.Facts} {useExec : Bool}
  {run : FoldExecution input output fi initial final useExec} {source target : Program}
  {runtime : Runtime World}

/-- Fold's linked replay matches each reachable state of its output with
the corresponding input state, including when control crosses modules. -/
theorem LinkedFold.source_of_reachable_target (linked : LinkedFold run source target)
    (rules : FoldStepRules linked runtime) {after : State World}
    (reached : ProgramReachable runtime target after) :
    ∃ before, RelatedExecution linked.linked runtime before after := by
  induction reached with
  | entry call process point valid entered =>
    have tables := linked.edit.reference_tables linked.linked.closureRelocation
      linked.linked.sourceTranslation linked.linked.targetTranslation
    have exports := linked.edit.pcLayout.exportedCall_entry call tables.1
    rw [entered] at exports
    cases original : call.entry source with
    | none => simp [original] at exports
    | some base =>
      have sourceValid : call.ValidFor source := by
        rw [ExportedCall.ValidFor, ← linked.edit.pcLayout.closure_signatures source.funs, ← tables.2.1]
        exact valid
      exact ⟨_, linked.linked.initial call process sourceValid original entered⟩
  | next beforeReached nextStep ih =>
    obtain ⟨before, related⟩ := ih
    have matched := linked.matched_step rules related
    rw [nextStep] at matched
    generalize took : step runtime source before = result at matched
    cases matched with
    | next advanced => exact ⟨_, .next related.1 took, advanced⟩
  | blocked _ nextStep _ =>
    exact (Licm.reference_step_unblocked linked.linked.targetTranslation nextStep).elim

theorem LinkedFold.related_reads (linked : LinkedFold run source target)
    {before after : State World} (related : RelatedExecution linked.linked runtime before after)
    (operand : Operand) : operand.read after.frame.regs = operand.read before.frame.regs := by
  obtain ⟨_, active, _, _, agreement⟩ := related
  have allLive : active.mask = fun _ => false := by
    change linked.linked.maskAt active.start = _
    rw [linked.keepsAllSlots]
  exact (agreement.frame.registers.read (operand := operand) (fun slot _ => by rw [allLive])).symm


private theorem source_selected_at_target_pc
    {edit : FunctionEdit input output fi} {f g : ssa.SsaFunction} {base relocated pc next : Nat}
    (paired : FunctionPlacement edit.replacement (f, base) (g, relocated))
    (moduleAt : f.mod_atom.val = edit.original.mod_atom.val)
    (location : next = edit.pcLayout f.mod_atom.val pc)
    (before : base ≤ pc ∧ pc < CoreToFullSsa.blockPc f base f.blocks.val.length)
    (after : edit.referenceBase ≤ next ∧
      next < CoreToFullSsa.blockPc edit.updated edit.referenceBase edit.updated.blocks.val.length) :
    f = edit.original ∧ base = edit.referenceBase := by
  cases paired with
  | selected => exact ⟨rfl, rfl⟩
  | otherModule different => exact (different moduleAt).elim
  | before earlier =>
    change next = Compaction.position (edit.keepPc edit.referenceBase f.mod_atom.val) pc at location
    have earlierBound : CoreToFullSsa.blockPc f base f.blocks.val.length ≤ edit.referenceBase := earlier
    have less := before.2.trans_le earlierBound
    rw [edit.position_before _ _ _ less.le] at location
    omega
  | after _ later =>
    change next = Compaction.position (edit.keepPc edit.referenceBase f.mod_atom.val) pc at location
    have laterBound : CoreToFullSsa.blockPc edit.original edit.referenceBase edit.original.blocks.val.length ≤ base := later
    rw [moduleAt, edit.position_after _ _ (laterBound.trans before.1)] at location
    change next = CoreToFullSsa.blockPc edit.updated edit.referenceBase edit.updated.blocks.val.length + _ at location
    omega

private theorem FoldedRow.live_width {atoms fi facts useExec defs row original before after}
    (folded : FoldedRow atoms fi facts useExec defs row original before after)
    (live : useExec = false ∨ execContains facts fi row true) :
    after.instrs.val.length = before.instrs.val.length := by
  cases folded with
  | inactive enabled missed =>
    rcases live with disabled | used
    · rw [enabled] at disabled
      cases disabled
    · obtain ⟨bits, stored, marked⟩ := missed
      obtain ⟨compared, comparison, read⟩ := used
      cases Option.some.inj (stored.symm.trans comparison)
      rw [marked] at read
      cases Result.ok_injective read
  | active _ _ _ _ width _ _ => exact width

private theorem FoldedRow.source_definition {atoms fi facts useExec defs row original before after}
    (folded : FoldedRow atoms fi facts useExec defs row original before after)
    {offset : Nat} {id : ssa.ValId} {destinations : List ssa.ValId}
    (written : (after.params.val :: after.instrs.val.map verifierDestinations)[offset]? = some destinations)
    (member : id ∈ destinations) :
    ∃ source, (before.params.val :: before.instrs.val.map verifierDestinations)[offset]? =
      some source ∧ id ∈ source := by
  cases offset with
  | zero =>
    cases folded
    all_goals exact ⟨destinations, written, member⟩
  | succ column =>
    cases folded with
    | inactive _ _ => cases written
    | active _ _ _ _ width rewritten _ =>
      rw [List.getElem?_cons_succ, List.getElem?_map] at written
      obtain ⟨updated, located, same⟩ := Option.map_eq_some_iff.mp written
      have inside : column < before.instrs.val.length := width ▸ (List.getElem?_eq_some_iff.mp located).1
      have found := List.getElem?_eq_getElem inside
      obtain ⟨reported, reportedAt, rewrite⟩ := rewritten found
      cases Option.some.inj (located.symm.trans reportedAt)
      have reads : (before.params.val :: before.instrs.val.map verifierDestinations)[column + 1]? =
          some (verifierDestinations before.instrs.val[column]) := by
        rw [List.getElem?_cons_succ, List.getElem?_map, found, Option.map_some]
      exact ⟨_, reads, (rewrite.destinations.trans same) ▸ member⟩

private theorem LinkedFold.source_write_of_related_target (linked : LinkedFold run source target)
    (rules : FoldStepRules linked runtime)
    {before after : State World} (related : RelatedExecution linked.linked runtime before after)
    (rows : linked.edit.original.blocks.val.length ≤ 2 ^ 32)
    {process : Process World} {args : List FullVal} {callers : List Continuation}
    (history : ReachableReferenceRun linked.code.updated.cfg runtime target process args callers after)
    {id : ssa.ValId} (written : ReferenceWriteSite linked.edit.updated linked.edit.referenceBase id after.frame.point.pc) :
    ∃ originalProcess originalArgs,
      ReachableReferenceRun linked.code.original.cfg runtime source originalProcess originalArgs before.stack before ∧
      ReferenceWriteSite linked.edit.original linked.edit.referenceBase id before.frame.point.pc := by
  obtain ⟨reachable, activation, masks, saved, agreement⟩ := related
  have fromModule : before.currentModule = activation.originalFunction.mod_atom.val :=
    activation.history.functionRun.inModule
  have toModule : after.currentModule = linked.edit.updated.mod_atom.val := history.run.functionRun.inModule
  have moduleAt : activation.originalFunction.mod_atom.val = linked.edit.original.mod_atom.val :=
    fromModule.symm.trans (agreement.moduleAtom.symm.trans
      (toModule.trans (congrArg UScalar.val linked.edit.header.modAtom)))
  have address : after.frame.point.pc = linked.edit.pcLayout activation.originalFunction.mod_atom.val before.frame.point.pc := by
    rw [← fromModule]
    exact congrArg Point.pc agreement.point
  have sourceInside := activation.history.functionRun.inFunction activation.before.closed
  change activation.base ≤ before.frame.point.pc ∧
    before.frame.point.pc < activation.base + activation.before.compiled.size at sourceInside
  rw [← activation.before.end_pc] at sourceInside
  have targetInside := history.run.functionRun.inFunction linked.code.updated.closed
  change linked.edit.referenceBase ≤ after.frame.point.pc ∧
    after.frame.point.pc < linked.edit.referenceBase + linked.code.updated.compiled.size at targetInside
  rw [← linked.code.updated.end_pc] at targetInside
  obtain ⟨sameFn, sameBase⟩ := source_selected_at_target_pc activation.paired moduleAt address sourceInside targetInside
  have selected : activation.start = ⟨linked.edit.original.mod_atom.val, linked.edit.referenceBase⟩ := by
    simp only [ActivationHistory.start, sameFn, sameBase]
  obtain ⟨seedProcess, seedArgs, oldHistory⟩ := activation.selected_reachable_run linked.code.original
    linked.code.originalResolve linked.code.originalLink selected
  have sourcePosition : ∃ (row column : Nat) (old : ssa.SsaBlock),
      linked.edit.original.blocks.val[row]? = some old ∧ column ≤ old.instrs.val.length ∧
      before.frame.point.pc = CoreToFullSsa.blockPc linked.edit.original linked.edit.referenceBase row + column := by
    obtain ⟨_, _, atPoint⟩ := linked.code.original.instruction_location
      (oldHistory.run.functionRun.inFunction linked.code.original.closed)
    cases atPoint with
    | instruction row column block _ _ found instruction position _ =>
      exact ⟨row, column, block, found, (List.getElem?_eq_some_iff.mp instruction).1.le, position⟩
    | terminator row block _ found position _ =>
      exact ⟨row, _, block, found, le_rfl, position⟩
  obtain ⟨row, column, old, atRow, inside, beforePc⟩ := sourcePosition
  let index : Usize := UScalar.ofNatCore row (vector_index_fits (List.getElem?_eq_some_iff.mp atRow).1)
  have indexValue : index.val = row := UScalar.ofNatCore_val_eq ..
  have indexedRow : linked.edit.original.blocks.val[index.val]? = some old := by rwa [indexValue]
  have indexedPc : before.frame.point.pc =
      CoreToFullSsa.blockPc linked.edit.original linked.edit.referenceBase index.val + column := by rwa [indexValue]
  have live := rules.live before index old column reachable oldHistory indexedRow indexedPc inside
  obtain ⟨new, atNew, width⟩ := linked.edit.row_width indexedRow
  obtain ⟨midBlk, _, folded, _, sameParams, sameInstrs, _⟩ := linked.folded_row indexedRow atNew
  have equalWidth : new.instrs.val.length = old.instrs.val.length := by
    rw [sameInstrs]; exact folded.live_width live
  have keepAll : ∀ offset < old.instrs.val.length, linked.edit.keep index.val offset = true :=
    kept_of_full_width (width.symm.trans equalWidth)
  have targetPc : after.frame.point.pc =
      CoreToFullSsa.blockPc linked.edit.updated linked.edit.referenceBase index.val + column := by
    rw [address, moduleAt, indexedPc, linked.edit.column_pc indexedRow inside]
    rw [RowCompaction.position_all_retained _ _ (fun offset bound => keepAll offset (bound.trans_le inside))]
  obtain ⟨writtenRow, offset, writtenBlock, destinations, writtenAt, writeAt, member, writerPc⟩ := written
  have afterRows : linked.edit.updated.blocks.val.length ≤ 2 ^ 32 := linked.edit.block_count.symm ▸ rows
  let writerId : U32 := UScalar.ofNatCore writtenRow (by
    have bound := (List.getElem?_eq_some_iff.mp writtenAt).1
    simpa only [UScalarTy.U32_numBits_eq] using bound.trans_le afterRows)
  let expectedId : U32 := UScalar.ofNatCore row (by
    have bound := (List.getElem?_eq_some_iff.mp atRow).1
    simpa only [UScalarTy.U32_numBits_eq] using bound.trans_le rows)
  have writtenValue : writerId.val = writtenRow := UScalar.ofNatCore_val_eq ..
  have expectedValue : expectedId.val = row := UScalar.ofNatCore_val_eq ..
  have offsetFits : offset ≤ writtenBlock.instrs.val.length := by
    have bound := (List.getElem?_eq_some_iff.mp writeAt).1
    change offset < (writtenBlock.params.val :: writtenBlock.instrs.val.map verifierDestinations).length at bound
    simp only [List.length_cons, List.length_map] at bound
    omega
  let actual : Licm.SourcePoint linked.edit.updated := ⟨writerId, writtenBlock, writtenAt, offset, offsetFits⟩
  let expected : Licm.SourcePoint linked.edit.updated :=
    ⟨expectedId, new, by rwa [expectedValue, ← indexValue], column, equalWidth.symm ▸ inside⟩
  have pointEq : actual.pc linked.edit.referenceBase = expected.pc linked.edit.referenceBase := by
    simpa only [Licm.SourcePoint.pc, actual, expected, writtenValue, expectedValue, ← indexValue]
      using writerPc.symm.trans targetPc
  have samePoint := Licm.SourcePoint.pc_injective pointEq
  have sameBlock : writtenBlock = new := congrArg Licm.SourcePoint.block samePoint
  have columnEq : offset = column := congrArg Licm.SourcePoint.column samePoint
  subst writtenBlock offset
  have midWriteAt : (midBlk.params.val :: midBlk.instrs.val.map verifierDestinations)[column]? = some destinations := by
    change (new.params.val :: new.instrs.val.map verifierDestinations)[column]? = some destinations at writeAt
    simpa only [sameParams, sameInstrs] using writeAt
  obtain ⟨originalDestinations, originalWrite, belongs⟩ := folded.source_definition midWriteAt member
  exact ⟨seedProcess, seedArgs, oldHistory, index.val, column, old, originalDestinations,
    indexedRow, originalWrite, belongs, indexedPc⟩


/-- A scoped value of the Fold output is the value of the same source
definition at its concrete write. This also covers reads whose static
dominance becomes stronger when Fold prunes an edge. -/
theorem LinkedFold.output_value_facts (linked : LinkedFold run source target)
    (rules : FoldStepRules linked runtime)
    (rows : linked.edit.original.blocks.val.length ≤ 2 ^ 32)
    (known : ValueFacts (ReferenceSlotValues linked.code.original runtime fi) final.vals) :
    ValueFacts (ReferenceSlotValues linked.code.updated runtime fi) final.vals := by
  intro function index table fact value stored claim observed
  obtain ⟨rfl, id, process, args, callers, state, rfl, reached, history, scope, read⟩ := observed
  obtain ⟨writer, writerReached, writerHistory, written, valueAt⟩ :=
    scoped_read_at_definition history reached scope read
  obtain ⟨before, related⟩ := linked.source_of_reachable_target rules writerReached
  obtain ⟨initialProcess, initialArgs, oldHistory, oldWritten⟩ :=
    linked.source_write_of_related_target rules related rows writerHistory written
  have sourceValue := (linked.related_reads related
    (CoreToFullSsa.operand linked.code.original.entry.params.val id)).symm
  rw [linked.code.entryParams] at valueAt
  exact known stored claim ⟨rfl, id, initialProcess, initialArgs, before.stack, before, rfl,
    related.1, oldHistory, ReferenceWriteSite.in_scope oldWritten, sourceValue.trans valueAt⟩

end BeamcProofs.Opt.FullPassSound.Fold
