import BeamcProofs.Ssa.VerifyDom

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize sidx_ok vidx_ok)

private def DefinitionRecorded (table : ssa.verify.Defs) (value : ssa.ValId) : Prop :=
  ∃ node, table.node.val[value.val]? = some node ∧ node ≠ ssa.verify.NONE

private theorem set_def_records_fresh {before after : ssa.verify.Defs}
    {value : ssa.ValId} {node : Std.U32} {pos : Std.I64}
    (recorded : ssa.verify.set_def before value node pos = ok (true, after))
    (notSentinel : node ≠ ssa.verify.NONE) :
    ¬DefinitionRecorded before value ∧
      after.node.val.length = before.node.val.length ∧
      ∀ old, DefinitionRecorded after old ↔ old = value ∨ DefinitionRecorded before old := by
  unfold ssa.verify.set_def at recorded
  simp only [lift, bind_ok] at recorded
  split at recorded
  · simp at recorded
  rw [bind_eq_ok] at recorded
  obtain ⟨old, read, recorded⟩ := recorded
  split at recorded
  · simp at recorded
  rename_i available
  have vacant : old = ssa.verify.NONE := UScalar.eq_of_val_eq (by simpa using available)
  obtain ⟨inside, atOld⟩ := vidx_ok _ _ _ read
  have atValue : before.node.val[value.val]? = some ssa.verify.NONE := by
    simpa only [cast_usize, vacant] using
      (List.getElem?_eq_getElem inside).trans (congrArg some atOld.symm)
  rw [bind_eq_ok] at recorded
  obtain ⟨⟨oldNode, writeNode⟩, nodeSlot, recorded⟩ := recorded
  change Std.bind (alloc.vec.Vec.index_mut _ before.pos _) _ = _ at recorded
  rw [bind_eq_ok] at recorded
  obtain ⟨⟨_, writePos⟩, _, recorded⟩ := recorded
  obtain ⟨valid, _, rfl⟩ := vidx_mut_ok _ _ _ _ nodeSlot
  obtain rfl := congrArg Prod.snd (Result.ok_injective recorded)
  have fresh : ¬DefinitionRecorded before value := by
    intro ⟨prior, atPrior, nonempty⟩
    exact nonempty (Option.some.inj (atPrior.symm.trans atValue))
  refine ⟨fresh, by simp only [alloc.vec.Vec.set_val_eq, List.length_set], fun test => ?_⟩
  by_cases same : test = value
  · subst test
    have updated : (before.node.set (UScalar.cast .Usize value) node).val[value.val]? = some node := by
      simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set, cast_usize]
      rw [cast_usize] at valid
      simp [valid]
    exact ⟨fun _ => .inl rfl, fun _ => ⟨node, updated, notSentinel⟩⟩
  · have indices : value.val ≠ test.val := fun eq => same (UScalar.eq_of_val_eq eq.symm)
    simp only [DefinitionRecorded, alloc.vec.Vec.set_val_eq, List.getElem?_set, cast_usize,
      indices, ↓reduceIte, same, false_or]

private theorem set_defs_records_unique {before after : ssa.verify.Defs}
    {values : Slice ssa.ValId} {node : Std.U32} {pos : Std.I64}
    (recorded : ssa.verify.set_defs before values node pos = ok (true, after))
    (notSentinel : node ≠ ssa.verify.NONE) :
    values.val.Nodup ∧ after.node.val.length = before.node.val.length ∧
      (∀ value ∈ values.val, ¬DefinitionRecorded before value) ∧
      (∀ value, DefinitionRecorded after value ↔ value ∈ values.val ∨ DefinitionRecorded before value) := by
  let records (current : ssa.verify.Defs) (processed : List ssa.ValId) : Prop :=
    processed.Nodup ∧ current.node.val.length = before.node.val.length ∧ (∀ value ∈ processed, ¬DefinitionRecorded before value) ∧
    (∀ value, DefinitionRecorded current value ↔ value ∈ processed ∨ DefinitionRecorded before value)
  change records after values.val
  unfold ssa.verify.set_defs ssa.verify.set_defs_loop at recorded
  refine loop_success _
    (fun (s : ssa.verify.Defs × Bool × Std.Usize) =>
      s.2.1 = true → records s.1 (values.val.take s.2.2.val))
    (fun (s : Bool × ssa.verify.Defs) => s.1 = true → records s.2 values.val)
    ?_ ?_ _ _ (fun _ => by simp [records]) recorded rfl
  · rintro ⟨current, flag, index⟩ next prior step
    simp only [ssa.verify.set_defs_loop.body] at step
    change (if index < Slice.len values then _ else _) = _ at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨⟨after, valid⟩, stored, step⟩ := step
      change Std.bind (index + 1#usize) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨following, advanced, step⟩ := step
      simp at step
      subst next
      intro validAfter
      change valid = true at validAfter
      subst valid
      split at stored
      · rename_i wasValid
        rw [bind_eq_ok] at stored
        obtain ⟨value, read, stored⟩ := stored
        obtain ⟨atIndex, located⟩ := sidx_ok _ _ _ read
        rw [bind_eq_ok] at stored
        obtain ⟨⟨good, output⟩, written, stored⟩ := stored
        change ok (output, good) = ok (after, true) at stored
        simp at stored
        obtain ⟨rfl, rfl⟩ := stored
        obtain ⟨fresh, sameWidth, keeps⟩ := set_def_records_fresh written notSentinel
        obtain ⟨noRepeat, width, excludes, recordedBefore⟩ := prior wasValid
        have absent : value ∉ values.val.take index.val :=
          fun seen => fresh ((recordedBefore value).2 (.inl seen))
        have newForInitial : ¬DefinitionRecorded before value :=
          fun existsBefore => fresh ((recordedBefore value).2 (.inr existsBefore))
        have increments := add1_ok _ _ advanced
        change records _ (values.val.take following.val)
        rw [increments, List.take_succ_eq_append_getElem atIndex, ← located]
        refine ⟨?_, sameWidth.trans width, ?_, ?_⟩
        · refine List.nodup_append.mpr ⟨noRepeat, by simp, ?_⟩
          intro item insideHead other insideTail equal
          exact absent ((equal.trans (List.mem_singleton.mp insideTail)) ▸ insideHead)
        · intro item seen
          rcases List.mem_append.mp seen with earlier | added
          · exact excludes item earlier
          · have isNew : item = value := by simpa using added
            exact isNew ▸ newForInitial
        · intro item
          rw [keeps, recordedBefore, List.mem_append, List.mem_singleton]
          tauto
      · simp_all
    · simp at step
  · rintro ⟨current, flag, index⟩ output prior finalStep
    simp only [ssa.verify.set_defs_loop.body] at finalStep
    change (if index < Slice.len values then _ else _) = _ at finalStep
    split at finalStep
    · simp [bind_eq_ok] at finalStep
    · rename_i reached
      simp at finalStep
      subst output
      intro valid
      have finished : values.val.length ≤ index.val := by simpa using reached
      simpa only [List.take_of_length_le finished] using prior valid

private def AddedDefinitions (before after : ssa.verify.Defs) (values : List ssa.ValId) : Prop :=
  values.Nodup ∧ after.node.val.length = before.node.val.length ∧
    (∀ value ∈ values, ¬DefinitionRecorded before value) ∧
    ∀ value, DefinitionRecorded after value ↔ value ∈ values ∨ DefinitionRecorded before value

private theorem AddedDefinitions.nil (table : ssa.verify.Defs) : AddedDefinitions table table [] := by
  simp [AddedDefinitions]

private theorem AddedDefinitions.append {before middle after : ssa.verify.Defs}
    {left right : List ssa.ValId}
    (earlier : AddedDefinitions before middle left) (later : AddedDefinitions middle after right) :
    AddedDefinitions before after (left ++ right) := by
  rcases earlier with ⟨noRepeatEarlier, earlierWidth, freshEarlier, recordsEarlier⟩
  rcases later with ⟨noRepeatLater, laterWidth, freshLater, recordsLater⟩
  refine ⟨List.nodup_append.mpr ⟨noRepeatEarlier, noRepeatLater, ?_⟩,
    laterWidth.trans earlierWidth, ?_, ?_⟩
  · intro a inEarlier b inLater equal
    exact freshLater b inLater ((recordsEarlier b).mpr (.inl (equal ▸ inEarlier)))
  · intro value member
    rcases List.mem_append.mp member with earlier | later
    · exact freshEarlier value earlier
    · exact fun claimed => freshLater value later ((recordsEarlier value).mpr (.inr claimed))
  · intro value
    rw [recordsLater, recordsEarlier, List.mem_append]
    tauto

/-- Destination IDs in the order used by the CoreSSA verifier. -/
def verifierDestinations : ssa.SsaInstr → List ssa.ValId
  | .ConstSmall dst _ | .ConstAtom dst _ | .ConstNil dst | .ConstFloatBits dst _
  | .BoxI64 dst _ | .UnboxI64 dst _ _ | .Add dst _ _ _ | .Sub dst _ _ _
  | .Mul dst _ _ _ | .IntDiv dst _ _ _ | .IntRem dst _ _ _ | .CmpEq dst _ _ | .CmpLt dst _ _
  | .MakeTuple dst _ _ | .TupleGet dst _ _ | .MakeCons dst _ _ | .ConsHead dst _ | .ConsTail dst _
  | .CallBif dst _ _ _ _ | .CallApply dst _ _ _ _ | .Send dst _ _ _
  | .ConstLiteral dst _ | .MakeFun dst _ _ | .CallFun dst _ _ _ => [dst]
  | .RecvPeek dst received => [dst, received]
  | .CallDirect destinations _ _ _ | .Prim destinations _ _ _ => destinations.val
  | .RecvWait .. | .RecvRemove | .RedsCheck _ | .HeapCheck _ | .Line _ => []

private theorem extended_destination_ids {input output : alloc.vec.Vec ssa.ValId}
    (computed : alloc.vec.Vec.extend_from_slice ssa.ValId.Insts.CoreCloneClone
      (alloc.vec.Vec.new ssa.ValId) input.deref = ok output) :
    output.val = input.val := by
  unfold alloc.vec.Vec.extend_from_slice at computed
  split at computed
  · change Std.bind (List.clone _ _) _ = _ at computed
    rw [bind_eq_ok] at computed
    obtain ⟨cloned, copied, produced⟩ := computed
    have specification := List.clone_spec
      (clone := ssa.ValId.Insts.CoreCloneClone.clone)
      (l := input.deref.val) (fun _ _ => rfl)
    rw [copied] at specification
    have content := ((WP.spec_ok cloned).mp specification).1
    rw [← Result.ok_injective produced]
    simp [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, content, BeamcProofs.Ssa.deref_val]
  · simp at computed

theorem verifierDestinations_eq {instruction : ssa.SsaInstr} {values : alloc.vec.Vec ssa.ValId}
    (computed : ssa.verify.instr_defs instruction (alloc.vec.Vec.new ssa.ValId) = ok values) :
    verifierDestinations instruction = values.val := by
  cases instruction <;> simp only [verifierDestinations, ssa.verify.instr_defs] at computed ⊢
  all_goals try (rw [BeamcProofs.Ssa.push_ok _ _ _ computed]; rfl)
  all_goals try (rw [← Result.ok_injective computed]; rfl)
  all_goals try exact (extended_destination_ids computed).symm
  case RecvPeek =>
    rw [bind_eq_ok] at computed
    obtain ⟨_, earlier, later⟩ := computed
    rw [BeamcProofs.Ssa.push_ok _ _ _ later, BeamcProofs.Ssa.push_ok _ _ _ earlier]
    rfl

/-- All definition rows in verifier graph numbering exclude the unassigned sentinel. -/
def VerifierDefinitionNodesFit (f : ssa.SsaFunction) (g : ssa.verify.SegGraph) : Prop :=
  (∀ {row block start}, alloc.vec.Vec.index_usize f.blocks row = ok block →
    alloc.vec.Vec.index_usize g.base row = ok start → start ≠ ssa.verify.NONE) ∧
  (∀ {row column block instruction start segment node pos},
    alloc.vec.Vec.index_usize f.blocks row = ok block →
    alloc.vec.Vec.index_usize block.instrs column = ok instruction →
    alloc.vec.Vec.index_usize g.base row = ok start →
    ssa.verify.SegGraph.seg_of g row column = ok segment →
    BeamcProofs.Ssa.DefinitionPosition instruction column start segment node pos →
    node ≠ ssa.verify.NONE)

private theorem def_instr_records_unique {f : ssa.SsaFunction} {g : ssa.verify.SegGraph}
    {before after : ssa.verify.Defs} {row column : Std.Usize}
    {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    (bounds : VerifierDefinitionNodesFit f g)
    (atBlock : alloc.vec.Vec.index_usize f.blocks row = ok block)
    (atInstruction : alloc.vec.Vec.index_usize block.instrs column = ok instruction)
    (recorded : ssa.verify.def_instr f g before row column = ok (true, after)) :
    AddedDefinitions before after (verifierDestinations instruction) := by
  unfold ssa.verify.def_instr at recorded
  rw [bind_eq_ok] at recorded
  obtain ⟨actual, readBlock, recorded⟩ := recorded
  rw [alloc.vec.Vec.index_slice_index] at readBlock
  obtain rfl := Result.ok_injective (atBlock.symm.trans readBlock)
  rw [bind_eq_ok] at recorded
  obtain ⟨actual, readInstruction, recorded⟩ := recorded
  rw [alloc.vec.Vec.index_slice_index] at readInstruction
  obtain rfl := Result.ok_injective (atInstruction.symm.trans readInstruction)
  rw [bind_eq_ok] at recorded
  obtain ⟨defs, computed, recorded⟩ := recorded
  rw [bind_eq_ok] at recorded
  obtain ⟨segment, hasSegment, recorded⟩ := recorded
  rw [bind_eq_ok] at recorded
  obtain ⟨actual, readInstruction, recorded⟩ := recorded
  rw [alloc.vec.Vec.index_slice_index] at readInstruction
  obtain rfl := Result.ok_injective (atInstruction.symm.trans readInstruction)
  rw [bind_eq_ok] at recorded
  obtain ⟨failure, exits, recorded⟩ := recorded
  rw [verifierDestinations_eq computed]
  cases failure with
  | none =>
    change Std.bind (alloc.vec.Vec.index _ g.base row) _ = _ at recorded
    rw [alloc.vec.Vec.index_slice_index, bind_eq_ok] at recorded
    obtain ⟨start, atStart, recorded⟩ := recorded
    rw [bind_eq_ok] at recorded
    obtain ⟨node, numbered, recorded⟩ := recorded
    simp only [lift, bind_ok] at recorded
    have regular := bounds.2 atBlock atInstruction atStart hasSegment (.inl ⟨exits, numbered, rfl⟩)
    simpa only [AddedDefinitions, BeamcProofs.Ssa.deref_val] using set_defs_records_unique recorded regular
  | some target =>
    change Std.bind (alloc.vec.Vec.index _ g.base row) _ = _ at recorded
    rw [alloc.vec.Vec.index_slice_index, bind_eq_ok] at recorded
    obtain ⟨start, atStart, recorded⟩ := recorded
    rw [bind_eq_ok] at recorded
    obtain ⟨current, numbered, recorded⟩ := recorded
    rw [bind_eq_ok] at recorded
    obtain ⟨node, next, recorded⟩ := recorded
    have regular := bounds.2 atBlock atInstruction atStart hasSegment
      (.inr ⟨target, current, exits, numbered, next, rfl⟩)
    simpa only [AddedDefinitions, BeamcProofs.Ssa.deref_val] using set_defs_records_unique recorded regular

/-- The block parameters followed by all instruction destinations in verifier order. -/
def verifierBlockDefinitions (block : ssa.SsaBlock) : List ssa.ValId :=
  block.params.val ++ block.instrs.val.flatMap verifierDestinations

private theorem def_block_records_unique {f : ssa.SsaFunction} {g : ssa.verify.SegGraph}
    {before after : ssa.verify.Defs} {row : Std.Usize} {block : ssa.SsaBlock}
    (bounds : VerifierDefinitionNodesFit f g)
    (atBlock : alloc.vec.Vec.index_usize f.blocks row = ok block)
    (recorded : ssa.verify.def_block f g before row = ok (true, after)) :
    AddedDefinitions before after (verifierBlockDefinitions block) := by
  unfold ssa.verify.def_block at recorded
  rw [bind_eq_ok] at recorded
  obtain ⟨checkedBlock, read, recorded⟩ := recorded
  rw [alloc.vec.Vec.index_slice_index] at read
  obtain rfl := Result.ok_injective (atBlock.symm.trans read)
  change Std.bind (alloc.vec.Vec.index _ g.base row) _ = _ at recorded
  rw [alloc.vec.Vec.index_slice_index, bind_eq_ok] at recorded
  obtain ⟨start, atStart, recorded⟩ := recorded
  rw [bind_eq_ok] at recorded
  obtain ⟨⟨validParams, params⟩, paramsRecorded, recorded⟩ := recorded
  have initial : validParams = true → AddedDefinitions before params block.params.val := by
    intro valid
    subst validParams
    simpa only [AddedDefinitions, BeamcProofs.Ssa.deref_val] using
      set_defs_records_unique paramsRecorded (bounds.1 atBlock atStart)
  unfold ssa.verify.def_block_loop at recorded
  refine loop_success _
    (fun (s : ssa.verify.Defs × Bool × Std.Usize) => s.2.1 = true →
      AddedDefinitions before s.1 (block.params.val ++
        (block.instrs.val.take s.2.2.val).flatMap verifierDestinations))
    (fun (s : Bool × ssa.verify.Defs) => s.1 = true →
      AddedDefinitions before s.2 (verifierBlockDefinitions block))
    ?_ ?_ _ _ (fun valid => by simpa using initial valid) recorded rfl
  · rintro ⟨current, flag, column⟩ next prior step
    simp only [ssa.verify.def_block_loop.body] at step
    rw [bind_eq_ok] at step
    obtain ⟨reading, rowRead, step⟩ := step
    rw [alloc.vec.Vec.index_slice_index] at rowRead
    obtain rfl := Result.ok_injective (atBlock.symm.trans rowRead)
    change (if column < alloc.vec.Vec.len block.instrs then _ else _) = _ at step
    split at step
    · rename_i inside
      rw [bind_eq_ok] at step
      obtain ⟨⟨after, valid⟩, recorded, step⟩ := step
      change Std.bind (column + 1#usize) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨following, advanced, step⟩ := step
      simp at step
      subst next
      intro validAfter
      change valid = true at validAfter
      subst valid
      split at recorded
      · rename_i wasValid
        rw [bind_eq_ok] at recorded
        obtain ⟨⟨good, output⟩, write, recorded⟩ := recorded
        change ok (output, good) = ok (after, true) at recorded
        simp at recorded
        obtain ⟨rfl, rfl⟩ := recorded
        have inBlock : column.val < block.instrs.val.length := by simpa using inside
        have instructionRead : alloc.vec.Vec.index_usize block.instrs column = ok block.instrs.val[column.val] := by
          simp [alloc.vec.Vec.index_usize, List.getElem?_eq_getElem inBlock]
        change ssa.verify.def_instr f g current row column = _ at write
        have added := def_instr_records_unique bounds atBlock instructionRead write
        change AddedDefinitions before _ (block.params.val ++
          (block.instrs.val.take following.val).flatMap verifierDestinations)
        rw [add1_ok _ _ advanced, List.take_succ_eq_append_getElem inBlock, List.flatMap_append,
          ← List.append_assoc]
        simpa using (prior wasValid).append added
      · simp_all
    · simp at step
  · rintro ⟨current, flag, column⟩ output prior finalStep
    simp only [ssa.verify.def_block_loop.body] at finalStep
    rw [bind_eq_ok] at finalStep
    obtain ⟨reading, rowRead, finalStep⟩ := finalStep
    rw [alloc.vec.Vec.index_slice_index] at rowRead
    obtain rfl := Result.ok_injective (atBlock.symm.trans rowRead)
    change (if column < alloc.vec.Vec.len block.instrs then _ else _) = _ at finalStep
    split at finalStep
    · simp [bind_eq_ok] at finalStep
    · rename_i reached
      simp at finalStep
      subst output
      intro valid
      have finished : block.instrs.val.length ≤ column.val := by simpa using reached
      simpa only [verifierBlockDefinitions, List.take_of_length_le finished] using prior valid

/-- Acceptance by the actual definition collector gives duplicate-free, in-range
IDs for every block parameter and instruction destination. -/
theorem collect_defs_layout {f : ssa.SsaFunction} {g : ssa.verify.SegGraph}
    {definitions : ssa.verify.Defs} (bounds : VerifierDefinitionNodesFit f g)
    (collected : ssa.verify.collect_defs f g = ok (some definitions)) :
    (f.blocks.val.flatMap verifierBlockDefinitions).Nodup ∧
      ∀ value ∈ f.blocks.val.flatMap verifierBlockDefinitions, value.val < f.val_types.val.length := by
  unfold ssa.verify.collect_defs at collected
  change Std.bind (alloc.vec.Vec.resize _ _ _ _) _ = _ at collected
  rw [bind_eq_ok] at collected
  obtain ⟨node, allocated, collected⟩ := collected
  rw [bind_eq_ok] at collected
  obtain ⟨pos, _, collected⟩ := collected
  rw [bind_eq_ok] at collected
  obtain ⟨⟨result, valid⟩, scanned, collected⟩ := collected
  cases valid
  · simp at collected
  have equal : result = definitions := by simpa using collected
  subst result
  let initial : ssa.verify.Defs := { node, pos }
  have initialWidth : initial.node.val.length = f.val_types.val.length := by
    have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32)
      f.val_types.len ssa.verify.NONE rfl
    rw [allocated] at spec
    simpa using congrArg List.length ((WP.spec_ok node).mp spec)
  suffices matched : AddedDefinitions initial definitions
      (f.blocks.val.flatMap verifierBlockDefinitions) by
    refine ⟨matched.1, fun value member => ?_⟩
    obtain ⟨_, read, _⟩ := (matched.2.2.2 value).mpr (.inl member)
    have within := (List.getElem?_eq_some_iff.mp read).1
    rwa [matched.2.1, initialWidth] at within
  unfold ssa.verify.collect_defs_loop at scanned
  refine loop_success _
    (fun (s : ssa.verify.Defs × Bool × Std.Usize) => s.2.1 = true →
      AddedDefinitions initial s.1 ((f.blocks.val.take s.2.2.val).flatMap verifierBlockDefinitions))
    (fun (s : ssa.verify.Defs × Bool) => s.2 = true →
      AddedDefinitions initial s.1 (f.blocks.val.flatMap verifierBlockDefinitions))
    ?_ ?_ _ _ (fun _ => by simpa using AddedDefinitions.nil initial) scanned rfl
  · rintro ⟨current, flag, row⟩ next prior step
    simp only [ssa.verify.collect_defs_loop.body] at step
    change (if row < alloc.vec.Vec.len f.blocks then _ else _) = _ at step
    split at step
    · rename_i inside
      rw [bind_eq_ok] at step
      obtain ⟨⟨after, valid⟩, recorded, step⟩ := step
      change Std.bind (row + 1#usize) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨following, advanced, step⟩ := step
      simp at step
      subst next
      intro validAfter
      change valid = true at validAfter
      subst valid
      split at recorded
      · rename_i wasValid
        rw [bind_eq_ok] at recorded
        obtain ⟨⟨good, output⟩, write, recorded⟩ := recorded
        change ok (output, good) = ok (after, true) at recorded
        simp at recorded
        obtain ⟨rfl, rfl⟩ := recorded
        have inFunction : row.val < f.blocks.val.length := by simpa using inside
        have blockRead : alloc.vec.Vec.index_usize f.blocks row = ok f.blocks.val[row.val] := by
          simp [alloc.vec.Vec.index_usize, List.getElem?_eq_getElem inFunction]
        change ssa.verify.def_block f g current row = _ at write
        have added := def_block_records_unique bounds blockRead write
        change AddedDefinitions initial _ ((f.blocks.val.take following.val).flatMap verifierBlockDefinitions)
        rw [add1_ok _ _ advanced, List.take_succ_eq_append_getElem inFunction, List.flatMap_append]
        simpa using (prior wasValid).append added
      · simp_all
    · simp at step
  · rintro ⟨current, flag, row⟩ output prior finalStep
    simp only [ssa.verify.collect_defs_loop.body] at finalStep
    change (if row < alloc.vec.Vec.len f.blocks then _ else _) = _ at finalStep
    split at finalStep
    · simp [bind_eq_ok] at finalStep
    · rename_i finished
      simp at finalStep
      subst output
      intro valid
      have allRows : f.blocks.val.length ≤ row.val := by simpa using finished
      simpa only [List.take_of_length_le allRows] using prior valid

theorem collect_defs_unique {f : ssa.SsaFunction} {g : ssa.verify.SegGraph}
    {definitions : ssa.verify.Defs} (bounds : VerifierDefinitionNodesFit f g)
    (collected : ssa.verify.collect_defs f g = ok (some definitions)) :
    (f.blocks.val.flatMap verifierBlockDefinitions).Nodup :=
  (collect_defs_layout bounds collected).1

end BeamcProofs.Opt.FullPassSound.Gvn
