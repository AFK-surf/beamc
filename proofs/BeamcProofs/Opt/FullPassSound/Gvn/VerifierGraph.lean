import BeamcProofs.Ssa.VerifyDom
import BeamcProofs.Opt.FullPassSound.Gvn.Segments
import BeamcProofs.Opt.FullPassSound.Gvn.VerifierDefinitions

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize edgeOf instr_edge_eq push_ok vidx_ok)

private theorem verifier_local_numbering {blocks : alloc.vec.Vec ssa.SsaBlock}
    {b : Std.Usize} {block : ssa.SsaBlock}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) blocks b = ok block)
    (tags : alloc.vec.Vec Std.U32) (seed : Std.U32) (cursor : Std.Usize) :
    ssa.verify.build_segments_loop1_loop0 blocks b tags seed cursor =
      opt.cfg.build_seg_loop1_loop0 tags block seed cursor := by
  unfold ssa.verify.build_segments_loop1_loop0 opt.cfg.build_seg_loop1_loop0
  congr 1
  funext state
  rcases state with ⟨values, number, index⟩
  unfold ssa.verify.build_segments_loop1_loop0.body opt.cfg.build_seg_loop1_loop0.body
  rw [read]
  simp only [bind_ok]
  split
  · congr 1
    funext pushed
    congr 1
    funext instruction
    rw [show opt.ir.instr_side_exit instruction = ok (edgeOf instruction) by cases instruction <;> rfl]
    unfold ssa.verify.edge_count
    rw [instr_edge_eq]
    cases edgeOf instruction with
    | none =>
      have zero : UScalar.cast_fromBool .U32 false = 0#u32 := by
        apply UScalar.eq_of_val_eq
        simp [UScalar.cast_fromBool]; decide
      simp [bind_ok, lift, core.option.Option.is_some, zero]
    | some target =>
      have one : UScalar.cast_fromBool .U32 true = 1#u32 := by
        apply UScalar.eq_of_val_eq
        simp [UScalar.cast_fromBool]; decide
      simp [bind_ok, lift, core.option.Option.is_some, one]
  · rfl

private def relativeSegmentTags : List ssa.SsaBlock → List Nat :=
  List.flatMap (fun block => segmentNumbers 0 block.instrs.val)

private theorem local_tags_length (start : Nat) (instructions : List ssa.SsaInstr) :
    (segmentNumbers start instructions).length = instructions.length := by
  induction instructions generalizing start with
  | nil => rfl
  | cons first rest ih => simp [segmentNumbers, ih]

private theorem numeric_advance {left right sum : Std.U32} (adds : left + right = ok sum) :
    sum.val = left.val + right.val := by
  have info := UScalar.add_equiv left right
  rw [adds] at info
  simp at info
  exact info.2.1

private theorem verifier_number_blocks {blocks : alloc.vec.Vec ssa.SsaBlock}
    {starts offsets tags outStarts outOffsets outTags : alloc.vec.Vec Std.U32}
    {row : Std.Usize} {seed total : Std.U32}
    (numbered : ssa.verify.build_segments_loop1 blocks blocks.len starts offsets row tags seed =
      ok (outStarts, outOffsets, outTags, total)) :
    outStarts.val.map UScalar.val =
      starts.val.map UScalar.val ++ (numberBlocks seed.val (blocks.val.drop row.val)).1 ∧
    outTags.val.map UScalar.val =
      tags.val.map UScalar.val ++ relativeSegmentTags (blocks.val.drop row.val) ∧
    total.val = (numberBlocks seed.val (blocks.val.drop row.val)).2.2 ∧
    outOffsets.val.map UScalar.val ++ [outTags.val.length % 2 ^ 32] =
      offsets.val.map UScalar.val ++ instructionOffsets tags.val.length (blocks.val.drop row.val) := by
  let finish := (numberBlocks seed.val (blocks.val.drop row.val)).2.2
  let expectedStarts := starts.val.map UScalar.val ++ (numberBlocks seed.val (blocks.val.drop row.val)).1
  let expectedTags := tags.val.map UScalar.val ++ relativeSegmentTags (blocks.val.drop row.val)
  let expectedOffsets := offsets.val.map UScalar.val ++ instructionOffsets tags.val.length (blocks.val.drop row.val)
  unfold ssa.verify.build_segments_loop1 at numbered
  refine Extracted.loop_partial _
    (fun (entries, positions, cursor, numbers, next) =>
      entries.val.map UScalar.val ++ (numberBlocks next.val (blocks.val.drop cursor.val)).1 = expectedStarts ∧
      numbers.val.map UScalar.val ++ relativeSegmentTags (blocks.val.drop cursor.val) = expectedTags ∧
      (numberBlocks next.val (blocks.val.drop cursor.val)).2.2 = finish ∧
      positions.val.map UScalar.val ++ instructionOffsets numbers.val.length
        (blocks.val.drop cursor.val) = expectedOffsets)
    (fun (entries, positions, numbers, next) =>
      entries.val.map UScalar.val = expectedStarts ∧ numbers.val.map UScalar.val = expectedTags ∧
      next.val = finish ∧ positions.val.map UScalar.val ++ [numbers.val.length % 2 ^ 32] = expectedOffsets)
    ?_ _ ⟨rfl, rfl, rfl, rfl⟩ _ numbered
  rintro ⟨entries, positions, cursor, numbers, segment⟩ ⟨startAt, tagsAt, count, offsetsAt⟩
  constructor
  · intro result finished
    simp only [ssa.verify.build_segments_loop1.body] at finished
    split at finished
    · simp [bind_eq_ok, lift, bind_ok] at finished
    · rename_i outside
      cases Result.ok_injective finished
      have exhausted : blocks.val.length ≤ cursor.val := Nat.le_of_not_gt (by simpa using outside)
      exact ⟨by simpa [List.drop_eq_nil_of_le exhausted, numberBlocks] using startAt,
        by simpa [List.drop_eq_nil_of_le exhausted, relativeSegmentTags] using tagsAt,
        by simpa [List.drop_eq_nil_of_le exhausted, numberBlocks] using count,
        by simpa [List.drop_eq_nil_of_le exhausted, instructionOffsets] using offsetsAt⟩
  · rintro ⟨nextEntries, nextPositions, following, nextNumbers, nextSegment⟩ step
    simp only [ssa.verify.build_segments_loop1.body] at step
    split at step
    · simp only [bind_eq_ok, lift, bind_ok] at step
      obtain ⟨pushed, addsStart, withOffset, addsOffset, ⟨marked, localCount⟩, markedBy, step⟩ := step
      change (do
        let size ← localCount + 1#u32
        let total ← segment + size
        let cursor ← cursor + 1#usize
        ok (cont (pushed, withOffset, cursor, marked, total))) =
        ok (cont (nextEntries, nextPositions, following, nextNumbers, nextSegment)) at step
      rw [bind_eq_ok] at step
      obtain ⟨size, counted, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨total, added, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨later, advanced, step⟩ := step
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
        Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      rename_i inside
      have atRow : cursor.val < blocks.val.length := by simpa using inside
      let block := blocks.val[cursor.val]
      have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
          blocks cursor = ok block := by
        rw [alloc.vec.Vec.index_slice_index]
        simp [alloc.vec.Vec.index_usize, block, List.getElem?_eq_getElem atRow]
      rw [verifier_local_numbering read] at markedBy
      obtain ⟨positionsCorrect, countCorrect⟩ := production_block_segments markedBy
      have pushedTags : nextNumbers.val.map UScalar.val =
          numbers.val.map UScalar.val ++ segmentNumbers 0 block.instrs.val := by
        simpa using positionsCorrect
      have blockCount : localCount.val = sideExitCount block.instrs.val := by simpa using countCorrect
      have nextAt : nextSegment.val = segment.val + sideExitCount block.instrs.val + 1 := by
        rw [numeric_advance added, numeric_advance counted, blockCount]
        simp [Nat.add_assoc]
      have nextLength : nextNumbers.val.length = numbers.val.length + block.instrs.val.length := by
        simpa only [List.length_map, List.length_append, local_tags_length] using congrArg List.length pushedTags
      have nextOffset : (UScalar.cast .U32 numbers.len).val = numbers.val.length % 2 ^ 32 := by
        simp [UScalar.cast_val_eq]
      change entries.val.map UScalar.val ++ (numberBlocks segment.val (blocks.val.drop cursor.val)).1 =
        expectedStarts at startAt
      change numbers.val.map UScalar.val ++ relativeSegmentTags (blocks.val.drop cursor.val) =
        expectedTags at tagsAt
      change (numberBlocks segment.val (blocks.val.drop cursor.val)).2.2 = finish at count
      change positions.val.map UScalar.val ++ instructionOffsets numbers.val.length
        (blocks.val.drop cursor.val) = expectedOffsets at offsetsAt
      rw [List.drop_eq_getElem_cons atRow] at startAt tagsAt count offsetsAt
      change pushed.val.map UScalar.val ++ (numberBlocks nextSegment.val (blocks.val.drop following.val)).1 =
        expectedStarts ∧ nextNumbers.val.map UScalar.val ++ relativeSegmentTags (blocks.val.drop following.val) =
        expectedTags ∧ (numberBlocks nextSegment.val (blocks.val.drop following.val)).2.2 = finish ∧
        nextPositions.val.map UScalar.val ++ instructionOffsets nextNumbers.val.length
          (blocks.val.drop following.val) = expectedOffsets
      rw [push_ok _ _ _ addsStart, List.map_append, List.map_singleton, pushedTags,
        add1_ok _ _ advanced, nextAt, List.append_assoc, List.singleton_append, List.append_assoc]
      refine ⟨startAt, tagsAt, count, ?_⟩
      rw [push_ok _ _ _ addsOffset, List.map_append, List.map_singleton, nextOffset,
        nextLength, List.append_assoc, List.singleton_append]
      exact offsetsAt
    · simp at step

/-- The verifier stores the same block starts as production GVN and
represents instruction segments by block-local offsets. -/
private theorem verifier_graph_numbering {f : ssa.SsaFunction} {graph : ssa.verify.SegGraph}
    (built : ssa.verify.build_segments f = ok graph) :
    graph.base.val.map UScalar.val = (numberBlocks 0 f.blocks.val).1 ∧
      graph.ibase.val.map UScalar.val = instructionOffsets 0 f.blocks.val ∧
      graph.seg.val.map UScalar.val = relativeSegmentTags f.blocks.val ∧
      segmentCount f.blocks.val < 2 ^ 32 := by
  simp only [ssa.verify.build_segments, bind_eq_ok, lift, bind_ok] at built
  obtain ⟨_, _, _, _, ⟨starts, positions, numbers, total⟩, numbered, built⟩ := built
  change Std.bind (alloc.vec.Vec.push positions (UScalar.cast .U32 numbers.len)) _ = _ at built
  simp only [bind_eq_ok] at built
  obtain ⟨lastPositions, appended, _, _, ⟨successorStarts, successors⟩, _, built⟩ := built
  change Std.bind (alloc.vec.Vec.push successorStarts (UScalar.cast .U32 successors.len)) _ = _ at built
  simp only [bind_eq_ok] at built
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, graphAt⟩ := built
  cases Result.ok_injective graphAt
  obtain ⟨startsAt, numbersAt, totalAt, positionsAt⟩ := verifier_number_blocks numbered
  have lastOffset : (UScalar.cast .U32 numbers.len).val = numbers.val.length % 2 ^ 32 := by
    simp [UScalar.cast_val_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.val,
      Slice.from_val, alloc.vec.Vec.from] using startsAt
  · rw [push_ok _ _ _ appended, List.map_append, List.map_singleton, lastOffset]
    simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.val,
      Slice.from_val, alloc.vec.Vec.from] using positionsAt
  · simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.val,
      Slice.from_val, alloc.vec.Vec.from] using numbersAt
  · rw [numberBlocks_total] at totalAt
    simp at totalAt
    have inRange : total.val < 2 ^ 32 := total.bv.isLt
    omega

private theorem verifier_slot_value {table : alloc.vec.Vec Std.U32} {index : Std.Usize}
    {value : Std.U32} (read : alloc.vec.Vec.index_usize table index = ok value) :
    (table.val.map UScalar.val)[index.val]? = some value.val := by
  obtain ⟨inside, atSlot⟩ :=
    vidx_ok _ _ _ ((alloc.vec.Vec.index_slice_index _ _).trans read)
  simp [List.getElem?_map, List.getElem?_eq_getElem inside, ← atSlot]

private theorem verifier_block_layout {blocks : alloc.vec.Vec ssa.SsaBlock} {row : Std.Usize}
    {block : ssa.SsaBlock} (read : alloc.vec.Vec.index_usize blocks row = ok block) :
    ∃ earlier later, blocks.val = earlier ++ block :: later ∧ earlier.length = row.val := by
  obtain ⟨inside, atBlock⟩ := vidx_ok _ _ _ ((alloc.vec.Vec.index_slice_index _ _).trans read)
  refine ⟨blocks.val.take row.val, blocks.val.drop (row.val + 1), ?_, by simp [Nat.min_eq_left (Nat.le_of_lt inside)]⟩
  rw [atBlock, ← List.drop_eq_getElem_cons inside, List.take_append_drop]

private theorem verifier_block_base (seed : Nat) (earlier later : List ssa.SsaBlock) (block : ssa.SsaBlock) :
    (numberBlocks seed (earlier ++ block :: later)).1[earlier.length]? =
      some (seed + segmentCount earlier) := by
  induction earlier generalizing seed with
  | nil => simp [numberBlocks, segmentCount]
  | cons first rest ih =>
    simpa [numberBlocks, segmentCount, Nat.add_assoc] using
      ih (seed + sideExitCount first.instrs.val + 1)

private theorem verifier_flat_offset (seed : Nat) (earlier later : List ssa.SsaBlock) (block : ssa.SsaBlock) :
    (instructionOffsets seed (earlier ++ block :: later))[earlier.length]? =
      some ((seed + instructionCount earlier) % 2 ^ 32) := by
  induction earlier generalizing seed with
  | nil => simp [instructionOffsets, instructionCount]
  | cons first rest ih =>
    simpa [instructionOffsets, instructionCount, Nat.add_assoc] using
      ih (seed + first.instrs.val.length)

private theorem verifier_relative_tag (earlier later : List ssa.SsaBlock) (block : ssa.SsaBlock)
    (pos : Nat) (inside : pos < block.instrs.val.length) :
    (relativeSegmentTags (earlier ++ block :: later))[instructionCount earlier + pos]? =
      some (sideExitCount (block.instrs.val.take pos)) := by
  induction earlier with
  | nil =>
    simp only [List.nil_append, instructionCount, List.map_nil, List.sum_nil, Nat.zero_add,
      relativeSegmentTags, List.flatMap_cons]
    rw [List.getElem?_append_left (by simpa [local_tags_length] using inside), segmentNumbers_get inside]
    simp
  | cons first rest ih =>
    simp only [List.cons_append, relativeSegmentTags, List.flatMap_cons,
      instructionCount, List.map_cons, List.sum_cons]
    rw [List.getElem?_append_right (by simp [local_tags_length]; omega), local_tags_length]
    have index : first.instrs.val.length + instructionCount rest + pos -
        first.instrs.val.length = instructionCount rest + pos := by omega
    change (relativeSegmentTags (rest ++ block :: later))[first.instrs.val.length +
      instructionCount rest + pos - first.instrs.val.length]? = _
    rw [index, ih]

/-- Translate the verifier's relative position to the source's instruction
segment number without assuming any correspondence of dominator trees. -/
theorem verifier_instruction_segment {f : ssa.SsaFunction} {graph : ssa.verify.SegGraph}
    {row column : Std.Usize} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {start tag : Std.U32}
    (built : ssa.verify.build_segments f = ok graph)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (atBlock : alloc.vec.Vec.index_usize f.blocks row = ok block)
    (atInstruction : alloc.vec.Vec.index_usize block.instrs column = ok instruction)
    (atStart : alloc.vec.Vec.index_usize graph.base row = ok start)
    (tagged : graph.seg_of row column = ok tag) :
    start.val = segmentCount (f.blocks.val.take row.val) ∧
      tag.val = sideExitCount (block.instrs.val.take column.val) := by
  obtain ⟨bases, offsets, tags, _⟩ := verifier_graph_numbering built
  obtain ⟨earlier, later, splitBlocks, rowAt⟩ := verifier_block_layout atBlock
  obtain ⟨inside, _⟩ :=
    vidx_ok _ _ _ ((alloc.vec.Vec.index_slice_index _ _).trans atInstruction)
  have startAt := verifier_slot_value atStart
  rw [bases, splitBlocks, ← rowAt, verifier_block_base, Nat.zero_add] at startAt
  have earlierBlocks : (f.blocks.val.take row.val) = earlier := by
    rw [splitBlocks, ← rowAt, List.take_left]
  refine ⟨by rw [earlierBlocks]; exact (Option.some.inj startAt).symm, ?_⟩
  simp only [ssa.verify.SegGraph.seg_of, bind_eq_ok, lift, bind_ok] at tagged
  obtain ⟨offset, offsetRead, absolute, adds, tagged⟩ := tagged
  rw [alloc.vec.Vec.index_slice_index] at offsetRead tagged
  have lowAt := verifier_slot_value offsetRead
  rw [offsets, splitBlocks, ← rowAt, verifier_flat_offset, Nat.zero_add] at lowAt
  have bound : instructionCount earlier < 2 ^ 32 := by
    rw [splitBlocks] at fits
    simp only [instructionCount, List.map_append, List.sum_append] at fits ⊢
    omega
  have offsetValue : offset.val = instructionCount earlier := by
    rw [Nat.mod_eq_of_lt bound] at lowAt
    exact (Option.some.inj lowAt).symm
  have absoluteAt : absolute.val = instructionCount earlier + column.val := by
    have sum := UScalar.add_equiv (UScalar.cast .Usize offset) column
    rw [adds] at sum
    simp at sum
    rw [sum.2.1, offsetValue]
  have tagAt := verifier_slot_value tagged
  rw [tags, absoluteAt, splitBlocks, verifier_relative_tag earlier later block _ inside] at tagAt
  exact (Option.some.inj tagAt).symm

private theorem verifier_block_segment_bound {f : ssa.SsaFunction} {graph : ssa.verify.SegGraph}
    {row : Std.Usize} {block : ssa.SsaBlock} {start : Std.U32}
    (built : ssa.verify.build_segments f = ok graph)
    (atBlock : alloc.vec.Vec.index_usize f.blocks row = ok block)
    (atStart : alloc.vec.Vec.index_usize graph.base row = ok start) :
    start.val + sideExitCount block.instrs.val < segmentCount f.blocks.val := by
  obtain ⟨bases, _, _, _⟩ := verifier_graph_numbering built
  obtain ⟨earlier, later, splitBlocks, rowAt⟩ := verifier_block_layout atBlock
  have startAt := verifier_slot_value atStart
  rw [bases, splitBlocks, ← rowAt, verifier_block_base, Nat.zero_add] at startAt
  rw [← Option.some.inj startAt, splitBlocks]
  simp [segmentCount, List.sum_append]
  omega

private theorem exit_prefix_le (instructions : List ssa.SsaInstr) (count : Nat) :
    sideExitCount (instructions.take count) ≤ sideExitCount instructions := by
  unfold sideExitCount
  exact ((List.take_sublist count instructions).filter _).length_le

/-- The exact verifier numbering reserves the sentinel for unassigned rows. -/
theorem verifier_definition_nodes_fit {f : ssa.SsaFunction} {graph : ssa.verify.SegGraph}
    (built : ssa.verify.build_segments f = ok graph)
    (fits : instructionCount f.blocks.val < 2 ^ 32) :
    VerifierDefinitionNodesFit f graph := by
  obtain ⟨_, _, _, totalFits⟩ := verifier_graph_numbering built
  have sentinel : ssa.verify.NONE.val = 2 ^ 32 - 1 := by
    simp [BeamcProofs.Ssa.none_val, U32.max, U32.numBits]
  constructor
  · intro row block start atBlock atStart
    have within := verifier_block_segment_bound built atBlock atStart
    intro reserved
    rw [reserved, sentinel] at within
    omega
  · intro row column block instruction start segment node pos atBlock atInstruction atStart atTag position
    have within := verifier_block_segment_bound built atBlock atStart
    obtain ⟨_, tag⟩ := verifier_instruction_segment built fits atBlock atInstruction atStart atTag
    obtain ⟨inside, found⟩ :=
      vidx_ok _ _ _ ((alloc.vec.Vec.index_slice_index _ _).trans atInstruction)
    have nodeBeforeEnd : node.val ≤ start.val + sideExitCount block.instrs.val := by
      rcases position with ⟨_, numbered, _⟩ | ⟨target, current, edge, numbered, advanced, _⟩
      · rw [numeric_advance numbered, tag]
        exact Nat.add_le_add_left (exit_prefix_le _ _) _
      · have edgeCounted : sideExitCount (block.instrs.val.take (column.val + 1)) =
            sideExitCount (block.instrs.val.take column.val) + 1 := by
          rw [List.take_succ_eq_append_getElem inside, ← found]
          have side : edgeOf instruction = some target :=
            Result.ok_injective ((instr_edge_eq instruction).symm.trans edge)
          simp [sideExitCount, List.filter_append, side]
        have count := exit_prefix_le block.instrs.val (column.val + 1)
        rw [edgeCounted] at count
        rw [numeric_advance advanced, numeric_advance numbered, tag]
        simp only [UScalar.ofNatCore_val_eq]
        omega
    intro reserved
    rw [reserved, sentinel] at nodeBeforeEnd
    omega

/-- Successful verification guarantees a unique definition for each SSA value. -/
theorem verified_unique_destinations {f : ssa.SsaFunction}
    (accepted : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32) :
    (f.blocks.val.flatMap verifierBlockDefinitions).Nodup := by
  obtain ⟨graph, definitions, _, _, _, _, built, collected, _⟩ :=
    BeamcProofs.Ssa.verify_dom_checks f accepted
  exact collect_defs_unique (verifier_definition_nodes_fit built fits) collected

private theorem verifierStartsSize (seed : Nat) (blocks : List ssa.SsaBlock) :
    (numberBlocks seed blocks).1.length = blocks.length := by
  induction blocks generalizing seed with
  | nil => rfl
  | cons first rest ih => simp [numberBlocks, ih]

theorem verifier_block_starts_size {f : ssa.SsaFunction} {graph : ssa.verify.SegGraph}
    (built : ssa.verify.build_segments f = ok graph) :
    graph.base.val.length = f.blocks.val.length := by
  have starts := (verifier_graph_numbering built).1
  simpa only [List.length_map, verifierStartsSize] using congrArg List.length starts

/-- The verifier's block lookup uses the count of segments in earlier blocks. -/
theorem verifier_block_segment {f : ssa.SsaFunction} {graph : ssa.verify.SegGraph}
    {before after : List ssa.SsaBlock} {block : ssa.SsaBlock}
    (built : ssa.verify.build_segments f = ok graph)
    (layout : f.blocks.val = before ++ block :: after) :
    (graph.base.val.map UScalar.val)[before.length]? = some (segmentCount before) := by
  rw [(verifier_graph_numbering built).1, layout, verifier_block_base, Nat.zero_add]

end BeamcProofs.Opt.FullPassSound.Gvn
