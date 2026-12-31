import BeamcProofs.Opt.Extracted.Dce

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok edgeOf push_ok vidx_ok)

/-- A segment ends just after each instruction with a failure edge. -/
def segmentNumbers (number : Nat) : List ssa.SsaInstr → List Nat
  | [] => []
  | i :: tail => number :: segmentNumbers (number + (edgeOf i).isSome.toNat) tail

/-- The number of instructions that split their block's segment. -/
def sideExitCount (code : List ssa.SsaInstr) : Nat :=
  (code.filter (fun i => (edgeOf i).isSome)).length

private theorem production_edge_count (instruction : ssa.SsaInstr) :
    ssa.verify.edge_count instruction = ok (UScalar.cast_fromBool .U32 (edgeOf instruction).isSome) := by
  unfold ssa.verify.edge_count
  rw [BeamcProofs.Ssa.instr_edge_eq]
  simp only [bind_ok]
  cases edgeOf instruction <;> rfl

private theorem production_segment_increment {before after : Std.U32} {branch : Option ssa.BlockId}
    (step : before + UScalar.cast_fromBool .U32 branch.isSome = ok after) :
    after.val = before.val + branch.isSome.toNat := by
  have result := UScalar.add_equiv before (UScalar.cast_fromBool .U32 branch.isSome)
  rw [step] at result
  simp at result
  cases branch <;> simpa [UScalar.cast_fromBool] using result.2.1

/-- The segment graph built by `ssa.verify.build_segments` assigns each instruction
the count of prior failure edges in its block plus the starting segment. -/
theorem production_block_segments {blocks : alloc.vec.Vec ssa.SsaBlock} {b : Std.Usize}
    {block : ssa.SsaBlock}
    {out output : alloc.vec.Vec Std.U32} {base final : Std.U32} {start : Std.Usize}
    (blockRead : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
      blocks b = ok block)
    (actual : ssa.verify.build_segments_loop1_loop0 blocks b out base start = ok (output, final)) :
    output.val.map UScalar.val =
      out.val.map UScalar.val ++ segmentNumbers base.val (block.instrs.val.drop start.val) ∧
    final.val = base.val + sideExitCount (block.instrs.val.drop start.val) := by
  let expected := out.val.map UScalar.val ++ segmentNumbers base.val (block.instrs.val.drop start.val)
  let finish := base.val + sideExitCount (block.instrs.val.drop start.val)
  unfold ssa.verify.build_segments_loop1_loop0 at actual
  refine Extracted.loop_partial _
    (fun (current, segment, cursor) =>
      current.val.map UScalar.val ++ segmentNumbers segment.val (block.instrs.val.drop cursor.val) = expected ∧
      segment.val + sideExitCount (block.instrs.val.drop cursor.val) = finish)
    (fun (current, segment) => current.val.map UScalar.val = expected ∧ segment.val = finish)
    ?_ _ ⟨rfl, rfl⟩ _ actual
  rintro ⟨current, segment, cursor⟩ ⟨numbers, count⟩
  constructor
  · intro result done
    simp only [ssa.verify.build_segments_loop1_loop0.body, blockRead, bind_ok] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i exhausted
      cases Result.ok_injective done
      have atEnd : block.instrs.val.length ≤ cursor.val := Nat.le_of_not_gt (by simpa using exhausted)
      exact ⟨by simpa [List.drop_eq_nil_of_le atEnd, segmentNumbers] using numbers,
        by simpa [List.drop_eq_nil_of_le atEnd, sideExitCount] using count⟩
  · rintro ⟨next, nextSegment, nextIndex⟩ more
    simp only [ssa.verify.build_segments_loop1_loop0.body, blockRead, bind_ok] at more
    split at more
    · rw [bind_eq_ok] at more
      obtain ⟨pushed, append, more⟩ := more
      rw [bind_eq_ok] at more
      obtain ⟨instruction, read, more⟩ := more
      simp only [production_edge_count, bind_ok] at more
      rw [bind_eq_ok] at more
      obtain ⟨nextNumber, advancedNumber, more⟩ := more
      rw [bind_eq_ok] at more
      obtain ⟨later, advancedIndex, more⟩ := more
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective more))
      obtain ⟨inside, atInstruction⟩ := vidx_ok _ _ _ read
      have position := add1_ok _ _ advancedIndex
      have segmentAt := production_segment_increment advancedNumber
      change pushed.val.map UScalar.val ++ segmentNumbers nextSegment.val
          (block.instrs.val.drop nextIndex.val) = expected ∧
        nextSegment.val + sideExitCount (block.instrs.val.drop nextIndex.val) = finish
      rw [push_ok _ _ _ append, List.map_append, List.map_singleton, List.append_assoc,
        List.singleton_append, position, segmentAt]
      change current.val.map UScalar.val ++ segmentNumbers segment.val
         (block.instrs.val.drop cursor.val) = expected at numbers
      change segment.val + sideExitCount (block.instrs.val.drop cursor.val) = finish at count
      rw [List.drop_eq_getElem_cons inside, ← atInstruction] at numbers count
      refine ⟨numbers, ?_⟩
      unfold sideExitCount at count ⊢
      cases edge : edgeOf instruction <;> simp [edge] at count ⊢ <;> omega
    · simp at more

/-- `ssa.verify.build_segments_loop1_loop0` only appends to `out`. -/
theorem production_block_segments_prefix {blocks : alloc.vec.Vec ssa.SsaBlock} {b : Std.Usize}
    {block : ssa.SsaBlock}
    {out output : alloc.vec.Vec Std.U32} {base final : Std.U32} {start : Std.Usize}
    (blockRead : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
      blocks b = ok block)
    (actual : ssa.verify.build_segments_loop1_loop0 blocks b out base start = ok (output, final)) :
    ∃ added, output.val = out.val ++ added := by
  unfold ssa.verify.build_segments_loop1_loop0 at actual
  refine Extracted.loop_partial _
    (fun (current, _, _) => ∃ added, current.val = out.val ++ added)
    (fun (current, _) => ∃ added, current.val = out.val ++ added)
    ?_ _ ⟨[], by simp⟩ _ actual
  rintro ⟨current, segment, cursor⟩ ⟨added, hcur⟩
  constructor
  · intro result done
    simp only [ssa.verify.build_segments_loop1_loop0.body, blockRead, bind_ok] at done
    split at done
    · simp [bind_eq_ok] at done
    · cases Result.ok_injective done
      exact ⟨added, hcur⟩
  · rintro ⟨next, nextSegment, nextIndex⟩ more
    simp only [ssa.verify.build_segments_loop1_loop0.body, blockRead, bind_ok] at more
    split at more
    · simp only [bind_eq_ok, lift, bind_ok] at more
      obtain ⟨pushed, append, _, _, _, _, _, _, _, _, more⟩ := more
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective more))
      exact ⟨added ++ [segment], by rw [push_ok _ _ _ append, hcur, List.append_assoc]⟩
    · simp at more


/-- Block start segments, per-instruction segments, and the total segment count. -/
def numberBlocks (base : Nat) : List ssa.SsaBlock → List Nat × List Nat × Nat
  | [] => ([], [], base)
  | block :: tail =>
    let next := numberBlocks (base + sideExitCount block.instrs.val + 1) tail
    (base :: next.1, segmentNumbers base block.instrs.val ++ next.2.1, next.2.2)

/-- Block-relative instruction segment tags (each block starts at `0`). -/
def relativeSegmentTags : List ssa.SsaBlock → List Nat :=
  List.flatMap (fun block => segmentNumbers 0 block.instrs.val)

private theorem segmentNumbers_length (base : Nat) (code : List ssa.SsaInstr) :
    (segmentNumbers base code).length = code.length := by
  induction code generalizing base with
  | nil => rfl
  | cons i tail ih => simp [segmentNumbers, ih]

/-- The flat instruction offsets for each block, followed by the end offset.
The core stores these offsets after a Rust cast to `u32`. -/
def instructionOffsets (offset : Nat) : List ssa.SsaBlock → List Nat
  | [] => [offset % 2 ^ 32]
  | block :: tail =>
    offset % 2 ^ 32 :: instructionOffsets (offset + block.instrs.val.length) tail

private theorem offset_cast (instructions : alloc.vec.Vec Std.U32) :
    (UScalar.cast .U32 instructions.len).val = instructions.val.length % 2 ^ 32 := by
  simp [UScalar.cast_val_eq]

private theorem add_u32_value {a b output : Std.U32} (run : a + b = ok output) :
    output.val = a.val + b.val := by
  have arithmetic := UScalar.add_equiv a b
  rw [run] at arithmetic
  simp at arithmetic
  exact arithmetic.2.1

/-- The `ssa.verify.build_segments` numbering loop assigns exact block starts
and block-relative instruction tags on every block. -/
theorem production_number_blocks {blocks : alloc.vec.Vec ssa.SsaBlock}
    {starts initialOffsets tags starts' offsets' tags' : alloc.vec.Vec Std.U32}
    {start : Std.Usize} {base total : Std.U32}
    (run : ssa.verify.build_segments_loop1 blocks blocks.len starts initialOffsets start tags base =
      ok (starts', offsets', tags', total)) :
    let rest := numberBlocks base.val (blocks.val.drop start.val)
    starts'.val.map UScalar.val = starts.val.map UScalar.val ++ rest.1 ∧
      tags'.val.map UScalar.val = tags.val.map UScalar.val ++ relativeSegmentTags (blocks.val.drop start.val) ∧
      total.val = rest.2.2 ∧
      offsets'.val.map UScalar.val ++ [tags'.val.length % 2 ^ 32] =
        initialOffsets.val.map UScalar.val ++
          instructionOffsets tags.val.length (blocks.val.drop start.val) := by
  let finish := numberBlocks base.val (blocks.val.drop start.val)
  let expectedStarts := starts.val.map UScalar.val ++ finish.1
  let expectedTags := tags.val.map UScalar.val ++ relativeSegmentTags (blocks.val.drop start.val)
  let expectedOffsets := initialOffsets.val.map UScalar.val ++
    instructionOffsets tags.val.length (blocks.val.drop start.val)
  unfold ssa.verify.build_segments_loop1 at run
  refine Extracted.loop_partial _
    (fun (entries, offsets, cursor, numbers, next) =>
      let suffix := numberBlocks next.val (blocks.val.drop cursor.val)
      entries.val.map UScalar.val ++ suffix.1 = expectedStarts ∧
        numbers.val.map UScalar.val ++ relativeSegmentTags (blocks.val.drop cursor.val) = expectedTags ∧
        suffix.2.2 = finish.2.2 ∧
        offsets.val.map UScalar.val ++ instructionOffsets numbers.val.length
          (blocks.val.drop cursor.val) = expectedOffsets)
    (fun (entries, offsets, numbers, next) =>
      entries.val.map UScalar.val = expectedStarts ∧
        numbers.val.map UScalar.val = expectedTags ∧ next.val = finish.2.2 ∧
        offsets.val.map UScalar.val ++ [numbers.val.length % 2 ^ 32] = expectedOffsets)
    ?_ _ ⟨rfl, rfl, rfl, rfl⟩ _ run
  rintro ⟨entries, offsets, cursor, numbers, segment⟩ ⟨startAt, tagsAt, count, offsetsAt⟩
  constructor
  · intro result done
    simp only [ssa.verify.build_segments_loop1.body] at done
    split at done
    · simp [bind_eq_ok, lift, bind_ok] at done
    · rename_i outside
      cases Result.ok_injective done
      have finished : blocks.val.length ≤ cursor.val := Nat.le_of_not_gt (by simpa using outside)
      exact ⟨by simpa [List.drop_eq_nil_of_le finished, numberBlocks] using startAt,
        by simpa [List.drop_eq_nil_of_le finished, relativeSegmentTags] using tagsAt,
        by simpa [List.drop_eq_nil_of_le finished, numberBlocks] using count,
        by simpa [List.drop_eq_nil_of_le finished, instructionOffsets] using offsetsAt⟩
  · rintro ⟨newEntries, newOffsets, later, newNumbers, newSegment⟩ more
    simp only [ssa.verify.build_segments_loop1.body] at more
    split at more
    · simp only [bind_eq_ok, lift, bind_ok] at more
      obtain ⟨pushed, append, offsetsPushed, appendedOffset,
        ⟨numbered, last⟩, mark, more⟩ := more
      change (do
        let size ← last + 1#u32
        let total1 ← segment + size
        let b1 ← cursor + 1#usize
        ok (cont (pushed, offsetsPushed, b1, numbered, total1))) =
        ok (cont (newEntries, newOffsets, later, newNumbers, newSegment)) at more
      rw [bind_eq_ok] at more
      obtain ⟨size, sizeAdded, more⟩ := more
      rw [bind_eq_ok] at more
      obtain ⟨_, increase, more⟩ := more
      rw [bind_eq_ok] at more
      obtain ⟨_, advance, more⟩ := more
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
        Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective more))
      rename_i inside
      have atRow : cursor.val < blocks.val.length := by simpa using inside
      let block := blocks.val[cursor.val]
      have blockRead : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
          blocks cursor = ok block := by
        rw [alloc.vec.Vec.index_slice_index]
        simp [alloc.vec.Vec.index_usize, block, List.getElem?_eq_getElem atRow]
      obtain ⟨positions, endOfBlock⟩ := production_block_segments blockRead mark
      have endAt : last.val = sideExitCount block.instrs.val := by
        simpa using endOfBlock
      have advanceBase : newSegment.val = segment.val + sideExitCount block.instrs.val + 1 := by
        rw [add_u32_value increase, add_u32_value sizeAdded, endAt]
        simp [Nat.add_assoc]
      have indexAt := add1_ok _ _ advance
      have pushedTags : newNumbers.val.map UScalar.val =
          numbers.val.map UScalar.val ++ segmentNumbers 0 block.instrs.val := by
        simpa using positions
      have nextLength : newNumbers.val.length = numbers.val.length + block.instrs.val.length := by
        simpa only [List.length_map, List.length_append, segmentNumbers_length] using
          congrArg List.length pushedTags
      change entries.val.map UScalar.val ++ (numberBlocks segment.val (blocks.val.drop cursor.val)).1 =
        expectedStarts at startAt
      change numbers.val.map UScalar.val ++ relativeSegmentTags (blocks.val.drop cursor.val) =
        expectedTags at tagsAt
      change (numberBlocks segment.val (blocks.val.drop cursor.val)).2.2 = finish.2.2 at count
      change offsets.val.map UScalar.val ++ instructionOffsets numbers.val.length
        (blocks.val.drop cursor.val) = expectedOffsets at offsetsAt
      rw [List.drop_eq_getElem_cons atRow] at startAt tagsAt count offsetsAt
      change pushed.val.map UScalar.val ++ (numberBlocks newSegment.val (blocks.val.drop later.val)).1 =
          expectedStarts ∧
        newNumbers.val.map UScalar.val ++ relativeSegmentTags (blocks.val.drop later.val) =
          expectedTags ∧
        (numberBlocks newSegment.val (blocks.val.drop later.val)).2.2 = finish.2.2 ∧
        newOffsets.val.map UScalar.val ++ instructionOffsets newNumbers.val.length
          (blocks.val.drop later.val) = expectedOffsets
      rw [push_ok _ _ _ append, List.map_append, List.map_singleton, pushedTags,
        indexAt, advanceBase, List.append_assoc, List.singleton_append, List.append_assoc]
      refine ⟨startAt, tagsAt, count, ?_⟩
      rw [push_ok _ _ _ appendedOffset, List.map_append, List.map_singleton, offset_cast,
        nextLength, List.append_assoc, List.singleton_append]
      exact offsetsAt
    · simp at more

private theorem build_segments_loop2_loop0_sstart_len
    {nb : Std.Usize} {base : alloc.vec.Vec Std.U32} {b : Std.Usize}
    {blk : ssa.SsaBlock} {sstart slist : alloc.vec.Vec Std.U32} {s : Std.U32} {k : Std.Usize}
    {sstart' slist' : alloc.vec.Vec Std.U32} {t : ssa.SsaTerm}
    (run : ssa.verify.build_segments_loop2_loop0 nb base b sstart slist blk s k =
      ok (sstart', slist', t)) :
    sstart'.val.length = sstart.val.length + sideExitCount (blk.instrs.val.drop k.val) := by
  let expected := sstart.val.length + sideExitCount (blk.instrs.val.drop k.val)
  unfold ssa.verify.build_segments_loop2_loop0 at run
  refine Extracted.loop_partial _
    (fun (ss, _, _, cursor) =>
      ss.val.length + sideExitCount (blk.instrs.val.drop cursor.val) = expected)
    (fun (ss, _, _) => ss.val.length = expected)
    ?_ _ rfl _ run
  rintro ⟨ss, sl, seg, cursor⟩ hinv
  constructor
  · intro res done
    simp only [ssa.verify.build_segments_loop2_loop0.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i hge
      cases Result.ok_injective done
      have hend : blk.instrs.val.length ≤ cursor.val := Nat.le_of_not_gt (by simpa using hge)
      simpa [List.drop_eq_nil_of_le hend, sideExitCount] using hinv
  · rintro ⟨ss', sl', seg', cursor'⟩ step
    simp only [ssa.verify.build_segments_loop2_loop0.body] at step
    split at step
    · rw [bind_eq_ok] at step; obtain ⟨si, hsi, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨o, ho, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨⟨ss1, sl1, seg1⟩, hmatch, step⟩ := step
      change Std.bind (cursor + 1#usize) _ = _ at step
      rw [bind_eq_ok] at step; obtain ⟨next, hnext, step⟩ := step
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      obtain ⟨hi, hsiVal⟩ := vidx_ok _ _ _ hsi
      rw [BeamcProofs.Ssa.instr_edge_eq] at ho
      have hoEq : o = edgeOf si := (Result.ok_injective ho).symm
      subst o
      dsimp only at hinv
      rw [List.drop_eq_getElem_cons hi, ← hsiVal] at hinv
      have hlen : ss1.val.length = ss.val.length + (edgeOf si).isSome.toNat := by
        cases hedge : edgeOf si with
        | none =>
          rw [hedge] at hmatch
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmatch)
          simp
        | some tgt =>
          rw [hedge] at hmatch
          simp only [bind_eq_ok, lift, bind_ok] at hmatch
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ss2, hpush, heq⟩ := hmatch
          have hfst := (Prod.mk.inj (Result.ok_injective heq)).1
          rw [← hfst, push_ok _ _ _ hpush]
          simp
      dsimp only
      rw [add1_ok _ _ hnext, hlen]
      unfold sideExitCount at hinv ⊢
      cases hedge : edgeOf si <;> simp [hedge] at hinv ⊢ <;> omega
    · simp at step

/-- The number of segments in consecutive blocks, including their terminators. -/
def segmentCount (blocks : List ssa.SsaBlock) : Nat :=
  (blocks.map fun block => sideExitCount block.instrs.val + 1).sum

theorem numberBlocks_total (base : Nat) (blocks : List ssa.SsaBlock) :
    (numberBlocks base blocks).2.2 = base + segmentCount blocks := by
  induction blocks generalizing base with
  | nil => simp [numberBlocks, segmentCount]
  | cons block rest ih =>
    simp [numberBlocks, segmentCount, ih, Nat.add_assoc]

private theorem numberBlocks_at_start (base : Nat) (earlier later : List ssa.SsaBlock)
    (block : ssa.SsaBlock) :
    (numberBlocks base (earlier ++ block :: later)).1[earlier.length]? =
      some (base + segmentCount earlier) := by
  induction earlier generalizing base with
  | nil => simp [numberBlocks, segmentCount]
  | cons head earlier ih =>
    simpa [numberBlocks, segmentCount, Nat.add_assoc] using
      ih (base + sideExitCount head.instrs.val + 1)

/-- The segment at an in-bounds instruction counts the failure edges strictly
before it in its block. -/
theorem segmentNumbers_get {start pc : Nat} {code : List ssa.SsaInstr}
    (inside : pc < code.length) :
    (segmentNumbers start code)[pc]? = some (start + sideExitCount (code.take pc)) := by
  induction code generalizing start pc with
  | nil => simp at inside
  | cons instruction tail ih =>
    cases pc with
    | zero => simp [segmentNumbers, sideExitCount]
    | succ index =>
      have inTail : index < tail.length := by simpa using inside
      simp only [segmentNumbers, List.getElem?_cons_succ, List.take_succ_cons]
      rw [ih inTail]
      cases side : edgeOf instruction <;> simp [sideExitCount, side, Nat.add_assoc, Nat.add_comm]

private theorem build_segments_loop2_sstart_len
    {blocks : alloc.vec.Vec ssa.SsaBlock} {nb : Std.Usize} {base : alloc.vec.Vec Std.U32}
    {b : Std.Usize} {sstart slist : alloc.vec.Vec Std.U32}
    {sstart' slist' : alloc.vec.Vec Std.U32}
    (hnb : nb = blocks.len)
    (run : ssa.verify.build_segments_loop2 blocks nb base b sstart slist = ok (sstart', slist')) :
    sstart'.val.length = sstart.val.length + segmentCount (blocks.val.drop b.val) := by
  let expected := sstart.val.length + segmentCount (blocks.val.drop b.val)
  unfold ssa.verify.build_segments_loop2 at run
  refine Extracted.loop_partial _
    (fun (cursor, ss, _) =>
      ss.val.length + segmentCount (blocks.val.drop cursor.val) = expected)
    (fun (ss, _) => ss.val.length = expected)
    ?_ _ rfl _ run
  rintro ⟨cursor, ss, sl⟩ hinv
  constructor
  · intro res done
    simp only [ssa.verify.build_segments_loop2.body, hnb] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i hge
      cases Result.ok_injective done
      have hend : blocks.val.length ≤ cursor.val := Nat.le_of_not_gt (by simpa using hge)
      simpa [List.drop_eq_nil_of_le hend, segmentCount] using hinv
  · rintro ⟨cursor', ss', sl'⟩ step
    simp only [ssa.verify.build_segments_loop2.body, hnb] at step
    split at step
    · rw [bind_eq_ok] at step; obtain ⟨blk, hblk, step⟩ := step
      simp only [lift, bind_ok] at step
      rw [bind_eq_ok] at step; obtain ⟨ss1, hpush, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨⟨ss2, sl2, st⟩, hinner, step⟩ := step
      change Std.bind (ssa.verify.term_succs st (alloc.vec.Vec.new (ssa.BlockId × Std.Usize))) _ = _ at step
      rw [bind_eq_ok] at step; obtain ⟨ts, _, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨slist2, _, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨cursor1, hnext, hcont⟩ := step
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective hcont))
      obtain ⟨hi, hblkVal⟩ := vidx_ok _ _ _ hblk
      have hss1 := congrArg List.length (push_ok _ _ _ hpush)
      have hss2 := build_segments_loop2_loop0_sstart_len hinner
      dsimp only at hinv ⊢
      rw [List.drop_eq_getElem_cons hi, ← hblkVal] at hinv
      rw [add1_ok _ _ hnext, hss2, hss1]
      simp only [List.length_append, List.length_singleton, UScalar.ofNatCore_val_eq, List.drop_zero] at hss2 ⊢
      simp only [segmentCount, List.map_cons, List.sum_cons] at hinv ⊢
      omega
    · simp at step

/-- The actual segment graph uses the block starts and block-relative instruction numbering
computed by `ssa.verify.build_segments`. -/
theorem production_segments {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    (run : opt.cfg.build_seg f = ok graph) :
    let numbered := numberBlocks 0 f.blocks.val
    graph.seg_start.val.map UScalar.val = numbered.1 ∧
      graph.seg.val.map UScalar.val = relativeSegmentTags f.blocks.val ∧
      graph.total.val = numbered.2.2 ∧
      (f.blocks.val ≠ [] → graph.ibase.val.map UScalar.val = instructionOffsets 0 f.blocks.val) := by
  simp only [opt.cfg.build_seg, bind_eq_ok, lift, bind_ok] at run
  obtain ⟨empty, isEmpty, run⟩ := run
  by_cases hempty : empty = true
  · subst empty
    simp only [ite_true] at run
    cases Result.ok_injective run
    have hnil : f.blocks.val = [] := by
      unfold alloc.vec.Vec.is_empty at isEmpty
      have : f.blocks.len.val = 0 := by simpa using isEmpty
      simpa [alloc.vec.Vec.len_val] using this
    rw [hnil]
    simp [numberBlocks, relativeSegmentTags, alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from]
  · rw [if_neg hempty] at run
    rw [bind_eq_ok] at run; obtain ⟨g, built, run⟩ := run
    rw [bind_eq_ok] at run; obtain ⟨⟨idom, rpo⟩, _, run⟩ := run
    change Std.bind (ssa.verify.dom_intervals idom.deref) _ = _ at run
    rw [bind_eq_ok] at run; obtain ⟨⟨pre, last⟩, _, run⟩ := run
    change Std.bind (ssa.verify.SegGraph.nodes g) _ = _ at run
    rw [bind_eq_ok] at run; obtain ⟨nodes, nodesOk, run⟩ := run
    cases Result.ok_injective run
    simp only [ssa.verify.build_segments, bind_eq_ok, lift, bind_ok] at built
    obtain ⟨_, _, _, _, ⟨starts, offsets, tags, total⟩, numbering, built⟩ := built
    change Std.bind (alloc.vec.Vec.push offsets (UScalar.cast .U32 tags.len)) _ = _ at built
    simp only [bind_eq_ok] at built
    obtain ⟨_, appendedOffset, _, _, ⟨successorStarts, successors⟩, hloop2, built⟩ := built
    change Std.bind (alloc.vec.Vec.push successorStarts (UScalar.cast .U32 successors.len)) _ = _ at built
    simp only [bind_eq_ok] at built
    obtain ⟨allSS, pushAllSS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, graphAt⟩ := built
    cases Result.ok_injective graphAt
    obtain ⟨startsCorrect, tagsCorrect, totalCorrect, offsetsCorrect⟩ :=
      production_number_blocks numbering
    have hssLen : allSS.val.length = total.val + 1 := by
      have h1 := build_segments_loop2_sstart_len rfl hloop2
      have h2 := congrArg List.length (push_ok _ _ _ pushAllSS)
      simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.val,
        Slice.from_val, alloc.vec.Vec.from, List.length_nil, Nat.zero_add,
        UScalar.ofNatCore_val_eq, List.drop_zero] at h1
      simp only [List.length_append, List.length_singleton] at h2
      have ht := totalCorrect
      rw [numberBlocks_total] at ht
      simp only [UScalar.ofNatCore_val_eq, List.drop_zero, Nat.zero_add] at ht
      exact h2.trans (congrArg (fun n : Nat => n + 1) (h1.trans ht.symm))
    have nodesVal : nodes.val = total.val := by
      unfold ssa.verify.SegGraph.nodes at nodesOk
      have hsub := UScalar.sub_equiv allSS.len 1#usize
      rw [nodesOk] at hsub
      simp [alloc.vec.Vec.len_val, hssLen] at hsub
      omega
    refine ⟨?_, ?_, ?_, fun _ => ?_⟩
    · simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.val,
        Slice.from_val, alloc.vec.Vec.from] using startsCorrect
    · simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.val,
        Slice.from_val, alloc.vec.Vec.from] using tagsCorrect
    · rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, nodesVal, totalCorrect]
      exact Nat.mod_eq_of_lt (totalCorrect ▸ total.bv.isLt)
    · rw [push_ok _ _ _ appendedOffset, List.map_append, List.map_singleton, offset_cast]
      simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.val,
        Slice.from_val, alloc.vec.Vec.from] using offsetsCorrect

/-- The number of instruction slots in consecutive blocks. -/
def instructionCount (blocks : List ssa.SsaBlock) : Nat :=
  (blocks.map fun block => block.instrs.val.length).sum

private theorem offsets_at_block (earlier later : List ssa.SsaBlock)
    (block : ssa.SsaBlock) (start : Nat) :
    let offsets := instructionOffsets start (earlier ++ block :: later)
    offsets[earlier.length]? = some ((start + instructionCount earlier) % 2 ^ 32) ∧
    offsets[earlier.length + 1]? =
      some ((start + instructionCount earlier + block.instrs.val.length) % 2 ^ 32) := by
  induction earlier generalizing start with
  | nil => cases later <;> simp [instructionCount, instructionOffsets]
  | cons head earlier ih =>
    simpa [instructionOffsets, instructionCount, Nat.add_assoc, Nat.add_left_comm,
      Nat.add_comm] using ih (start + head.instrs.val.length)

private theorem relativeSegmentTags_get (earlier later : List ssa.SsaBlock)
    (block : ssa.SsaBlock) (pc : Nat) (inside : pc < block.instrs.val.length) :
    (relativeSegmentTags (earlier ++ block :: later))[instructionCount earlier + pc]? =
      (segmentNumbers 0 block.instrs.val)[pc]? := by
  induction earlier with
  | nil =>
    simp only [List.nil_append, instructionCount, List.map_nil, List.sum_nil, Nat.zero_add,
      relativeSegmentTags, List.flatMap_cons]
    exact List.getElem?_append_left (by simpa [segmentNumbers_length] using inside)
  | cons head earlier ih =>
    simp only [List.cons_append, relativeSegmentTags, List.flatMap_cons,
      instructionCount, List.map_cons, List.sum_cons]
    rw [List.getElem?_append_right (by simp [segmentNumbers_length]; omega), segmentNumbers_length]
    have index : head.instrs.val.length + instructionCount earlier + pc -
        head.instrs.val.length = instructionCount earlier + pc := by omega
    change (relativeSegmentTags (earlier ++ block :: later))[head.instrs.val.length +
      instructionCount earlier + pc - head.instrs.val.length]? = _
    rw [index, ih]

private theorem segment_number_at_instruction (earlier later : List ssa.SsaBlock)
    (block : ssa.SsaBlock) (start pc : Nat) (inside : pc < block.instrs.val.length) :
    (numberBlocks start (earlier ++ block :: later)).2.1[instructionCount earlier + pc]? =
      (segmentNumbers (start + segmentCount earlier) block.instrs.val)[pc]? := by
  induction earlier generalizing start with
  | nil =>
    simp only [List.nil_append, instructionCount, List.map_nil, List.sum_nil, Nat.zero_add,
      segmentCount, Nat.add_zero, numberBlocks]
    exact List.getElem?_append_left (by simpa [segmentNumbers_length] using inside)
  | cons head earlier ih =>
    simp only [List.cons_append, numberBlocks, instructionCount, List.map_cons, List.sum_cons]
    rw [List.getElem?_append_right (by simp [segmentNumbers_length]; omega), segmentNumbers_length]
    have index : head.instrs.val.length + instructionCount earlier + pc -
        head.instrs.val.length = instructionCount earlier + pc := by omega
    change (numberBlocks (start + sideExitCount head.instrs.val + 1)
      (earlier ++ block :: later)).2.1[head.instrs.val.length + instructionCount earlier + pc -
        head.instrs.val.length]? = _
    rw [index]
    simpa [segmentCount, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      ih (start + sideExitCount head.instrs.val + 1)

private theorem read_segment_value {table : alloc.vec.Vec Std.U32} {index : Std.Usize}
    {value : Std.U32}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      table index = ok value) :
    (table.val.map UScalar.val)[index.val]? = some value.val := by
  obtain ⟨inside, atIndex⟩ := vidx_ok _ _ _ read
  simp [List.getElem?_map, List.getElem?_eq_getElem inside, ← atIndex]

/-- A successful production lookup of an actual instruction uses its block's
failure-edge numbering when the block's flat offsets fit the core's index type. -/
theorem production_point_segment {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    {block : ssa.SsaBlock} {earlier later : List ssa.SsaBlock}
    {row pc segment : Std.U32}
    (built : opt.cfg.build_seg f = ok graph)
    (layout : f.blocks.val = earlier ++ block :: later)
    (rowAt : row.val = earlier.length)
    (inBlock : pc.val < block.instrs.val.length)
    (offsetsFit : instructionCount earlier + block.instrs.val.length < 2 ^ 32)
    (actual : graph.point_seg row pc = ok segment) :
    (segmentNumbers (segmentCount earlier) block.instrs.val)[pc.val]? = some segment.val := by
  have hne : f.blocks.val ≠ [] := by simp [layout]
  obtain ⟨starts, tags, _, offsetsFn⟩ := production_segments built
  have offsets := offsetsFn hne
  simp only [layout] at starts tags offsets
  simp only [opt.cfg.SegCfg.point_seg, lift, bind_ok, bind_eq_ok] at actual
  obtain ⟨lo, loRead, nextRow, nextRowOK, hi, hiRead, width, subtracted, actual⟩ := actual
  have rowNatural : (UScalar.cast .Usize row).val = earlier.length :=
    (BeamcProofs.Ssa.cast_usize row).trans rowAt
  have nextRowNatural : nextRow.val = earlier.length + 1 :=
    (add1_ok _ _ nextRowOK).trans (congrArg (· + 1) rowNatural)
  have loEq := read_segment_value loRead
  have hiEq := read_segment_value hiRead
  rw [offsets, rowNatural] at loEq
  rw [offsets, nextRowNatural] at hiEq
  obtain ⟨loSpec, hiSpec⟩ := offsets_at_block earlier later block 0
  have loFits : instructionCount earlier < 2 ^ 32 := by omega
  have loValue : lo.val = instructionCount earlier := by
    rw [loSpec, Nat.zero_add, Nat.mod_eq_of_lt loFits] at loEq
    exact (Option.some.inj loEq).symm
  have hiValue : hi.val = instructionCount earlier + block.instrs.val.length := by
    rw [hiSpec, Nat.zero_add, Nat.mod_eq_of_lt offsetsFit] at hiEq
    exact (Option.some.inj hiEq).symm
  have widthValue : width.val = block.instrs.val.length := by
    have difference := UScalar.sub_equiv hi lo
    rw [subtracted] at difference
    simp at difference
    omega
  have valid : pc < width := by simpa [widthValue] using inBlock
  rw [ite_eq_left valid] at actual
  simp only [opt.cfg.SegCfg.instr_seg, lift, bind_ok, bind_eq_ok] at actual
  obtain ⟨baseVal, baseRead, lo', loRead', offset, offsetOK, relTag, relRead, absOK⟩ := actual
  have loSame : lo' = lo := Result.ok_injective (loRead'.symm.trans loRead)
  subst lo'
  have baseEq := read_segment_value baseRead
  rw [starts, rowNatural, numberBlocks_at_start 0 earlier later block, Nat.zero_add] at baseEq
  have baseNatural : baseVal.val = segmentCount earlier := (Option.some.inj baseEq).symm
  have atOffset : (UScalar.cast .Usize offset).val = instructionCount earlier + pc.val :=
    (BeamcProofs.Ssa.cast_usize offset).trans
      ((add_u32_value offsetOK).trans (congrArg (· + pc.val) loValue))
  have relAt := read_segment_value relRead
  rw [tags, atOffset, relativeSegmentTags_get earlier later block pc.val inBlock,
    segmentNumbers_get inBlock, Nat.zero_add] at relAt
  have relNatural : relTag.val = sideExitCount (block.instrs.val.take pc.val) :=
    (Option.some.inj relAt).symm
  rw [segmentNumbers_get inBlock, add_u32_value absOK, baseNatural, relNatural]

private theorem instruction_tag_at {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    {block : ssa.SsaBlock} {earlier later : List ssa.SsaBlock}
    {row pc tag : Std.U32}
    (built : opt.cfg.build_seg f = ok graph)
    (layout : f.blocks.val = earlier ++ block :: later)
    (rowAt : row.val = earlier.length)
    (inBlock : pc.val < block.instrs.val.length)
    (offsetsFit : instructionCount earlier < 2 ^ 32)
    (tagRead : graph.instr_seg (UScalar.cast .Usize row) pc = ok tag) :
    (segmentNumbers (segmentCount earlier) block.instrs.val)[pc.val]? = some tag.val := by
  have hne : f.blocks.val ≠ [] := by simp [layout]
  obtain ⟨starts, tags, _, offsetsFn⟩ := production_segments built
  have offsets := offsetsFn hne
  simp only [layout] at starts tags offsets
  simp only [opt.cfg.SegCfg.instr_seg, lift, bind_ok, bind_eq_ok] at tagRead
  obtain ⟨baseVal, baseRead, lo, loRead, offset, added, relTag, relRead, absAdded⟩ := tagRead
  have baseAt := read_segment_value baseRead
  rw [starts, BeamcProofs.Ssa.cast_usize, rowAt,
    numberBlocks_at_start 0 earlier later block, Nat.zero_add] at baseAt
  have baseNatural : baseVal.val = segmentCount earlier := (Option.some.inj baseAt).symm
  have loAt := read_segment_value loRead
  rw [offsets, BeamcProofs.Ssa.cast_usize, rowAt,
    (offsets_at_block earlier later block 0).1, Nat.zero_add,
    Nat.mod_eq_of_lt offsetsFit] at loAt
  have loValue := (Option.some.inj loAt).symm
  have relAt := read_segment_value relRead
  rw [tags, BeamcProofs.Ssa.cast_usize, add_u32_value added, loValue,
    relativeSegmentTags_get earlier later block pc.val inBlock,
    segmentNumbers_get inBlock, Nat.zero_add] at relAt
  have relNatural : relTag.val = sideExitCount (block.instrs.val.take pc.val) :=
    (Option.some.inj relAt).symm
  rw [segmentNumbers_get inBlock, add_u32_value absAdded, baseNatural, relNatural]

private theorem sideExitCount_take_mono (code : List ssa.SsaInstr) (a b : Nat)
    (order : a ≤ b) : sideExitCount (code.take a) ≤ sideExitCount (code.take b) := by
  induction code generalizing a b with
  | nil => simp
  | cons instruction tail ih =>
    cases a with
    | zero => simp [sideExitCount]
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        have rest := ih a b (by omega)
        simp only [List.take_succ_cons]
        cases side : edgeOf instruction <;>
          simp [sideExitCount, side] at rest ⊢ <;> omega

/-- If production GVN reports that an instruction definition and its use
are in the same segment, the earlier instruction precedes the use even
when availability begins in the definition's success segment. -/
theorem production_same_segment_order {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    {block : ssa.SsaBlock} {earlier later : List ssa.SsaBlock}
    {row definition use tag useSegment : Std.U32} {failure : Option ssa.BlockId}
    (built : opt.cfg.build_seg f = ok graph)
    (layout : f.blocks.val = earlier ++ block :: later)
    (rowAt : row.val = earlier.length)
    (defInBlock : definition.val < block.instrs.val.length)
    (useInBlock : use.val < block.instrs.val.length)
    (offsetsFit : instructionCount earlier + block.instrs.val.length < 2 ^ 32)
    (tagRead : graph.instr_seg (UScalar.cast .Usize row) definition = ok tag)
    (useRead : graph.point_seg row use = ok useSegment)
    (sameSegment : (if failure.isSome then tag + 1#u32 else ok tag) = ok useSegment)
    (orderChecked : failure.isSome ∨ definition < use) :
    definition.val < use.val := by
  rcases orderChecked with failureEdge | order
  · have defTag := instruction_tag_at built layout rowAt defInBlock (by omega) tagRead
    have useTag := production_point_segment built layout rowAt useInBlock offsetsFit useRead
    rw [segmentNumbers_get defInBlock] at defTag
    rw [segmentNumbers_get useInBlock] at useTag
    have d := Option.some.inj defTag
    have u := Option.some.inj useTag
    rw [ite_eq_left failureEdge] at sameSegment
    have laterTag : useSegment.val = tag.val + 1 := by
      simpa only [UScalar.ofNatCore_val_eq] using add_u32_value sameSegment
    by_contra notEarlier
    have exits := sideExitCount_take_mono block.instrs.val use.val definition.val (by omega)
    omega
  · exact order

private theorem segmentCount_append (first second : List ssa.SsaBlock) :
    segmentCount (first ++ second) = segmentCount first + segmentCount second := by
  simp [segmentCount, List.sum_append]

private theorem numberBlocks_starts_size (base : Nat) (blocks : List ssa.SsaBlock) :
    (numberBlocks base blocks).1.length = blocks.length := by
  induction blocks generalizing base with
  | nil => rfl
  | cons block rest ih => simp [numberBlocks, ih]

/-- Every source block starts at the segment following all preceding blocks. -/
theorem production_block_entry_segment {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    {block : ssa.SsaBlock} {earlier later : List ssa.SsaBlock}
    (built : opt.cfg.build_seg f = ok graph)
    (layout : f.blocks.val = earlier ++ block :: later) :
    ∃ segment : Std.U32, graph.seg_start.val[earlier.length]? = some segment ∧
      segment.val = segmentCount earlier := by
  have starts := (production_segments built).1
  rw [layout] at starts
  have read := numberBlocks_at_start 0 earlier later block
  rw [← starts, List.getElem?_map, Nat.zero_add] at read
  cases found : graph.seg_start.val[earlier.length]? with
  | none => simp [found] at read
  | some segment =>
    rw [found, Option.map_some] at read
    exact ⟨segment, rfl, Option.some.inj read⟩

private theorem segment_minus_one {value result : Std.U32} (run : value - 1#u32 = ok result) :
    result.val + 1 = value.val := by
  have fact := UScalar.sub_equiv value 1#u32
  rw [run] at fact
  simp at fact
  omega

/-- The last segment of a source block follows all its side-exiting
instructions, even when the block has no instructions. -/
theorem production_block_last_segment {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    {block : ssa.SsaBlock} {earlier later : List ssa.SsaBlock} {row segment : Std.U32}
    (built : opt.cfg.build_seg f = ok graph)
    (layout : f.blocks.val = earlier ++ block :: later)
    (rowAt : row.val = earlier.length)
    (run : graph.last_seg row = ok segment) :
    segment.val = segmentCount earlier + sideExitCount block.instrs.val := by
  have allStarts := (production_segments built).1
  have startsLength : graph.seg_start.val.length = f.blocks.val.length := by
    simpa only [List.length_map, numberBlocks_starts_size] using congrArg List.length allStarts
  have single : segmentCount [block] = sideExitCount block.instrs.val + 1 := by
    simp [segmentCount]
  simp only [opt.cfg.SegCfg.last_seg, lift, bind_ok, bind_eq_ok] at run
  obtain ⟨next, advanced, run⟩ := run
  have nextAt : next.val = earlier.length + 1 := by
    rw [add1_ok _ _ advanced, BeamcProofs.Ssa.cast_usize, rowAt]
  split at run
  · rename_i more
    rw [bind_eq_ok] at run
    obtain ⟨following, nextRead, deducted⟩ := run
    have after : next.val < f.blocks.val.length := by
      change next.val < graph.seg_start.len.val at more
      simpa only [alloc.vec.Vec.len_val, startsLength] using more
    cases later with
    | nil =>
      simp [layout, nextAt] at after
    | cons afterBlock rest =>
      have otherLayout : f.blocks.val = (earlier ++ [block]) ++ afterBlock :: rest := by
        simpa [List.append_assoc] using layout
      obtain ⟨first, firstAt, firstVal⟩ := production_block_entry_segment built otherLayout
      have countAt : (graph.seg_start.val.map UScalar.val)[next.val]? = some following.val :=
        read_segment_value nextRead
      have firstIndex : (earlier ++ [block]).length = next.val := by simp [nextAt]
      rw [← firstIndex, List.getElem?_map, firstAt, Option.map_some] at countAt
      have numeric := Option.some.inj countAt
      have subtract := segment_minus_one deducted
      rw [← numeric, firstVal, segmentCount_append, single] at subtract
      omega
  · rename_i stopped
    have finished : f.blocks.val.length ≤ next.val := by
      apply Nat.le_of_not_gt
      change ¬next.val < graph.seg_start.len.val at stopped
      simpa only [alloc.vec.Vec.len_val, startsLength] using stopped
    have noMore : later = [] := by
      cases later with
      | nil => rfl
      | cons head tail => simp [layout, nextAt] at finished
    have total := (production_segments built).2.2.1
    rw [numberBlocks_total, Nat.zero_add, layout, noMore, segmentCount_append] at total
    have subtract := segment_minus_one run
    rw [total, single] at subtract
    omega


/-- The stored instruction tag agrees with its original block and slot.
The flat base must fit the offset stored by the Rust cast. -/
theorem production_instruction_segment_read {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    {before after : List ssa.SsaBlock} {block : ssa.SsaBlock} {index : Nat}
    (built : opt.cfg.build_seg f = ok graph)
    (layout : f.blocks.val = before ++ block :: after)
    (inside : index < block.instrs.val.length) (fits : instructionCount before < 2 ^ 32) :
    ∃ start lo rel : Std.U32,
      graph.seg_start.val[before.length]? = some start ∧
      graph.ibase.val[before.length]? = some lo ∧
      graph.seg.val[lo.val + index]? = some rel ∧
      start.val = segmentCount before ∧
      rel.val = sideExitCount (block.instrs.val.take index) := by
  have hne : f.blocks.val ≠ [] := by simp [layout]
  obtain ⟨starts, numbered, _, offsetsFn⟩ := production_segments built
  have offsets := offsetsFn hne
  rw [layout] at starts numbered offsets
  have startFound := numberBlocks_at_start 0 before after block
  rw [← starts, List.getElem?_map, Nat.zero_add] at startFound
  have loFound := (offsets_at_block before after block 0).1
  rw [← offsets, List.getElem?_map, Nat.zero_add, Nat.mod_eq_of_lt fits] at loFound
  cases startAt : graph.seg_start.val[before.length]? with
  | none => simp [startAt] at startFound
  | some start =>
    rw [startAt, Option.map_some] at startFound
    cases loAt : graph.ibase.val[before.length]? with
    | none => simp [loAt] at loFound
    | some lo =>
      rw [loAt, Option.map_some] at loFound
      have loValue := Option.some.inj loFound
      have relAt := relativeSegmentTags_get before after block index inside
      rw [← numbered, List.getElem?_map, ← loValue, segmentNumbers_get inside, Nat.zero_add] at relAt
      cases found : graph.seg.val[lo.val + index]? with
      | none => simp [found] at relAt
      | some rel =>
        rw [found, Option.map_some] at relAt
        exact ⟨start, lo, rel, rfl, rfl, found, Option.some.inj startFound, Option.some.inj relAt⟩

end BeamcProofs.Opt.FullPassSound.Gvn
