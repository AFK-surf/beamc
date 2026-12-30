import BeamcProofs.Opt.Extracted.Dce
import BeamcProofs.Opt.FullPassSound.Gvn.Intervals
import BeamcProofs.Opt.FullPassSound.Gvn.Production
import BeamcProofs.Opt.FullPassSound.Gvn.Segments

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize edgeOf push_ok sidx_ok termTargets vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

/-- The marks for the active successor row agree with its contents.
Unvisited entries carry the sentinel or a prior stamp. -/
structure DedupRow (state : opt.cfg.Dedup) (row : List Std.U32) : Prop where
  stampValid : state.stamp ≠ opt.cfg.NONE
  stampBound : ∀ mark ∈ state.mark.val, mark = opt.cfg.NONE ∨ mark.val ≤ state.stamp.val
  represented : ∀ node : Std.U32, state.mark.val[node.val]? = some state.stamp ↔ node ∈ row
  nodup : row.Nodup

/-- A real deduplicating push either leaves the output alone or appends
the current target and marks its corresponding slot. -/
private theorem production_dedup_push_shape {input output : opt.cfg.Dedup}
    {edges targets : alloc.vec.Vec Std.U32} {node : Std.U32}
    (run : input.push edges node = ok (output, targets)) :
    ∃ mark, input.mark.val[node.val]? = some mark ∧
      if mark = input.stamp
      then output = input ∧ targets = edges
      else output = { input with mark := input.mark.set (UScalar.cast .Usize node) input.stamp } ∧
        targets.val = edges.val ++ [node] := by
  simp only [opt.cfg.Dedup.push, lift, bind_ok, bind_eq_ok] at run
  obtain ⟨mark, read, run⟩ := run
  obtain ⟨inside, value⟩ := vidx_ok _ _ _ read
  have lookup : input.mark.val[node.val]? = some mark := by
    rw [← cast_usize node, List.getElem?_eq_getElem inside, ← value]
  refine ⟨mark, lookup, ?_⟩
  by_cases same : mark = input.stamp
  · simp only [same, bne_self_eq_false, Bool.false_eq_true, ite_false] at run
    cases Result.ok_injective run
    simp [same]
  · have different : (mark != input.stamp) = true := by
      simpa using (fun equal => same (UScalar.eq_of_val_eq equal) : mark.val ≠ input.stamp.val)
    simp only [different, ite_true, bind_eq_ok] at run
    obtain ⟨⟨previous, store⟩, place, run⟩ := run
    change Std.bind (edges.push node) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨pushed, append, run⟩ := run
    obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ place
    cases Result.ok_injective run
    simp only [same, ite_false, true_and]
    exact push_ok _ _ _ append

/-- The CSR row after the real push contains precisely its previous successors
and the new target. Every earlier row remains a prefix of the buffer. -/
theorem production_dedup_push {input output : opt.cfg.Dedup}
    {edges targets : alloc.vec.Vec Std.U32} {node : Std.U32} {earlier row : List Std.U32}
    (valid : DedupRow input row)
    (before : edges.val = earlier ++ row)
    (run : input.push edges node = ok (output, targets)) :
    ∃ newRow, targets.val = earlier ++ newRow ∧ DedupRow output newRow ∧
      ∀ target, target ∈ newRow ↔ target = node ∨ target ∈ row := by
  obtain ⟨mark, lookup, result⟩ := production_dedup_push_shape run
  by_cases same : mark = input.stamp
  · have member := (valid.represented node).mp (same ▸ lookup)
    simp only [same, ite_true] at result
    obtain ⟨rfl, rfl⟩ := result
    refine ⟨row, before, valid, ?_⟩
    intro target
    exact ⟨Or.inr, fun h => h.elim (fun eq => eq ▸ member) id⟩
  · rw [ite_eq_right same] at result
    obtain ⟨rfl, appended⟩ := result
    have fresh : node ∉ row := fun member => same (Option.some.inj
      (lookup.symm.trans ((valid.represented node).mpr member)))
    refine ⟨row ++ [node], by simpa [before, List.append_assoc] using appended,
      ⟨valid.stampValid, ?_, ?_, List.nodup_append.mpr ⟨valid.nodup, List.nodup_singleton _,
        fun a ha b hb => by
          rw [List.mem_singleton] at hb
          subst hb
          exact fun e => fresh (e ▸ ha)⟩⟩, ?_⟩
    · intro mark present
      change mark ∈ (input.mark.set (UScalar.cast .Usize node) input.stamp).val at present
      rw [alloc.vec.Vec.set_val_eq] at present
      obtain ⟨index, atIndex⟩ := List.mem_iff_getElem?.mp present
      rw [cast_usize] at atIndex
      by_cases here : index = node.val
      · subst index
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp lookup).1] at atIndex
        exact .inr (le_of_eq (congrArg UScalar.val (Option.some.inj atIndex).symm))
      · rw [List.getElem?_set_ne (Ne.symm here)] at atIndex
        exact valid.stampBound mark (List.mem_of_getElem? atIndex)
    · intro target
      change (input.mark.set (UScalar.cast .Usize node) input.stamp).val[target.val]? =
        some input.stamp ↔ target ∈ row ++ [node]
      rw [alloc.vec.Vec.set_val_eq, cast_usize]
      by_cases atTarget : target = node
      · subst target
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp lookup).1]
        simp
      · have notSame : node.val ≠ target.val := fun h => atTarget (UScalar.eq_of_val_eq h.symm)
        rw [List.getElem?_set_ne notSame, valid.represented]
        simp [atTarget]
    · intro target
      rw [List.mem_append, List.mem_singleton, or_comm]

private theorem zeroStamp_valid : (0#u32 : Std.U32) ≠ opt.cfg.NONE := by
  unfold opt.cfg.NONE core.num.U32.MAX
  decide

private theorem empty_dedup_row {state : opt.cfg.Dedup} (valid : state.stamp ≠ opt.cfg.NONE)
    (filled : ∀ mark ∈ state.mark.val, mark = opt.cfg.NONE) : DedupRow state [] := by
  refine ⟨valid, fun mark inMarks => .inl (filled mark inMarks), ?_, List.nodup_nil⟩
  intro node
  constructor
  · intro marked
    exact (valid (filled _ (List.mem_of_getElem? marked))).elim
  · simp

/-- The producer starts with an empty row and a fresh stamp. -/
theorem production_dedup_new {capacity : Std.Usize} {state : opt.cfg.Dedup}
    (run : opt.cfg.Dedup.new capacity = ok state) : DedupRow state [] := by
  rw [opt.cfg.Dedup.new, bind_eq_ok] at run
  obtain ⟨marks, resized, run⟩ := run
  cases Result.ok_injective run
  refine empty_dedup_row zeroStamp_valid ?_
  have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32
    (alloc.vec.Vec.new Std.U32) capacity opt.cfg.NONE rfl
  rw [resized] at spec
  have contents := (WP.spec_ok marks).mp spec
  intro mark present
  change mark ∈ marks.val at present
  rw [contents] at present
  simp [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val,
    List.resize] at present
  exact present.2

private theorem reset_marks {marks cleared : alloc.vec.Vec Std.U32}
    (run : opt.cfg.Dedup.next_list_loop marks 0#usize = ok cleared) :
    ∀ mark ∈ cleared.val, mark = opt.cfg.NONE := by
  unfold opt.cfg.Dedup.next_list_loop at run
  refine Extracted.loop_partial _
    (fun (current, next) => ∀ index < next.val, ∀ mark,
      current.val[index]? = some mark → mark = opt.cfg.NONE)
    (fun output => ∀ mark ∈ output.val, mark = opt.cfg.NONE) ?_ _ ?_ _ run
  · rintro ⟨current, cursor⟩ prior
    constructor
    · intro output leaves
      simp only [opt.cfg.Dedup.next_list_loop.body] at leaves
      split at leaves
      · simp [bind_eq_ok] at leaves
      · rename_i outside
        cases Result.ok_injective leaves
        intro mark present
        obtain ⟨index, atIndex⟩ := List.mem_iff_getElem?.mp present
        have inside := (List.getElem?_eq_some_iff.mp atIndex).1
        have finished : current.val.length ≤ cursor.val := Nat.le_of_not_gt (by simpa using outside)
        exact prior index (by omega) mark atIndex
    · rintro ⟨new, later⟩ advance
      simp only [opt.cfg.Dedup.next_list_loop.body] at advance
      split at advance
      · rw [bind_eq_ok] at advance
        obtain ⟨⟨previous, put⟩, atCursor, advance⟩ := advance
        obtain ⟨inside, _, rfl⟩ := vidx_mut_ok _ _ _ _ atCursor
        change Std.bind (cursor + 1#usize) _ = _ at advance
        rw [bind_eq_ok] at advance
        obtain ⟨next, nextOK, advance⟩ := advance
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective advance))
        have nextAt := add1_ok _ _ nextOK
        intro index before mark present
        change (current.set cursor opt.cfg.NONE).val[index]? = some mark at present
        rw [alloc.vec.Vec.set_val_eq] at present
        by_cases same : index = cursor.val
        · subst index
          rw [List.getElem?_set_self inside] at present
          exact (Option.some.inj present).symm
        · rw [List.getElem?_set_ne (Ne.symm same)] at present
          exact prior index (by change index < next.val at before; omega) mark present
      · simp at advance
  · intro index before
    change index < (0#usize : Std.Usize).val at before
    simp at before

/-- Advancing the producer's stamp empties the row, including on the
sentinel rollover that clears the backing marks. -/
theorem production_dedup_next {input output : opt.cfg.Dedup} {row : List Std.U32}
    (valid : DedupRow input row) (run : input.next_list = ok output) :
    DedupRow output [] := by
  rw [opt.cfg.Dedup.next_list, bind_eq_ok] at run
  obtain ⟨next, advanced, run⟩ := run
  by_cases rollover : next = opt.cfg.NONE
  · rw [ite_eq_left rollover, bind_eq_ok] at run
    obtain ⟨cleared, reset, run⟩ := run
    cases Result.ok_injective run
    exact empty_dedup_row zeroStamp_valid (reset_marks reset)
  · rw [ite_eq_right rollover] at run
    cases Result.ok_injective run
    have arithmetic := UScalar.add_equiv input.stamp (1#u32)
    rw [advanced] at arithmetic
    simp at arithmetic
    have increased : next.val = input.stamp.val + 1 := by simpa using arithmetic.2.1
    refine ⟨rollover, ?_, ?_, List.nodup_nil⟩
    · intro mark present
      change mark = opt.cfg.NONE ∨ mark.val ≤ next.val
      exact (valid.stampBound mark present).imp_right (by omega)
    · intro node
      constructor
      · intro marked
        change input.mark.val[node.val]? = some next at marked
        rcases valid.stampBound next (List.mem_of_getElem? marked) with sentinel | old
        · exact (rollover sentinel).elim
        · omega
      · simp

def succTargetSegment (starts : Slice Std.U32) (blocks : Std.U32)
    (target : ssa.BlockId) (segment : Std.U32) : Prop :=
  target < blocks ∧ starts.val[target.val]? = some segment

private theorem push_block_target {input output : opt.cfg.Dedup}
    {edges targets : alloc.vec.Vec Std.U32} {starts : Slice Std.U32}
    {blocks : Std.U32} {target : ssa.BlockId} {earlier row : List Std.U32}
    (valid : DedupRow input row) (before : edges.val = earlier ++ row)
    (run : (if target < blocks then do
      let index ← lift (UScalar.cast .Usize target)
      let segment ← Slice.index_usize starts index
      input.push edges segment
      else ok (input, edges)) = ok (output, targets)) :
    ∃ newRow, targets.val = earlier ++ newRow ∧ DedupRow output newRow ∧
      ∀ segment, segment ∈ newRow ↔ segment ∈ row ∨ succTargetSegment starts blocks target segment := by
  by_cases inside : target < blocks
  · simp only [inside, ite_true, lift, bind_ok, bind_eq_ok] at run
    obtain ⟨segment, read, pushed⟩ := run
    obtain ⟨inTable, atIndex⟩ := sidx_ok _ _ _ read
    have lookup : starts.val[target.val]? = some segment := by
      rw [← cast_usize target, List.getElem?_eq_getElem inTable, ← atIndex]
    obtain ⟨new, buffer, preserved, exactMembers⟩ := production_dedup_push valid before pushed
    refine ⟨new, buffer, preserved, ?_⟩
    intro member
    rw [exactMembers, succTargetSegment, lookup]
    simp [inside, or_comm, eq_comm]
  · rw [ite_eq_right inside] at run
    cases Result.ok_injective run
    exact ⟨row, before, valid, by simp [succTargetSegment, inside]⟩

private theorem push_switch_targets {cases : alloc.vec.Vec ssa.SwitchCase}
    {blocks : Std.U32} {starts : Slice Std.U32}
    {input output : opt.cfg.Dedup} {edges targets : alloc.vec.Vec Std.U32}
    {earlier row : List Std.U32} {start : Std.Usize}
    (valid : DedupRow input row) (before : edges.val = earlier ++ row)
    (run : opt.cfg.push_term_segs_loop cases blocks starts input edges start =
      ok (output, targets)) :
    ∃ newRow, targets.val = earlier ++ newRow ∧ DedupRow output newRow ∧
      ∀ segment, segment ∈ newRow ↔ segment ∈ row ∨
        ∃ arm ∈ cases.val.drop start.val, succTargetSegment starts blocks arm.target segment := by
  let original (segment : Std.U32) := segment ∈ row ∨
    ∃ arm ∈ cases.val.drop start.val, succTargetSegment starts blocks arm.target segment
  unfold opt.cfg.push_term_segs_loop at run
  refine Extracted.loop_partial _
    (fun (state, buffer, cursor) => ∃ active, buffer.val = earlier ++ active ∧
      DedupRow state active ∧ ∀ segment,
      (segment ∈ active ∨ ∃ arm ∈ cases.val.drop cursor.val,
        succTargetSegment starts blocks arm.target segment) ↔ original segment)
    (fun (state, buffer) => ∃ active, buffer.val = earlier ++ active ∧
      DedupRow state active ∧ ∀ segment, segment ∈ active ↔ original segment)
    ?_ _ ⟨row, before, valid, fun _ => Iff.rfl⟩ _ run
  rintro ⟨state, buffer, cursor⟩ ⟨active, contents, marks, exactMembers⟩
  constructor
  · intro final done
    simp only [opt.cfg.push_term_segs_loop.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i outside
      cases Result.ok_injective done
      have finished : cases.val.length ≤ cursor.val := Nat.le_of_not_gt (by simpa using outside)
      exact ⟨active, contents, marks, by simpa [List.drop_eq_nil_of_le finished] using exactMembers⟩
  · rintro ⟨next, out, later⟩ advance
    simp only [opt.cfg.push_term_segs_loop.body] at advance
    split at advance
    · rw [bind_eq_ok] at advance
      obtain ⟨arm, read, advance⟩ := advance
      rw [bind_eq_ok] at advance
      obtain ⟨⟨state', buffer'⟩, pushed, advance⟩ := advance
      change Std.bind (cursor + 1#usize) _ = _ at advance
      rw [bind_eq_ok] at advance
      obtain ⟨_, nextOK, advance⟩ := advance
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective advance))
      obtain ⟨found, atArm⟩ := vidx_ok _ _ _ read
      obtain ⟨updated, outShape, outMarks, outMembers⟩ := push_block_target marks contents pushed
      refine ⟨updated, outShape, outMarks, ?_⟩
      intro segment
      rw [outMembers segment, add1_ok _ _ nextOK, ← exactMembers segment,
        List.drop_eq_getElem_cons found, ← atArm]
      simp only [List.mem_cons, or_assoc]
      aesop
    · simp at advance

/-- The terminator pass records exactly the segment of every in-range target.
Switch cases and the default are included even when they share a target. -/
theorem production_terminator_successors {term : ssa.SsaTerm}
    {blocks : Std.U32} {starts : Slice Std.U32}
    {input output : opt.cfg.Dedup} {edges targets : alloc.vec.Vec Std.U32}
    {earlier row : List Std.U32}
    (valid : DedupRow input row) (before : edges.val = earlier ++ row)
    (run : opt.cfg.push_term_segs term blocks starts input edges = ok (output, targets)) :
    ∃ newRow, targets.val = earlier ++ newRow ∧ DedupRow output newRow ∧
      ∀ segment, segment ∈ newRow ↔ segment ∈ row ∨
        ∃ target ∈ termTargets term, succTargetSegment starts blocks target segment := by
  cases term <;> simp only [opt.cfg.push_term_segs] at run
  all_goals
    try
      obtain ⟨sameState, sameBuffer⟩ := Prod.mk.inj (Result.ok_injective run)
      rw [← sameState, ← sameBuffer]
      exact ⟨row, before, valid, by simp [termTargets]⟩
  case Jump =>
    obtain ⟨active, contents, marks, members⟩ := push_block_target valid before run
    exact ⟨active, contents, marks, by simpa [termTargets] using members⟩
  case Branch =>
    rw [bind_eq_ok] at run
    obtain ⟨⟨midState, midBuffer⟩, pushed, run⟩ := run
    obtain ⟨firstRow, firstBuffer, firstMarks, firstMembers⟩ :=
      push_block_target valid before pushed
    obtain ⟨secondRow, secondBuffer, secondMarks, secondMembers⟩ :=
      push_block_target firstMarks firstBuffer run
    refine ⟨secondRow, secondBuffer, secondMarks, ?_⟩
    intro segment
    rw [secondMembers, firstMembers]
    simp [termTargets, or_assoc]
  case Switch =>
    rw [bind_eq_ok] at run
    obtain ⟨⟨midState, midBuffer⟩, arms, run⟩ := run
    obtain ⟨withArms, armsBuffer, armsMarks, armsMembers⟩ := push_switch_targets valid before arms
    obtain ⟨withDefault, finalBuffer, finalMarks, finalMembers⟩ :=
      push_block_target armsMarks armsBuffer run
    refine ⟨withDefault, finalBuffer, finalMarks, ?_⟩
    intro segment
    simp only [finalMembers, armsMembers, termTargets, UScalar.ofNatCore_val_eq, List.drop_zero,
      List.mem_append, List.mem_map, List.mem_singleton]
    aesop

private theorem push_failure_target {input output : opt.cfg.Dedup}
    {edges targets starts : alloc.vec.Vec Std.U32} {blocks : Std.U32}
    {target : ssa.BlockId} {earlier row : List Std.U32}
    (valid : DedupRow input row) (before : edges.val = earlier ++ row)
    (run : (if target < blocks then do
      let segment ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        starts (UScalar.cast .Usize target)
      let (next, out) ← input.push edges segment
      ok (out, next)
      else ok (edges, input)) = ok (targets, output)) :
    ∃ newRow, targets.val = earlier ++ newRow ∧ DedupRow output newRow ∧
      ∀ segment, segment ∈ newRow ↔ segment ∈ row ∨ succTargetSegment starts.slice blocks target segment := by
  by_cases inside : target < blocks
  · simp only [inside, ite_true, bind_eq_ok] at run
    obtain ⟨segment, read, ⟨_, _⟩, pushed, run⟩ := run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    obtain ⟨inTable, atIndex⟩ := vidx_ok _ _ _ read
    have lookup : starts.slice.val[target.val]? = some segment := by
      change starts.val[target.val]? = some segment
      rw [← cast_usize target, List.getElem?_eq_getElem inTable, ← atIndex]
    obtain ⟨new, buffer, preserved, exactMembers⟩ := production_dedup_push valid before pushed
    refine ⟨new, buffer, preserved, ?_⟩
    intro member
    rw [exactMembers, succTargetSegment, lookup]
    simp [inside, or_comm, eq_comm]
  · rw [ite_eq_right inside] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨row, before, valid, by simp [succTargetSegment, inside]⟩

/-- One failure-edge split appends exactly the failure destination, when it
is in range, and the instruction's success continuation. It then starts
an empty row for the next segment. -/
theorem production_split_successors
    {starts offsets tags rows outputRows edges outputEdges : alloc.vec.Vec Std.U32}
    {input output : opt.cfg.Dedup} {block : ssa.SsaBlock} {blocks : Std.U32}
    {row pc nextPc : Std.Usize} {instruction : ssa.SsaInstr} {failure : ssa.BlockId}
    (instructionAt : block.instrs.val[pc.val]? = some instruction)
    (sideExit : opt.ir.instr_side_exit instruction = ok (some failure))
    (empty : DedupRow input [])
    (run : opt.cfg.build_seg_loop2_loop0.body starts offsets row tags blocks block rows edges
      input pc = ok (cont (outputRows, outputEdges, output, nextPc))) :
    ∃ source continuation : Std.U32, ∃ destinations : List Std.U32,
      (∃ base : Std.U32, ∃ flat : Std.Usize,
        offsets.val[row.val]? = some base ∧
        flat.val = base.val + pc.val ∧ tags.val[flat.val]? = some source) ∧
      continuation.val = source.val + 1 ∧
      outputEdges.val = edges.val ++ destinations ∧
      outputRows.val.map UScalar.val =
        rows.val.map UScalar.val ++ [outputEdges.val.length % 2 ^ 32] ∧
      DedupRow output [] ∧ nextPc.val = pc.val + 1 ∧ destinations.Nodup ∧
      ∀ segment, segment ∈ destinations ↔
        segment = continuation ∨ succTargetSegment starts.slice blocks failure segment := by
  simp only [opt.cfg.build_seg_loop2_loop0.body] at run
  split at run
  · rw [bind_eq_ok] at run
    obtain ⟨readInstruction, read, run⟩ := run
    obtain ⟨inside, stored⟩ := vidx_ok _ _ _ read
    rw [List.getElem?_eq_getElem inside, ← stored] at instructionAt
    cases Option.some.inj instructionAt
    simp only [sideExit, bind_ok, lift] at run
    rw [bind_eq_ok] at run
    obtain ⟨⟨newRows, newEdges, newState⟩, splitResult, run⟩ := run
    change Std.bind (pc + 1#usize) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨_, advanced, run⟩ := run
    obtain ⟨rfl, rfl, rfl, rfl⟩ :=
      Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective run))
    rw [bind_eq_ok] at splitResult
    obtain ⟨⟨failedEdges, failedState⟩, failureRun, splitResult⟩ := splitResult
    obtain ⟨failed, failedContents, failedInvariant, failedMembers⟩ :=
      push_failure_target (edges := edges) (earlier := edges.val) empty (by simp) failureRun
    change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      offsets row) _ = _ at splitResult
    simp only [bind_eq_ok] at splitResult
    obtain ⟨base, offsetRead, flat, flattened, source, atSource, continuation, increment,
      ⟨withContinuation, successors⟩, added, splitResult⟩ := splitResult
    change Std.bind (rows.push (UScalar.cast .U32 successors.len)) _ = _ at splitResult
    simp only [bind_eq_ok] at splitResult
    obtain ⟨outRows, appended, nextState, reset, splitResult⟩ := splitResult
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective splitResult)
    obtain ⟨destinations, contents, recorded, exactMembers⟩ :=
      production_dedup_push failedInvariant failedContents added
    refine ⟨source, continuation, destinations, ?_, ?_, contents, ?_,
      production_dedup_next recorded reset, add1_ok _ _ advanced, recorded.nodup, ?_⟩
    · obtain ⟨lo, loAt⟩ := vidx_ok _ _ _ offsetRead
      obtain ⟨atTag, tagValue⟩ := vidx_ok _ _ _ atSource
      have arithmetic := UScalar.add_equiv (UScalar.cast .Usize base) pc
      rw [flattened] at arithmetic
      simp at arithmetic
      refine ⟨base, flat, ?_, by simpa [cast_usize] using arithmetic.2.1, ?_⟩
      · rw [List.getElem?_eq_getElem lo, ← loAt]
      · rw [List.getElem?_eq_getElem atTag, ← tagValue]
    · have arithmetic := UScalar.add_equiv source (1#u32)
      rw [increment] at arithmetic
      simp at arithmetic
      simpa using arithmetic.2.1
    · rw [push_ok _ _ _ appended, List.map_append, List.map_singleton]
      simp [UScalar.cast_val_eq]
    · intro segment
      rw [exactMembers, failedMembers]
      simp
  · simp at run

/-- An instruction without a side exit leaves its successor row open. -/
private theorem production_without_split
    {starts offsets tags rows outputRows edges outputEdges : alloc.vec.Vec Std.U32}
    {input output : opt.cfg.Dedup} {block : ssa.SsaBlock} {blocks : Std.U32}
    {row pc nextPc : Std.Usize} {instruction : ssa.SsaInstr}
    (instructionAt : block.instrs.val[pc.val]? = some instruction)
    (sideExit : opt.ir.instr_side_exit instruction = ok none)
    (run : opt.cfg.build_seg_loop2_loop0.body starts offsets row tags blocks block rows edges
      input pc = ok (cont (outputRows, outputEdges, output, nextPc))) :
    outputRows = rows ∧ outputEdges = edges ∧ output = input ∧ nextPc.val = pc.val + 1 := by
  simp only [opt.cfg.build_seg_loop2_loop0.body] at run
  split at run
  · rw [bind_eq_ok] at run
    obtain ⟨readInstruction, read, run⟩ := run
    obtain ⟨inside, stored⟩ := vidx_ok _ _ _ read
    rw [List.getElem?_eq_getElem inside, ← stored] at instructionAt
    cases Option.some.inj instructionAt
    simp only [sideExit, bind_ok, lift] at run
    change Std.bind (pc + 1#usize) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨_, advanced, run⟩ := run
    obtain ⟨rfl, rfl, rfl, rfl⟩ :=
      Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective run))
    exact ⟨rfl, rfl, rfl, add1_ok _ _ advanced⟩
  · simp at run

def succSplitDestination (starts offsets tags : alloc.vec.Vec Std.U32)
    (blocks : Std.U32) (row pc : Nat) (failure : ssa.BlockId) (segment : Std.U32) : Prop :=
  (∃ base source, offsets.val[row]? = some base ∧
    tags.val[base.val + pc]? = some source ∧ segment.val = source.val + 1) ∨
  succTargetSegment starts.slice blocks failure segment

def succFailureRows (starts offsets tags : alloc.vec.Vec Std.U32)
    (blocks : Std.U32) (row : Nat) (pc : Nat) : List ssa.SsaInstr → List (Std.U32 → Prop)
  | [] => []
  | instruction :: rest =>
    let remaining := succFailureRows starts offsets tags blocks row (pc + 1) rest
    match edgeOf instruction with
    | none => remaining
    | some target => succSplitDestination starts offsets tags blocks row pc target :: remaining

private def csrRowEnds (offset : Nat) : List (List Std.U32) → List Nat
  | [] => []
  | row :: rest =>
    (offset + row.length) % 2 ^ 32 :: csrRowEnds (offset + row.length) rest

def succRowRecords (actual : List Std.U32) (expected : Std.U32 → Prop) : Prop :=
  actual.Nodup ∧ ∀ segment, segment ∈ actual ↔ expected segment

private theorem succRowRecords_snoc {previous : List (List Std.U32)} {expected : List (Std.U32 → Prop)}
    {current : List Std.U32} {spec : Std.U32 → Prop}
    (rows : List.Forall₂ succRowRecords previous expected) (last : succRowRecords current spec) :
    List.Forall₂ succRowRecords (previous ++ [current]) (expected ++ [spec]) := by
  induction rows with
  | nil => exact .cons last .nil
  | cons first _ ih => exact .cons first ih

private theorem succRowRecords_append
    {left right : List (List Std.U32)} {leftSpec rightSpec : List (Std.U32 → Prop)}
    (first : List.Forall₂ succRowRecords left leftSpec)
    (second : List.Forall₂ succRowRecords right rightSpec) :
    List.Forall₂ succRowRecords (left ++ right) (leftSpec ++ rightSpec) := by
  induction first with
  | nil => exact second
  | cons row _ ih => exact .cons row ih

private theorem csrRowEnds_snoc (offset : Nat) (rows : List (List Std.U32)) (last : List Std.U32) :
    csrRowEnds offset (rows ++ [last]) =
      csrRowEnds offset rows ++ [(offset + rows.flatten.length + last.length) % 2 ^ 32] := by
  induction rows generalizing offset with
  | nil => simp [csrRowEnds]
  | cons row rest ih => simp [csrRowEnds, ih, Nat.add_assoc]

private theorem extracted_side_exit (instruction : ssa.SsaInstr) :
    opt.ir.instr_side_exit instruction = ok (edgeOf instruction) := by
  cases instruction <;> rfl

/-- Every split inside a block contributes its failure and continuation row,
in instruction order, and the terminator's row is left open. -/
theorem production_block_split_rows
    {starts offsets tags rows outputRows edges outputEdges : alloc.vec.Vec Std.U32}
    {input output : opt.cfg.Dedup} {block : ssa.SsaBlock} {blocks : Std.U32}
    {row pc : Std.Usize} {term : ssa.SsaTerm}
    (empty : DedupRow input [])
    (run : opt.cfg.build_seg_loop2_loop0 starts offsets row tags rows edges blocks input block pc =
      ok (outputRows, outputEdges, output, term)) :
    ∃ completed, outputEdges.val = edges.val ++ completed.flatten ∧
      outputRows.val.map UScalar.val = rows.val.map UScalar.val ++ csrRowEnds edges.val.length completed ∧
      List.Forall₂ succRowRecords completed
        (succFailureRows starts offsets tags blocks row.val pc.val (block.instrs.val.drop pc.val)) ∧
      DedupRow output [] ∧ term = block.term := by
  let pending (cursor : Nat) :=
    succFailureRows starts offsets tags blocks row.val cursor (block.instrs.val.drop cursor)
  unfold opt.cfg.build_seg_loop2_loop0 at run
  refine Extracted.loop_partial _
    (fun (ends, buffer, marks, cursor) => ∃ completed expected,
      buffer.val = edges.val ++ completed.flatten ∧
      ends.val.map UScalar.val = rows.val.map UScalar.val ++ csrRowEnds edges.val.length completed ∧
      List.Forall₂ succRowRecords completed expected ∧ expected ++ pending cursor.val = pending pc.val ∧
      DedupRow marks [])
    (fun (ends, buffer, marks, term) => ∃ completed,
      buffer.val = edges.val ++ completed.flatten ∧
      ends.val.map UScalar.val = rows.val.map UScalar.val ++ csrRowEnds edges.val.length completed ∧
      List.Forall₂ succRowRecords completed (pending pc.val) ∧ DedupRow marks [] ∧ term = block.term)
    ?_ _ ⟨[], [], by simp, by simp [csrRowEnds], .nil, rfl, empty⟩ _ run
  rintro ⟨ends, buffer, marks, cursor⟩ ⟨completed, expected, contents, cuts, recorded, remaining, empty⟩
  constructor
  · intro final done
    simp only [opt.cfg.build_seg_loop2_loop0.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i outside
      cases Result.ok_injective done
      have exhausted : block.instrs.val.length ≤ cursor.val := Nat.le_of_not_gt (by simpa using outside)
      have allRows : expected = pending pc.val := by
        simpa [pending, List.drop_eq_nil_of_le exhausted, succFailureRows] using remaining
      exact ⟨completed, contents, cuts, allRows ▸ recorded, empty, rfl⟩
  · rintro ⟨outputEnds, outputBuffer, outputMarks, next⟩ step
    by_cases inBlock : cursor < block.instrs.len
    · have inside : cursor.val < block.instrs.val.length := by simpa using inBlock
      let instruction := block.instrs.val[cursor.val]
      have read : block.instrs.val[cursor.val]? = some instruction :=
        List.getElem?_eq_getElem inside
      have unroll : pending cursor.val =
          match edgeOf instruction with
          | none => pending (cursor.val + 1)
          | some target => succSplitDestination starts offsets tags blocks row.val cursor.val target ::
              pending (cursor.val + 1) := by
        simp only [pending, List.drop_eq_getElem_cons inside, succFailureRows, instruction]
      cases successor : edgeOf instruction with
      | none =>
        have checked : opt.ir.instr_side_exit instruction = ok none :=
          (extracted_side_exit instruction).trans (congrArg ok successor)
        obtain ⟨rfl, rfl, rfl, nextAt⟩ := production_without_split read checked step
        refine ⟨completed, expected, contents, cuts, recorded, ?_, empty⟩
        have nextRows : pending cursor.val = pending (cursor.val + 1) := by
          simpa only [successor] using unroll
        simpa only [nextAt, ← nextRows] using remaining
      | some failure =>
        have checked : opt.ir.instr_side_exit instruction = ok (some failure) :=
          (extracted_side_exit instruction).trans (congrArg ok successor)
        obtain ⟨source, continuation, successors, ⟨base, flat, baseAt, flatAt, sourceAt⟩,
          continuationAt, outputContents, boundaries, nextEmpty, nextAt, nodupS, members⟩ :=
          production_split_successors read checked empty step
        have rowExact : succRowRecords successors
            (succSplitDestination starts offsets tags blocks row.val cursor.val failure) := by
          refine ⟨nodupS, fun segment => ?_⟩
          rw [members, succSplitDestination]
          refine or_congr ?_ Iff.rfl
          constructor
          · rintro rfl
            exact ⟨base, source, baseAt, by simpa [flatAt] using sourceAt, continuationAt⟩
          · rintro ⟨otherBase, otherSource, otherBaseAt, otherSourceAt, continued⟩
            have sameBase := Option.some.inj (baseAt.symm.trans otherBaseAt)
            subst otherBase
            rw [← flatAt] at otherSourceAt
            have sameSource := Option.some.inj (sourceAt.symm.trans otherSourceAt)
            subst otherSource
            exact UScalar.eq_of_val_eq (continued.trans continuationAt.symm)
        refine ⟨completed ++ [successors], expected ++ [_], ?_, ?_,
          succRowRecords_snoc recorded rowExact, ?_, nextEmpty⟩
        · simp [outputContents, contents, List.append_assoc]
        · rw [boundaries, cuts, csrRowEnds_snoc, List.append_assoc, outputContents, contents]
          simp [Nat.add_assoc]
        · rw [nextAt, List.append_assoc, List.singleton_append]
          simpa only [successor, unroll] using remaining
    · simp [opt.cfg.build_seg_loop2_loop0.body, inBlock] at step

def succTerminatorRow (starts : Slice Std.U32) (blocks : Std.U32)
    (term : ssa.SsaTerm) (segment : Std.U32) : Prop :=
  ∃ target ∈ termTargets term, succTargetSegment starts blocks target segment

def succFunctionRows (starts offsets tags : alloc.vec.Vec Std.U32)
    (blocks : Std.U32) (row : Nat) : List ssa.SsaBlock → List (Std.U32 → Prop)
  | [] => []
  | block :: rest =>
    succFailureRows starts offsets tags blocks row 0 block.instrs.val ++
      succTerminatorRow starts.slice blocks block.term :: succFunctionRows starts offsets tags blocks (row + 1) rest

private def csrRowStarts (offset : Nat) : List (List Std.U32) → List Nat
  | [] => []
  | row :: rest => offset % 2 ^ 32 :: csrRowStarts (offset + row.length) rest

private theorem csrRowStarts_append (base : Nat) (a b : List (List Std.U32)) :
    csrRowStarts base (a ++ b) =
      csrRowStarts base a ++ csrRowStarts (base + a.flatten.length) b := by
  induction a generalizing base with
  | nil => simp [csrRowStarts]
  | cons row rest ih => simp [csrRowStarts, ih, Nat.add_assoc]

private theorem starts_with_final_row (base : Nat) (split : List (List Std.U32))
    (last : List Std.U32) :
    csrRowStarts base (split ++ [last]) = base % 2 ^ 32 :: csrRowEnds base split := by
  induction split generalizing base with
  | nil => rfl
  | cons row rest ih => simp [csrRowStarts, csrRowEnds, ih]

/-- The whole function's production loop records the source CFG's side-exit
and terminator rows in order, with CSR offsets to the flattened rows. -/
theorem production_function_successors
    {source : alloc.vec.Vec ssa.SsaBlock} {start : Std.Usize} {blocks : Std.U32}
    {starts offsets tags rows outputRows edges outputEdges : alloc.vec.Vec Std.U32}
    {input : opt.cfg.Dedup} {active : List Std.U32}
    (valid : DedupRow input active)
    (run : opt.cfg.build_seg_loop2 source source.len starts offsets start tags
      rows edges blocks input = ok (outputRows, outputEdges)) :
    ∃ completed, outputEdges.val = edges.val ++ completed.flatten ∧
      outputRows.val.map UScalar.val = rows.val.map UScalar.val ++ csrRowStarts edges.val.length completed ∧
      List.Forall₂ succRowRecords completed
        (succFunctionRows starts offsets tags blocks start.val (source.val.drop start.val)) := by
  let pending (cursor : Nat) := succFunctionRows starts offsets tags blocks cursor (source.val.drop cursor)
  unfold opt.cfg.build_seg_loop2 at run
  refine Extracted.loop_partial _
    (fun (cursor, cuts, buffer, marks) => ∃ completed expected activeRow,
      buffer.val = edges.val ++ completed.flatten ∧
      cuts.val.map UScalar.val = rows.val.map UScalar.val ++ csrRowStarts edges.val.length completed ∧
      List.Forall₂ succRowRecords completed expected ∧ expected ++ pending cursor.val = pending start.val ∧
      DedupRow marks activeRow)
    (fun (cuts, buffer) => ∃ completed,
      buffer.val = edges.val ++ completed.flatten ∧
      cuts.val.map UScalar.val = rows.val.map UScalar.val ++ csrRowStarts edges.val.length completed ∧
      List.Forall₂ succRowRecords completed (pending start.val))
    ?_ _ ⟨[], [], active, by simp, by simp [csrRowStarts], .nil, rfl, valid⟩ _ run
  rintro ⟨cursor, cuts, buffer, marks⟩
    ⟨completed, expected, activeRow, contents, boundaries, recorded, remaining, valid⟩
  constructor
  · intro final done
    simp only [opt.cfg.build_seg_loop2.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i outside
      cases Result.ok_injective done
      have finished : source.val.length ≤ cursor.val := Nat.le_of_not_gt (by simpa using outside)
      have allRows : expected = pending start.val := by
        simpa [pending, List.drop_eq_nil_of_le finished, succFunctionRows] using remaining
      exact ⟨completed, contents, boundaries, allRows ▸ recorded⟩
  · rintro ⟨next, outputCuts, outputBuffer, outputMarks⟩ step
    simp only [opt.cfg.build_seg_loop2.body] at step
    split at step
    · simp only [lift, bind_ok, bind_eq_ok] at step
      obtain ⟨block, read, openCuts, opened, resetMarks, reset, ⟨closedCuts, closedBuffer, closedMarks, term⟩,
        splits, step⟩ := step
      change Std.bind (opt.cfg.push_term_segs term blocks starts.deref closedMarks closedBuffer) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨⟨afterMarks, afterBuffer⟩, terminated, step⟩ := step
      change Std.bind (cursor + 1#usize) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨_, advanced, step⟩ := step
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      obtain ⟨inside, stored⟩ := vidx_ok _ _ _ read
      obtain ⟨splitRows, splitContents, splitBoundaries, splitRecords, atTerm, rfl⟩ :=
        production_block_split_rows (production_dedup_next valid reset) splits
      obtain ⟨last, finalContents, finalMarks, lastMembers⟩ :=
        production_terminator_successors atTerm (by simpa using splitContents) terminated
      have termRecord : succRowRecords last (succTerminatorRow starts.slice blocks block.term) := by
        refine ⟨finalMarks.nodup, fun segment => ?_⟩
        simpa [succTerminatorRow, succTargetSegment, alloc.vec.Vec.val] using lastMembers segment
      let specs := succFailureRows starts offsets tags blocks cursor.val 0 block.instrs.val ++
        [succTerminatorRow starts.slice blocks block.term]
      have seen : List.Forall₂ succRowRecords (splitRows ++ [last]) specs := by
        apply succRowRecords_snoc _ termRecord
        simpa only [UScalar.ofNatCore_val_eq, List.drop_zero] using splitRecords
      refine ⟨completed ++ (splitRows ++ [last]), expected ++ specs, last, ?_, ?_,
        succRowRecords_append recorded seen, ?_, finalMarks⟩
      · simp [finalContents, contents, List.append_assoc]
      · have size : buffer.val.length = edges.val.length + completed.flatten.length := by
          simpa only [List.length_append] using congrArg List.length contents
        rw [splitBoundaries, push_ok _ _ _ opened, List.map_append, List.map_singleton,
          csrRowStarts_append, starts_with_final_row, boundaries]
        simp [UScalar.cast_val_eq, size, List.append_assoc]
      · have nextAt := add1_ok _ _ advanced
        rw [nextAt, List.append_assoc]
        have atBlock : pending cursor.val = specs ++ pending (cursor.val + 1) := by
          simp [pending, List.drop_eq_getElem_cons inside, ← stored, succFunctionRows, specs]
        simpa only [← atBlock] using remaining
    · simp at step

/-- The edge buffer immediately before the production solver. The bound
covers the actual narrow offsets, including the final sentinel offset. -/
def SegmentEdgesFit (f : ssa.SsaFunction) (graph : opt.cfg.SegCfg) : Prop :=
  ∀ (capacity : Std.Usize) (dedup : opt.cfg.Dedup) (starts edges : alloc.vec.Vec Std.U32),
    (UScalar.cast .Usize graph.total) + 1#usize = ok capacity →
    opt.cfg.Dedup.new capacity = ok dedup →
    opt.cfg.build_seg_loop2 f.blocks f.blocks.len graph.seg_start graph.ibase 0#usize graph.iseg
      (alloc.vec.Vec.with_capacity Std.U32 capacity) (alloc.vec.Vec.new Std.U32)
      (UScalar.cast .U32 f.blocks.len) dedup = ok (starts, edges) →
    edges.val.length < 2 ^ 32

private theorem production_dominator_input_with_bound {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    (run : opt.cfg.build_seg f = ok graph) :
    ∃ (starts edges : alloc.vec.Vec Std.U32) (rows : List (List Std.U32)),
      opt.cfg.dom_intervals (UScalar.cast .Usize graph.total) starts.deref edges.deref =
        ok (graph.dom_pre, graph.dom_last) ∧
      (SegmentEdgesFit f graph → edges.val.length < 2 ^ 32) ∧
      edges.val = rows.flatten ∧
      starts.val.map UScalar.val = csrRowStarts 0 rows ++ [edges.val.length % 2 ^ 32] ∧
      List.Forall₂ succRowRecords rows
        (succFunctionRows graph.seg_start graph.ibase graph.iseg
          (UScalar.cast .U32 f.blocks.len) 0 f.blocks.val) := by
  simp only [opt.cfg.build_seg, bind_eq_ok, lift, bind_ok] at run
  obtain ⟨_, _, _, _, ⟨starts, offsets, tags, total⟩, _, run⟩ := run
  change Std.bind (offsets.push (UScalar.cast .U32 tags.len)) _ = _ at run
  simp only [bind_eq_ok] at run
  obtain ⟨withEnd, _, capacity, capacityAt, dedup, initialized, ⟨successorStarts, edges⟩, built, run⟩ := run
  change Std.bind (successorStarts.push (UScalar.cast .U32 edges.len)) _ = _ at run
  simp only [bind_eq_ok] at run
  obtain ⟨allStarts, endAdded, ⟨pre, last⟩, dominated, run⟩ := run
  cases Result.ok_injective run
  obtain ⟨rows, contents, offsets, rowSpec⟩ :=
    production_function_successors (production_dedup_new initialized) built
  refine ⟨allStarts, edges, rows, dominated,
    (fun bound => bound capacity dedup successorStarts edges capacityAt initialized built), ?_, ?_, ?_⟩
  · simpa [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val] using contents
  · rw [push_ok _ _ _ endAdded, List.map_append, List.map_singleton, offsets]
    simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.val,
      alloc.vec.Vec.from, Slice.from_val, UScalar.cast_val_eq]
  · simpa only [UScalar.ofNatCore_val_eq, List.drop_zero] using rowSpec

/-- The production dominator computation receives the exact successor rows
and their recorded offsets from the same successful graph build. -/
theorem production_dominator_input {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    (run : opt.cfg.build_seg f = ok graph) :
    ∃ (starts edges : alloc.vec.Vec Std.U32) (rows : List (List Std.U32)),
      opt.cfg.dom_intervals (UScalar.cast .Usize graph.total) starts.deref edges.deref =
        ok (graph.dom_pre, graph.dom_last) ∧
      edges.val = rows.flatten ∧
      starts.val.map UScalar.val = csrRowStarts 0 rows ++ [edges.val.length % 2 ^ 32] ∧
      List.Forall₂ succRowRecords rows
        (succFunctionRows graph.seg_start graph.ibase graph.iseg
          (UScalar.cast .U32 f.blocks.len) 0 f.blocks.val) := by
  obtain ⟨starts, edges, rows, solved, _, contents, positions, recorded⟩ :=
    production_dominator_input_with_bound run
  exact ⟨starts, edges, rows, solved, contents, positions, recorded⟩

private theorem succFailureRows_size (starts offsets tags : alloc.vec.Vec Std.U32)
    (blocks : Std.U32) (row pc : Nat) (instructions : List ssa.SsaInstr) :
    (succFailureRows starts offsets tags blocks row pc instructions).length = sideExitCount instructions := by
  induction instructions generalizing pc with
  | nil => rfl
  | cons instruction rest ih =>
    cases exit : edgeOf instruction <;> simp [succFailureRows, sideExitCount, exit, ih]

private theorem succFunctionRows_size (starts offsets tags : alloc.vec.Vec Std.U32)
    (blocks : Std.U32) (row : Nat) (source : List ssa.SsaBlock) :
    (succFunctionRows starts offsets tags blocks row source).length = segmentCount source := by
  induction source generalizing row with
  | nil => rfl
  | cons block rest ih =>
    simp only [succFunctionRows, List.length_append, List.length_cons, succFailureRows_size, ih,
      segmentCount, List.map_cons, List.sum_cons]
    omega

private theorem csrRowStarts_size (offset : Nat) (rows : List (List Std.U32)) :
    (csrRowStarts offset rows).length = rows.length := by
  induction rows generalizing offset with
  | nil => rfl
  | cons row rest ih => simp [csrRowStarts, ih]

/-- The actual solver receives a row start for each segment and one final offset. -/
theorem production_dominator_input_sized {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    (run : opt.cfg.build_seg f = ok graph) :
    ∃ starts edges : alloc.vec.Vec Std.U32,
      opt.cfg.dom_intervals (UScalar.cast .Usize graph.total) starts.deref edges.deref =
        ok (graph.dom_pre, graph.dom_last) ∧
      starts.val.length = graph.total.val + 1 := by
  obtain ⟨starts, edges, rows, solved, _, positions, records⟩ := production_dominator_input run
  have total := (production_segments run).2.2.1
  rw [numberBlocks_total, Nat.zero_add] at total
  have size := records.length_eq
  rw [succFunctionRows_size] at size
  have boundaryLength := congrArg List.length positions
  simp only [List.length_map, List.length_append, List.length_singleton, csrRowStarts_size] at boundaryLength
  exact ⟨starts, edges, solved, by omega⟩

private theorem dominator_scalar_lookup
    {table : alloc.vec.Vec Std.U32} {node label : Std.U32}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      table (UScalar.cast .Usize node) = ok label) :
    table.val[node.val]? = some label := by
  obtain ⟨inside, found⟩ := vidx_ok _ _ _ read
  rw [← cast_usize node, List.getElem?_eq_getElem inside, ← found]

private theorem checked_solver_dominates {graph : opt.cfg.SegCfg}
    {starts edges : alloc.vec.Vec Std.U32}
    (numbered : opt.cfg.dom_intervals (UScalar.cast .Usize graph.total) starts.deref edges.deref =
      ok (graph.dom_pre, graph.dom_last))
    (sized : starts.val.length = graph.total.val + 1)
    {definition use : Std.U32}
    (checked : graph.dominates (UScalar.cast .Usize definition) (UScalar.cast .Usize use) = ok true) :
    CsrDominates starts.deref edges.deref definition use := by
  obtain ⟨first, current, last, firstRead, currentRead, lastRead, knownFirst, knownCurrent, lo, hi⟩ :=
    production_segment_dominance checked
  have nonempty : UScalar.cast .Usize graph.total ≠ 0#usize := by
    intro empty
    have zeroRun := numbered
    rw [empty, opt.cfg.dom_intervals, bind_eq_ok] at zeroRun
    obtain ⟨emptyPre, allocated, zeroRun⟩ := zeroRun
    have nothing : emptyPre = graph.dom_pre := by
      simp only [ite_true] at zeroRun
      exact (Prod.mk.inj (Result.ok_injective zeroRun)).1
    have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
      0#usize opt.cfg.NONE rfl
    rw [allocated] at spec
    have emptyPreLength : graph.dom_pre.val.length = 0 := by
      rw [← nothing, (WP.spec_ok emptyPre).mp spec, List.resize_length]
      rfl
    obtain ⟨inside, _⟩ := vidx_ok _ _ _ firstRead
    omega
  obtain ⟨computation⟩ := production_dominator_computation nonempty numbered
  have completeStarts : (UScalar.cast .Usize graph.total).val < starts.deref.val.length := by
    simp [sized]
  have validCount : (UScalar.cast .Usize graph.total).val ≤ opt.cfg.NONE.val := by
    have before : graph.total.val < 2 ^ 32 := graph.total.bv.isLt
    have maxValue : opt.cfg.NONE.val = 2 ^ 32 - 1 := by
      unfold opt.cfg.NONE core.num.U32.MAX
      rfl
    rw [cast_usize, maxValue]
    omega
  exact computation.interval_dominates completeStarts validCount
    (dominator_scalar_lookup firstRead) knownFirst (dominator_scalar_lookup currentRead) knownCurrent
    (dominator_scalar_lookup lastRead) lo hi

/-- A positive dominance test in the actual segmentation proves path
dominance in the very graph the extracted algorithm constructed. -/
theorem production_checked_dominates {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    (built : opt.cfg.build_seg f = ok graph)
    {definition use : Std.U32}
    (checked : graph.dominates (UScalar.cast .Usize definition) (UScalar.cast .Usize use) = ok true) :
    ∃ starts edges : alloc.vec.Vec Std.U32,
      opt.cfg.dom_intervals (UScalar.cast .Usize graph.total) starts.deref edges.deref =
        ok (graph.dom_pre, graph.dom_last) ∧
      CsrDominates starts.deref edges.deref definition use := by
  obtain ⟨starts, edges, numbered, sized⟩ := production_dominator_input_sized built
  exact ⟨starts, edges, numbered, checked_solver_dominates numbered sized checked⟩

/-- An edge in the source segment layout, including terminators and both
outcomes of side-exiting instructions. -/
def SegmentSuccessor (f : ssa.SsaFunction) (graph : opt.cfg.SegCfg)
    (source target : Std.U32) : Prop :=
  ∃ row : Std.U32 → Prop,
    (succFunctionRows graph.seg_start graph.ibase graph.iseg
      (UScalar.cast .U32 f.blocks.len) 0 f.blocks.val)[source.val]? = some row ∧ row target

private theorem scalar_at_mapped {values : List Std.U32} {index expected : Nat}
    (read : (values.map UScalar.val)[index]? = some expected) :
    ∃ found : Std.U32, values[index]? = some found ∧ found.val = expected := by
  rw [List.getElem?_map] at read
  cases original : values[index]? with
  | none => simp [original] at read
  | some value =>
    rw [original, Option.map_some] at read
    exact ⟨value, rfl, Option.some.inj read⟩

private theorem csr_row_members {starts edges : alloc.vec.Vec Std.U32}
    {rows : List (List Std.U32)} {source target : Std.U32} {row : List Std.U32}
    (edgesAreRows : edges.val = rows.flatten)
    (positions : starts.val.map UScalar.val = csrRowStarts 0 rows ++ [edges.val.length % 2 ^ 32])
    (fits : edges.val.length < 2 ^ 32)
    (selected : rows[source.val]? = some row) :
    CsrSuccessor starts.deref edges.deref source target ↔ target ∈ row := by
  obtain ⟨inside, atRow⟩ := List.getElem?_eq_some_iff.mp selected
  let earlier := rows.take source.val
  let later := rows.drop (source.val + 1)
  have decomposition : earlier ++ row :: later = rows := by
    have join := List.take_append_drop source.val rows
    rw [List.drop_eq_getElem_cons inside, atRow] at join
    exact join
  have rowNumber : earlier.length = source.val := by
    simp [earlier, Nat.min_eq_left (Nat.le_of_lt inside)]
  have data : edges.val = earlier.flatten ++ (row ++ later.flatten) := by
    rw [edgesAreRows, ← decomposition, List.flatten_append, List.flatten_cons]
  have dataSize : edges.val.length = earlier.flatten.length + row.length + later.flatten.length := by
    rw [data]
    simp [Nat.add_assoc]
  have numeric : starts.val.map UScalar.val = csrRowStarts 0 (rows ++ [[]]) := by
    rw [positions, csrRowStarts_append, ← edgesAreRows]
    simp [csrRowStarts]
  have splitPositions : starts.val.map UScalar.val = csrRowStarts 0 earlier ++
      csrRowStarts earlier.flatten.length (row :: (later ++ [[]])) := by
    rw [numeric, ← decomposition, List.append_assoc, List.cons_append, csrRowStarts_append]
    simp
  have leftRead : (starts.val.map UScalar.val)[source.val]? = some earlier.flatten.length := by
    rw [splitPositions, List.getElem?_append_right (by simp [csrRowStarts_size, rowNumber])]
    rw [csrRowStarts_size, rowNumber, Nat.sub_self]
    change some (earlier.flatten.length % 2 ^ 32) = some earlier.flatten.length
    rw [Nat.mod_eq_of_lt (by omega : earlier.flatten.length < 2 ^ 32)]
  have rightRead : (starts.val.map UScalar.val)[source.val + 1]? =
      some (earlier.flatten.length + row.length) := by
    rw [splitPositions, List.getElem?_append_right (by simp [csrRowStarts_size, rowNumber])]
    have next : source.val + 1 - source.val = 1 := by omega
    have noWrap : earlier.flatten.length + row.length < 2 ^ 32 := by omega
    rw [csrRowStarts_size, rowNumber, next]
    cases later <;>
      change some ((earlier.flatten.length + row.length) % 2 ^ 32) =
        some (earlier.flatten.length + row.length) <;>
      rw [Nat.mod_eq_of_lt noWrap]
  obtain ⟨first, startsAt, startVal⟩ := scalar_at_mapped leftRead
  obtain ⟨last, endsAt, endVal⟩ := scalar_at_mapped rightRead
  have readSlot {index : Nat} (lo : first.val ≤ index) (hi : index < last.val) :
      edges.val[index]? = row[index - first.val]? := by
    rw [data, List.getElem?_append_right (by omega : earlier.flatten.length ≤ index),
      List.getElem?_append_left (by omega : index - earlier.flatten.length < row.length), startVal]
  constructor
  · rintro ⟨lo, hi, index, loAt, hiAt, lower, upper, found⟩
    have loEq := Option.some.inj (loAt.symm.trans (by simpa [alloc.vec.Vec.val] using startsAt))
    have hiEq := Option.some.inj (hiAt.symm.trans (by simpa [alloc.vec.Vec.val] using endsAt))
    rw [loEq] at lower
    rw [hiEq] at upper
    have fromBuffer : edges.val[index]? = some target := by simpa [alloc.vec.Vec.val] using found
    rw [readSlot lower upper] at fromBuffer
    exact List.mem_of_getElem? fromBuffer
  · intro member
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
    have valid := (List.getElem?_eq_some_iff.mp found).1
    have upper : first.val + index < last.val := by omega
    refine ⟨first, last, first.val + index, ?_, ?_, by omega, upper, ?_⟩
    · simpa [alloc.vec.Vec.val] using startsAt
    · simpa [alloc.vec.Vec.val] using endsAt
    · simpa [alloc.vec.Vec.val] using
        (readSlot (show first.val ≤ first.val + index by omega) upper).trans (by simpa using found)

private theorem rowRecord_at {rows : List (List Std.U32)} {specs : List (Std.U32 → Prop)}
    (records : List.Forall₂ succRowRecords rows specs) (index : Nat) {row : List Std.U32}
    (read : rows[index]? = some row) :
    ∃ spec, specs[index]? = some spec ∧ succRowRecords row spec := by
  induction records generalizing index with
  | nil => simp at read
  | cons records rest ih =>
    cases index with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at read
      subst row
      exact ⟨_, rfl, records⟩
    | succ index => exact ih index read

private theorem csr_layout {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    {starts edges : alloc.vec.Vec Std.U32} {rows : List (List Std.U32)}
    (built : opt.cfg.build_seg f = ok graph)
    (contents : edges.val = rows.flatten)
    (positions : starts.val.map UScalar.val = csrRowStarts 0 rows ++ [edges.val.length % 2 ^ 32])
    (records : List.Forall₂ succRowRecords rows
      (succFunctionRows graph.seg_start graph.ibase graph.iseg (UScalar.cast .U32 f.blocks.len) 0 f.blocks.val)) :
    starts.val.length = graph.total.val + 1 ∧
    (edges.val.length < 2 ^ 32 → ∀ source target,
      CsrSuccessor starts.deref edges.deref source target ↔ SegmentSuccessor f graph source target) := by
  have total := (production_segments built).2.2.1
  rw [numberBlocks_total, Nat.zero_add] at total
  have specsLength := succFunctionRows_size graph.seg_start graph.ibase graph.iseg
    (UScalar.cast .U32 f.blocks.len) 0 f.blocks.val
  rw [← total] at specsLength
  have rowLength := records.length_eq.trans specsLength
  have boundaryLength := congrArg List.length positions
  simp only [List.length_map, List.length_append, List.length_singleton, csrRowStarts_size,
    rowLength] at boundaryLength
  refine ⟨boundaryLength, ?_⟩
  intro fits source target
  by_cases valid : source.val < graph.total.val
  · have rowIn : source.val < rows.length := by omega
    let row := rows[source.val]
    have selected : rows[source.val]? = some row := List.getElem?_eq_getElem rowIn
    obtain ⟨spec, atSpec, record⟩ := rowRecord_at records source.val selected
    rw [csr_row_members contents positions fits selected, record.2 target]
    unfold SegmentSuccessor
    rw [atSpec]
    simp
  · have outside : graph.total.val ≤ source.val := Nat.le_of_not_gt valid
    have notRead : starts.deref.val[source.val + 1]? = none := by
      have upper : starts.val.length ≤ source.val + 1 := by omega
      simpa [alloc.vec.Vec.val] using List.getElem?_eq_none (l := starts.val) upper
    have noRow : (succFunctionRows graph.seg_start graph.ibase graph.iseg
        (UScalar.cast .U32 f.blocks.len) 0 f.blocks.val)[source.val]? = none :=
      List.getElem?_eq_none (specsLength ▸ outside)
    constructor
    · rintro ⟨_, last, _, _, endsAt, _, _, _⟩
      rw [notRead] at endsAt
      cases endsAt
    · rintro ⟨_, observed, _⟩
      rw [noRow] at observed
      cases observed

/-- The actual CSR stores precisely the source segment successors when the
flattened edge offsets fit the Rust U32 table. -/
theorem production_segment_csr {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    (built : opt.cfg.build_seg f = ok graph) :
    ∃ starts edges : alloc.vec.Vec Std.U32,
      opt.cfg.dom_intervals (UScalar.cast .Usize graph.total) starts.deref edges.deref =
        ok (graph.dom_pre, graph.dom_last) ∧
      starts.val.length = graph.total.val + 1 ∧
      (edges.val.length < 2 ^ 32 → ∀ source target,
        CsrSuccessor starts.deref edges.deref source target ↔ SegmentSuccessor f graph source target) := by
  obtain ⟨starts, edges, rows, solved, contents, positions, records⟩ :=
    production_dominator_input built
  exact ⟨starts, edges, solved, csr_layout built contents positions records⟩

/-- The same production CSR correspondence, with the bound discharged
on the edge buffer the graph constructor actually passed to the solver. -/
theorem production_segment_csr_bounded {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    (built : opt.cfg.build_seg f = ok graph) (bound : SegmentEdgesFit f graph) :
    ∃ starts edges : alloc.vec.Vec Std.U32,
      opt.cfg.dom_intervals (UScalar.cast .Usize graph.total) starts.deref edges.deref =
        ok (graph.dom_pre, graph.dom_last) ∧
      starts.val.length = graph.total.val + 1 ∧
      (∀ source target,
        CsrSuccessor starts.deref edges.deref source target ↔ SegmentSuccessor f graph source target) ∧
      (∀ definition use,
        graph.dominates (UScalar.cast .Usize definition) (UScalar.cast .Usize use) = ok true →
        CsrDominates starts.deref edges.deref definition use) := by
  obtain ⟨starts, edges, rows, solved, width, contents, positions, records⟩ :=
    production_dominator_input_with_bound built
  obtain ⟨sized, layout⟩ := csr_layout built contents positions records
  exact ⟨starts, edges, solved, sized, layout (width bound),
    fun _ _ checked => checked_solver_dominates solved sized checked⟩

/-- Every path through the source segment layout from entry to the use
visits the definition segment. -/
def SegmentDominates (f : ssa.SsaFunction) (graph : opt.cfg.SegCfg)
    (definition use : Std.U32) : Prop :=
  definition = 0#u32 ∨
    ¬Relation.ReflTransGen
      (fun source target => SegmentSuccessor f graph source target ∧ target ≠ definition)
      0#u32 use

private theorem segmentDominates_of_csr {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    {starts edges : Slice Std.U32} {definition use : Std.U32}
    (layout : ∀ source target, CsrSuccessor starts edges source target ↔ SegmentSuccessor f graph source target)
    (dominates : CsrDominates starts edges definition use) :
    SegmentDominates f graph definition use := by
  rcases dominates with entry | every
  · exact Or.inl entry
  · refine Or.inr (fun avoided => every ?_)
    clear every
    induction avoided with
    | refl => exact .refl
    | tail _ step prior => exact prior.tail ⟨(layout _ _).mpr step.1, step.2⟩

/-- The positive production test proves dominance using the edge buffer
constructed by this graph build. -/
theorem production_checked_source_dominates_bounded {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    (built : opt.cfg.build_seg f = ok graph) (fits : SegmentEdgesFit f graph)
    {definition use : Std.U32}
    (checked : graph.dominates (UScalar.cast .Usize definition) (UScalar.cast .Usize use) = ok true) :
    SegmentDominates f graph definition use := by
  obtain ⟨_, _, _, _, layout, dominates⟩ := production_segment_csr_bounded built fits
  exact segmentDominates_of_csr layout (dominates _ _ checked)

/-- If the stored edge offsets fit their U32 representation, the positive
production test also proves dominance in the source segment layout. -/
theorem production_checked_source_dominates {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    (built : opt.cfg.build_seg f = ok graph)
    {definition use : Std.U32}
    (checked : graph.dominates (UScalar.cast .Usize definition) (UScalar.cast .Usize use) = ok true) :
    ∃ starts edges : alloc.vec.Vec Std.U32,
      opt.cfg.dom_intervals (UScalar.cast .Usize graph.total) starts.deref edges.deref =
        ok (graph.dom_pre, graph.dom_last) ∧
      (edges.val.length < 2 ^ 32 → SegmentDominates f graph definition use) := by
  obtain ⟨starts, edges, numbered, sized, layout⟩ := production_segment_csr built
  exact ⟨starts, edges, numbered, fun fits =>
    segmentDominates_of_csr (layout fits) (checked_solver_dominates numbered sized checked)⟩

private theorem succFunctionRows_append (starts offsets tags : alloc.vec.Vec Std.U32)
    (blocks : Std.U32) (row : Nat) (earlier later : List ssa.SsaBlock) :
    succFunctionRows starts offsets tags blocks row (earlier ++ later) =
      succFunctionRows starts offsets tags blocks row earlier ++
        succFunctionRows starts offsets tags blocks (row + earlier.length) later := by
  induction earlier generalizing row with
  | nil => simp [succFunctionRows]
  | cons block rest ih =>
    have next : row + 1 + rest.length = row + (block :: rest).length := by
      simp only [List.length_cons]
      omega
    simp only [List.cons_append, succFunctionRows, ih, next, List.append_assoc]

private theorem succFailureRows_append (starts offsets tags : alloc.vec.Vec Std.U32)
    (blocks : Std.U32) (row pc : Nat) (earlier later : List ssa.SsaInstr) :
    succFailureRows starts offsets tags blocks row pc (earlier ++ later) =
      succFailureRows starts offsets tags blocks row pc earlier ++
        succFailureRows starts offsets tags blocks row (pc + earlier.length) later := by
  induction earlier generalizing pc with
  | nil => simp [succFailureRows]
  | cons instruction rest ih =>
    have next : pc + 1 + rest.length = pc + (instruction :: rest).length := by
      simp only [List.length_cons]
      omega
    cases side : edgeOf instruction <;>
      simp only [List.cons_append, succFailureRows, side, ih, next]

private theorem succFunctionRows_at_block (starts offsets tags : alloc.vec.Vec Std.U32)
    (blocks : Std.U32) (earlier later : List ssa.SsaBlock) (block : ssa.SsaBlock)
    (withinBlock : Nat) :
    (succFunctionRows starts offsets tags blocks 0 (earlier ++ block :: later))[
        segmentCount earlier + withinBlock]? =
      (succFailureRows starts offsets tags blocks earlier.length 0 block.instrs.val ++
        succTerminatorRow starts.slice blocks block.term ::
          succFunctionRows starts offsets tags blocks (earlier.length + 1) later)[withinBlock]? := by
  rw [succFunctionRows_append, List.getElem?_append_right (by rw [succFunctionRows_size]; omega),
    succFunctionRows_size]
  simp [succFunctionRows]

private theorem failureRow_at_instruction (starts offsets tags : alloc.vec.Vec Std.U32)
    (blocks : Std.U32) (block pc : Nat) (earlier later : List ssa.SsaInstr)
    {instruction : ssa.SsaInstr} {target : ssa.BlockId} (side : edgeOf instruction = some target) :
    (succFailureRows starts offsets tags blocks block pc (earlier ++ instruction :: later))[
        sideExitCount earlier]? =
      some (succSplitDestination starts offsets tags blocks block (pc + earlier.length) target) := by
  rw [succFailureRows_append, List.getElem?_append_right (by rw [succFailureRows_size]), succFailureRows_size]
  simp [succFailureRows, side]

private theorem side_exit_successor_row {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    {block : ssa.SsaBlock} {priorBlocks followingBlocks : List ssa.SsaBlock}
    {instruction : ssa.SsaInstr} {before after : List ssa.SsaInstr} {failure : ssa.BlockId}
    (blocks : f.blocks.val = priorBlocks ++ block :: followingBlocks)
    (atInstruction : block.instrs.val = before ++ instruction :: after)
    (side : edgeOf instruction = some failure)
    {source target : Std.U32}
    (atSource : source.val = segmentCount priorBlocks + sideExitCount before)
    (spec : succSplitDestination graph.seg_start graph.ibase graph.iseg
      (UScalar.cast .U32 f.blocks.len) priorBlocks.length before.length failure target) :
    SegmentSuccessor f graph source target := by
  refine ⟨_, ?_, spec⟩
  rw [blocks, atSource, succFunctionRows_at_block, atInstruction]
  have known := failureRow_at_instruction graph.seg_start graph.ibase graph.iseg
    (UScalar.cast .U32 f.blocks.len) priorBlocks.length 0 before after side
  have valid := (List.getElem?_eq_some_iff.mp known).1
  rw [List.getElem?_append_left valid]
  simpa only [Nat.zero_add] using known

/-- A successful side-exiting instruction advances to the next segment. -/
theorem source_success_segment_edge {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    {block : ssa.SsaBlock} {priorBlocks followingBlocks : List ssa.SsaBlock}
    {instruction : ssa.SsaInstr} {before after : List ssa.SsaInstr} {failure : ssa.BlockId}
    (blocks : f.blocks.val = priorBlocks ++ block :: followingBlocks)
    (atInstruction : block.instrs.val = before ++ instruction :: after)
    (side : edgeOf instruction = some failure)
    {source target base : Std.U32}
    (atSource : source.val = segmentCount priorBlocks + sideExitCount before)
    (blockBase : graph.ibase.val[priorBlocks.length]? = some base)
    (atTag : graph.iseg.val[base.val + before.length]? = some source)
    (advance : target.val = source.val + 1) : SegmentSuccessor f graph source target :=
  side_exit_successor_row blocks atInstruction side atSource (Or.inl ⟨base, source, blockBase, atTag, advance⟩)

/-- The failure outcome enters the first segment of its target block. -/
theorem source_failure_segment_edge {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    {block : ssa.SsaBlock} {priorBlocks followingBlocks : List ssa.SsaBlock}
    {instruction : ssa.SsaInstr} {before after : List ssa.SsaInstr} {failure : ssa.BlockId}
    (blocks : f.blocks.val = priorBlocks ++ block :: followingBlocks)
    (atInstruction : block.instrs.val = before ++ instruction :: after)
    (side : edgeOf instruction = some failure)
    {source target : Std.U32}
    (atSource : source.val = segmentCount priorBlocks + sideExitCount before)
    (valid : failure < UScalar.cast .U32 f.blocks.len)
    (atTarget : graph.seg_start.val[failure.val]? = some target) : SegmentSuccessor f graph source target :=
  side_exit_successor_row blocks atInstruction side atSource
    (Or.inr ⟨valid, by simpa [alloc.vec.Vec.val] using atTarget⟩)

/-- The final segment contains each terminator successor. -/
theorem source_terminator_segment_edge {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    {block : ssa.SsaBlock} {priorBlocks followingBlocks : List ssa.SsaBlock}
    (blocks : f.blocks.val = priorBlocks ++ block :: followingBlocks)
    {source target : Std.U32} {destination : ssa.BlockId}
    (atSource : source.val = segmentCount priorBlocks + sideExitCount block.instrs.val)
    (listed : destination ∈ termTargets block.term)
    (valid : destination < UScalar.cast .U32 f.blocks.len)
    (atTarget : graph.seg_start.val[destination.val]? = some target) :
    SegmentSuccessor f graph source target := by
  refine ⟨succTerminatorRow graph.seg_start.slice (UScalar.cast .U32 f.blocks.len) block.term, ?_, ?_⟩
  · rw [blocks, atSource, succFunctionRows_at_block,
      List.getElem?_append_right (by rw [succFailureRows_size]), succFailureRows_size, Nat.sub_self]
    rfl
  · exact ⟨destination, listed, valid, by simpa [alloc.vec.Vec.val] using atTarget⟩

end BeamcProofs.Opt.FullPassSound.Gvn
