import BeamcProofs.Opt.FullPassSound.Gvn.VerifierGraph

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize edgeOf instr_edge_eq push_ok termTargets vidx_ok)

private def checkedTarget (starts : alloc.vec.Vec Std.U32) (count : Nat) (target : ssa.BlockId) : List Nat :=
  if target.val < count then (starts.val[target.val]?).toList.map UScalar.val else []

private theorem write_checked_target {starts prior after : alloc.vec.Vec Std.U32}
    {count : Std.Usize} {target : ssa.BlockId}
    (pushed : (if UScalar.cast .Usize target < count then
      do
        let start ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          starts (UScalar.cast .Usize target)
        alloc.vec.Vec.push prior start
      else ok prior) = ok after) :
    after.val.map UScalar.val = prior.val.map UScalar.val ++ checkedTarget starts count.val target := by
  unfold checkedTarget
  split at pushed
  · rename_i accepted
    have within : target.val < count.val := by simpa only [UScalar.lt_equiv, cast_usize] using accepted
    rw [bind_eq_ok] at pushed
    obtain ⟨start, read, appended⟩ := pushed
    obtain ⟨inside, atStart⟩ := vidx_ok _ _ _ read
    have atTarget : starts.val[target.val]? = some start := by
      simpa only [cast_usize] using (List.getElem?_eq_getElem inside).trans (congrArg some atStart.symm)
    simp [within, atTarget, push_ok _ _ _ appended]
  · rename_i rejected
    have outside : ¬target.val < count.val := by simpa only [UScalar.lt_equiv, cast_usize] using rejected
    rw [← Result.ok_injective pushed]
    simp [outside]

private theorem verifier_terminator_targets {term : ssa.SsaTerm}
    {targets : alloc.vec.Vec (ssa.BlockId × Std.Usize)}
    (run : ssa.verify.term_succs term (alloc.vec.Vec.new _) = ok targets) :
    targets.val.map Prod.fst = termTargets term := by
  cases term <;> simp only [ssa.verify.term_succs, termTargets] at run ⊢
  all_goals try (rw [← Result.ok_injective run]; rfl)
  case Jump =>
    rw [push_ok _ _ _ run]
    rfl
  case Branch =>
    rw [bind_eq_ok] at run
    obtain ⟨first, wroteFirst, wroteNext⟩ := run
    rw [push_ok _ _ _ wroteNext, push_ok _ _ _ wroteFirst]
    rfl
  case Switch =>
    rw [bind_eq_ok] at run
    obtain ⟨cases, wroteCases, wroteDefault⟩ := run
    rw [push_ok _ _ _ wroteDefault, BeamcProofs.Ssa.term_succs_loop_eq _ _ _ wroteCases]
    simp [BeamcProofs.Ssa.succOfCase, List.map_map, Function.comp_def]

private theorem verifier_terminator_row {starts previous result : alloc.vec.Vec Std.U32}
    {count cursor : Std.Usize} {targets : alloc.vec.Vec (ssa.BlockId × Std.Usize)}
    (run : ssa.verify.build_segments_loop2_loop1 count starts previous cursor targets = ok result) :
    result.val.map UScalar.val = previous.val.map UScalar.val ++
      (targets.val.drop cursor.val).flatMap (fun info => checkedTarget starts count.val info.1) := by
  let expected := previous.val.map UScalar.val ++
    (targets.val.drop cursor.val).flatMap (fun info => checkedTarget starts count.val info.1)
  unfold ssa.verify.build_segments_loop2_loop1 at run
  refine Extracted.loop_partial _
    (fun (current, index) => current.val.map UScalar.val ++
      (targets.val.drop index.val).flatMap (fun info => checkedTarget starts count.val info.1) = expected)
    (fun out => out.val.map UScalar.val = expected) ?_ _ rfl _ run
  rintro ⟨current, index⟩ prior
  constructor
  · intro output finished
    simp only [ssa.verify.build_segments_loop2_loop1.body] at finished
    split at finished
    · simp [bind_eq_ok, lift, bind_ok] at finished
    · rename_i stopped
      cases Result.ok_injective finished
      have full : targets.val.length ≤ index.val := Nat.le_of_not_gt (by simpa using stopped)
      simpa [List.drop_eq_nil_of_le full] using prior
  · rintro ⟨following, later⟩ step
    simp only [ssa.verify.build_segments_loop2_loop1.body] at step
    split at step
    · simp only [bind_eq_ok, lift, bind_ok] at step
      obtain ⟨⟨target, nargs⟩, read, step⟩ := step
      change Std.bind (if UScalar.cast .Usize target < count then _ else _) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨pushed, written, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨next, bumped, step⟩ := step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      obtain ⟨inside, atTarget⟩ := vidx_ok _ _ _ read
      change current.val.map UScalar.val ++ (targets.val.drop index.val).flatMap
        (fun info => checkedTarget starts count.val info.1) = expected at prior
      rw [List.drop_eq_getElem_cons inside, ← atTarget, List.flatMap_cons] at prior
      change pushed.val.map UScalar.val ++ (targets.val.drop next.val).flatMap
        (fun info => checkedTarget starts count.val info.1) = expected
      rw [write_checked_target written, List.append_assoc, add1_ok _ _ bumped]
      exact prior
    · simp at step

private def verifierFailureRows (starts : alloc.vec.Vec Std.U32) (count first : Nat) :
    Nat → List ssa.SsaInstr → List (List Nat)
  | _, [] => []
  | offset, instruction :: rest =>
    match edgeOf instruction with
    | none => verifierFailureRows starts count first offset rest
    | some target =>
      (checkedTarget starts count target ++ [first + offset + 1]) ::
        verifierFailureRows starts count first (offset + 1) rest

private def verifierRowEnds (offset : Nat) : List (List Nat) → List Nat
  | [] => []
  | row :: rest =>
    (offset + row.length) % 2 ^ 32 :: verifierRowEnds (offset + row.length) rest

private theorem verifier_add {left right result : Std.U32} (run : left + right = ok result) :
    result.val = left.val + right.val := by
  have calculation := UScalar.add_equiv left right
  rw [run] at calculation
  simp at calculation
  exact calculation.2.1

private theorem verifier_failure_rows {starts indices edges finalIndices finalEdges : alloc.vec.Vec Std.U32}
    {count row cursor : Std.Usize} {block : ssa.SsaBlock} {offset first : Std.U32} {term : ssa.SsaTerm}
    (atStart : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) starts row = ok first)
    (run : ssa.verify.build_segments_loop2_loop0 count starts row indices edges block offset cursor =
      ok (finalIndices, finalEdges, term)) :
    let rows := verifierFailureRows starts count.val first.val offset.val (block.instrs.val.drop cursor.val)
    finalIndices.val.map UScalar.val = indices.val.map UScalar.val ++ verifierRowEnds edges.val.length rows ∧
      finalEdges.val.map UScalar.val = edges.val.map UScalar.val ++ rows.flatten ∧ term = block.term := by
  let rows (offset index : Nat) :=
    verifierFailureRows starts count.val first.val offset (block.instrs.val.drop index)
  let expectedIndices := indices.val.map UScalar.val ++ verifierRowEnds edges.val.length (rows offset.val cursor.val)
  let expectedEdges := edges.val.map UScalar.val ++ (rows offset.val cursor.val).flatten
  unfold ssa.verify.build_segments_loop2_loop0 at run
  refine Extracted.loop_partial _
    (fun (currentIndices, currentEdges, localOffset, atInstruction) =>
      currentIndices.val.map UScalar.val ++
        verifierRowEnds currentEdges.val.length (rows localOffset.val atInstruction.val) = expectedIndices ∧
      currentEdges.val.map UScalar.val ++ (rows localOffset.val atInstruction.val).flatten = expectedEdges)
    (fun (outputIndices, outputEdges, finalTerm) =>
      outputIndices.val.map UScalar.val = expectedIndices ∧ outputEdges.val.map UScalar.val = expectedEdges ∧
      finalTerm = block.term) ?_ _ ⟨rfl, rfl⟩ _ run
  rintro ⟨currentIndices, currentEdges, localOffset, index⟩ ⟨priorIndices, priorEdges⟩
  constructor
  · intro output done
    simp only [ssa.verify.build_segments_loop2_loop0.body] at done
    split at done
    · simp [bind_eq_ok, lift, bind_ok] at done
    · rename_i stopped
      cases Result.ok_injective done
      have full : block.instrs.val.length ≤ index.val := Nat.le_of_not_gt (by simpa using stopped)
      exact ⟨by simpa [rows, List.drop_eq_nil_of_le full, verifierFailureRows, verifierRowEnds] using priorIndices,
        by simpa [rows, List.drop_eq_nil_of_le full, verifierFailureRows] using priorEdges, rfl⟩
  · rintro ⟨nextIndices, nextEdges, nextOffset, nextIndex⟩ step
    simp only [ssa.verify.build_segments_loop2_loop0.body] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨instruction, read, step⟩ := step
      simp only [instr_edge_eq, bind_ok] at step
      obtain ⟨inside, found⟩ := vidx_ok _ _ _ read
      have suffix : block.instrs.val.drop index.val = instruction :: block.instrs.val.drop (index.val + 1) := by
        rw [List.drop_eq_getElem_cons inside, ← found]
      cases side : edgeOf instruction with
      | none =>
        simp only [side, bind_ok] at step
        change Std.bind (index + 1#usize) _ = _ at step
        rw [bind_eq_ok] at step
        obtain ⟨later, bumped, step⟩ := step
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
        simp only [rows, suffix, verifierFailureRows, side] at priorIndices priorEdges
        simpa only [rows, add1_ok _ _ bumped] using And.intro priorIndices priorEdges
      | some target =>
        simp only [side, atStart, lift, bind_ok] at step
        rw [bind_eq_ok] at step
        obtain ⟨⟨pushedIndices, pushedEdges, pushedOffset⟩, writes, step⟩ := step
        change Std.bind (index + 1#usize) _ = _ at step
        rw [bind_eq_ok] at step
        obtain ⟨later, bumped, step⟩ := step
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
        rw [bind_eq_ok] at writes
        obtain ⟨current, formed, writes⟩ := writes
        change Std.bind (if UScalar.cast .Usize target < count then _ else _) _ = _ at writes
        rw [bind_eq_ok] at writes
        obtain ⟨withTarget, wroteTarget, writes⟩ := writes
        rw [bind_eq_ok] at writes
        obtain ⟨continued, continuedBy, writes⟩ := writes
        rw [bind_eq_ok] at writes
        obtain ⟨withContinuation, wroteContinuation, writes⟩ := writes
        rw [bind_eq_ok] at writes
        obtain ⟨advanced, offsetBy, writes⟩ := writes
        rw [bind_eq_ok] at writes
        obtain ⟨withEnd, wroteEnd, writes⟩ := writes
        have nextNumber : continued.val = first.val + localOffset.val + 1 := by
          rw [verifier_add continuedBy, verifier_add formed]
          simp
        have advancing : advanced.val = localOffset.val + 1 := by
          simpa using verifier_add offsetBy
        have extended : withContinuation.val.map UScalar.val = currentEdges.val.map UScalar.val ++
            (checkedTarget starts count.val target ++ [first.val + localOffset.val + 1]) := by
          rw [push_ok _ _ _ wroteContinuation, List.map_append, List.map_singleton, nextNumber,
            write_checked_target wroteTarget, List.append_assoc]
        have endAt : withContinuation.val.length = currentEdges.val.length +
            (checkedTarget starts count.val target ++ [first.val + localOffset.val + 1]).length := by
          simpa only [List.length_map, List.length_append] using congrArg List.length extended
        have lastOffset : (UScalar.cast .U32 withContinuation.len).val = withContinuation.val.length % 2 ^ 32 := by
          simp [UScalar.cast_val_eq]
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective writes)
        simp only [rows, suffix, verifierFailureRows, side] at priorIndices priorEdges
        simp only [rows, add1_ok _ _ bumped, advancing]
        constructor
        · rw [push_ok _ _ _ wroteEnd, List.map_append, List.map_singleton, lastOffset,
            endAt, List.append_assoc, List.singleton_append]
          exact priorIndices
        · rw [extended, List.append_assoc]
          exact priorEdges
    · simp at step

private def verifierBlockRows (starts : alloc.vec.Vec Std.U32) (count row : Nat)
    (block : ssa.SsaBlock) : List (List Nat) :=
  verifierFailureRows starts count (starts.val[row]?.getD 0#u32).val 0 block.instrs.val ++
    [(termTargets block.term).flatMap (checkedTarget starts count)]

private def verifierFunctionRows (starts : alloc.vec.Vec Std.U32) (count : Nat) :
    Nat → List ssa.SsaBlock → List (List Nat)
  | _, [] => []
  | row, block :: rest =>
    verifierBlockRows starts count row block ++ verifierFunctionRows starts count (row + 1) rest

private def verifierRowStarts : Nat → List (List Nat) → List Nat
  | _, [] => []
  | offset, row :: rest =>
    offset % 2 ^ 32 :: verifierRowStarts (offset + row.length) rest

private theorem verifierRowStarts_append (offset : Nat) (left right : List (List Nat)) :
    verifierRowStarts offset (left ++ right) =
      verifierRowStarts offset left ++ verifierRowStarts (offset + left.flatten.length) right := by
  induction left generalizing offset with
  | nil => simp [verifierRowStarts]
  | cons first rest ih => simp [verifierRowStarts, ih, Nat.add_assoc]

private theorem rowStarts_with_final (offset : Nat) (splits : List (List Nat)) (last : List Nat) :
    verifierRowStarts offset (splits ++ [last]) = offset % 2 ^ 32 :: verifierRowEnds offset splits := by
  induction splits generalizing offset with
  | nil => simp [verifierRowStarts, verifierRowEnds]
  | cons first rest ih => simp [verifierRowStarts, verifierRowEnds, ih]

private theorem verifier_function_rows {blocks : alloc.vec.Vec ssa.SsaBlock}
    {starts indices edges outIndices outEdges : alloc.vec.Vec Std.U32} {cursor : Std.Usize}
    (enough : blocks.val.length ≤ starts.val.length)
    (run : ssa.verify.build_segments_loop2 blocks blocks.len starts cursor indices edges =
      ok (outIndices, outEdges)) :
    let rows := verifierFunctionRows starts blocks.val.length cursor.val (blocks.val.drop cursor.val)
    outIndices.val.map UScalar.val = indices.val.map UScalar.val ++ verifierRowStarts edges.val.length rows ∧
      outEdges.val.map UScalar.val = edges.val.map UScalar.val ++ rows.flatten := by
  let rows (index : Nat) := verifierFunctionRows starts blocks.val.length index (blocks.val.drop index)
  let expectedIndices := indices.val.map UScalar.val ++ verifierRowStarts edges.val.length (rows cursor.val)
  let expectedEdges := edges.val.map UScalar.val ++ (rows cursor.val).flatten
  unfold ssa.verify.build_segments_loop2 at run
  refine Extracted.loop_partial _
    (fun (row, currentIndices, currentEdges) =>
      currentIndices.val.map UScalar.val ++ verifierRowStarts currentEdges.val.length (rows row.val) =
        expectedIndices ∧ currentEdges.val.map UScalar.val ++ (rows row.val).flatten = expectedEdges)
    (fun (finalIndices, finalEdges) => finalIndices.val.map UScalar.val = expectedIndices ∧
      finalEdges.val.map UScalar.val = expectedEdges) ?_ _ ⟨rfl, rfl⟩ _ run
  rintro ⟨index, currentIndices, currentEdges⟩ ⟨priorIndices, priorEdges⟩
  constructor
  · intro output done
    simp only [ssa.verify.build_segments_loop2.body] at done
    split at done
    · simp [bind_eq_ok, lift, bind_ok] at done
    · rename_i outside
      cases Result.ok_injective done
      have finished : blocks.val.length ≤ index.val := Nat.le_of_not_gt (by simpa using outside)
      exact ⟨by simpa [rows, List.drop_eq_nil_of_le finished, verifierFunctionRows, verifierRowStarts] using priorIndices,
        by simpa [rows, List.drop_eq_nil_of_le finished, verifierFunctionRows] using priorEdges⟩
  · rintro ⟨laterIndex, laterIndices, laterEdges⟩ step
    simp only [ssa.verify.build_segments_loop2.body] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨block, lookup, step⟩ := step
      simp only [lift, bind_ok] at step
      rw [bind_eq_ok] at step
      obtain ⟨afterStart, writesStart, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨⟨afterSplits, withSplits, last⟩, splits, step⟩ := step
      change Std.bind (ssa.verify.term_succs last _) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨targets, enumerates, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨completed, listed, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨following, bumped, step⟩ := step
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      obtain ⟨inside, blockAt⟩ := vidx_ok _ _ _ lookup
      have baseInside := inside.trans_le enough
      let first := starts.val[index.val]
      have readStart : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          starts index = ok first := by
        rw [alloc.vec.Vec.index_slice_index]
        simp [alloc.vec.Vec.index_usize, first, List.getElem?_eq_getElem baseInside]
      obtain ⟨splitStarts, splitEdges, rfl⟩ := verifier_failure_rows readStart splits
      have lastRow := verifier_terminator_row listed
      simp only [UScalar.ofNatCore_val_eq, List.drop_zero] at lastRow
      change laterEdges.val.map UScalar.val = withSplits.val.map UScalar.val ++
        targets.val.flatMap (fun info => checkedTarget starts blocks.val.length info.1) at lastRow
      rw [← List.flatMap_map Prod.fst (checkedTarget starts blocks.val.length),
        verifier_terminator_targets enumerates] at lastRow
      have baseRead : starts.val[index.val]?.getD 0#u32 = first := by
        simp [first, List.getElem?_eq_getElem baseInside]
      let blockRows := verifierBlockRows starts blocks.val.length index.val block
      have shift : laterIndices.val.map UScalar.val =
          currentIndices.val.map UScalar.val ++ verifierRowStarts currentEdges.val.length blockRows := by
        rw [splitStarts, push_ok _ _ _ writesStart, List.map_append, List.map_singleton,
          List.append_assoc, List.singleton_append, show (UScalar.cast .U32 currentEdges.len).val =
            currentEdges.val.length % 2 ^ 32 by simp [UScalar.cast_val_eq]]
        simp only [blockRows, verifierBlockRows, baseRead, rowStarts_with_final, List.drop_zero,
          UScalar.ofNatCore_val_eq]
        rfl
      have extension : laterEdges.val.map UScalar.val = currentEdges.val.map UScalar.val ++ blockRows.flatten := by
        rw [lastRow, splitEdges]
        simp [blockRows, verifierBlockRows, baseRead, List.append_assoc]
      have extendedLength : laterEdges.val.length = currentEdges.val.length + blockRows.flatten.length := by
        simpa only [List.length_map, List.length_append] using congrArg List.length extension
      change currentIndices.val.map UScalar.val ++ verifierRowStarts currentEdges.val.length (rows index.val) =
        expectedIndices at priorIndices
      change currentEdges.val.map UScalar.val ++ (rows index.val).flatten = expectedEdges at priorEdges
      unfold rows at priorIndices priorEdges
      rw [List.drop_eq_getElem_cons inside, ← blockAt, verifierFunctionRows] at priorIndices priorEdges
      change laterIndices.val.map UScalar.val ++ verifierRowStarts laterEdges.val.length (rows following.val) =
        expectedIndices ∧ laterEdges.val.map UScalar.val ++ (rows following.val).flatten = expectedEdges
      rw [shift, extension, extendedLength, add1_ok _ _ bumped, List.append_assoc, List.append_assoc]
      refine ⟨?_, ?_⟩
      · rw [verifierRowStarts_append] at priorIndices
        exact priorIndices
      · simpa [rows] using priorEdges
    · simp at step

private theorem verifier_actual_csr {f : ssa.SsaFunction} {graph : ssa.verify.SegGraph}
    (built : ssa.verify.build_segments f = ok graph)
    (enough : f.blocks.val.length ≤ graph.base.val.length) :
    let rows := verifierFunctionRows graph.base f.blocks.val.length 0 f.blocks.val
    graph.slist.val.map UScalar.val = rows.flatten ∧
      graph.sstart.val.map UScalar.val =
        verifierRowStarts 0 rows ++ [graph.slist.val.length % 2 ^ 32] := by
  simp only [ssa.verify.build_segments, bind_eq_ok, lift, bind_ok] at built
  obtain ⟨_, _, _, _, ⟨starts, positions, numbers, total⟩, _, built⟩ := built
  change Std.bind (alloc.vec.Vec.push positions (UScalar.cast .U32 numbers.len)) _ = _ at built
  simp only [bind_eq_ok] at built
  obtain ⟨_, _, _, _, ⟨successorStarts, successors⟩, traversed, built⟩ := built
  change Std.bind (alloc.vec.Vec.push successorStarts (UScalar.cast .U32 successors.len)) _ = _ at built
  simp only [bind_eq_ok] at built
  obtain ⟨_, finalOffset, _, _, _, _, _, _, _, _, _, _, _, _, _, _, graphAt⟩ := built
  cases Result.ok_injective graphAt
  obtain ⟨offsets, edges⟩ := verifier_function_rows enough traversed
  have finalValue : (UScalar.cast .U32 successors.len).val = successors.val.length % 2 ^ 32 := by
    simp [UScalar.cast_val_eq]
  refine ⟨?_, ?_⟩
  · simpa [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val] using edges
  · rw [push_ok _ _ _ finalOffset, List.map_append, List.map_singleton, finalValue]
    have empty : (alloc.vec.Vec.new Std.U32).val = [] := rfl
    have startsCorrect : successorStarts.val.map UScalar.val =
        verifierRowStarts 0 (verifierFunctionRows starts f.blocks.val.length 0 f.blocks.val) := by
      simpa [alloc.vec.Vec.with_capacity, empty] using offsets
    rw [startsCorrect]

private theorem verifier_starts_terminal (offset : Nat) (rows : List (List Nat)) :
    verifierRowStarts offset rows ++ [(offset + rows.flatten.length) % 2 ^ 32] =
      verifierRowStarts offset (rows ++ [[]]) := by
  rw [verifierRowStarts_append]
  rfl

private theorem verifier_starts_size {seed : Nat} {rows : List (List Nat)} :
    (verifierRowStarts seed rows).length = rows.length := by
  induction rows generalizing seed with
  | nil => rfl
  | cons first rest ih => simp [verifierRowStarts, ih]

private theorem verifier_scalar_read {values : List Std.U32} {index result : Nat}
    (read : (values.map UScalar.val)[index]? = some result) :
    ∃ inside : index < values.length, values[index].val = result := by
  obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp read
  refine ⟨by simpa using inside, ?_⟩
  simpa only [List.getElem_map] using value

/-- Membership in a mathematical row gives a segment edge read from the
actual verifier CSR, within the extraction's 32-bit successor offsets. -/
private theorem verifier_edge_of_row {graph : ssa.verify.SegGraph} {rows : List (List Nat)}
    {row : List Nat} {source target : Nat}
    (edges : graph.slist.val.map UScalar.val = rows.flatten)
    (starts : graph.sstart.val.map UScalar.val =
      verifierRowStarts 0 rows ++ [graph.slist.val.length % 2 ^ 32])
    (fits : graph.slist.val.length < 2 ^ 32)
    (selected : rows[source]? = some row) (member : target ∈ row) :
    BeamcProofs.Ssa.SegmentEdge graph source target := by
  obtain ⟨inside, selectedRow⟩ := List.getElem?_eq_some_iff.mp selected
  let earlier := rows.take source
  let later := rows.drop (source + 1)
  have layout : rows = earlier ++ row :: later := by
    dsimp [earlier, later]
    rw [← selectedRow, ← List.drop_eq_getElem_cons inside, List.take_append_drop]
  have atRow : earlier.length = source := by simp [earlier, Nat.min_eq_left (Nat.le_of_lt inside)]
  have data : graph.slist.val.map UScalar.val = earlier.flatten ++ (row ++ later.flatten) := by
    simp [edges, layout]
  have dataSize : graph.slist.val.length = earlier.flatten.length + row.length + later.flatten.length := by
    simpa only [List.length_map, List.length_append, Nat.add_assoc] using congrArg List.length data
  have positions : graph.sstart.val.map UScalar.val =
      verifierRowStarts 0 earlier ++ verifierRowStarts earlier.flatten.length (row :: (later ++ [[]])) := by
    have graphSize : graph.slist.val.length = rows.flatten.length := by
      simpa only [List.length_map] using congrArg List.length edges
    rw [starts, graphSize, ← Nat.zero_add rows.flatten.length, verifier_starts_terminal,
      layout, List.append_assoc, List.cons_append, verifierRowStarts_append, Nat.zero_add]
  have atStart : (graph.sstart.val.map UScalar.val)[source]? = some earlier.flatten.length := by
    rw [positions, List.getElem?_append_right (by simp [verifier_starts_size, atRow]),
      verifier_starts_size, atRow, Nat.sub_self]
    change some (earlier.flatten.length % 2 ^ 32) = _
    rw [Nat.mod_eq_of_lt (by omega)]
  have atEnd : (graph.sstart.val.map UScalar.val)[source + 1]? = some (earlier.flatten.length + row.length) := by
    rw [positions, List.getElem?_append_right (by simp [verifier_starts_size, atRow]),
      verifier_starts_size, atRow, show source + 1 - source = 1 by omega]
    cases later with
    | nil =>
      change some ((earlier.flatten.length + row.length) % 2 ^ 32) = _
      rw [Nat.mod_eq_of_lt (by omega)]
    | cons first rest =>
      change some ((earlier.flatten.length + row.length) % 2 ^ 32) = _
      rw [Nat.mod_eq_of_lt (by omega)]
  obtain ⟨position, rowRead⟩ := List.mem_iff_getElem?.mp member
  have insideRow := (List.getElem?_eq_some_iff.mp rowRead).1
  let fullPosition := earlier.flatten.length + position
  have targetRead : (graph.slist.val.map UScalar.val)[fullPosition]? = some target := by
    rw [data, List.getElem?_append_right (by dsimp [fullPosition]; omega),
      show fullPosition - earlier.flatten.length = position by dsimp [fullPosition]; omega,
      List.getElem?_append_left insideRow]
    exact rowRead
  obtain ⟨atLo, lo⟩ := verifier_scalar_read atStart
  obtain ⟨atHi, hi⟩ := verifier_scalar_read atEnd
  obtain ⟨atList, targetAt⟩ := verifier_scalar_read targetRead
  refine ⟨atLo, atHi, fullPosition, atList, ?_, ?_, targetAt⟩
  · rw [lo]
    dsimp [fullPosition]
    omega
  · rw [hi]
    dsimp [fullPosition]
    omega

private theorem verifierFailureRows_size (starts : alloc.vec.Vec Std.U32) (count first localOffset : Nat)
    (instructions : List ssa.SsaInstr) :
    (verifierFailureRows starts count first localOffset instructions).length = sideExitCount instructions := by
  induction instructions generalizing localOffset with
  | nil => rfl
  | cons instruction rest ih =>
    cases side : edgeOf instruction <;> simp [verifierFailureRows, sideExitCount, side, ih]

private theorem verifierFunctionRows_size (starts : alloc.vec.Vec Std.U32) (count row : Nat)
    (blocks : List ssa.SsaBlock) :
    (verifierFunctionRows starts count row blocks).length = segmentCount blocks := by
  induction blocks generalizing row with
  | nil => rfl
  | cons block rest ih =>
    simp [verifierFunctionRows, verifierBlockRows, verifierFailureRows_size,
      segmentCount, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem verifierFunctionRows_append (starts : alloc.vec.Vec Std.U32) (count row : Nat)
    (before after : List ssa.SsaBlock) :
    verifierFunctionRows starts count row (before ++ after) =
      verifierFunctionRows starts count row before ++
        verifierFunctionRows starts count (row + before.length) after := by
  induction before generalizing row with
  | nil => simp [verifierFunctionRows]
  | cons block rest ih =>
    simp [verifierFunctionRows, ih, Nat.add_comm, Nat.add_left_comm, List.append_assoc]

private theorem verifier_row_at_block {f : ssa.SsaFunction} {starts : alloc.vec.Vec Std.U32}
    {before after : List ssa.SsaBlock} {block : ssa.SsaBlock}
    {offset : Nat} {outcomes : List Nat}
    (layout : f.blocks.val = before ++ block :: after)
    (member : (verifierBlockRows starts f.blocks.val.length before.length block)[offset]? = some outcomes) :
    (verifierFunctionRows starts f.blocks.val.length 0 f.blocks.val)[segmentCount before + offset]? =
      some outcomes := by
  have inside := (List.getElem?_eq_some_iff.mp member).1
  generalize held : f.blocks.val.length = count at member inside ⊢
  rw [layout, verifierFunctionRows_append, Nat.zero_add, verifierFunctionRows]
  rw [List.getElem?_append_right (by rw [verifierFunctionRows_size]; omega), verifierFunctionRows_size,
    show segmentCount before + offset - segmentCount before = offset by omega,
    List.getElem?_append_left inside]
  exact member

private theorem verifier_failure_at (starts : alloc.vec.Vec Std.U32) (count first localOffset : Nat)
    {earlier later : List ssa.SsaInstr} {instruction : ssa.SsaInstr} {target : ssa.BlockId}
    (side : edgeOf instruction = some target) :
    (verifierFailureRows starts count first localOffset (earlier ++ instruction :: later))[sideExitCount earlier]? =
      some (checkedTarget starts count target ++ [first + localOffset + sideExitCount earlier + 1]) := by
  induction earlier generalizing localOffset with
  | nil => simp [verifierFailureRows, side, sideExitCount]
  | cons instruction earlier ih =>
    cases other : edgeOf instruction with
    | none => simpa [verifierFailureRows, sideExitCount, other] using ih localOffset
    | some =>
      simpa [verifierFailureRows, sideExitCount, other, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm, List.getElem?_cons_succ] using ih (localOffset + 1)

private theorem verifier_segment_of_target {f : ssa.SsaFunction} {graph : ssa.verify.SegGraph}
    {before after : List ssa.SsaBlock} {block : ssa.SsaBlock} {target : ssa.BlockId}
    (built : ssa.verify.build_segments f = ok graph)
    (layout : f.blocks.val = before ++ block :: after) (atRow : target.val = before.length) :
    checkedTarget graph.base f.blocks.val.length target = [segmentCount before] := by
  have inside : target.val < f.blocks.val.length := by rw [atRow, layout]; simp
  have selected := verifier_block_segment built layout
  unfold checkedTarget
  rw [ite_eq_left inside, atRow]
  cases atStart : graph.base.val[before.length]? with
  | none => simp [List.getElem?_map, atStart] at selected
  | some start => simpa [List.getElem?_map, atStart] using selected

private theorem verifier_row_start {f : ssa.SsaFunction} {graph : ssa.verify.SegGraph}
    {before after : List ssa.SsaBlock} {block : ssa.SsaBlock}
    (built : ssa.verify.build_segments f = ok graph)
    (layout : f.blocks.val = before ++ block :: after) :
    ((graph.base.val[before.length]?).getD 0#u32).val = segmentCount before := by
  have found := verifier_block_segment built layout
  cases atStart : graph.base.val[before.length]? with
  | none => simp [List.getElem?_map, atStart] at found
  | some start => simpa [List.getElem?_map, atStart] using found

/-- A source instruction with a failure target contributes a success edge
and, for a valid target, an edge to the failure block's entry. -/
theorem verifier_instruction_edges {f : ssa.SsaFunction} {graph : ssa.verify.SegGraph}
    {before after : List ssa.SsaBlock} {block : ssa.SsaBlock}
    {earlier later : List ssa.SsaInstr} {instruction : ssa.SsaInstr} {target : ssa.BlockId}
    (built : ssa.verify.build_segments f = ok graph)
    (edgesFit : graph.slist.val.length < 2 ^ 32)
    (layout : f.blocks.val = before ++ block :: after)
    (atInstruction : block.instrs.val = earlier ++ instruction :: later)
    (side : edgeOf instruction = some target) :
    let segment := segmentCount before + sideExitCount earlier
    BeamcProofs.Ssa.SegmentEdge graph segment (segment + 1) ∧
      ∀ {prefixBlocks suffixBlocks : List ssa.SsaBlock} {targetBlock : ssa.SsaBlock},
        f.blocks.val = prefixBlocks ++ targetBlock :: suffixBlocks →
        target.val = prefixBlocks.length →
        BeamcProofs.Ssa.SegmentEdge graph segment (segmentCount prefixBlocks) := by
  obtain ⟨values, offsets⟩ := verifier_actual_csr built (verifier_block_starts_size built).ge
  have failure := verifier_failure_at graph.base f.blocks.val.length (segmentCount before) 0
    (earlier := earlier) (later := later) side
  simp only [Nat.add_zero] at failure
  let expected := checkedTarget graph.base f.blocks.val.length target ++
    [segmentCount before + sideExitCount earlier + 1]
  have selected : (verifierBlockRows graph.base f.blocks.val.length before.length block)[sideExitCount earlier]? = some expected := by
    unfold verifierBlockRows
    rw [verifier_row_start built layout, atInstruction,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp failure).1]
    exact failure
  have row := verifier_row_at_block layout selected
  refine ⟨verifier_edge_of_row values offsets edgesFit row (by simp [expected]), ?_⟩
  intro prefixBlocks suffixBlocks targetBlock targetLayout targetRow
  apply verifier_edge_of_row values offsets edgesFit row
  simp [expected, verifier_segment_of_target built targetLayout targetRow]

theorem verifier_terminator_edge {f : ssa.SsaFunction} {graph : ssa.verify.SegGraph}
    {before after targetBefore targetAfter : List ssa.SsaBlock} {block targetBlock : ssa.SsaBlock}
    {target : ssa.BlockId}
    (built : ssa.verify.build_segments f = ok graph)
    (edgesFit : graph.slist.val.length < 2 ^ 32)
    (layout : f.blocks.val = before ++ block :: after)
    (targetLayout : f.blocks.val = targetBefore ++ targetBlock :: targetAfter)
    (targetRow : target.val = targetBefore.length)
    (takes : target ∈ termTargets block.term) :
    BeamcProofs.Ssa.SegmentEdge graph (segmentCount before + sideExitCount block.instrs.val)
      (segmentCount targetBefore) := by
  obtain ⟨values, offsets⟩ := verifier_actual_csr built (verifier_block_starts_size built).ge
  have selected : (verifierBlockRows graph.base f.blocks.val.length before.length block)[sideExitCount block.instrs.val]? =
      some ((termTargets block.term).flatMap (checkedTarget graph.base f.blocks.val.length)) := by
    unfold verifierBlockRows
    rw [List.getElem?_append_right (by simp [verifierFailureRows_size]), verifierFailureRows_size,
      Nat.sub_self]
    rfl
  apply verifier_edge_of_row values offsets edgesFit (verifier_row_at_block layout selected)
  exact List.mem_flatMap.mpr ⟨target, takes, by
    simp [verifier_segment_of_target built targetLayout targetRow]⟩

end BeamcProofs.Opt.FullPassSound.Gvn
