import BeamcProofs.Opt.Extracted.Dce

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize push_ok vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

private abbrev Blocks := alloc.vec.Vec ssa.SsaBlock
private abbrev Instructions := alloc.vec.Vec ssa.SsaInstr

private abbrev Positions := alloc.vec.Vec (U32 × U32)

/-- The exact coordinate test used by the production compaction sweep. -/
def candidateAt (candidates : List (U32 × U32)) (row col : Nat) : Bool :=
  candidates.any (fun pair => pair.1.val == row && pair.2.val == col)

theorem compactionTestsCandidate {candidates : Positions} {row col : Usize} {found : Bool}
    (executed : opt.licm.licm_loop0_loop3_loop0_loop0 candidates row col false 0#usize = ok found) :
    found = candidateAt candidates.val row.val col.val := by
  unfold opt.licm.licm_loop0_loop3_loop0_loop0 at executed
  refine Extracted.loop_partial _
    (fun (seen, i) => seen = candidateAt (candidates.val.take i.val) row.val col.val)
    (fun result => result = candidateAt candidates.val row.val col.val) ?_ _ ?_ _ executed
  swap
  · simp [candidateAt]
  rintro ⟨seen, cursor⟩ earlier
  constructor
  · intro output done
    simp only [opt.licm.licm_loop0_loop3_loop0_loop0.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i exhausted
      cases Result.ok_injective done
      have passed : candidates.val.length ≤ cursor.val := by simpa using exhausted
      simpa only [List.take_of_length_le passed] using earlier
  · rintro ⟨next, following⟩ step
    simp only [opt.licm.licm_loop0_loop3_loop0_loop0.body] at step
    split at step
    swap
    · cases Result.ok_injective step
    rw [bind_eq_ok] at step
    obtain ⟨⟨block, column⟩, read, step⟩ := step
    let tested := if (UScalar.cast .Usize block) = row then
        if (UScalar.cast .Usize column) = col then true else seen
      else seen
    have testResult :
        (if (UScalar.cast .Usize block) = row then
          (if (UScalar.cast .Usize column) = col then ok true else ok seen)
        else ok seen) = ok tested := by
      unfold tested
      split
      · split <;> rfl
      · rfl
    simp only [lift, bind_ok] at step
    change (do
      let state ← if (UScalar.cast .Usize block) = row then
          if (UScalar.cast .Usize column) = col then ok true else ok seen
        else ok seen
      let index ← cursor + 1#usize
      ok (cont (state, index))) = ok (cont (next, following)) at step
    rw [testResult, bind_ok, bind_eq_ok] at step
    obtain ⟨index, advance, step⟩ := step
    have sameOutput := ControlFlow.cont.inj (Result.ok_injective step)
    have sameSeen : tested = next := congrArg Prod.fst sameOutput
    have sameIndex : index = following := congrArg Prod.snd sameOutput
    subst next following
    obtain ⟨inside, actual⟩ := vidx_ok _ _ _ read
    change tested = candidateAt (candidates.val.take index.val) row.val col.val
    rw [add1_ok _ _ advance, List.take_succ_eq_append_getElem inside, ← actual]
    unfold candidateAt at earlier ⊢
    rw [List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    have rows : (UScalar.cast .Usize block) = row ↔ block.val = row.val := by
      rw [← cast_usize block]
      exact ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
    have columns : (UScalar.cast .Usize column) = col ↔ column.val = col.val := by
      rw [← cast_usize column]
      exact ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
    rw [← earlier]
    simp only [tested, rows, columns]
    by_cases hrow : block.val = row.val <;> by_cases hcol : column.val = col.val <;>
      simp [hrow, hcol]

/-- Keep the instructions whose original coordinates do not appear in the
candidate list. The replacement sentinel at a candidate is never kept. -/
theorem compactCandidateRow {before after : Instructions} {candidates : Positions} {row : Usize}
    (executed : opt.licm.licm_loop0_loop3_loop0 candidates row before
      (alloc.vec.Vec.with_capacity _ before.len) 0#usize = ok after) :
    after.val = (before.val.zipIdx.filter (fun pair =>
      !(candidateAt candidates.val row.val pair.2))).map Prod.fst := by
  let retained (items : List ssa.SsaInstr) (length : Nat) :=
    ((items.take length).zipIdx.filter (fun pair => !(candidateAt candidates.val row.val pair.2))).map Prod.fst
  let invariant (current keep : Instructions) (cursor : Nat) :=
    current.val.length = before.val.length ∧
      (∀ i, cursor ≤ i → current.val[i]? = before.val[i]?) ∧ keep.val = retained before.val cursor
  unfold opt.licm.licm_loop0_loop3_loop0 at executed
  refine Extracted.loop_partial _
    (fun (current, keep, cursor) => invariant current keep cursor.val)
    (fun output => output.val =
      (before.val.zipIdx.filter (fun pair => !(candidateAt candidates.val row.val pair.2))).map Prod.fst)
    ?_ _ ?_ _ executed
  swap
  · exact ⟨rfl, fun _ _ => rfl, rfl⟩
  rintro ⟨current, keep, cursor⟩ ⟨len, unvisited, kept⟩
  constructor
  · intro output done
    simp only [opt.licm.licm_loop0_loop3_loop0.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i exhausted
      cases Result.ok_injective done
      have passed : before.val.length ≤ cursor.val := len ▸ (by simpa using exhausted)
      simpa only [retained, List.take_of_length_le passed] using kept
  · rintro ⟨current', keep', following⟩ step
    simp only [opt.licm.licm_loop0_loop3_loop0.body] at step
    split at step
    swap
    · cases Result.ok_injective step
    rename_i inside
    have bound : cursor.val < before.val.length := len ▸ (by simpa using inside)
    rw [bind_eq_ok] at step
    obtain ⟨seen, test, step⟩ := step
    have tested := compactionTestsCandidate test
    have grow : retained before.val (cursor.val + 1) =
        retained before.val cursor ++ (if seen then [] else [before.val[cursor.val]]) := by
      unfold retained
      rw [List.take_succ_eq_append_getElem bound, List.zipIdx_append, List.filter_append, List.map_append]
      simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt bound), Nat.zero_add,
        List.zipIdx_cons, List.zipIdx_nil, List.filter_cons, ← tested]
      cases seen <;> rfl
    rw [bind_eq_ok] at step
    obtain ⟨⟨values, keptValues⟩, next, step⟩ := step
    change Std.bind (cursor + 1#usize) _ = _ at step
    rw [bind_eq_ok] at step
    obtain ⟨index, advance, step⟩ := step
    change ok (cont (values, keptValues, index)) = ok (cont (current', keep', following)) at step
    have sameOutput := ControlFlow.cont.inj (Result.ok_injective step)
    have sameValues : values = current' := congrArg Prod.fst sameOutput
    have sameKept : keptValues = keep' := congrArg (fun output => output.2.1) sameOutput
    have sameIndex : index = following := congrArg (fun output => output.2.2) sameOutput
    subst current' keep' following
    have successor := add1_ok _ _ advance
    change invariant values keptValues index.val
    cases seen
    · simp only [Bool.false_eq_true, ite_false] at next
      rw [bind_eq_ok] at next
      obtain ⟨⟨instruction, put⟩, read, next⟩ := next
      change Std.bind (alloc.vec.Vec.push keep instruction) _ = _ at next
      rw [bind_eq_ok] at next
      obtain ⟨kept', append, next⟩ := next
      change ok (put .RecvRemove, kept') = ok (values, keptValues) at next
      obtain ⟨cursorIn, atInstruction, rfl⟩ := vidx_mut_ok _ _ _ _ read
      cases Result.ok_injective next
      refine ⟨by simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using len, ?_, ?_⟩
      · intro i later
        have diff : cursor.val ≠ i := by omega
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne diff]
        exact unvisited i (by omega)
      · have same : instruction = before.val[cursor.val] := by
          apply Option.some.inj
          rw [← List.getElem?_eq_getElem bound, ← unvisited _ le_rfl]
          exact (congrArg some atInstruction).trans (List.getElem?_eq_getElem cursorIn).symm
        rw [push_ok _ _ _ append, kept, successor, grow, same]
        rfl
    · change ok (current, keep) = ok (values, keptValues) at next
      cases Result.ok_injective next
      refine ⟨len, fun i later => unvisited i (by omega), ?_⟩
      rw [kept, successor, grow]
      simp only [ite_true, List.append_nil]

def instructionAt (f : ssa.SsaFunction) (pos : U32 × U32) : Option ssa.SsaInstr :=
  f.blocks.val[pos.1.val]?.bind (fun block => block.instrs.val[pos.2.val]?)

/-- The temporary replacement does not affect row identities, parameter
bindings, terminators or instruction counts. -/
def rowShape (row : ssa.SsaBlock) : U32 × alloc.vec.Vec ssa.ValId × ssa.SsaTerm × Nat :=
  (row.id, row.params, row.term, row.instrs.val.length)

/-- Taking the actual candidates preserves their scan order and leaves all
coordinates outside the candidate set untouched. -/
theorem takeHoists {before marked : ssa.SsaFunction} {candidates : Positions}
    {taken : Instructions} (distinct : candidates.val.Nodup)
    (executed : opt.licm.licm_loop0_loop2 candidates before
      (alloc.vec.Vec.with_capacity _ candidates.len) 0#usize = ok (marked, taken)) :
    List.mapM (instructionAt before) candidates.val = some taken.val ∧
      (∀ pos, pos ∉ candidates.val → instructionAt marked pos = instructionAt before pos) ∧
      marked.blocks.val.map rowShape = before.blocks.val.map rowShape := by
  let invariant (current : ssa.SsaFunction) (pending : Instructions) (cursor : Nat) :=
    List.mapM (instructionAt before) (candidates.val.take cursor) = some pending.val ∧
      (∀ pos, pos ∉ candidates.val.take cursor → instructionAt current pos = instructionAt before pos) ∧
      current.blocks.val.map rowShape = before.blocks.val.map rowShape
  unfold opt.licm.licm_loop0_loop2 at executed
  refine Extracted.loop_partial _
    (fun (current, pending, cursor) => invariant current pending cursor.val)
    (fun (current, pending) =>
      List.mapM (instructionAt before) candidates.val = some pending.val ∧
        (∀ pos, pos ∉ candidates.val → instructionAt current pos = instructionAt before pos) ∧
        current.blocks.val.map rowShape = before.blocks.val.map rowShape)
    ?_ _ ?_ _ executed
  swap
  · exact ⟨rfl, fun _ _ => rfl, rfl⟩
  rintro ⟨current, pending, cursor⟩ ⟨collected, unchanged, shape⟩
  constructor
  · intro output done
    simp only [opt.licm.licm_loop0_loop2.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i exhausted
      cases Result.ok_injective done
      have passed : candidates.val.length ≤ cursor.val := by simpa using exhausted
      simpa only [List.take_of_length_le passed] using And.intro collected (And.intro unchanged shape)
  · rintro ⟨marked', taken', following⟩ step
    simp only [opt.licm.licm_loop0_loop2.body] at step
    split at step
    swap
    · cases Result.ok_injective step
    rw [bind_eq_ok] at step
    obtain ⟨⟨row, col⟩, indexRead, step⟩ := step
    simp only [lift, bind_ok] at step
    let r := UScalar.cast .Usize row
    let c := UScalar.cast .Usize col
    change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) current.blocks r)
      _ = _ at step
    rw [bind_eq_ok] at step
    obtain ⟨⟨block, putBlock⟩, rowRead, step⟩ := step
    change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) block.instrs c)
      _ = _ at step
    rw [bind_eq_ok] at step
    obtain ⟨⟨instr, putInstr⟩, colRead, step⟩ := step
    change Std.bind (alloc.vec.Vec.push pending instr) _ = _ at step
    rw [bind_eq_ok] at step
    obtain ⟨pending', pushed, step⟩ := step
    rw [bind_eq_ok] at step
    obtain ⟨next, advance, step⟩ := step
    change ok (cont ({ current with blocks := putBlock { block with instrs := putInstr .RecvRemove } },
      pending', next)) = ok (cont (marked', taken', following)) at step
    obtain ⟨rowIn, atRow, rfl⟩ := vidx_mut_ok _ _ _ _ rowRead
    obtain ⟨colIn, atInstr, rfl⟩ := vidx_mut_ok _ _ _ _ colRead
    obtain ⟨within, indexAt⟩ := vidx_ok _ _ _ indexRead
    have actualRow : current.blocks.val[r.val]? = some block :=
      List.getElem?_eq_some_iff.mpr ⟨rowIn, atRow.symm⟩
    have actualInstr : block.instrs.val[c.val]? = some instr :=
      List.getElem?_eq_some_iff.mpr ⟨colIn, atInstr.symm⟩
    have same := ControlFlow.cont.inj (Result.ok_injective step)
    let replacedBlock := { block with instrs := block.instrs.set c .RecvRemove }
    let replacedFunction := { current with blocks := current.blocks.set r replacedBlock }
    have sameFunction : replacedFunction = marked' := congrArg Prod.fst same
    have sameTaken : pending' = taken' := congrArg (fun output => output.2.1) same
    have sameIndex : next = following := congrArg (fun output => output.2.2) same
    subst marked' taken' following
    have fresh : (row, col) ∉ candidates.val.take cursor.val := by
      intro present
      obtain ⟨n, nIn, nAt⟩ := List.mem_iff_getElem.mp present
      have nLt : n < cursor.val := by
        simpa only [List.length_take, Nat.min_eq_left within.le] using nIn
      have sameAt : candidates.val[n]'(nLt.trans within) = candidates.val[cursor.val] := by
        rw [← indexAt]
        simpa using nAt
      have sameIndex : (⟨n, nLt.trans within⟩ : Fin candidates.val.length) = ⟨cursor.val, within⟩ :=
        (List.nodup_iff_injective_getElem.mp distinct) sameAt
      exact (Nat.ne_of_lt nLt) (congrArg Fin.val sameIndex)
    have oldValue : instructionAt before (row, col) = some instr := by
      rw [← unchanged (row, col) fresh]
      simpa only [instructionAt, r, c, Prod.fst, Prod.snd, cast_usize, Option.bind_some] using
        (show current.blocks.val[r.val]?.bind (fun b => b.instrs.val[c.val]?) = some instr by
          rw [actualRow, Option.bind_some, actualInstr])
    change invariant replacedFunction pending' next.val
    unfold invariant
    rw [add1_ok _ _ advance, List.take_succ_eq_append_getElem within, ← indexAt]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.mapM_append, collected]
      simp only [List.mapM_cons, oldValue, List.mapM_nil, push_ok _ _ _ pushed]
      rfl
    · intro pos absent
      have oldAbsent : pos ∉ candidates.val.take cursor.val :=
        fun included => absent (List.mem_append_left _ included)
      have other : pos ≠ (row, col) := fun same => absent (by simp [same])
      obtain ⟨a, b⟩ := pos
      rw [← unchanged (a, b) oldAbsent]
      unfold instructionAt
      change (current.blocks.set r _).val[a.val]?.bind (fun block => block.instrs.val[b.val]?) = _
      rw [alloc.vec.Vec.set_val_eq]
      by_cases sameRow : row.val = a.val
      · have equalRow : row = a := UScalar.eq_of_val_eq sameRow
        subst a
        have otherCol : c.val ≠ b.val := by
          intro eq
          have equalCol : col = b := by
            apply UScalar.eq_of_val_eq
            simpa only [c, cast_usize] using eq
          exact other (by simp [equalCol])
        change (current.blocks.val.set r.val _)[row.val]?.bind _ =
          current.blocks.val[row.val]?.bind _
        rw [show row.val = r.val from (cast_usize row).symm, List.getElem?_set_self rowIn,
          actualRow, Option.bind_some, Option.bind_some, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne otherCol]
      · have diff : r.val ≠ a.val := by simpa only [r, cast_usize] using sameRow
        rw [List.getElem?_set_ne diff]
    · change (current.blocks.set r replacedBlock).val.map rowShape = before.blocks.val.map rowShape
      rw [← shape]
      apply List.ext_getElem?
      intro i
      simp only [List.getElem?_map, alloc.vec.Vec.set_val_eq]
      by_cases equal : i = r.val
      · subst i
        rw [List.getElem?_set_self rowIn, actualRow]
        simp [replacedBlock, rowShape, alloc.vec.Vec.set_val_eq]
      · rw [List.getElem?_set_ne (Ne.symm equal)]

/-- The actual append loop restores the taken instructions in their original
scan order. The preheader keeps its existing instructions and control row. -/
theorem append_hoists {before after : Blocks} {preheader : Usize}
    {taken taken' : Instructions} {entry : ssa.SsaBlock}
    (located : before.val[preheader.val]? = some entry)
    (executed : opt.licm.licm_loop0_loop4 preheader before taken 0#usize = ok (after, taken')) :
    after.val.length = before.val.length ∧ taken'.val.length = taken.val.length ∧
      (∀ row, row ≠ preheader.val → after.val[row]? = before.val[row]?) ∧
      ∃ inserted, after.val[preheader.val]? = some { entry with instrs := inserted } ∧
        inserted.val = entry.instrs.val ++ taken.val := by
  let invariant (blocks : Blocks) (pending : Instructions) (cursor : Nat) : Prop :=
    blocks.val.length = before.val.length ∧ pending.val.length = taken.val.length ∧
      (∀ i, cursor ≤ i → pending.val[i]? = taken.val[i]?) ∧
      (∀ row, row ≠ preheader.val → blocks.val[row]? = before.val[row]?) ∧
      ∃ inserted, blocks.val[preheader.val]? = some { entry with instrs := inserted } ∧
        inserted.val = entry.instrs.val ++ taken.val.take cursor
  unfold opt.licm.licm_loop0_loop4 at executed
  refine Extracted.loop_partial _
    (fun (blocks, pending, cursor) => invariant blocks pending cursor.val)
    (fun (blocks, pending) => blocks.val.length = before.val.length ∧
      pending.val.length = taken.val.length ∧
      (∀ row, row ≠ preheader.val → blocks.val[row]? = before.val[row]?) ∧
      ∃ inserted, blocks.val[preheader.val]? = some { entry with instrs := inserted } ∧
        inserted.val = entry.instrs.val ++ taken.val) ?_ _ ?_ _ executed
  swap
  · exact ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, entry.instrs, located, by simp⟩
  rintro ⟨blocks, pending, cursor⟩ ⟨rowCount, pendingCount, unvisited, other, inserted, here, order⟩
  constructor
  · intro output done
    simp only [opt.licm.licm_loop0_loop4.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i finished
      cases Result.ok_injective done
      have exhausted : taken.val.length ≤ cursor.val := by
        have enough : pending.val.length ≤ cursor.val := by simpa using finished
        omega
      exact ⟨rowCount, pendingCount, other, inserted, here, by
        rw [order, List.take_of_length_le exhausted]⟩
  · rintro ⟨blocks', pending', next⟩ step
    simp only [opt.licm.licm_loop0_loop4.body] at step
    split at step
    swap
    · cases Result.ok_injective step
    rw [bind_eq_ok] at step
    obtain ⟨⟨row, setRow⟩, readRow, step⟩ := step
    change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _)
      pending cursor) _ = _ at step
    rw [bind_eq_ok] at step
    obtain ⟨⟨instr, setInstr⟩, readInstr, step⟩ := step
    change Std.bind (alloc.vec.Vec.push row.instrs instr) _ = _ at step
    rw [bind_eq_ok] at step
    obtain ⟨rowInstrs, append, step⟩ := step
    rw [bind_eq_ok] at step
    obtain ⟨nextIndex, advance, step⟩ := step
    change ok (cont (setRow { row with instrs := rowInstrs }, setInstr .RecvRemove, nextIndex)) =
      ok (cont (blocks', pending', next)) at step
    obtain ⟨rowIn, rowAt, rfl⟩ := vidx_mut_ok _ _ _ _ readRow
    obtain ⟨instrIn, instrAt, rfl⟩ := vidx_mut_ok _ _ _ _ readInstr
    cases ControlFlow.cont.inj (Result.ok_injective step)
    have sameRow : row = { entry with instrs := inserted } :=
      Option.some.inj ((List.getElem?_eq_some_iff.mpr ⟨rowIn, rowAt.symm⟩).symm.trans here)
    subst row
    have instrIn' : cursor.val < taken.val.length := by omega
    have sameInstr : instr = taken.val[cursor.val] := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem instrIn', ← unvisited _ le_rfl]
      exact (congrArg some instrAt).trans (List.getElem?_eq_getElem instrIn).symm
    refine ⟨by simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using rowCount,
      by simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using pendingCount, ?_, ?_,
      rowInstrs, ?_, ?_⟩
    · intro i later
      have cursorNext := add1_ok _ _ advance
      have ne : cursor.val ≠ i := by omega
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne ne]
      exact unvisited i (by omega)
    · intro i elsewhere
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm elsewhere)]
      exact other i elsewhere
    · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self rowIn, sameRow]
    · rw [push_ok _ _ _ append, sameRow]
      change inserted.val ++ [instr] = _
      rw [order, add1_ok _ _ advance,
        List.take_succ_eq_append_getElem instrIn', sameInstr, List.append_assoc]


def keepInstructions (positions : List (U32 × U32)) (row : Nat) (instructions : List ssa.SsaInstr) :=
  (instructions.zipIdx.filter (fun pair => !(candidateAt positions row pair.2))).map Prod.fst

/-- All rows retain their metadata. Only rows in the recorded natural loop
have their candidate coordinates filtered out by the production sweep. -/
structure CompactedRows (body : opt.util.BitSet) (positions : Positions)
    (before after : Blocks) : Prop where
  length : after.val.length = before.val.length
  row : ∀ i block, before.val[i]? = some block →
    ∃ next, after.val[i]? = some next ∧
      next.id = block.id ∧ next.params = block.params ∧ next.term = block.term ∧
      next.instrs.val = if BeamcCore.Opt.InterfProofs.bmem body i then
        keepInstructions positions.val i block.instrs.val else block.instrs.val

theorem compactHoistRows {source : ssa.SsaFunction} {body : opt.util.BitSet}
    {positions : Positions}
    {id : ssa.FuncId} {modAtom funAtom : U32} {arity : U16} {conv : ssa.CallConv}
    {params rets types : alloc.vec.Vec ssa.ValType} {blocks : Blocks}
    (run : opt.licm.licm_loop0_loop3 body positions source 0#usize =
      ok (id, modAtom, funAtom, arity, conv, params, rets, blocks, types)) :
    CompactedRows body positions source.blocks blocks := by
  let ResultAt (current : Blocks) (cursor : Nat) :=
    ∀ i original, source.blocks.val[i]? = some original →
      if i < cursor then
        ∃ next, current.val[i]? = some next ∧
          next.id = original.id ∧ next.params = original.params ∧ next.term = original.term ∧
          next.instrs.val = if BeamcCore.Opt.InterfProofs.bmem body i then
            keepInstructions positions.val i original.instrs.val else original.instrs.val
      else current.val[i]? = some original
  unfold opt.licm.licm_loop0_loop3 at run
  refine Extracted.loop_partial _
    (fun (f, cursor) => f.blocks.val.length = source.blocks.val.length ∧ ResultAt f.blocks cursor.val)
    (fun (_, _, _, _, _, _, _, rows, _) => CompactedRows body positions source.blocks rows)
    ?_ _ ⟨rfl, by simp [ResultAt]⟩ _ run
  rintro ⟨current, cursor⟩ ⟨length, records⟩
  constructor
  · intro output done
    simp only [opt.licm.licm_loop0_loop3.body] at done
    split at done
    · simp only [bind_eq_ok] at done
      obtain ⟨member, _, done⟩ := done
      cases member <;> simp [bind_eq_ok] at done
    · rename_i beyond
      cases Result.ok_injective done
      refine ⟨length, fun i original read => ?_⟩
      have inside := (List.getElem?_eq_some_iff.mp read).1
      have finished : source.blocks.val.length ≤ cursor.val := by simpa [length] using beyond
      simpa only [ite_eq_left (inside.trans_le finished)] using records i original read
  · rintro ⟨target, following⟩ step
    simp only [opt.licm.licm_loop0_loop3.body] at step
    split at step
    swap
    · cases Result.ok_injective step
    rw [bind_eq_ok] at step
    obtain ⟨member, inBody, step⟩ := step
    have bit : BeamcCore.Opt.InterfProofs.bmem body cursor.val = member := by
      simpa only [BeamcCore.Opt.InterfProofs.contains_eq, Result.ok.injEq] using inBody
    cases member
    · simp only [Bool.false_eq_true, ite_false, bind_eq_ok] at step
      obtain ⟨_, inc, step⟩ := step
      cases Result.ok_injective step
      refine ⟨length, ?_⟩
      intro i original read
      have prior := records i original read
      by_cases here : i = cursor.val
      · subst i
        change (if cursor.val < following.val then _ else _)
        rw [ite_eq_left (by have := add1_ok _ _ inc; omega)]
        refine ⟨original, ?_, rfl, rfl, rfl, by simp [bit]⟩
        simpa only [ite_eq_right (Nat.lt_irrefl _)] using prior
      · have same : i < following.val ↔ i < cursor.val := by have := add1_ok _ _ inc; omega
        simpa only [same] using prior
    · simp only [ite_true, bind_eq_ok] at step
      obtain ⟨⟨row, put⟩, focus, step⟩ := step
      obtain ⟨inside, atRow, rfl⟩ := vidx_mut_ok _ _ _ _ focus
      change Std.bind (opt.licm.licm_loop0_loop3_loop0 positions cursor row.instrs
        (alloc.vec.Vec.with_capacity _ row.instrs.len) 0#usize) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨kept, compacted, step⟩ := step
      let empty := { row with instrs := alloc.vec.Vec.new ssa.SsaInstr }
      change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _)
        (current.blocks.set cursor empty) cursor) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨⟨previous, replace⟩, reread, step⟩ := step
      obtain ⟨size, oldRow, rfl⟩ := vidx_mut_ok _ _ _ _ reread
      have atReplaced : (current.blocks.set cursor empty).val[cursor.val]? = some empty := by
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside]
      have previousIsEmpty : previous = empty := Option.some.inj
        ((List.getElem?_eq_some_iff.mpr ⟨size, oldRow.symm⟩).symm.trans atReplaced)
      rw [previousIsEmpty] at step
      change Std.bind (cursor + 1#usize) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨advance, inc, step⟩ := step
      let updated := { row with instrs := kept }
      change ok (cont ({ current with blocks := (current.blocks.set cursor empty).set cursor updated },
        advance)) = _ at step
      cases Result.ok_injective step
      have nextIndex := add1_ok _ _ inc
      have changes : ((current.blocks.set cursor empty).set cursor updated).val =
          current.blocks.val.set cursor.val updated := by
        simp only [alloc.vec.Vec.set_val_eq, List.set_set]
      refine ⟨by rw [changes, List.length_set, length], ?_⟩
      intro i original read
      have prior := records i original read
      by_cases here : i = cursor.val
      · subst i
        have passed : cursor.val < following.val := by omega
        rw [ite_eq_left passed]
        have old : current.blocks.val[cursor.val]? = some original := by
          simpa only [ite_eq_right (Nat.lt_irrefl _)] using prior
        have atCurrent : current.blocks.val[cursor.val]? = some row :=
          List.getElem?_eq_some_iff.mpr ⟨inside, atRow.symm⟩
        have equal : original = row := Option.some.inj (old.symm.trans atCurrent)
        subst original
        refine ⟨updated, ?_, rfl, rfl, rfl, ?_⟩
        · rw [changes, List.getElem?_set_self inside]
        · simpa only [bit, ite_true, updated, keepInstructions] using compactCandidateRow compacted
      · have same : i < following.val ↔ i < cursor.val := by omega
        simp only [same]
        split
        · rename_i earlier
          obtain ⟨existing, atExisting, hid, binders, term, code⟩ :=
            (ite_eq_left earlier ▸ prior)
          exact ⟨existing, by rw [changes, List.getElem?_set_ne (Ne.symm here), atExisting],
            hid, binders, term, code⟩
        · rename_i notYet
          rw [changes, List.getElem?_set_ne (Ne.symm here)]
          simpa only [ite_eq_right notYet] using prior

end BeamcProofs.Opt.FullPassSound.Licm
