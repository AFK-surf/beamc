import BeamcProofs.Sim.SsaToMach.LowerRtLiteralPlan
import BeamcProofs.Sim.SsaToMach.LowerRtReductionLink

namespace BeamcProofs.Sim.SsaToMach.LowerRtLiteralWriteback

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcCore.LowerRt.LiteralPlacementModel (Move)
open BeamcCore.LowerRt.lower_rt.literal_placement
open BeamcProofs.Opt.Extracted (loop_partial)
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize sidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

def atLocation (block column : Usize) (move : Move) : Bool :=
  (move.1 == block) && (move.2.1 == column)

def moveInstruction (move : Move) : ssa.SsaInstr :=
  .ConstLiteral move.2.2.1 move.2.2.2

private theorem drop_at_lookup {α : Type} {rows : List α} {i : Nat} {row : α}
    (read : rows[i]? = some row) : rows.drop i = row :: rows.drop (i + 1) := by
  obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp read
  rw [List.drop_eq_getElem_cons inside, same]

/-- At each original position the production cursor emits the matching
prefix of the remaining plan. It stops before the next different position. -/
theorem place_batch {before after : alloc.vec.Vec ssa.SsaInstr} {moves : Slice Move}
    {start finish block column : Usize}
    (run : place before moves start block column = ok (after, finish)) :
    ∃ batch, moves.val.drop start.val = batch ++ moves.val.drop finish.val ∧
      (∀ m ∈ batch, atLocation block column m = true) ∧
      after.val = before.val ++ batch.map moveInstruction ∧
      ((moves.val[finish.val]?).map (atLocation block column)).getD false = false := by
  unfold place place_loop at run
  let placed (cursor : Usize) (rows : alloc.vec.Vec ssa.SsaInstr) :=
    ∃ batch, moves.val.drop start.val = batch ++ moves.val.drop cursor.val ∧
      (∀ m ∈ batch, atLocation block column m = true) ∧
      rows.val = before.val ++ batch.map moveInstruction
  refine loop_partial _ (fun (cursor, rows) => placed cursor rows)
    (fun (rows, cursor) => ∃ batch, moves.val.drop start.val = batch ++ moves.val.drop cursor.val ∧
      (∀ m ∈ batch, atLocation block column m = true) ∧
      rows.val = before.val ++ batch.map moveInstruction ∧
      ((moves.val[cursor.val]?).map (atLocation block column)).getD false = false)
    ?_ _ ⟨[], rfl, by simp, by simp⟩ _ run
  rintro ⟨cursor, rows⟩ ⟨batch, splitPlan, matching, written⟩
  have one out (step : place_loop.body moves block column cursor rows = ok out) :
      match out with
      | .done (rows, cursor) => ∃ batch,
          moves.val.drop start.val = batch ++ moves.val.drop cursor.val ∧
          (∀ m ∈ batch, atLocation block column m = true) ∧
          rows.val = before.val ++ batch.map moveInstruction ∧
          ((moves.val[cursor.val]?).map (atLocation block column)).getD false = false
      | .cont (cursor, rows) => placed cursor rows := by
    simp only [place_loop.body, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, bind_ok] at step
    cases read : moves.val[cursor.val]? with
    | none =>
      rw [read] at step
      cases Result.ok_injective step
      exact ⟨batch, splitPlan, matching, written, by simp [read]⟩
    | some move =>
      rcases move with ⟨target, position, value, lit⟩
      rw [read] at step
      change (if (target != block) = true then ok (done (rows, cursor))
        else if (position != column) = true then ok (done (rows, cursor))
        else do
          let placed ← alloc.vec.Vec.push rows (.ConstLiteral value lit)
          let next ← cursor + 1#usize
          ok (cont (next, placed))) = ok out at step
      by_cases targetIsBlock : target = block
      · subst target
        by_cases positionIsColumn : position = column
        · subst position
          simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at step
          obtain ⟨output, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨next, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
          have moved := drop_at_lookup read
          have succ := add1_ok _ _ advanced
          refine ⟨batch ++ [(block, column, value, lit)], ?_, ?_, ?_⟩
          · rwa [succ, List.append_assoc, List.singleton_append, ← moved]
          · intro m inBatch
            rcases List.mem_append.mp inBatch with prior | current
            · exact matching m prior
            · obtain rfl := List.mem_singleton.mp current
              simp [atLocation]
          · rw [BeamcProofs.Ssa.push_ok _ _ _ pushed, written, List.map_append, List.map_singleton, List.append_assoc]
            rfl
        · have different : (position != column) = true := bne_iff_ne.mpr positionIsColumn
          simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, different, ite_true] at step
          cases Result.ok_injective step
          exact ⟨batch, splitPlan, matching, written, by simp [read, atLocation, positionIsColumn]⟩
      · have different : (target != block) = true := bne_iff_ne.mpr targetIsBlock
        simp only [different, ite_true] at step
        cases Result.ok_injective step
        exact ⟨batch, splitPlan, matching, written, by simp [read, atLocation, targetIsBlock]⟩
  exact ⟨fun result step => by rcases result with ⟨_, _⟩; exact one _ step,
    fun result step => by rcases result with ⟨_, _⟩; exact one _ step⟩

def retainInstruction (flags : List Bool) : ssa.SsaInstr → Bool
  | .ConstLiteral dst _ => !(flags[dst.val]?).getD false
  | _ => true

private theorem batch_prefix (select : Move → Bool) {pending seen rest : List Move}
    (splitPlan : pending = seen ++ rest) (matched : ∀ move ∈ seen, select move = true)
    (stopped : (rest.head?.map select).getD false = false) :
    pending.takeWhile select = seen ∧ pending.dropWhile select = rest := by
  subst pending
  induction seen with
  | nil =>
    cases rest with
    | nil => exact ⟨rfl, rfl⟩
    | cons head tail =>
      change select head = false at stopped
      simp [stopped]
  | cons move tail ih =>
    have take : select move = true := matched move List.mem_cons_self
    have later : ∀ move ∈ tail, select move = true := fun move mem =>
      matched move (List.mem_cons_of_mem _ mem)
    obtain ⟨taken, pending⟩ := ih later
    simp [take, taken, pending]

private theorem place_prefix {before after : alloc.vec.Vec ssa.SsaInstr} {moves : Slice Move}
    {start finish block column : Usize}
    (run : place before moves start block column = ok (after, finish)) :
    after.val = before.val ++ ((moves.val.drop start.val).takeWhile (atLocation block column)).map moveInstruction ∧
      moves.val.drop finish.val = (moves.val.drop start.val).dropWhile (atLocation block column) := by
  obtain ⟨batch, splitPlan, matched, written, stopped⟩ := place_batch run
  have atEnd : (((moves.val.drop finish.val).head?).map (atLocation block column)).getD false = false := by
    simpa only [List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero] using stopped
  obtain ⟨took, kept⟩ := batch_prefix _ splitPlan matched atEnd
  exact ⟨took.symm ▸ written, kept.symm⟩

def atPosition (block column : Nat) (move : Move) : Bool :=
  (move.1.val == block) && (move.2.1.val == column)

private theorem atLocation_eq (block column : Usize) :
    atLocation block column = atPosition block.val column.val := by
  funext move
  apply Bool.eq_iff_iff.mpr
  simp only [atLocation, atPosition, Bool.and_eq_true_iff, beq_iff_eq]
  exact ⟨fun ⟨a, b⟩ => ⟨congrArg UScalar.val a, congrArg UScalar.val b⟩,
    fun ⟨a, b⟩ => ⟨UScalar.eq_of_val_eq a, UScalar.eq_of_val_eq b⟩⟩

/-- The reference sequence visits each instruction and then the terminator
position. A position emits its batch before copying the surviving row. -/
def writeRows (flags : List Bool) (block : Nat) :
    (old : List ssa.SsaInstr) → List Move → Nat → List ssa.SsaInstr × List Move
  | [], moves, column =>
    let here := atPosition block column
    ((moves.takeWhile here).map moveInstruction, moves.dropWhile here)
  | instruction :: remaining, moves, column =>
    let here := atPosition block column
    let replay := writeRows flags block remaining (moves.dropWhile here) (column + 1)
    ((moves.takeWhile here).map moveInstruction ++ [instruction].filter (retainInstruction flags) ++ replay.1,
      replay.2)

private theorem read_skip {flags : Slice Bool} {dst : U32} {skip : Bool}
    (read : Slice.index_usize flags (UScalar.cast .Usize dst) = ok skip) :
    (flags.val[dst.val]?).getD false = skip := by
  obtain ⟨valid, found⟩ := sidx_ok _ _ _ read
  have atValue : flags.val[(UScalar.cast .Usize dst).val]? = some skip :=
    (List.getElem?_eq_getElem valid).trans (congrArg some found.symm)
  rw [cast_usize] at atValue
  rw [atValue]
  rfl

private theorem apply_block_step {moves : Slice Move} {flags : Slice Bool}
    {block count cursor column cursor' column' : Usize}
    {old output old' output' : alloc.vec.Vec ssa.SsaInstr}
    (inside : column < count)
    (step : apply_block_loop.body moves flags block count old cursor output column =
      ok (cont (old', cursor', output', column'))) :
    ∃ original : ssa.SsaInstr,
      old.val[column.val]? = some original ∧
      old'.val = old.val.set column.val .RecvRemove ∧
      column'.val = column.val + 1 ∧
      output'.val = output.val ++
        ((moves.val.drop cursor.val).takeWhile (atPosition block.val column.val)).map moveInstruction ++
        [original].filter (retainInstruction flags.val) ∧
      moves.val.drop cursor'.val = (moves.val.drop cursor.val).dropWhile (atPosition block.val column.val) := by
  simp only [apply_block_loop.body, ite_eq_left inside] at step
  obtain ⟨⟨withBatch, next⟩, emitted, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨⟨instruction, rewrite⟩, opened, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨present, instructionAt, rfl⟩ := vidx_mut_ok _ _ _ _ opened
  simp only [core.mem.replace] at step
  obtain ⟨⟨scratched, picked, skip⟩, selected, step⟩ := (bind_eq_ok _ _ _).mp step
  have choose : scratched = old.set column .RecvRemove ∧ picked = instruction ∧
      skip = !retainInstruction flags.val instruction := by
    clear step
    cases instruction <;> dsimp only at selected
    all_goals try solve
      | have eq := Result.ok_injective selected
        have a := congrArg Prod.fst eq
        have b := congrArg (fun result => result.2.1) eq
        have c := congrArg (fun result => result.2.2) eq
        exact ⟨a.symm, b.symm, c.symm⟩
    case ConstLiteral dst lit =>
      simp only [lift, bind_ok] at selected
      obtain ⟨skipped, read, selected⟩ := (bind_eq_ok _ _ _).mp selected
      have same := read_skip read
      cases skipped <;> simp [retainInstruction, same] at selected ⊢ <;>
        obtain ⟨a, b, c⟩ := selected <;> exact ⟨a.symm, b.symm, c⟩
  obtain ⟨changed, copiedInstruction, flag⟩ := choose
  subst scratched picked skip
  obtain ⟨withRow, copied, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨advanced, inc, step⟩ := (bind_eq_ok _ _ _).mp step
  cases Result.ok_injective step
  have inserted := place_prefix emitted
  rw [atLocation_eq] at inserted
  have oldRead : old.val[column.val]? = some instruction :=
    (List.getElem?_eq_getElem present).trans (congrArg some instructionAt.symm)
  refine ⟨instruction, oldRead, alloc.vec.Vec.set_val_eq .., add1_ok _ _ inc, ?_, inserted.2⟩
  cases retained : retainInstruction flags.val instruction with
  | false =>
    simp only [retained, Bool.not_false, ite_true] at copied
    cases Result.ok_injective copied
    simpa only [List.filter_cons, retained, Bool.false_eq_true, ite_false, List.filter_nil,
      List.append_nil] using inserted.1
  | true =>
    simp only [retained, Bool.not_true, Bool.false_eq_true, ite_false] at copied
    rw [BeamcProofs.Ssa.push_ok _ _ _ copied, inserted.1]
    simp [retained]

private theorem drop_after_set {α : Type} (rows : List α) (column : Nat) (value : α) :
    (rows.set column value).drop (column + 1) = rows.drop (column + 1) := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_drop]
  exact List.getElem?_set_ne (by omega)

theorem apply_block_rows {old output : alloc.vec.Vec ssa.SsaInstr} {moves : Slice Move}
    {flags : Slice Bool} {start finish block : Usize}
    (run : apply_block old moves flags start block = ok (output, finish)) :
    (output.val, moves.val.drop finish.val) =
      writeRows flags.val block.val old.val (moves.val.drop start.val) 0 := by
  unfold apply_block at run
  obtain ⟨⟨cursor, rows⟩, collected, terminal⟩ := (bind_eq_ok _ _ _).mp run
  let count := old.len
  let expected := writeRows flags.val block.val old.val (moves.val.drop start.val) 0
  let boundary := fun (written : alloc.vec.Vec ssa.SsaInstr) (after : Usize) =>
    (written.val ++ (writeRows flags.val block.val [] (moves.val.drop after.val) count.val).1,
      (writeRows flags.val block.val [] (moves.val.drop after.val) count.val).2)
  have replay : boundary rows cursor = expected := by
    unfold apply_block_loop at collected
    let invariant : alloc.vec.Vec ssa.SsaInstr × Usize × alloc.vec.Vec ssa.SsaInstr × Usize → Prop :=
      fun (pending, position, written, col) =>
      col.val ≤ count.val ∧ pending.val.length = count.val ∧
        (written.val ++
          (writeRows flags.val block.val (pending.val.drop col.val)
            (moves.val.drop position.val) col.val).1,
          (writeRows flags.val block.val (pending.val.drop col.val)
            (moves.val.drop position.val) col.val).2) = expected
    refine loop_partial _ invariant (fun (n, doneRows) => boundary doneRows n = expected)
      ?_ _ ?_ _ collected
    · rintro ⟨pending, position, written, col⟩ ⟨bounded, len, remaining⟩
      constructor
      · rintro ⟨after, written'⟩ stopped
        change apply_block_loop.body moves flags block count pending position written col = _ at stopped
        by_cases inside : col < count
        · simp only [apply_block_loop.body, ite_eq_left inside] at stopped
          obtain ⟨⟨_, _⟩, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
          obtain ⟨⟨_, _⟩, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
          obtain ⟨⟨_, _, _⟩, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
          obtain ⟨_, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
          obtain ⟨_, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
          cases Result.ok_injective stopped
        · simp only [apply_block_loop.body, ite_eq_right inside] at stopped
          cases Result.ok_injective stopped
          have finalColumn : col.val = count.val := by
            change ¬col.val < count.val at inside
            omega
          unfold boundary
          rw [finalColumn, ← len] at remaining
          simpa only [← len, List.drop_length] using remaining
      · rintro ⟨pending', next, written', col'⟩ advanced
        by_cases inside : col < count
        · obtain ⟨original, read, cleared, successor, appended, consumed⟩ :=
            apply_block_step inside advanced
          refine ⟨?_, by rw [cleared, List.length_set, len], ?_⟩
          · change col.val < count.val at inside
            omega
          · rw [successor, cleared, drop_after_set, appended, consumed]
            rw [drop_at_lookup read] at remaining
            simpa only [writeRows, List.append_assoc] using remaining
        · change apply_block_loop.body moves flags block count pending position written col = _ at advanced
          simp only [apply_block_loop.body, ite_eq_right inside] at advanced
          cases Result.ok_injective advanced
    · refine ⟨by simp, (alloc.vec.Vec.len_val _).symm, ?_⟩
      simp [alloc.vec.Vec.with_capacity, expected]
  obtain ⟨emitted, consumed⟩ := place_prefix terminal
  rw [atLocation_eq] at emitted consumed
  rw [emitted, consumed]
  exact replay


abbrev WrittenBlock := ssa.BlockId × alloc.vec.Vec ssa.ValId × ssa.SsaTerm × List ssa.SsaInstr

def writtenBlock (row : ssa.SsaBlock) : WrittenBlock :=
  (row.id, row.params, row.term, row.instrs.val)

def writeBlocks (flags : List Bool) :
    List ssa.SsaBlock → List Move → Nat → List WrittenBlock × List Move
  | [], moves, _ => ([], moves)
  | row :: tail, moves, index =>
    let saved := writeRows flags index row.instrs.val moves 0
    let rest := writeBlocks flags tail saved.2 (index + 1)
    ((row.id, row.params, row.term, saved.1) :: rest.1, rest.2)

private theorem apply_moves_step {moves : Slice Move} {flags : Slice Bool}
    {current updated : ssa.SsaFunction} {cursor next index index' : Usize}
    (inside : index < current.blocks.len)
    (run : apply_moves_loop.body moves flags current cursor index = ok (cont (updated, next, index'))) :
    ∃ row newRows, current.blocks.val[index.val]? = some row ∧
      updated = { current with blocks := current.blocks.set index { row with instrs := newRows } } ∧
      index'.val = index.val + 1 ∧
      (newRows.val, moves.val.drop next.val) =
        writeRows flags.val index.val row.instrs.val (moves.val.drop cursor.val) 0 := by
  simp only [apply_moves_loop.body, ite_eq_left inside] at run
  obtain ⟨⟨old, _⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨newRows, following⟩, written, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨saved, _⟩, reopened, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨slot, advanced, stored⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective stored
  obtain ⟨_, savedAt, rfl⟩ := vidx_mut_ok _ _ _ _ reopened
  obtain ⟨within, oldAt, rfl⟩ := vidx_mut_ok _ _ _ _ opened
  have savedEq : saved = { old with instrs := alloc.vec.Vec.new ssa.SsaInstr } := by
    simpa only [alloc.vec.Vec.set_val_eq, List.getElem_set_self] using savedAt
  subst saved
  refine ⟨old, newRows, (List.getElem?_eq_getElem within).trans (congrArg some oldAt.symm), ?_,
    add1_ok _ _ advanced, apply_block_rows written⟩
  congr 1
  apply alloc.vec.Vec.ext
  simp only [alloc.vec.Vec.set_val_eq, List.set_set, List.getElem_set_self]

/-- The executable writeback follows original block and instruction positions,
including the batch immediately before each terminator. -/
theorem apply_moves_rows {input output : ssa.SsaFunction} {moves : Slice Move} {flags : Slice Bool}
    (run : apply_moves input moves flags = ok output) :
    output.blocks.val.map writtenBlock =
      if moves.val.isEmpty then input.blocks.val.map writtenBlock
      else (writeBlocks flags.val input.blocks.val moves.val 0).1 := by
  simp only [apply_moves, core.slice.Slice.is_empty, bind_ok] at run
  have emptyCheck : decide (moves.length = 0) = moves.val.isEmpty := by
    cases rows : moves.val <;> simp [Slice.length, rows]
  rw [emptyCheck] at run
  by_cases empty : moves.val.isEmpty = true
  · simp only [empty, ite_true] at run ⊢
    cases Result.ok_injective run
    rfl
  · simp only [empty] at run ⊢
    obtain ⟨⟨id, modAtom, funAtom, arity, conv, params, returns, blocks, values⟩, swept, result⟩ :=
      (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective result
    unfold apply_moves_loop at swept
    let expected := (writeBlocks flags.val input.blocks.val moves.val 0).1
    let invariant : ssa.SsaFunction × Usize × Usize → Prop :=
      fun (current, cursor, index) =>
        index.val ≤ current.blocks.val.length ∧
        (current.blocks.val.take index.val).map writtenBlock ++
          (writeBlocks flags.val (current.blocks.val.drop index.val)
            (moves.val.drop cursor.val) index.val).1 = expected
    refine loop_partial _ invariant
      (fun (_, _, _, _, _, _, _, rows, _) => rows.val.map writtenBlock = expected)
      ?_ _ ?_ _ swept
    · rintro ⟨current, cursor, index⟩ ⟨bounded, progress⟩
      constructor
      · intro result stopped
        change apply_moves_loop.body moves flags current cursor index = _ at stopped
        by_cases inside : index < current.blocks.len
        · simp only [apply_moves_loop.body, ite_eq_left inside] at stopped
          obtain ⟨⟨_, _⟩, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
          obtain ⟨⟨_, _⟩, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
          obtain ⟨⟨_, _⟩, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
          obtain ⟨_, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
          cases Result.ok_injective stopped
        · simp only [apply_moves_loop.body, ite_eq_right inside] at stopped
          cases Result.ok_injective stopped
          have exhausted : current.blocks.val.length ≤ index.val := by
            simpa only [UScalar.lt_equiv, alloc.vec.Vec.len_val, Nat.not_lt] using inside
          simp only [List.take_of_length_le exhausted, List.drop_of_length_le exhausted,
            writeBlocks, List.append_nil] at progress
          exact progress
      · rintro ⟨updated, next, index'⟩ advanced
        change apply_moves_loop.body moves flags current cursor index = _ at advanced
        by_cases inside : index < current.blocks.len
        · obtain ⟨old, newRows, atOld, rfl, successor, replay⟩ := apply_moves_step inside advanced
          have within := (List.getElem?_eq_some_iff.mp atOld).1
          change index'.val ≤ (current.blocks.set index _).val.length ∧
            ((current.blocks.set index _).val.take index'.val).map writtenBlock ++ _ = expected
          have newBound : index.val < (current.blocks.set index { old with instrs := newRows }).val.length := by
            simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using within
          rw [successor, List.take_succ_eq_append_getElem newBound]
          simp only [alloc.vec.Vec.set_val_eq, List.length_set, List.take_set_of_le (Nat.le_refl _),
            List.getElem_set_self, List.map_append, List.map_singleton, drop_after_set]
          refine ⟨within, ?_⟩
          rw [drop_at_lookup atOld] at progress
          simp only [writeBlocks, ← replay] at progress
          simpa only [writtenBlock, List.append_assoc, List.singleton_append] using progress
        · simp only [apply_moves_loop.body, ite_eq_right inside] at advanced
          cases Result.ok_injective advanced
    · simp [invariant, expected]

open LowerRtLiteralPlan (MoveFlags)
open LowerRtReductionLink (RowFilter)
open LowerRtPlacement (functionHeader literal_placement_sink_layout)

def literalFilter (flags : List Bool) : RowFilter :=
  ⟨retainInstruction flags, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem covered_plan_rows {flags : List Bool} {moves : List Move}
    (marked : ∀ m ∈ moves, flags[m.2.2.1.val]? = some true)
    (selected : Move → Bool) :
    (((moves.takeWhile selected).map moveInstruction).filter (retainInstruction flags)) = [] := by
  induction moves with
  | nil => rfl
  | cons move tail ih =>
    have tailMarked : ∀ m ∈ tail, flags[m.2.2.1.val]? = some true :=
      fun m hm => marked m (List.mem_cons_of_mem _ hm)
    cases found : selected move
    · simp [found]
    · have skip := marked move List.mem_cons_self
      simpa [found, moveInstruction, retainInstruction, skip] using ih tailMarked

private theorem writeRows_erase (flags : List Bool)
    (block column : Nat) (rows : List ssa.SsaInstr) (moves : List Move)
    (marked : ∀ m ∈ moves, flags[m.2.2.1.val]? = some true) :
    (writeRows flags block rows moves column).1.filter (retainInstruction flags) =
      rows.filter (retainInstruction flags) := by
  induction rows generalizing moves column with
  | nil => exact covered_plan_rows marked _
  | cons original rows ih =>
    have suffix : ∀ m ∈ moves.dropWhile (atPosition block column),
        flags[m.2.2.1.val]? = some true := by
      intro m member
      apply marked
      exact (List.dropWhile_sublist _).subset member
    simp only [writeRows, List.filter_append, covered_plan_rows marked, List.nil_append,
      ih (column + 1) _ suffix]
    cases keep : retainInstruction flags original <;> simp [keep]

private theorem writeRows_pending (flags : List Bool) (block column : Nat)
    (rows : List ssa.SsaInstr) (moves : List Move) :
    (writeRows flags block rows moves column).2.Sublist moves := by
  induction rows generalizing moves column with
  | nil => exact List.dropWhile_sublist _
  | cons _ _ ih =>
    exact (ih (column + 1) _).trans (List.dropWhile_sublist _)

private def eraseRows (flags : List Bool) (b : WrittenBlock) : WrittenBlock :=
  (b.1, b.2.1, b.2.2.1, b.2.2.2.filter (retainInstruction flags))

private theorem writeBlocks_erase (flags : List Bool)
    (block : Nat) (rows : List ssa.SsaBlock) (moves : List Move)
    (marked : ∀ m ∈ moves, flags[m.2.2.1.val]? = some true) :
    (writeBlocks flags rows moves block).1.map (eraseRows flags) =
      rows.map ((literalFilter flags).block) := by
  induction rows generalizing moves block with
  | nil => rfl
  | cons row rows ih =>
    have suffix : ∀ m ∈ (writeRows flags block row.instrs.val moves 0).2,
        flags[m.2.2.1.val]? = some true := fun m hm =>
      marked m ((writeRows_pending flags block 0 row.instrs.val moves).subset hm)
    simp only [writeBlocks, List.map_cons, ih (block + 1) _ suffix, eraseRows,
      RowFilter.block, literalFilter, writeRows_erase flags block 0 row.instrs.val moves marked]

/-- Erasing exactly the moved literals on each side yields the same rows,
including block parameters and terminators. -/
theorem apply_moves_erased_layout {input output : ssa.SsaFunction} {moves : Slice Move} {flags : Slice Bool}
    (marked : MoveFlags moves.val flags.val)
    (run : apply_moves input moves flags = ok output) :
    functionHeader output = functionHeader input ∧
      output.blocks.val.map (literalFilter flags.val).block =
        input.blocks.val.map (literalFilter flags.val).block := by
  refine ⟨(literal_placement_sink_layout run).1, ?_⟩
  have rows := congrArg (List.map (eraseRows flags.val)) (apply_moves_rows run)
  simp only [List.map_map] at rows
  change output.blocks.val.map (literalFilter flags.val).block = _ at rows
  split at rows
  · rw [rows, List.map_map]
    apply List.map_congr_left
    intro b _
    rfl
  · rw [rows]
    exact writeBlocks_erase flags.val 0 input.blocks.val moves.val
      (fun m hm => (marked _).mpr ⟨m, hm, rfl⟩)


open BeamcCore.LowerRt.LiteralPlacementModel (moveLE moveKey)

def AtOrAfter (block column : Nat) (move : Move) : Prop :=
  block < move.1.val ∨ block = move.1.val ∧ column ≤ move.2.1.val

private theorem moveLE_position {first second : Move} (compared : moveLE first second = true) :
    AtOrAfter first.1.val first.2.1.val second := by
  have notGreater := Ordering.isLE_iff_ne_gt.mp compared
  change ¬ (compare first.1.val second.1.val).then
    ((compare first.2.1.val second.2.1.val).then
      (compare first.2.2.1.val second.2.2.1.val |>.then
        (compare first.2.2.2.val second.2.2.2.val))) = .gt at notGreater
  rw [Ordering.then_eq_gt, Ordering.then_eq_gt] at notGreater
  simp only [Nat.compare_eq_gt, Nat.compare_eq_eq] at notGreater
  dsimp only [AtOrAfter]
  omega

private theorem atPosition_iff {block column : Nat} {move : Move} :
    atPosition block column move = true ↔ move.1.val = block ∧ move.2.1.val = column := by
  simp only [atPosition, Bool.and_eq_true_iff, beq_iff_eq]

private theorem next_position {block column : Nat} {move : Move}
    (after : AtOrAfter block column move) (notHere : atPosition block column move ≠ true) :
    AtOrAfter block (column + 1) move := by
  rcases after with row | ⟨row, col⟩
  · exact .inl row
  · refine .inr ⟨row, ?_⟩
    by_contra! insufficient
    exact notHere (atPosition_iff.mpr ⟨row.symm, by omega⟩)

private theorem drop_position {block column : Nat} {moves : List Move}
    (ordered : moves.Pairwise (fun a b => moveLE a b = true))
    (lower : ∀ m ∈ moves, AtOrAfter block column m) :
    ∀ m ∈ moves.dropWhile (atPosition block column), AtOrAfter block (column + 1) m := by
  induction moves with
  | nil => simp
  | cons first tail ih =>
    obtain ⟨before, orderedTail⟩ := List.pairwise_cons.mp ordered
    cases here : atPosition block column first
    · have later := next_position (lower first List.mem_cons_self) (by simp [here])
      simp only [List.dropWhile_cons, here, Bool.false_eq_true, ite_false]
      intro m member
      rcases List.mem_cons.mp member with rfl | member
      · exact later
      · have placed := moveLE_position (before m member)
        dsimp only [AtOrAfter] at placed later ⊢
        omega
    · simp only [List.dropWhile_cons, here, ite_true]
      exact ih orderedTail (fun m hm => lower m (List.mem_cons_of_mem _ hm))

private theorem selected_of_mem {select : Move → Bool} {moves : List Move} {m : Move}
    (member : m ∈ moves.takeWhile select) : select m = true := by
  induction moves with
  | nil => simp at member
  | cons head tail ih =>
    cases picked : select head
    · simp [picked] at member
    · simp only [List.takeWhile_cons, picked, ite_true, List.mem_cons] at member
      rcases member with rfl | later
      · exact picked
      · exact ih later

private theorem take_position {block column : Nat} {moves : List Move}
    (ordered : moves.Pairwise (fun a b => moveLE a b = true))
    (lower : ∀ m ∈ moves, AtOrAfter block column m)
    {m : Move} (member : m ∈ moves) (here : atPosition block column m = true) :
    m ∈ moves.takeWhile (atPosition block column) := by
  have all := List.takeWhile_append_dropWhile (l := moves) (p := atPosition block column)
  rw [← all, List.mem_append] at member
  apply member.resolve_right
  intro skipped
  have later := drop_position ordered lower m skipped
  obtain ⟨row, col⟩ := atPosition_iff.mp here
  simp only [AtOrAfter, row, col] at later
  rcases later with lt | ⟨_, lt⟩ <;> omega

/-- A planned placement falls inside the destination block, including the
position just before its terminator. -/
theorem move_target {f : ssa.SsaFunction} {moves : alloc.vec.Vec Move}
    {flags : alloc.vec.Vec Bool} {move : Move}
    (large : has_large_pool f = ok true) (plan : BeamcCore.LowerRt.lower_rt.literal_placement.plan f = ok (moves, flags))
    (member : move ∈ moves.val) :
    ∃ row, f.blocks.val[move.1.val]? = some row ∧ move.2.1.val ≤ row.instrs.val.length := by
  obtain ⟨row, atRow, value, _, use⟩ := LowerRtLiteralPlan.move_first_read large plan member
  refine ⟨row, atRow, ?_⟩
  rcases use with ⟨si, args, atInstr, _⟩ | ⟨atTerm, _⟩
  · exact (List.getElem?_eq_some_iff.mp atInstr).1.le
  · exact atTerm.le


private theorem writeRows_after (flags : List Bool) (block column : Nat)
    (rows : List ssa.SsaInstr) (moves : List Move)
    (ordered : moves.Pairwise (fun a b => moveLE a b = true))
    (lower : ∀ m ∈ moves, AtOrAfter block column m) :
    ∀ m ∈ (writeRows flags block rows moves column).2, AtOrAfter block (column + rows.length + 1) m := by
  induction rows generalizing column moves with
  | nil => exact drop_position ordered lower
  | cons instruction rows ih =>
    simp only [writeRows, List.length_cons]
    rw [show column + (rows.length + 1) + 1 = (column + 1) + rows.length + 1 by omega]
    exact ih (column + 1) _ (ordered.sublist (List.dropWhile_sublist _)) (drop_position ordered lower)

private theorem insert_member_position {flags : List Bool} {block column : Nat}
    {rows : List ssa.SsaInstr} {moves : List Move}
    (marked : ∀ m ∈ moves, flags[m.2.2.1.val]? = some true)
    (ordered : moves.Pairwise (fun a b => moveLE a b = true))
    (lower : ∀ m ∈ moves, AtOrAfter block column m)
    {m : Move} (member : m ∈ moves) (row : m.1.val = block)
    (inWidth : m.2.1.val ≤ column + rows.length) :
    ∃ before after, (writeRows flags block rows moves column).1 = before ++ moveInstruction m :: after ∧
      before.filter (retainInstruction flags) =
        (rows.take (m.2.1.val - column)).filter (retainInstruction flags) := by
  induction rows generalizing column moves with
  | nil =>
    have minCol : column ≤ m.2.1.val := by
      rcases lower m member with earlier | ⟨_, le⟩
      · omega
      · exact le
    have exactCol : m.2.1.val = column := by simp only [List.length_nil, Nat.add_zero] at inWidth; omega
    have batched := take_position ordered lower member (atPosition_iff.mpr ⟨row, exactCol⟩)
    obtain ⟨before, after, split⟩ := List.mem_iff_append.mp
      (List.mem_map_of_mem (f := moveInstruction) batched)
    refine ⟨before, after, split, ?_⟩
    have erased := covered_plan_rows marked (atPosition block column)
    rw [split, List.filter_append] at erased
    simpa only [List.take_nil, List.filter_nil] using (List.append_eq_nil_iff.mp erased).1
  | cons instruction rows ih =>
    cases here : atPosition block column m
    · have all := List.takeWhile_append_dropWhile (l := moves) (p := atPosition block column)
      have missed : m ∉ moves.takeWhile (atPosition block column) := by
        intro contained
        have picked := selected_of_mem contained
        simp [here] at picked
      have pending : m ∈ moves.dropWhile (atPosition block column) := by
        rw [← all, List.mem_append] at member
        exact member.resolve_left missed
      have lower' := drop_position ordered lower
      have inside' : m.2.1.val ≤ (column + 1) + rows.length := by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using inWidth
      obtain ⟨before, after, written, erased⟩ := ih
        (fun n hn => marked n (List.dropWhile_subset _ hn))
        (ordered.sublist (List.dropWhile_sublist _)) lower' pending inside'
      let batch := ((moves.takeWhile (atPosition block column)).map moveInstruction) ++
        [instruction].filter (retainInstruction flags)
      refine ⟨batch ++ before, after, ?_, ?_⟩
      · simp only [writeRows, written, batch, List.append_assoc]
      · have oldEnough : column + 1 ≤ m.2.1.val := by
          rcases lower' m pending with earlier | ⟨_, le⟩
          · omega
          · exact le
        have splitTake : m.2.1.val - column = (m.2.1.val - (column + 1)) + 1 := by omega
        simp only [batch, List.filter_append, covered_plan_rows marked, List.nil_append, erased,
          splitTake, List.take_succ_cons, List.filter_filter, Bool.and_self]
        cases kept : retainInstruction flags instruction <;> simp [kept]
    · have batched := take_position ordered lower member here
      obtain ⟨before, after, split⟩ := List.mem_iff_append.mp
        (List.mem_map_of_mem (f := moveInstruction) batched)
      refine ⟨before, after ++ [instruction].filter (retainInstruction flags) ++
        (writeRows flags block rows (moves.dropWhile (atPosition block column)) (column + 1)).1, ?_, ?_⟩
      · simp only [writeRows, split, List.append_assoc, List.cons_append]
      · have erased := covered_plan_rows marked (atPosition block column)
        rw [split, List.filter_append] at erased
        have index := (atPosition_iff.mp here).2
        simpa only [index, Nat.sub_self, List.take_zero, List.filter_nil] using
          (List.append_eq_nil_iff.mp erased).1


private def ValidTarget (rows : List ssa.SsaBlock) (block : Nat) (move : Move) : Prop :=
  block ≤ move.1.val ∧ ∃ row, rows[move.1.val - block]? = some row ∧ move.2.1.val ≤ row.instrs.val.length

private theorem pending_after_block {flags : List Bool} {block : Nat}
    {row : ssa.SsaBlock} {rows : List ssa.SsaBlock} {moves : List Move}
    (ordered : moves.Pairwise (fun a b => moveLE a b = true))
    (valid : ∀ m ∈ moves, ValidTarget (row :: rows) block m) :
    ∀ m ∈ (writeRows flags block row.instrs.val moves 0).2, ValidTarget rows (block + 1) m := by
  have lower (m : Move) (member : m ∈ moves) : AtOrAfter block 0 m := by
    have less := (valid m member).1
    rcases Nat.lt_or_eq_of_le less with less | equal
    · exact .inl less
    · exact .inr ⟨equal, Nat.zero_le _⟩
  intro m left
  obtain ⟨_, target, found, within⟩ := valid m
    ((writeRows_pending flags block 0 row.instrs.val moves).subset left)
  have later := writeRows_after flags block 0 row.instrs.val moves ordered lower m left
  have next : block + 1 ≤ m.1.val := by
    rcases later with later | ⟨same, after⟩
    · exact later
    · have atHead : m.1.val - block = 0 := by omega
      rw [atHead] at found
      cases Option.some.inj found
      omega
  have atTail : m.1.val - block = (m.1.val - (block + 1)) + 1 := by omega
  exact ⟨next, target, by simpa only [atTail, List.getElem?_cons_succ] using found, within⟩

private theorem writeRows_preserve_later (flags : List Bool) {block : Nat} (column : Nat)
    (rows : List ssa.SsaInstr) {moves : List Move} {m : Move}
    (later : block < m.1.val) (member : m ∈ moves) :
    m ∈ (writeRows flags block rows moves column).2 := by
  have rest (i : Nat) {moves : List Move} (mem : m ∈ moves) :
      m ∈ moves.dropWhile (atPosition block i) := by
    have split := List.takeWhile_append_dropWhile (l := moves) (p := atPosition block i)
    rw [← split, List.mem_append] at mem
    apply mem.resolve_left
    intro batch
    exact Nat.ne_of_gt later (atPosition_iff.mp (selected_of_mem batch)).1
  induction rows generalizing moves column with
  | nil => exact rest column member
  | cons _ _ ih => exact ih (column + 1) (rest column member)

private theorem writeBlocks_insert (flags : List Bool)
    (block : Nat) (rows : List ssa.SsaBlock) (moves : List Move)
    (marked : ∀ m ∈ moves, flags[m.2.2.1.val]? = some true)
    (ordered : moves.Pairwise (fun a b => moveLE a b = true))
    (valid : ∀ m ∈ moves, ValidTarget rows block m)
    {m : Move} (member : m ∈ moves) :
    ∃ row before after,
      rows[m.1.val - block]? = some row ∧
      (writeBlocks flags rows moves block).1[m.1.val - block]? =
        some (row.id, row.params, row.term, before ++ moveInstruction m :: after) ∧
      before.filter (retainInstruction flags) =
        (row.instrs.val.take m.2.1.val).filter (retainInstruction flags) := by
  induction rows generalizing block moves with
  | nil =>
    obtain ⟨_, row, missing, _⟩ := valid m member
    simp at missing
  | cons row rows ih =>
    obtain ⟨bound, target, found, validCol⟩ := valid m member
    by_cases here : m.1.val = block
    · have lower (m' : Move) (membership : m' ∈ moves) : AtOrAfter block 0 m' := by
        rcases Nat.lt_or_eq_of_le (valid m' membership).1 with less | equal
        · exact .inl less
        · exact .inr ⟨equal, Nat.zero_le _⟩
      simp only [here, Nat.sub_self, List.getElem?_cons_zero] at found
      cases Option.some.inj found
      obtain ⟨before, after, placed, residue⟩ :=
        insert_member_position marked ordered lower member here (by simpa only [Nat.zero_add] using validCol)
      refine ⟨row, before, after, ?_, ?_, by simpa only [Nat.sub_zero] using residue⟩
      · simp only [here, Nat.sub_self, List.getElem?_cons_zero]
      · simp only [here, Nat.sub_self, writeBlocks, List.getElem?_cons_zero, placed]
    · have later : block < m.1.val := by omega
      let pending := (writeRows flags block row.instrs.val moves 0).2
      have sub := writeRows_pending flags block 0 row.instrs.val moves
      obtain ⟨target, before, after, sourceAt, targetAt, residue⟩ := ih (block + 1) pending
        (fun m' hm => marked m' (sub.subset hm)) (ordered.sublist sub)
        (pending_after_block ordered valid) (writeRows_preserve_later flags 0 row.instrs.val later member)
      have atTail : m.1.val - block = (m.1.val - (block + 1)) + 1 := by omega
      refine ⟨target, before, after, ?_, ?_, residue⟩
      · simpa only [atTail, List.getElem?_cons_succ] using sourceAt
      · simpa only [atTail, writeBlocks, List.getElem?_cons_succ] using targetAt

/-- A planned move is present at its actual target block. The length of the
retained prefix is the same as at the original planned coordinate. -/
theorem apply_moves_insert {input output : ssa.SsaFunction}
    {moves : alloc.vec.Vec Move} {flags : alloc.vec.Vec Bool}
    (large : has_large_pool input = ok true)
    (plan : BeamcCore.LowerRt.lower_rt.literal_placement.plan input = ok (moves, flags))
    (run : apply_moves input moves.deref flags.deref = ok output)
    {m : Move} (member : m ∈ moves.val) :
    ∃ source target before after,
      input.blocks.val[m.1.val]? = some source ∧ output.blocks.val[m.1.val]? = some target ∧
      target.instrs.val = before ++ moveInstruction m :: after ∧
      before.filter (retainInstruction flags.val) =
        (source.instrs.val.take m.2.1.val).filter (retainInstruction flags.val) := by
  obtain ⟨_, _, _, marked, order⟩ := LowerRtLiteralPlan.plan_moves large plan
  have shape := apply_moves_rows run
  simp only [alloc.vec.Vec.deref, Slice.from_val] at shape
  have nonempty : moves.val.isEmpty = false := by
    cases empty : moves.val <;> simp [empty] at member ⊢
  simp only [nonempty, Bool.false_eq_true, ite_false] at shape
  obtain ⟨src, prefixRows, rest, srcAt, written, erased⟩ := writeBlocks_insert flags.val 0
    input.blocks.val moves.val (fun m hm => (marked _).mpr ⟨m, hm, rfl⟩) order
    (fun m hm => ⟨Nat.zero_le _, by simpa only [Nat.sub_zero] using move_target large plan hm⟩) member
  simp only [Nat.sub_zero] at srcAt written
  rw [← shape, List.getElem?_map] at written
  cases read : output.blocks.val[m.1.val]? with
  | none => simp [read] at written
  | some dst =>
    simp only [read, Option.map_some, Option.some.injEq, writtenBlock, Prod.mk.injEq] at written
    exact ⟨src, dst, prefixRows, rest, srcAt, rfl, written.2.2.2, erased⟩


private theorem writeRows_origin {flags : List Bool} {block column : Nat}
    {rows : List ssa.SsaInstr} {moves : List Move} {instr : ssa.SsaInstr}
    (member : instr ∈ (writeRows flags block rows moves column).1) :
    instr ∈ rows ∨ ∃ m ∈ moves, instr = moveInstruction m := by
  have batch {items : List Move} {col : Nat} (inBatch : instr ∈ (items.takeWhile (atPosition block col)).map moveInstruction) :
      ∃ m ∈ items, instr = moveInstruction m := by
    obtain ⟨m, taken, made⟩ := List.mem_map.mp inBatch
    exact ⟨m, List.takeWhile_subset _ taken, made.symm⟩
  induction rows generalizing column moves with
  | nil => exact .inr (batch member)
  | cons original rows ih =>
    simp only [writeRows, List.mem_append] at member
    rcases member with (moved | kept) | rest
    · exact .inr (batch moved)
    · exact .inl (List.mem_cons.mpr (.inl (List.mem_singleton.mp (List.mem_filter.mp kept).1)))
    · rcases ih rest with retained | ⟨m, pending, eq⟩
      · exact .inl (List.mem_cons_of_mem _ retained)
      · exact .inr ⟨m, List.dropWhile_subset _ pending, eq⟩

private theorem writeBlocks_origin {flags : List Bool} {start row : Nat}
    {rows : List ssa.SsaBlock} {moves : List Move} {written : WrittenBlock}
    (atWritten : (writeBlocks flags rows moves start).1[row]? = some written) :
    ∃ original, rows[row]? = some original ∧ ∀ instr ∈ written.2.2.2,
      instr ∈ original.instrs.val ∨ ∃ m ∈ moves, instr = moveInstruction m := by
  induction rows generalizing start row moves with
  | nil => simp [writeBlocks] at atWritten
  | cons original rows ih =>
    cases row with
    | zero =>
      simp only [writeBlocks, List.getElem?_cons_zero] at atWritten
      cases Option.some.inj atWritten
      exact ⟨original, rfl, fun _ hin => writeRows_origin hin⟩
    | succ row =>
      simp only [writeBlocks, List.getElem?_cons_succ] at atWritten
      obtain ⟨old, read, origins⟩ := ih atWritten
      refine ⟨old, read, ?_⟩
      intro instr member
      rcases origins instr member with found | ⟨m, pending, written⟩
      · exact .inl found
      · exact .inr ⟨m, (writeRows_pending flags start 0 original.instrs.val moves).subset pending, written⟩

/-- The writer introduces no new defining instruction other than the
literal rows named by the production plan. -/
theorem apply_moves_origin {input output : ssa.SsaFunction} {moves : Slice Move} {flags : Slice Bool}
    (run : apply_moves input moves flags = ok output)
    {row : Nat} {block : ssa.SsaBlock} (atBlock : output.blocks.val[row]? = some block) :
    ∃ original, input.blocks.val[row]? = some original ∧ ∀ instr ∈ block.instrs.val,
      instr ∈ original.instrs.val ∨ ∃ m ∈ moves.val, instr = moveInstruction m := by
  have read := congrArg (fun xs => xs[row]?) (apply_moves_rows run)
  simp only [List.getElem?_map, atBlock, Option.map_some] at read
  split at read
  · cases orig : input.blocks.val[row]? with
    | none => simp [orig] at read
    | some original =>
      refine ⟨original, rfl, ?_⟩
      simp only [List.getElem?_map, orig, Option.map_some] at read
      have instructions := congrArg (fun rows : WrittenBlock => rows.2.2.2) (Option.some.inj read)
      change block.instrs.val = original.instrs.val at instructions
      exact fun _ hm => .inl (instructions ▸ hm)
  · exact writeBlocks_origin read.symm

end BeamcProofs.Sim.SsaToMach.LowerRtLiteralWriteback
