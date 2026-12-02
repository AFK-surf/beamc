import BeamcProofs.Opt.FullPassSound.Gvn.Scan

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

/-- The production bitmap requests removing an existing instruction only
when both the row and its Boolean flag are present. -/
def Marked (bitmap : alloc.vec.Vec (alloc.vec.Vec Bool)) (row column : Nat) : Prop :=
  ∃ flags, bitmap.val[row]? = some flags ∧ flags.val[column]? = some true

private theorem zeroResize_has_no_mark {old fresh : alloc.vec.Vec Bool} {length : Std.Usize}
    (empty : old.val = [])
    (resize : alloc.vec.Vec.resize core.clone.CloneBool old length false = ok fresh) :
    ∀ (index : Nat), fresh.val[index]? ≠ some true := by
  have spec := alloc.vec.Vec.resize_spec core.clone.CloneBool old length false rfl
  rw [resize] at spec
  have values : fresh.val = old.val.resize length.val false := (WP.spec_ok fresh).mp spec
  rw [empty] at values
  intro index marked
  have member := List.mem_of_getElem? marked
  simp [values, List.resize] at member

private theorem newly_marked_cell {bitmap rows output : alloc.vec.Vec (alloc.vec.Vec Bool)}
    {row column : Std.Usize} {flags : alloc.vec.Vec Bool}
    (sameRows : rows = bitmap ∨ ∃ empty,
      rows = bitmap.set row empty ∧ ∀ (index : Nat), empty.val[index]? ≠ some true)
    (atRow : rows.val[row.val]? = some flags)
    (written : output = rows.set row (flags.set column true)) :
    ∀ block position, Marked output block position →
      Marked bitmap block position ∨ (block = row.val ∧ position = column.val) := by
  intro block position marked
  obtain ⟨after, read, present⟩ := marked
  have rowInside := (List.getElem?_eq_some_iff.mp atRow).1
  by_cases atBlock : block = row.val
  · subst block
    rw [written, alloc.vec.Vec.set_val_eq, List.getElem?_set_self rowInside] at read
    cases Option.some.inj read
    by_cases atColumn : position = column.val
    · exact .inr ⟨rfl, atColumn⟩
    · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm atColumn)] at present
      rcases sameRows with rfl | ⟨empty, setEmpty, noMarks⟩
      · exact .inl ⟨flags, atRow, present⟩
      · have originalInside : row.val < bitmap.val.length := by
          simpa only [setEmpty, alloc.vec.Vec.set_val_eq, List.length_set] using rowInside
        rw [setEmpty, alloc.vec.Vec.set_val_eq, List.getElem?_set_self originalInside] at atRow
        cases Option.some.inj atRow
        exact False.elim (noMarks position present)
  · rw [written, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm atBlock)] at read
    rcases sameRows with rfl | ⟨empty, setEmpty, _⟩
    · exact .inl ⟨after, read, present⟩
    · rw [setEmpty, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm atBlock)] at read
      exact .inl ⟨after, read, present⟩

/-- A successful instruction scan introduces no bitmap flags outside its
current row and column. A new flag corresponds to an actual deletion. -/
theorem production_new_mark {f : ssa.SsaFunction} {segments : opt.cfg.SegCfg}
    {capacity blockIndex instrCount instrIndex nextIndex : Std.Usize}
    {table nextTable : alloc.vec.Vec Std.U32} {entries nextEntries : alloc.vec.Vec opt.gvn.Entry}
    {aliases nextAliases : alloc.vec.Vec ssa.ValId} {removed nextRemoved : Std.U32}
    {gone nextGone : alloc.vec.Vec (alloc.vec.Vec Bool)} {blocks : alloc.vec.Vec ssa.SsaBlock}
    (run : opt.gvn.gvn_loop2_loop0.body f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.val_types segments capacity blockIndex instrCount f.blocks
      table entries aliases removed gone instrIndex =
        ok (cont (blocks, nextTable, nextEntries, nextAliases, nextRemoved, nextGone, nextIndex)))
    {row column : Nat} (marked : Marked nextGone row column) (new : ¬ Marked gone row column) :
    row = blockIndex.val ∧ column = instrIndex.val ∧ nextRemoved ≠ removed := by
  simp only [opt.gvn.gvn_loop2_loop0.body] at run
  split at run
  · rw [bind_eq_ok] at run
    obtain ⟨⟨before, setBlock⟩, _, run⟩ := run
    change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr)
      before.instrs instrIndex) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨⟨original, setInstruction⟩, _, run⟩ := run
    change Std.bind (opt.ir.instr_subst_uses original aliases.deref) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨rewritten, _, run⟩ := run
    let patched := setBlock { before with instrs := setInstruction rewritten }
    change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
      patched blockIndex) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨block, _, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨instruction, _, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨candidate, _, run⟩ := run
    cases candidate with
    | none =>
      rw [bind_eq_ok] at run
      obtain ⟨_, _, run⟩ := run
      simp at run
      obtain ⟨_, _, _, _, _, rfl, _⟩ := run
      exact (new marked).elim
    | some pair =>
      obtain ⟨key, dst⟩ := pair
      change Std.bind (opt.gvn.hash key) _ = _ at run
      rw [bind_eq_ok] at run
      obtain ⟨hash, _, run⟩ := run
      simp only [lift, bind_ok] at run
      rw [bind_eq_ok] at run
      obtain ⟨_, _, run⟩ := run
      rw [bind_eq_ok] at run
      obtain ⟨⟨slot, found⟩, _, run⟩ := run
      change Std.bind _ _ = _ at run
      rw [bind_eq_ok] at run
      obtain ⟨⟨afterTable, afterEntries, afterAliases, afterRemoved, afterGone⟩, writes, run⟩ := run
      change Std.bind (instrIndex + 1#usize) _ = _ at run
      rw [bind_eq_ok] at run
      obtain ⟨_, _, run⟩ := run
      simp at run
      obtain ⟨_, _, _, _, rfl, rfl, _⟩ := run
      cases found with
      | none =>
        simp only [bind_eq_ok] at writes
        obtain ⟨pushed, _, ⟨_, restore⟩, _, writes⟩ := writes
        have same := Result.ok_injective writes
        have sameMarks := congrArg
          (fun (parts : alloc.vec.Vec Std.U32 × alloc.vec.Vec opt.gvn.Entry ×
              alloc.vec.Vec ssa.ValId × Std.U32 × alloc.vec.Vec (alloc.vec.Vec Bool)) =>
            parts.2.2.2.2) same
        change gone = afterGone at sameMarks
        rw [← sameMarks] at marked
        exact (new marked).elim
      | some representative =>
        change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.ValId)
          aliases (UScalar.cast .Usize dst)) _ = _ at writes
        rw [bind_eq_ok] at writes
        obtain ⟨⟨previous, putAlias⟩, _, writes⟩ := writes
        change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Bool))
          gone blockIndex) _ = _ at writes
        rw [bind_eq_ok] at writes
        obtain ⟨oldFlags, readFlags, writes⟩ := writes
        rw [bind_eq_ok] at writes
        obtain ⟨empty, checked, writes⟩ := writes
        rw [bind_eq_ok] at writes
        obtain ⟨⟨_, rows⟩, allocated, writes⟩ := writes
        have rowsFrame : rows = gone ∨ ∃ blank,
            rows = gone.set blockIndex blank ∧ ∀ (k : Nat), blank.val[k]? ≠ some true := by
          cases empty with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at allocated
            exact .inl (congrArg Prod.snd (Result.ok_injective allocated)).symm
          | true =>
            simp only [↓reduceIte, bind_eq_ok] at allocated
            obtain ⟨⟨initial, setRow⟩, loaded, allocated⟩ := allocated
            obtain ⟨inside, rowAt, rfl⟩ := vidx_mut_ok _ _ _ _ loaded
            change Std.bind (alloc.vec.Vec.resize core.clone.CloneBool initial instrCount false) _ = _ at allocated
            rw [bind_eq_ok] at allocated
            obtain ⟨blank, resize, result⟩ := allocated
            have fromOld : initial = oldFlags := by
              obtain ⟨_, whereAt⟩ := vidx_ok _ _ _ readFlags
              exact rowAt.trans whereAt.symm
            have oldEmpty : oldFlags.val = [] := by simpa [alloc.vec.Vec.is_empty] using checked
            exact .inr ⟨blank, (congrArg Prod.snd (Result.ok_injective result)).symm,
              zeroResize_has_no_mark (congrArg alloc.vec.Vec.val fromOld |>.trans oldEmpty) resize⟩
        change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Bool))
          rows blockIndex) _ = _ at writes
        rw [bind_eq_ok] at writes
        obtain ⟨⟨flags, putRow⟩, readRow, writes⟩ := writes
        obtain ⟨rIn, rAt, rfl⟩ := vidx_mut_ok _ _ _ _ readRow
        change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
          flags instrIndex) _ = _ at writes
        rw [bind_eq_ok] at writes
        obtain ⟨⟨flag, putFlag⟩, readFlag, writes⟩ := writes
        obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ readFlag
        change Std.bind (removed + 1#u32) _ = _ at writes
        rw [bind_eq_ok] at writes
        obtain ⟨incremented, increment, writes⟩ := writes
        simp at writes
        obtain ⟨_, _, _, rfl, rfl⟩ := writes
        have rowPresent : rows.val[blockIndex.val]? = some flags :=
          (List.getElem?_eq_getElem rIn).trans (congrArg some rAt.symm)
        have added := newly_marked_cell rowsFrame rowPresent rfl row column marked
        rcases added with existing | ⟨rfl, rfl⟩
        · exact (new existing).elim
        · have advance := UScalar.add_equiv removed 1#u32
          rw [increment] at advance
          simp at advance
          have nonzero : incremented.val = removed.val + 1 := by simpa using advance.2.1
          refine ⟨rfl, rfl, ?_⟩
          intro same
          have impossible := congrArg UScalar.val same
          omega
  · simp at run



/-- The production scan created this table entry at an actual instruction with
the recorded key and result slot. Its coordinates precede bitmap compaction. -/
def EntryOrigin (template : ssa.SsaFunction) (entry : opt.gvn.Entry) : Prop :=
  ∃ (blocks : alloc.vec.Vec ssa.SsaBlock) (block : ssa.SsaBlock) (instruction : ssa.SsaInstr)
    (row index : Std.Usize),
      scanShape blocks = scanShape template.blocks ∧
      entry.block = UScalar.cast .U32 row ∧ entry.idx = UScalar.cast .U32 index ∧
      blocks.val[row.val]? = some block ∧ block.instrs.val[index.val]? = some instruction ∧
      opt.gvn.key_of template.val_types.deref instruction = ok (some (entry.key, entry.val))

private theorem scan_entries_step {template f : ssa.SsaFunction} {segments : opt.cfg.SegCfg}
    {capacity blockIndex instrCount instrIndex nextIndex : Std.Usize}
    {table nextTable : alloc.vec.Vec Std.U32} {entries nextEntries : alloc.vec.Vec opt.gvn.Entry}
    {aliases nextAliases : alloc.vec.Vec ssa.ValId} {removed nextRemoved : Std.U32}
    {gone nextGone : alloc.vec.Vec (alloc.vec.Vec Bool)} {blocks : alloc.vec.Vec ssa.SsaBlock}
    (shape : scanShape blocks = scanShape template.blocks)
    (types : f.val_types = template.val_types)
    (prior : ∀ entry ∈ entries.val, EntryOrigin template entry)
    (run : opt.gvn.gvn_loop2_loop0.body f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.val_types segments capacity blockIndex instrCount f.blocks
      table entries aliases removed gone instrIndex =
        ok (cont (blocks, nextTable, nextEntries, nextAliases, nextRemoved, nextGone, nextIndex))) :
    ∀ entry ∈ nextEntries.val, EntryOrigin template entry := by
  intro entry member
  rcases production_scan_alias_update run with ⟨_, _, entriesAfter⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, sameEntries, _⟩
  · rcases entriesAfter entry member with earlier | ⟨atRow, atIndex, block, instruction, blockRead, instrRead, numbered⟩
    · exact prior entry earlier
    · obtain ⟨blockIn, readBlock⟩ := vidx_ok _ _ _ blockRead
      obtain ⟨instrIn, readInstr⟩ := vidx_ok _ _ _ instrRead
      exact ⟨blocks, block, instruction, blockIndex, instrIndex, shape, atRow, atIndex,
        (List.getElem?_eq_getElem blockIn).trans (congrArg some readBlock.symm),
        (List.getElem?_eq_getElem instrIn).trans (congrArg some readInstr.symm),
        by simpa only [types] using numbered⟩
  · exact prior entry (sameEntries ▸ member)

/-- Evidence recorded when a deletion mark is first set. The chosen table
entry has the same key and passed the actual production availability test. -/
def MarkOrigin (template : ssa.SsaFunction) (segments : opt.cfg.SegCfg)
    (row column : Nat) : Prop :=
  ∃ (blocks : alloc.vec.Vec ssa.SsaBlock) (atBlock : ssa.SsaBlock) (instruction : ssa.SsaInstr)
      (entry : opt.gvn.Entry) (dst : ssa.ValId) (blockIndex instrIndex : Std.Usize),
    scanShape blocks = scanShape template.blocks ∧ EntryOrigin template entry ∧
    blockIndex.val = row ∧ instrIndex.val = column ∧
    blocks.val[row]? = some atBlock ∧
    atBlock.instrs.val[column]? = some instruction ∧
    opt.gvn.key_of template.val_types.deref instruction = ok (some (entry.key, dst)) ∧
    segments.available template (.Instr entry.block entry.idx)
      (UScalar.cast .U32 blockIndex) (UScalar.cast .U32 instrIndex) = ok true

private theorem scan_block_mark_origins {template f : ssa.SsaFunction} {segments : opt.cfg.SegCfg}
    {capacity blockIndex instrCount start : Std.Usize} {table : alloc.vec.Vec Std.U32}
    {entries : alloc.vec.Vec opt.gvn.Entry} {aliases : alloc.vec.Vec ssa.ValId}
    {removed : Std.U32} {gone : alloc.vec.Vec (alloc.vec.Vec Bool)} {output}
    {row column : Nat}
    (shape : scanShape f.blocks = scanShape template.blocks)
    (types : f.val_types = template.val_types)
    (entriesKnown : ∀ entry ∈ entries.val, EntryOrigin template entry)
    (prior : Marked gone row column → MarkOrigin template segments row column)
    (run : opt.gvn.gvn_loop2_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types segments capacity table entries
      aliases removed gone blockIndex instrCount start = ok output) :
    (∀ entry ∈ output.2.2.1.val, EntryOrigin template entry) ∧
      (Marked output.2.2.2.2.2 row column → MarkOrigin template segments row column) := by
  let recorded (marks : alloc.vec.Vec (alloc.vec.Vec Bool)) :=
    Marked marks row column → MarkOrigin template segments row column
  unfold opt.gvn.gvn_loop2_loop0 at run
  refine Extracted.loop_partial _
    (fun (blocks, _, e, _, _, g, _) => (∀ entry ∈ e.val, EntryOrigin template entry) ∧
      recorded g ∧ scanShape blocks = scanShape template.blocks)
    (fun (_, _, e, _, _, g) => (∀ entry ∈ e.val, EntryOrigin template entry) ∧ recorded g)
    ?_ _ ⟨entriesKnown, prior, shape⟩ _ run
  rintro ⟨current, table, entries, aliases, removed, gone, cursor⟩ ⟨entriesKnown, prior, shape⟩
  constructor
  · intro result done
    simp only [opt.gvn.gvn_loop2_loop0.body] at done
    split at done
    · rw [bind_eq_ok] at done
      obtain ⟨⟨block, putBlock⟩, _, done⟩ := done
      change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr)
        block.instrs cursor) _ = _ at done
      rw [bind_eq_ok] at done
      obtain ⟨⟨instruction, putInstruction⟩, _, done⟩ := done
      change Std.bind (opt.ir.instr_subst_uses instruction aliases.deref) _ = _ at done
      rw [bind_eq_ok] at done
      obtain ⟨updated, _, done⟩ := done
      change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        (putBlock { block with instrs := putInstruction updated }) blockIndex) _ = _ at done
      rw [bind_eq_ok] at done
      obtain ⟨_, _, done⟩ := done
      rw [bind_eq_ok] at done
      obtain ⟨_, _, done⟩ := done
      rw [bind_eq_ok] at done
      obtain ⟨key, _, done⟩ := done
      cases key with
      | none => simp [bind_eq_ok] at done
      | some pair =>
        obtain ⟨key, _⟩ := pair
        change Std.bind (opt.gvn.hash key) _ = _ at done
        rw [bind_eq_ok] at done
        obtain ⟨_, _, done⟩ := done
        simp only [lift, bind_ok] at done
        rw [bind_eq_ok] at done
        obtain ⟨_, _, done⟩ := done
        rw [bind_eq_ok] at done
        obtain ⟨⟨_, _⟩, _, done⟩ := done
        change Std.bind _ _ = _ at done
        rw [bind_eq_ok] at done
        obtain ⟨⟨_, _, _, _, _⟩, _, done⟩ := done
        change Std.bind (cursor + 1#usize) _ = _ at done
        simp [bind_eq_ok] at done
    · cases Result.ok_injective done
      exact ⟨entriesKnown, prior⟩
  · rintro ⟨blocks, nextTable, nextEntries, nextAliases, nextRemoved, nextGone, later⟩ more
    have unchanged : scanShape blocks = scanShape template.blocks := by
      obtain ⟨block, instr, rewritten, blockAt, instrAt, rewrite, updated, _⟩ :=
        production_gvn_scan_updates_current (f := { f with blocks := current }) more
      rw [updated]
      exact (scanShape_update blockAt instrAt rewrite).trans shape
    have entriesStillKnown :=
      scan_entries_step (f := { f with blocks := current }) unchanged types entriesKnown more
    refine ⟨entriesStillKnown, ?_, unchanged⟩
    intro marks
    by_cases previous : Marked gone row column
    · exact prior previous
    · obtain ⟨rowAt, columnAt, changeCount⟩ :=
        production_new_mark (f := { f with blocks := current }) more marks previous
      obtain ⟨block, instr, key, dst, readsBlock, readsInstr, keyOf, entry, inserted, sameKey, available, _⟩ :=
        production_removal_uses_available_entry (f := { f with blocks := current }) more changeCount
      obtain ⟨blockIn, blockAt⟩ := vidx_ok _ _ _ readsBlock
      obtain ⟨instrIn, instrAt⟩ := vidx_ok _ _ _ readsInstr
      refine ⟨blocks, block, instr, entry, dst, blockIndex, cursor, unchanged, entriesKnown entry inserted,
        rowAt.symm, columnAt.symm, ?_, ?_, by simpa only [sameKey, types] using keyOf,
        scanShape_available unchanged available⟩
      · rw [rowAt]
        exact (List.getElem?_eq_getElem blockIn).trans (congrArg some blockAt.symm)
      · rw [columnAt]
        exact (List.getElem?_eq_getElem instrIn).trans (congrArg some instrAt.symm)

private theorem scan_mark_origins {template f : ssa.SsaFunction} {segments : opt.cfg.SegCfg}
    {rpo : alloc.vec.Vec Std.U32} {capacity start : Std.Usize} {table : alloc.vec.Vec Std.U32}
    {entries : alloc.vec.Vec opt.gvn.Entry} {aliases : alloc.vec.Vec ssa.ValId}
    {removed : Std.U32} {gone : alloc.vec.Vec (alloc.vec.Vec Bool)} {output}
    {row column : Nat}
    (shape : scanShape f.blocks = scanShape template.blocks)
    (types : f.val_types = template.val_types)
    (entriesKnown : ∀ entry ∈ entries.val, EntryOrigin template entry)
    (prior : Marked gone row column → MarkOrigin template segments row column)
    (run : opt.gvn.gvn_loop2 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types rpo segments capacity table
      entries aliases removed gone start = ok output) :
    Marked output.2.2.2 row column → MarkOrigin template segments row column := by
  let recorded (marks : alloc.vec.Vec (alloc.vec.Vec Bool)) :=
    Marked marks row column → MarkOrigin template segments row column
  unfold opt.gvn.gvn_loop2 at run
  refine Extracted.loop_partial _
    (fun (blocks, _, e, _, _, g, _) => (∀ entry ∈ e.val, EntryOrigin template entry) ∧
      recorded g ∧ scanShape blocks = scanShape template.blocks)
    (fun (_, _, _, g) => recorded g)
    ?_ _ ⟨entriesKnown, prior, shape⟩ _ run
  rintro ⟨current, table, entries, aliases, removed, gone, cursor⟩ ⟨entriesKnown, prior, shape⟩
  constructor
  · intro result done
    simp only [opt.gvn.gvn_loop2.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · cases Result.ok_injective done
      exact prior
  · intro next more
    simp only [opt.gvn.gvn_loop2.body] at more
    split at more
    · rw [bind_eq_ok] at more
      obtain ⟨rowIndex, _, more⟩ := more
      simp only [lift, bind_ok] at more
      rw [bind_eq_ok] at more
      obtain ⟨block, _, more⟩ := more
      rw [bind_eq_ok] at more
      obtain ⟨⟨_, _, _, _, _, _⟩, scanned, more⟩ := more
      change Std.bind (cursor + 1#usize) _ = _ at more
      rw [bind_eq_ok] at more
      obtain ⟨_, _, more⟩ := more
      cases Result.ok_injective more
      obtain ⟨entriesAfter, marksAfter⟩ := scan_block_mark_origins
        (f := { f with blocks := current }) shape types entriesKnown prior scanned
      exact ⟨entriesAfter, marksAfter, (scan_block_shape (f := { f with blocks := current }) scanned).trans shape⟩
    · simp at more

theorem initial_gvn_bitmap_empty {bitmap : alloc.vec.Vec (alloc.vec.Vec Bool)} {length : Std.Usize}
    (initialization : alloc.vec.Vec.resize (core.clone.CloneallocvecVec core.clone.CloneBool)
      (alloc.vec.Vec.new (alloc.vec.Vec Bool)) length (alloc.vec.Vec.new Bool) = ok bitmap) :
    ∀ row column, ¬ Marked bitmap row column := by
  have cloneEmpty : (core.clone.CloneallocvecVec core.clone.CloneBool).clone (alloc.vec.Vec.new Bool) =
      ok (alloc.vec.Vec.new Bool) := by
    change alloc.vec.CloneVec.clone core.clone.CloneBool (alloc.vec.Vec.new Bool) =
      ok (alloc.vec.Vec.new Bool)
    unfold alloc.vec.CloneVec.clone
    obtain ⟨copy, cloned, rfl⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).1
      (Slice.clone_spec (clone := core.clone.CloneBool.clone)
        (s := (alloc.vec.Vec.new Bool).slice) (fun _ _ => rfl))
    change Std.bind (Slice.clone core.clone.CloneBool.clone (alloc.vec.Vec.new Bool).slice)
      (fun slice => ok ({ slice } : alloc.vec.Vec Bool)) = _
    rw [cloned, bind_ok]
  have spec := alloc.vec.Vec.resize_spec (core.clone.CloneallocvecVec core.clone.CloneBool)
    (alloc.vec.Vec.new (alloc.vec.Vec Bool)) length (alloc.vec.Vec.new Bool) cloneEmpty
  rw [initialization] at spec
  have flags := (WP.spec_ok bitmap).mp spec
  intro row column witness
  obtain ⟨marks, read, marked⟩ := witness
  have membership := List.mem_of_getElem? read
  have stored : length.val ≠ 0 ∧ marks = alloc.vec.Vec.new Bool := by
    simpa [flags, alloc.vec.Vec.new, List.resize] using membership
  have noFlags := stored.2
  simp [noFlags, alloc.vec.Vec.new] at marked

/-- Every set bit of a successful GVN run has a witness from the production
scan. Initial allocation cannot create a deletion mark. -/
theorem GvnExecution.mark_origin {input optimized : ssa.SsaProgram}
    {fi : Std.Usize} {removed : Std.U32} (run : GvnExecution input optimized fi removed)
    {row column : Nat} (marked : Marked run.marks row column) :
    MarkOrigin run.original run.segments row column :=
  scan_mark_origins rfl rfl
    (by intro _ member; simp [alloc.vec.Vec.new] at member)
    (fun initial => (initial_gvn_bitmap_empty run.initializeMarks row column initial).elim)
    run.scan marked

end BeamcProofs.Opt.FullPassSound.Gvn
