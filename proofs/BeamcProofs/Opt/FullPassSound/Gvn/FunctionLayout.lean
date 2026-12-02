import BeamcProofs.Opt.FullPassSound.Gvn.Scan
import BeamcProofs.Opt.Extracted.CoreToFullSsa

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Extracted.CoreToFullSsa (blockPc)

private theorem position_add (keep : Nat → Bool) (start count : Nat) :
    Compaction.position keep (start + count) =
      Compaction.position keep start + Compaction.position (fun index => keep (start + index)) count := by
  induction count with
  | zero => simp [Compaction.position]
  | succ count ih =>
    rw [← Nat.add_assoc, Compaction.position_next, ih, Compaction.position_next]
    omega

private theorem position_congr_bounded {first second : Nat → Bool} (count : Nat)
    (agrees : ∀ index < count, first index = second index) :
    Compaction.position first count = Compaction.position second count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [Compaction.position_next, Compaction.position_next, agrees count (Nat.lt_succ_self _),
      ih (fun index inside => agrees index (inside.trans (Nat.lt_succ_self _)))]

private def rowOffset (blocks : List ssa.SsaBlock) (row : Nat) : Nat :=
  ((blocks.take row).map fun block => block.instrs.val.length + 1).sum

private theorem rowOffset_succ (block : ssa.SsaBlock) (rest : List ssa.SsaBlock) (row : Nat) :
    rowOffset (block :: rest) (row + 1) = block.instrs.val.length + 1 + rowOffset rest row := by
  simp [rowOffset]

private theorem blockPc_rowOffset (f : ssa.SsaFunction) (base row : Nat) :
    blockPc f base row = base + rowOffset f.blocks.val row := by
  unfold blockPc rowOffset
  generalize f.blocks.val.take row = prior
  induction prior generalizing base with
  | nil => simp
  | cons block rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

/-- The keep predicate for one function's lowered code, starting at its
first instruction. Every row ends with its original terminator. -/
def keepRows (bitmap : Nat → Option (alloc.vec.Vec Bool)) : List ssa.SsaBlock → Nat → Bool
  | [], _ => true
  | block :: rest, offset =>
    if offset < block.instrs.val.length then retainedAt (bitmap 0) offset
    else if offset = block.instrs.val.length then true
    else keepRows (fun row => bitmap (row + 1)) rest (offset - (block.instrs.val.length + 1))

private theorem keepRows_under (bitmap : Nat → Option (alloc.vec.Vec Bool)) (block : ssa.SsaBlock)
    (rest : List ssa.SsaBlock) {offset : Nat} (inside : offset < block.instrs.val.length) :
    keepRows bitmap (block :: rest) offset = retainedAt (bitmap 0) offset := by
  simp only [keepRows, ite_eq_left inside]

private theorem keepRows_term (bitmap : Nat → Option (alloc.vec.Vec Bool)) (block : ssa.SsaBlock)
    (rest : List ssa.SsaBlock) : keepRows bitmap (block :: rest) block.instrs.val.length = true := by
  simp [keepRows]

private theorem keepRows_after (bitmap : Nat → Option (alloc.vec.Vec Bool)) (block : ssa.SsaBlock)
    (rest : List ssa.SsaBlock) (offset : Nat) :
    keepRows bitmap (block :: rest) (block.instrs.val.length + 1 + offset) =
      keepRows (fun row => bitmap (row + 1)) rest offset := by
  simp only [keepRows]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- The bit at an original lowered coordinate is exactly the production
instruction flag, or true at a terminator. -/
theorem keepRows_point {source : List ssa.SsaBlock}
    (bitmap : Nat → Option (alloc.vec.Vec Bool)) {row column : Nat} {block : ssa.SsaBlock}
    (found : source[row]? = some block) (within : column ≤ block.instrs.val.length) :
    keepRows bitmap source (rowOffset source row + column) =
      if column < block.instrs.val.length then retainedAt (bitmap row) column else true := by
  induction source generalizing bitmap row with
  | nil => simp at found
  | cons head tail ih =>
    cases row with
    | zero =>
      have same : head = block := Option.some.inj found
      subst head
      have atZero : rowOffset (block :: tail) 0 = 0 := rfl
      rw [atZero, Nat.zero_add]
      by_cases instruction : column < block.instrs.val.length
      · simpa only [ite_eq_left instruction] using keepRows_under bitmap block tail instruction
      · have final : column = block.instrs.val.length := by omega
        subst column
        simpa only [Nat.lt_irrefl, ite_false] using keepRows_term bitmap block tail
    | succ row =>
      rw [rowOffset_succ, Nat.add_assoc, keepRows_after]
      exact ih (fun index => bitmap (index + 1)) (by simpa only [List.getElem?_cons_succ] using found)

private theorem keepRows_block_width (bitmap : Nat → Option (alloc.vec.Vec Bool))
    (block : ssa.SsaBlock) (rest : List ssa.SsaBlock) :
    Compaction.position (keepRows bitmap (block :: rest)) (block.instrs.val.length + 1) =
      Compaction.position (retainedAt (bitmap 0)) block.instrs.val.length + 1 := by
  rw [Compaction.position_next, keepRows_term]
  congr 1
  apply position_congr_bounded
  intro index before
  exact keepRows_under bitmap block rest before

private theorem keepRows_prefix {source target : List ssa.SsaBlock}
    (bitmap : Nat → Option (alloc.vec.Vec Bool))
    (widths : ∀ (row : Nat) (block : ssa.SsaBlock), source[row]? = some block →
      ∃ final, target[row]? = some final ∧
        final.instrs.val.length = Compaction.position (retainedAt (bitmap row)) block.instrs.val.length)
    (row : Nat) (within : row ≤ source.length) :
    Compaction.position (keepRows bitmap source) (rowOffset source row) = rowOffset target row := by
  induction source generalizing target bitmap row with
  | nil =>
    have : row = 0 := by simpa using within
    subst row
    rfl
  | cons head rest ih =>
    cases row with
    | zero => rfl
    | succ row =>
      obtain ⟨final, found, width⟩ := widths 0 head rfl
      cases target with
      | nil => simp at found
      | cons first following =>
        have same : first = final := Option.some.inj found
        subst first
        rw [rowOffset_succ, rowOffset_succ, position_add, keepRows_block_width, ← width]
        have shift : (fun offset => keepRows bitmap (head :: rest) (head.instrs.val.length + 1 + offset)) =
            keepRows (fun other => bitmap (other + 1)) rest := by
          funext offset
          exact keepRows_after bitmap head rest offset
        rw [shift, ih (fun other => bitmap (other + 1)) (target := following) ?_ row]
        · exact Nat.le_of_succ_le_succ within
        · intro other block read
          simpa only [List.getElem?_cons_succ] using widths (other + 1) block
            (by simpa only [List.getElem?_cons_succ] using read)

/-- The actual final row has exactly as many instructions as retained bits
in the original row, followed by its terminator. -/
theorem GvnExecution.final_row_width {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) {row : Nat} {block : ssa.SsaBlock}
    (source : run.original.blocks.val[row]? = some block) :
    ∃ final, run.updated.blocks.val[row]? = some final ∧
      final.instrs.val.length =
        Compaction.position (retainedAt run.marks.val[row]?) block.instrs.val.length := by
  obtain ⟨scanned, compacted, final, scannedAt, shape, _, compact, finalAt, rewritten, _, _⟩ :=
    run.final_block source
  refine ⟨final, finalAt, ?_⟩
  rw [rewritten.code.1, compact.instruction_count, scanShape_instruction_count shape scannedAt source]

/-- Relative to the respective linked function entries, the actual target
block entry is the original entry mapped by the production keep predicate. -/
theorem GvnExecution.final_block_pc {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) (base newBase row : Nat)
    (inside : row ≤ run.original.blocks.val.length) :
    blockPc run.updated newBase row = newBase +
      Compaction.position (keepRows (fun i => run.marks.val[i]?) run.original.blocks.val)
        (blockPc run.original base row - base) := by
  rw [blockPc_rowOffset, blockPc_rowOffset, Nat.add_sub_cancel_left, keepRows_prefix]
  · exact fun _ _ source => run.final_row_width source
  · exact inside

/-- For each original instruction coordinate or terminator the address map
counts retained instructions before that coordinate in its own block. -/
theorem GvnExecution.compacted_pc {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) (base newBase : Nat)
    {row column : Nat} {block : ssa.SsaBlock} (found : run.original.blocks.val[row]? = some block)
    (within : column ≤ block.instrs.val.length) :
    newBase + Compaction.position (keepRows (fun i => run.marks.val[i]?) run.original.blocks.val)
      (blockPc run.original base row + column - base) =
    blockPc run.updated newBase row + Compaction.position (retainedAt run.marks.val[row]?) column := by
  have rowBound := (List.getElem?_eq_some_iff.mp found).1.le
  have atStart : blockPc run.original base row - base = rowOffset run.original.blocks.val row := by
    rw [blockPc_rowOffset, Nat.add_sub_cancel_left]
  have atColumn : blockPc run.original base row + column - base =
      rowOffset run.original.blocks.val row + column := by
    rw [blockPc_rowOffset, Nat.add_assoc, Nat.add_sub_cancel_left]
  have samePrefix :
      Compaction.position (fun index => keepRows (fun i => run.marks.val[i]?) run.original.blocks.val
        (rowOffset run.original.blocks.val row + index)) column =
      Compaction.position (retainedAt run.marks.val[row]?) column := by
    apply position_congr_bounded
    intro index earlier
    have inBlock : index < block.instrs.val.length := earlier.trans_le within
    simpa only [ite_eq_left inBlock] using
      keepRows_point (fun i => run.marks.val[i]?) found inBlock.le
  rw [run.final_block_pc base newBase row rowBound, atStart, atColumn, position_add, samePrefix, Nat.add_assoc]

/-- The concrete compacted instruction at the relocated index comes from the
production scan and receives the production resolved substitution. -/
theorem GvnExecution.final_retained_instruction {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} (run : GvnExecution input optimized fi removed)
    {row column : Nat} {scanned : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    (scannedAt : run.scanned.val[row]? = some scanned)
    (inputAt : scanned.instrs.val[column]? = some instruction)
    (retained : retainedAt run.marks.val[row]? column = true) :
    ∃ final rewritten, run.updated.blocks.val[row]? = some final ∧
      final.instrs.val[Compaction.position (retainedAt run.marks.val[row]?) column]? = some rewritten ∧
      opt.ir.instr_subst_uses instruction run.resolved = Result.ok rewritten := by
  have compact := run.scan_and_compaction.2 row
  rw [scannedAt] at compact
  cases atCompacted : run.compacted.val[row]? with
  | none =>
    rw [atCompacted] at compact
    cases bitmap : run.marks.val[row]? with
    | none => simp [CompactedBlock, bitmap] at compact
    | some flags =>
      by_cases empty : flags.val = [] <;> simp [CompactedBlock, bitmap, empty] at compact
  | some block =>
    have atBlock : CompactedBlock run.marks.val[row]? (some scanned) (some block) := by
      simpa only [atCompacted] using compact
    obtain ⟨final, finalAt, output⟩ := run.rewritten_blocks.2 row block atCompacted
    have kept := (atBlock.at_retained retained).trans inputAt
    obtain ⟨rewritten, found, rewrite⟩ := output.code.2 _ instruction kept
    exact ⟨final, rewritten, finalAt, found, rewrite⟩


private theorem CompactedBlock.metadata {bitmap : Option (alloc.vec.Vec Bool)}
    {source target : Option ssa.SsaBlock} (actual : CompactedBlock bitmap source target) :
    target.map (fun block => (block.id, block.params, block.term)) =
      source.map (fun block => (block.id, block.params, block.term)) := by
  cases bitmap with
  | none => rw [show target = source from actual]
  | some flags =>
    by_cases empty : flags.val = []
    · simp only [CompactedBlock, ite_eq_left empty] at actual
      rw [actual]
    · simp only [CompactedBlock, ite_eq_right empty] at actual
      obtain ⟨block, instructions, sourceAt, _, targetAt, _⟩ := actual
      rw [sourceAt, targetAt]
      rfl

theorem GvnExecution.updated_fields {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) :
    run.updated = { run.original with blocks := run.updated.blocks } := by
  obtain ⟨blocks, eq⟩ := production_substitution_preserves_function run.substitution
  have body : run.updated.blocks = blocks := congrArg ssa.SsaFunction.blocks eq
  rw [body, eq]

/-- GVN removes instruction slots while preserving the array of basic blocks. -/
theorem GvnExecution.block_count {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) :
    run.updated.blocks.val.length = run.original.blocks.val.length := by
  have shape := congrArg List.length run.scan_and_compaction.1
  simp only [scanShape, List.length_map] at shape
  suffices width : run.compacted.val.length = run.scanned.val.length by
    rw [run.rewritten_blocks.1, width, shape]
  apply Nat.le_antisymm
  · by_contra! more
    let n := run.scanned.val.length
    have empty : run.scanned.val[n]? = none := List.getElem?_eq_none_iff.mpr le_rfl
    have same := (run.scan_and_compaction.2 n).metadata
    have inside : n < run.compacted.val.length := more
    rw [empty, List.getElem?_eq_getElem inside] at same
    cases same
  · by_contra! more
    let n := run.compacted.val.length
    have empty : run.compacted.val[n]? = none := List.getElem?_eq_none_iff.mpr le_rfl
    have same := (run.scan_and_compaction.2 n).metadata
    have inside : n < run.scanned.val.length := more
    rw [empty, List.getElem?_eq_getElem inside] at same
    cases same

/-- GVN leaves block identities and parameter vectors available to the linker
at their original row. -/
theorem GvnExecution.final_block_params {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) (row : Nat) :
    (run.updated.blocks.val[row]?).map ssa.SsaBlock.params =
      (run.original.blocks.val[row]?).map ssa.SsaBlock.params := by
  cases found : run.original.blocks.val[row]? with
  | none =>
    have beyond := List.getElem?_eq_none_iff.mp found
    have empty : run.updated.blocks.val[row]? = none :=
      List.getElem?_eq_none_iff.mpr (run.block_count ▸ beyond)
    rw [empty]
  | some original =>
    obtain ⟨_, _, final, _, _, _, _, finalAt, _, _, params⟩ := run.final_block found
    rw [finalAt, Option.map_some, Option.map_some, params]

private theorem scanShape_terminator {original scanned : alloc.vec.Vec ssa.SsaBlock}
    {row : Nat} {before after : ssa.SsaBlock}
    (shape : scanShape scanned = scanShape original)
    (source : original.val[row]? = some before)
    (edited : scanned.val[row]? = some after) : after.term = before.term := by
  have same := congrArg (fun blocks => blocks[row]?.map (fun b => b.2.2.1)) shape
  simp only [scanShape, List.getElem?_map, edited, source, Option.map_some] at same
  exact Option.some.inj same

/-- Compaction leaves the original terminator in its original row and the
final rewrite acts on its arguments through the resolved alias table. -/
theorem GvnExecution.final_terminator {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) {row : Nat} {block : ssa.SsaBlock}
    (source : run.original.blocks.val[row]? = some block) :
    ∃ final, run.updated.blocks.val[row]? = some final ∧
      opt.ir.term_subst_uses block.term run.resolved = Result.ok final.term := by
  obtain ⟨scanned, compacted, final, scannedAt, shape, _, compact, finalAt, rewrite, _, _⟩ :=
    run.final_block source
  have same : compacted.term = scanned.term := congrArg Prod.snd (congrArg Prod.snd
    (Option.some.inj compact.metadata))
  have original := scanShape_terminator shape source scannedAt
  exact ⟨final, finalAt, by simpa only [same, original] using rewrite.term⟩


private theorem keepRows_outside (bitmap : Nat → Option (alloc.vec.Vec Bool))
    (blocks : List ssa.SsaBlock) (offset : Nat) (beyond : rowOffset blocks blocks.length ≤ offset) :
    keepRows bitmap blocks offset = true := by
  induction blocks generalizing bitmap offset with
  | nil => rfl
  | cons block rest ih =>
    rw [List.length_cons, rowOffset_succ] at beyond
    let width := block.instrs.val.length + 1
    have atLeast : width ≤ offset := by unfold width; omega
    have splitAt : offset = width + (offset - width) := by omega
    rw [splitAt, keepRows_after]
    exact ih (fun row => bitmap (row + 1)) (offset - width) (by unfold width; omega)

private theorem position_all_retained (keep : Nat → Bool) (count : Nat)
    (all : ∀ index < count, keep index = true) : Compaction.position keep count = count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [Compaction.position_next, all count (Nat.lt_succ_self _), ite_eq_left rfl,
      ih (fun i inside => all i (inside.trans (Nat.lt_succ_self _)))]

/-- The only omitted PCs are those selected by the production bitmap in the
one function edited by this invocation. -/
def GvnExecution.keepPc {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) (base : Nat) (modAtom pc : Nat) : Bool :=
  if modAtom = run.original.mod_atom.val ∧ base ≤ pc then
    keepRows (fun row => run.marks.val[row]?) run.original.blocks.val (pc - base)
  else true

theorem GvnExecution.keepPc_other_module {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} (run : GvnExecution input optimized fi removed) (base modAtom pc : Nat)
    (other : modAtom ≠ run.original.mod_atom.val) :
    run.keepPc base modAtom pc = true := by
  simp [GvnExecution.keepPc, other]

theorem GvnExecution.keepPc_before {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} (run : GvnExecution input optimized fi removed) (base modAtom pc : Nat)
    (before : pc < base) :
    run.keepPc base modAtom pc = true := by
  simp [GvnExecution.keepPc, Nat.not_le_of_gt before]

theorem GvnExecution.keepPc_after {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) (base modAtom pc : Nat)
    (after : blockPc run.original base run.original.blocks.val.length ≤ pc) :
    run.keepPc base modAtom pc = true := by
  rw [blockPc_rowOffset] at after
  unfold GvnExecution.keepPc
  split
  · apply keepRows_outside
    omega
  · rfl

theorem GvnExecution.position_other_module {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} (run : GvnExecution input optimized fi removed) (base modAtom pc : Nat)
    (other : modAtom ≠ run.original.mod_atom.val) :
    Compaction.position (run.keepPc base modAtom) pc = pc :=
  position_all_retained _ _ (fun index _ => run.keepPc_other_module base modAtom index other)

theorem GvnExecution.position_before {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) (base modAtom pc : Nat) (before : pc ≤ base) :
    Compaction.position (run.keepPc base modAtom) pc = pc :=
  position_all_retained _ _ (fun index inside => run.keepPc_before base modAtom index (inside.trans_le before))

theorem GvnExecution.position_inside {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) (base offset : Nat) :
    Compaction.position (run.keepPc base run.original.mod_atom.val) (base + offset) =
      base + Compaction.position (keepRows (fun row => run.marks.val[row]?) run.original.blocks.val) offset := by
  rw [position_add, run.position_before base run.original.mod_atom.val base le_rfl]
  congr 1
  apply position_congr_bounded
  intro index _
  simp [GvnExecution.keepPc]

/-- A retained PC in a later function is shifted only by the shrinkage of
the one edited function in that module. -/
theorem GvnExecution.position_after {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) (base pc : Nat)
    (later : blockPc run.original base run.original.blocks.val.length ≤ pc) :
    Compaction.position (run.keepPc base run.original.mod_atom.val) pc =
      blockPc run.updated base run.updated.blocks.val.length +
        (pc - blockPc run.original base run.original.blocks.val.length) := by
  let oldEnd := blockPc run.original base run.original.blocks.val.length
  have splitAt : pc = oldEnd + (pc - oldEnd) := by
    change oldEnd ≤ pc at later
    omega
  have trailing := position_all_retained
    (fun offset => run.keepPc base run.original.mod_atom.val (oldEnd + offset)) (pc - oldEnd)
    (fun offset _ => run.keepPc_after base _ _ (by
      change oldEnd ≤ oldEnd + offset
      omega))
  have atEnd :
      Compaction.position (run.keepPc base run.original.mod_atom.val) oldEnd =
        blockPc run.updated base run.updated.blocks.val.length := by
    have sourceEnd : oldEnd = base + rowOffset run.original.blocks.val run.original.blocks.val.length :=
      blockPc_rowOffset _ _ _
    rw [sourceEnd, run.position_inside, run.block_count]
    have final := run.final_block_pc base base run.original.blocks.val.length le_rfl
    rw [blockPc_rowOffset run.original base, Nat.add_sub_cancel_left] at final
    exact final.symm
  conv_lhs => rw [splitAt, position_add]
  rw [trailing, atEnd]

theorem reference_blockPc_add_base (f : ssa.SsaFunction) (base row : Nat) :
    blockPc f base row = base + blockPc f 0 row := by
  simp only [blockPc_rowOffset, Nat.zero_add]

theorem GvnExecution.position_block_entry {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} (run : GvnExecution input optimized fi removed)
    (base row : Nat) (within : row ≤ run.original.blocks.val.length) :
    Compaction.position (run.keepPc base run.original.mod_atom.val) (blockPc run.original base row) =
      blockPc run.updated base row := by
  rw [run.final_block_pc base base row within, blockPc_rowOffset run.original base,
    Nat.add_sub_cancel_left, run.position_inside]

theorem GvnExecution.keepPc_instruction {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) (base : Nat)
    {row column : Nat} {block : ssa.SsaBlock} (found : run.original.blocks.val[row]? = some block)
    (within : column ≤ block.instrs.val.length) :
    run.keepPc base run.original.mod_atom.val (blockPc run.original base row + column) =
      if column < block.instrs.val.length then retainedAt run.marks.val[row]? column else true := by
  rw [blockPc_rowOffset, Nat.add_assoc]
  have inside : base ≤ base + (rowOffset run.original.blocks.val row + column) := Nat.le_add_right _ _
  simp only [GvnExecution.keepPc, and_true, inside, ite_true, Nat.add_sub_cancel_left]
  exact keepRows_point (fun i => run.marks.val[i]?) found within

end BeamcProofs.Opt.FullPassSound.Gvn
