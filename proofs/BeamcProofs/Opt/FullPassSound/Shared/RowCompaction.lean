import BeamcProofs.Opt.Extracted.CoreToFullSsa
import BeamcProofs.Opt.FullPassSound.Layout

namespace BeamcProofs.Opt.FullPassSound.RowCompaction

open BeamcCore.Opt
open Extracted.CoreToFullSsa (blockPc)

theorem compact_filterMap {α β : Type} (f : α → Option β) (code : List α)
    (keep : Nat → Bool)
    (ignored : ∀ index item, code[index]? = some item → keep index = false → f item = none) :
    (Compaction.compact keep code).filterMap f = code.filterMap f := by
  induction code generalizing keep with
  | nil => rfl
  | cons head rest ih =>
    have tail := ih (fun index => keep (index + 1))
      (fun index item found omitted => ignored (index + 1) item found omitted)
    cases here : keep 0 with
    | false =>
      have gone := ignored 0 head rfl here
      simp only [Compaction.compact, here, Bool.false_eq_true, ite_false, tail,
        List.filterMap_cons, gone]
    | true =>
      simp only [Compaction.compact, here, ite_true, List.filterMap_cons, tail]

theorem position_add (keep : Nat → Bool) (start count : Nat) :
    Compaction.position keep (start + count) =
      Compaction.position keep start + Compaction.position (fun index => keep (start + index)) count := by
  induction count with
  | zero => simp [Compaction.position]
  | succ count ih =>
    rw [← Nat.add_assoc, Compaction.position_next, ih, Compaction.position_next]
    omega

theorem position_congr_bounded {first second : Nat → Bool} (count : Nat)
    (agrees : ∀ index < count, first index = second index) :
    Compaction.position first count = Compaction.position second count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [Compaction.position_next, Compaction.position_next, agrees count (Nat.lt_succ_self _),
      ih (fun index inside => agrees index (inside.trans (Nat.lt_succ_self _)))]

def rowOffset (blocks : List ssa.SsaBlock) (row : Nat) : Nat :=
  ((blocks.take row).map fun block => block.instrs.val.length + 1).sum

private theorem rowOffset_succ (block : ssa.SsaBlock) (rest : List ssa.SsaBlock) (row : Nat) :
    rowOffset (block :: rest) (row + 1) = block.instrs.val.length + 1 + rowOffset rest row := by
  simp [rowOffset]

theorem blockPc_rowOffset (f : ssa.SsaFunction) (base row : Nat) :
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
def keepRows (retained : Nat → Nat → Bool) : List ssa.SsaBlock → Nat → Bool
  | [], _ => true
  | block :: rest, offset =>
    if offset < block.instrs.val.length then retained 0 offset
    else if offset = block.instrs.val.length then true
    else keepRows (fun row => retained (row + 1)) rest (offset - (block.instrs.val.length + 1))

private theorem keepRows_under (retained : Nat → Nat → Bool) (block : ssa.SsaBlock)
    (rest : List ssa.SsaBlock) {offset : Nat} (inside : offset < block.instrs.val.length) :
    keepRows retained (block :: rest) offset = retained 0 offset := by
  simp only [keepRows, ite_eq_left inside]

private theorem keepRows_term (retained : Nat → Nat → Bool) (block : ssa.SsaBlock)
    (rest : List ssa.SsaBlock) : keepRows retained (block :: rest) block.instrs.val.length = true := by
  simp [keepRows]

private theorem keepRows_after (retained : Nat → Nat → Bool) (block : ssa.SsaBlock)
    (rest : List ssa.SsaBlock) (offset : Nat) :
    keepRows retained (block :: rest) (block.instrs.val.length + 1 + offset) =
      keepRows (fun row => retained (row + 1)) rest offset := by
  simp only [keepRows]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- The bit at an original lowered coordinate is exactly the production
instruction flag, or true at a terminator. -/
theorem keepRows_point {source : List ssa.SsaBlock}
    (retained : Nat → Nat → Bool) {row column : Nat} {block : ssa.SsaBlock}
    (found : source[row]? = some block) (within : column ≤ block.instrs.val.length) :
    keepRows retained source (rowOffset source row + column) =
      if column < block.instrs.val.length then retained row column else true := by
  induction source generalizing retained row with
  | nil => simp at found
  | cons head tail ih =>
    cases row with
    | zero =>
      have same : head = block := Option.some.inj found
      subst head
      have atZero : rowOffset (block :: tail) 0 = 0 := rfl
      rw [atZero, Nat.zero_add]
      by_cases instruction : column < block.instrs.val.length
      · simpa only [ite_eq_left instruction] using keepRows_under retained block tail instruction
      · have final : column = block.instrs.val.length := by omega
        subst column
        simpa only [Nat.lt_irrefl, ite_false] using keepRows_term retained block tail
    | succ row =>
      rw [rowOffset_succ, Nat.add_assoc, keepRows_after]
      exact ih (fun index => retained (index + 1)) (by simpa only [List.getElem?_cons_succ] using found)

private theorem keepRows_block_width (retained : Nat → Nat → Bool)
    (block : ssa.SsaBlock) (rest : List ssa.SsaBlock) :
    Compaction.position (keepRows retained (block :: rest)) (block.instrs.val.length + 1) =
      Compaction.position (retained 0) block.instrs.val.length + 1 := by
  rw [Compaction.position_next, keepRows_term]
  congr 1
  apply position_congr_bounded
  intro index before
  exact keepRows_under retained block rest before

private theorem keepRows_prefix {source target : List ssa.SsaBlock}
    (retained : Nat → Nat → Bool)
    (widths : ∀ (row : Nat) (block : ssa.SsaBlock), source[row]? = some block →
      ∃ final, target[row]? = some final ∧
        final.instrs.val.length = Compaction.position (retained row) block.instrs.val.length)
    (row : Nat) (within : row ≤ source.length) :
    Compaction.position (keepRows retained source) (rowOffset source row) = rowOffset target row := by
  induction source generalizing target retained row with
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
        have shift : (fun offset => keepRows retained (head :: rest) (head.instrs.val.length + 1 + offset)) =
            keepRows (fun other => retained (other + 1)) rest := by
          funext offset
          exact keepRows_after retained head rest offset
        rw [shift, ih (fun other => retained (other + 1)) (target := following) ?_ row]
        · exact Nat.le_of_succ_le_succ within
        · intro other block read
          simpa only [List.getElem?_cons_succ] using widths (other + 1) block
            (by simpa only [List.getElem?_cons_succ] using read)

theorem keepRows_outside (retained : Nat → Nat → Bool)
    (blocks : List ssa.SsaBlock) (offset : Nat) (beyond : rowOffset blocks blocks.length ≤ offset) :
    keepRows retained blocks offset = true := by
  induction blocks generalizing retained offset with
  | nil => rfl
  | cons block rest ih =>
    rw [List.length_cons, rowOffset_succ] at beyond
    let width := block.instrs.val.length + 1
    have atLeast : width ≤ offset := by unfold width; omega
    have splitAt : offset = width + (offset - width) := by omega
    rw [splitAt, keepRows_after]
    exact ih (fun row => retained (row + 1)) (offset - width) (by unfold width; omega)

theorem position_all_retained (keep : Nat → Bool) (count : Nat)
    (all : ∀ index < count, keep index = true) : Compaction.position keep count = count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [Compaction.position_next, all count (Nat.lt_succ_self _), ite_eq_left rfl,
      ih (fun i inside => all i (inside.trans (Nat.lt_succ_self _)))]

/-- The target row starts after exactly the retained source columns
of preceding rows, including their terminators. -/
theorem block_pc (source target : ssa.SsaFunction) (retained : Nat → Nat → Bool)
    (widths : ∀ row block, source.blocks.val[row]? = some block →
      ∃ final, target.blocks.val[row]? = some final ∧
        final.instrs.val.length = Compaction.position (retained row) block.instrs.val.length)
    (base newBase row : Nat) (inside : row ≤ source.blocks.val.length) :
    blockPc target newBase row = newBase +
      Compaction.position (keepRows retained source.blocks.val) (blockPc source base row - base) := by
  rw [blockPc_rowOffset, blockPc_rowOffset, Nat.add_sub_cancel_left, keepRows_prefix retained widths row inside]

/-- The target address of a column counts the retained columns within
that row after relocating the row's entry. -/
theorem column_pc (source target : ssa.SsaFunction) (retained : Nat → Nat → Bool)
    (widths : ∀ row block, source.blocks.val[row]? = some block →
      ∃ final, target.blocks.val[row]? = some final ∧
        final.instrs.val.length = Compaction.position (retained row) block.instrs.val.length)
    (base newBase : Nat) {row column : Nat} {block : ssa.SsaBlock}
    (found : source.blocks.val[row]? = some block) (within : column ≤ block.instrs.val.length) :
    newBase + Compaction.position (keepRows retained source.blocks.val)
      (blockPc source base row + column - base) =
    blockPc target newBase row + Compaction.position (retained row) column := by
  have rowBound := (List.getElem?_eq_some_iff.mp found).1.le
  have atStart : blockPc source base row - base = rowOffset source.blocks.val row := by
    rw [blockPc_rowOffset, Nat.add_sub_cancel_left]
  have atColumn : blockPc source base row + column - base =
      rowOffset source.blocks.val row + column := by
    rw [blockPc_rowOffset, Nat.add_assoc, Nat.add_sub_cancel_left]
  have samePrefix :
      Compaction.position (fun index => keepRows retained source.blocks.val
        (rowOffset source.blocks.val row + index)) column =
      Compaction.position (retained row) column := by
    apply position_congr_bounded
    intro index earlier
    have inBlock : index < block.instrs.val.length := earlier.trans_le within
    simpa only [ite_eq_left inBlock] using keepRows_point retained found inBlock.le
  rw [block_pc source target retained widths base newBase row rowBound, atStart, atColumn,
    position_add, samePrefix, Nat.add_assoc]

end BeamcProofs.Opt.FullPassSound.RowCompaction
