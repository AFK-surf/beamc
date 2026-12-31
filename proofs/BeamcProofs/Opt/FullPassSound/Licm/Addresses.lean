import BeamcProofs.Opt.FullPassSound.Licm.Coordinates
import BeamcProofs.Opt.FullPassSound.Licm.Layout

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std
open BeamcCore.Opt
open RowCompaction (rowOffset blockPc_rowOffset)
open Extracted.CoreToFullSsa (blockPc)

private def motionOffset (columnAt : Nat → Nat → Nat) : Nat →
    List ssa.SsaBlock → List ssa.SsaBlock → Nat → Nat
  | row, source :: rest, target :: after, offset =>
    if offset ≤ source.instrs.val.length then columnAt row offset
    else target.instrs.val.length + 1 +
      motionOffset columnAt (row + 1) rest after (offset - (source.instrs.val.length + 1))
  | _, _, _, offset => offset

private theorem rowOffset_cons (head : ssa.SsaBlock) (tail : List ssa.SsaBlock) (row : Nat) :
    rowOffset (head :: tail) (row + 1) =
      head.instrs.val.length + 1 + rowOffset tail row := by
  simp [rowOffset]

private theorem motionOffset_at (columnAt : Nat → Nat → Nat)
    (source target : List ssa.SsaBlock) (start row column : Nat)
    {block : ssa.SsaBlock}
    (original : source[row]? = some block) (hasTarget : row < target.length)
    (inside : column ≤ block.instrs.val.length) :
    motionOffset columnAt start source target (rowOffset source row + column) =
      rowOffset target row + columnAt (start + row) column := by
  induction source generalizing start row target with
  | nil => simp at original
  | cons head tail ih =>
    cases target with
    | nil => simp at hasTarget
    | cons first later =>
      cases row with
      | zero =>
        have same : head = block := Option.some.inj original
        subst head
        simp [motionOffset, rowOffset, inside]
      | succ row =>
        rw [rowOffset_cons, rowOffset_cons]
        rw [Nat.add_assoc, motionOffset, ite_eq_right (by omega)]
        have offset : head.instrs.val.length + 1 + (rowOffset tail row + column) -
            (head.instrs.val.length + 1) = rowOffset tail row + column := Nat.add_sub_cancel_left _ _
        rw [offset]
        have there : row < later.length := Nat.lt_of_succ_lt_succ hasTarget
        rw [ih later (start + 1) row original there,
          show start + 1 + row = start + (row + 1) by omega]
        omega

theorem offset_in_rows {code : List ssa.SsaBlock} {row col : Nat}
    {block : ssa.SsaBlock} (read : code[row]? = some block) (inside : col ≤ block.instrs.val.length) :
    rowOffset code row + col < rowOffset code code.length := by
  induction code generalizing row with
  | nil => simp at read
  | cons head tail ih =>
    cases row with
    | zero =>
      have same : head = block := Option.some.inj read
      subst head
      rw [List.length_cons, rowOffset_cons]
      rw [show rowOffset (block :: tail) 0 = 0 from rfl, Nat.zero_add]
      omega
    | succ row =>
      rw [List.length_cons, rowOffset_cons, rowOffset_cons]
      have earlier := ih (by simpa only [List.getElem?_cons_succ] using read)
      omega

/-- Relocate columns within each row of an edited function, using the
actual code widths to locate the corresponding block on each side. -/
def rowLayout {p q : ssa.SsaProgram} {fi : Usize} (edit : FunctionReplacement p q fi)
    (columnAt : Nat → Nat → Nat) : PcLayout :=
  motionLayout edit (motionOffset columnAt 0 edit.original.blocks.val edit.updated.blocks.val)

theorem rowLayout.column {p q : ssa.SsaProgram} {fi : Usize} (edit : FunctionReplacement p q fi)
    (columnAt : Nat → Nat → Nat) (entry : columnAt 0 0 = 0) {row col : Nat}
    {block : ssa.SsaBlock} (found : edit.original.blocks.val[row]? = some block)
    (existsInTarget : row < edit.updated.blocks.val.length) (inside : col ≤ block.instrs.val.length) :
    rowLayout edit columnAt edit.original.mod_atom.val (blockPc edit.original edit.referenceBase row + col) =
      blockPc edit.updated edit.referenceBase row + columnAt row col := by
  have range := offset_in_rows found inside
  have point := motionOffset_at columnAt edit.original.blocks.val edit.updated.blocks.val 0 row col
    found existsInTarget inside
  simp only [Nat.zero_add] at point
  unfold rowLayout motionLayout
  simp only [blockPc_rowOffset]
  simp only [ne_eq, not_true_eq_false, false_or]
  split
  · rename_i atStart
    have zeroOffset : rowOffset edit.original.blocks.val row + col = 0 := by omega
    rw [zeroOffset] at point
    have origin : motionOffset columnAt 0 edit.original.blocks.val edit.updated.blocks.val 0 = 0 := by
      cases edit.original.blocks.val <;> cases edit.updated.blocks.val <;> simp [motionOffset, entry]
    rw [origin] at point
    omega
  · rw [ite_eq_right (by omega), Nat.add_assoc, Nat.add_sub_cancel_left, point]
    omega

theorem rowLayout.entries {p q : ssa.SsaProgram} {fi : Usize}
    (edit : FunctionReplacement p q fi) (columnAt : Nat → Nat → Nat)
    (nonempty : edit.referenceBase <
      blockPc edit.original edit.referenceBase edit.original.blocks.val.length) :
    edit.RelocatesEntries (rowLayout edit columnAt) :=
  motionLayout_entries edit _ nonempty

theorem rowLayout.unchanged {p q : ssa.SsaProgram} {fi : Usize}
    (edit : FunctionReplacement p q fi) (columnAt : Nat → Nat → Nat)
    (nonempty : edit.referenceBase <
      blockPc edit.original edit.referenceBase edit.original.blocks.val.length)
    {f g : ssa.SsaFunction} {base relocated pc : Nat}
    (paired : FunctionPlacement edit (f, base) (g, relocated))
    (different : f.mod_atom.val ≠ edit.original.mod_atom.val ∨ base ≠ edit.referenceBase)
    (starts : base ≤ pc) (within : pc < blockPc f base f.blocks.val.length) :
    rowLayout edit columnAt f.mod_atom.val pc = relocated + (pc - base) :=
  (motionLayout_unchanged (motionOffset columnAt 0 edit.original.blocks.val edit.updated.blocks.val)
    nonempty paired different starts within).2

/-- Relocate locations in the selected LICM function and shift functions
that follow it in the same linked module. -/
def roundLayout {p q : ssa.SsaProgram} {fi : Usize} (edit : FunctionReplacement p q fi)
    (positions : List (U32 × U32)) : PcLayout :=
  rowLayout edit (retainedColumn positions)

theorem roundLayout.column {p q : ssa.SsaProgram} {fi : Usize} (edit : FunctionReplacement p q fi)
    (positions : List (U32 × U32)) {row col : Nat} {block : ssa.SsaBlock}
    (found : edit.original.blocks.val[row]? = some block)
    (existsInTarget : row < edit.updated.blocks.val.length)
    (inside : col ≤ block.instrs.val.length) :
    roundLayout edit positions edit.original.mod_atom.val
        (blockPc edit.original edit.referenceBase row + col) =
      blockPc edit.updated edit.referenceBase row + retainedColumn positions row col :=
  rowLayout.column edit (retainedColumn positions) rfl found existsInTarget inside

theorem roundLayout.unchanged {p q : ssa.SsaProgram} {fi : Usize}
    (edit : FunctionReplacement p q fi) (positions : List (U32 × U32))
    (nonempty : edit.referenceBase <
      blockPc edit.original edit.referenceBase edit.original.blocks.val.length)
    {f g : ssa.SsaFunction} {base relocated pc : Nat}
    (paired : FunctionPlacement edit (f, base) (g, relocated))
    (different : f.mod_atom.val ≠ edit.original.mod_atom.val ∨ base ≠ edit.referenceBase)
    (starts : base ≤ pc) (within : pc < blockPc f base f.blocks.val.length) :
    roundLayout edit positions f.mod_atom.val pc = relocated + (pc - base) :=
  rowLayout.unchanged edit (retainedColumn positions) nonempty paired different starts within

end BeamcProofs.Opt.FullPassSound.Licm
