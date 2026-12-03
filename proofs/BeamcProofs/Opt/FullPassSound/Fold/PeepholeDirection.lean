import BeamcProofs.Opt.FullPassSound.Fold.PeepholeCodeLayout

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Extracted.CoreToFullSsa (blockPc)

private theorem block_pc_nondecreasing (f : ssa.SsaFunction) (base : Nat) {first last : Nat}
    (before : first ≤ last) : blockPc f base first ≤ blockPc f base last := by
  have grow (xs : List ssa.SsaBlock) (acc : Nat) :
      acc ≤ xs.foldl (fun pc b => pc + b.instrs.val.length + 1) acc := by
    induction xs generalizing acc with
    | nil => exact Nat.le_refl _
    | cons block rest ih =>
      simp only [List.foldl_cons]
      exact (show acc ≤ acc + block.instrs.val.length + 1 by omega).trans (ih _)
  have shorter := List.take_prefix first (f.blocks.val.take last)
  rw [List.take_take, Nat.min_eq_left before] at shorter
  obtain ⟨rest, split⟩ := shorter
  unfold blockPc
  rw [← split, List.foldl_append]
  exact grow rest _

private theorem header_before_column {f : ssa.SsaFunction} {base row column destination : Nat}
    {block : ssa.SsaBlock}
    (found : f.blocks.val[row]? = some block)
    (inside : column ≤ block.instrs.val.length) :
    blockPc f base destination ≤ blockPc f base row + column ↔ destination ≤ row := by
  constructor
  · intro destinationBefore
    by_contra order
    have nextRow := Nat.succ_le_of_lt (Nat.lt_of_not_ge order)
    have startsLater := block_pc_nondecreasing f base nextRow
    have next : blockPc f base (row + 1) = blockPc f base row + (block.instrs.val.length + 1) := by
      unfold blockPc
      obtain ⟨within, stored⟩ := List.getElem?_eq_some_iff.mp found
      rw [List.take_succ_eq_append_getElem within, List.foldl_append, stored, List.foldl_cons, List.foldl_nil,
        Nat.add_assoc]
    rw [show row.succ = row + 1 from rfl, next] at startsLater
    omega
  · intro rowBefore
    exact (block_pc_nondecreasing f base rowBefore).trans (Nat.le_add_right _ _)

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final}

/-- Peephole preserves whether a jump to another row's entry is forward
or backward, including jumps to the current row's own entry. -/
theorem PeepholeCoordinates.jump_direction (coordinates : PeepholeCoordinates run)
    {row column destination : Nat} {block dest : ssa.SsaBlock}
    (found : run.original.blocks.val[row]? = some block)
    (target : run.original.blocks.val[destination]? = some dest)
    (inside : column ≤ block.instrs.val.length) :
    coordinates.layout run.original.mod_atom.val (blockPc run.original run.replacement.referenceBase destination) ≤
      coordinates.layout run.original.mod_atom.val (blockPc run.original run.replacement.referenceBase row + column) ↔
    blockPc run.original run.replacement.referenceBase destination ≤
      blockPc run.original run.replacement.referenceBase row + column := by
  obtain ⟨staged, updated, _, atTarget, exactCode, rewritten⟩ := (coordinates.row found).code
  have length : coordinates.column row column ≤ updated.instrs.val.length := by
    rw [rewritten.code.1, exactCode]
    unfold PeepholeCoordinates.column
    have widths := congrArg (fun code : List (List ssa.SsaInstr) => code.flatten.length)
      (List.take_append_drop column (coordinates.chunks row))
    simp only [List.flatten_append, List.length_append] at widths
    omega
  rw [← Nat.add_zero (blockPc run.original run.replacement.referenceBase destination),
    coordinates.address target (Nat.zero_le _), coordinates.address found inside]
  change blockPc run.updated run.replacement.referenceBase destination + 0 ≤
      blockPc run.updated run.replacement.referenceBase row + coordinates.column row column ↔
    blockPc run.original run.replacement.referenceBase destination + 0 ≤
      blockPc run.original run.replacement.referenceBase row + column
  rw [Nat.add_zero, Nat.add_zero, header_before_column atTarget length, header_before_column found inside]

end BeamcProofs.Opt.FullPassSound.Fold
