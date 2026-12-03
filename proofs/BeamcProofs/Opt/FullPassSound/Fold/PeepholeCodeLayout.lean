import BeamcProofs.Opt.FullPassSound.Fold.PeepholeRowEmission
import BeamcProofs.Opt.FullPassSound.Licm.Addresses

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (cast_usize)
open Extracted.CoreToFullSsa (blockPc)

private theorem PeepholeBlocks.outside_rpo {lits fi cfg start initial cursor final}
    (seen : PeepholeBlocks lits fi cfg start initial cursor final) {row : Nat}
    (outside : ∀ id : U32, id ∈ cfg.rpo.val → id.val ≠ row) :
    final.fn.blocks.val[row]? = initial.fn.blocks.val[row]? := by
  induction seen with
  | start => rfl
  | @next _ next before after earlier atRpo changed ih =>
    obtain ⟨_, _, _, _, _, replaced, _, _⟩ := changed.frame
    have different := outside next (List.mem_of_getElem? atRpo)
    rw [replaced, alloc.vec.Vec.set_val_eq, cast_usize, List.getElem?_set_ne different]
    exact ih

private theorem flatten_singletons {α : Type} (items : List α) :
    (items.map fun item => [item]).flatten = items := by
  induction items with
  | nil => rfl
  | cons first rest ih => simp [ih]

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final}

/-- Coordinates record the actual code produced for one source row,
including its final use substitution. -/
structure PeepholeRowCoordinates (run : PeepholeExecution input output fi initial final)
    (row : Nat) (original : ssa.SsaBlock) (chunks : List (List ssa.SsaInstr)) : Prop where
  sourceWidth : chunks.length = original.instrs.val.length
  code : ∃ staged target,
    run.scanned.blocks.val[row]? = some staged ∧ run.updated.blocks.val[row]? = some target ∧
    staged.instrs.val = chunks.flatten ∧ Gvn.RewrittenBlock run.resolved staged target
  visited : ∀ id : U32, id.val = row → id ∈ run.cfg.rpo.val →
    ∃ state : PeepholeRowState, PeepholeRowEntry run id state ∧
      ∀ {column chunk}, chunks[column]? = some chunk →
      PeepholeChunkAt input.literals.deref fi original.instrs 0#usize state column
        ((chunks.take column).flatten) chunk
  unvisited : (∀ id : U32, id.val = row → id ∈ run.cfg.rpo.val → False) →
    chunks = original.instrs.val.map fun instruction => [instruction]

private theorem PeepholeExecution.row_coordinates (run : PeepholeExecution input output fi initial final)
    {row : Nat} {block : ssa.SsaBlock} (found : run.original.blocks.val[row]? = some block) :
    ∃ chunks, PeepholeRowCoordinates run row block chunks := by
  classical
  by_cases listed : ∃ id : U32, id.val = row ∧ id ∈ run.cfg.rpo.val
  · obtain ⟨id, rfl, inOrder⟩ := listed
    obtain ⟨state, staged, target, chunks, stagedAt, targetAt, rewrites, count, contents, entry, sites⟩ :=
      run.row_emission found inOrder
    exact ⟨chunks, count, ⟨staged, target, stagedAt, targetAt, contents, rewrites⟩,
      (fun actual same _ => ⟨state, (UScalar.eq_of_val_eq same).symm ▸ entry, sites⟩),
      fun impossible => (impossible id rfl inOrder).elim⟩
  · obtain ⟨origins, sweep⟩ := peephole_blocks (initial := ⟨initial, run.original, run.initialState⟩)
      (by simp) run.rows
    have same := sweep.outside_rpo (row := row) (fun id member eq => listed ⟨id, eq, member⟩)
    have atStage : run.scanned.blocks.val[row]? = some block := same.trans found
    obtain ⟨target, atTarget, rewritten⟩ := run.final_code atStage
    exact ⟨block.instrs.val.map fun instruction => [instruction], List.length_map _,
      ⟨block, target, atStage, atTarget, (flatten_singletons _).symm, rewritten⟩,
      (fun id atRow member => False.elim (listed ⟨id, atRow, member⟩)), fun _ => rfl⟩

/-- One emitted segment for every original instruction, before and after
the exact substitution performed by Peephole. -/
structure PeepholeCoordinates (run : PeepholeExecution input output fi initial final) where
  chunks : Nat → List (List ssa.SsaInstr)
  row : ∀ {index : Nat} {original : ssa.SsaBlock}, run.original.blocks.val[index]? = some original →
    PeepholeRowCoordinates run index original (chunks index)

theorem PeepholeExecution.coordinates (run : PeepholeExecution input output fi initial final) :
    Nonempty (PeepholeCoordinates run) := by
  classical
  have perRow (index : Nat) :
      ∃ chunks, ∀ original, run.original.blocks.val[index]? = some original →
        PeepholeRowCoordinates run index original chunks := by
    cases lookup : run.original.blocks.val[index]? with
    | none => exact ⟨[], fun _ impossible => by cases impossible⟩
    | some block =>
      obtain ⟨chunks, actual⟩ := run.row_coordinates lookup
      exact ⟨chunks, fun _ equal => Option.some.inj equal ▸ actual⟩
  choose chunks actual using perRow
  exact ⟨⟨chunks, fun found => actual _ _ found⟩⟩

def PeepholeCoordinates.column (coordinates : PeepholeCoordinates run) (row column : Nat) : Nat :=
  ((coordinates.chunks row).take column).flatten.length

def PeepholeCoordinates.layout (coordinates : PeepholeCoordinates run) : PcLayout :=
  Licm.rowLayout run.replacement coordinates.column

theorem PeepholeCoordinates.column_next (coordinates : PeepholeCoordinates run) {row column : Nat}
    {chunk : List ssa.SsaInstr} (found : (coordinates.chunks row)[column]? = some chunk) :
    coordinates.column row (column + 1) = coordinates.column row column + chunk.length := by
  obtain ⟨inside, fetched⟩ := List.getElem?_eq_some_iff.mp found
  simp only [PeepholeCoordinates.column, List.take_succ_eq_append_getElem inside, fetched,
    List.flatten_append, List.flatten_singleton, List.length_append]

theorem PeepholeCoordinates.address (coordinates : PeepholeCoordinates run) {row col : Nat}
    {original : ssa.SsaBlock} (found : run.original.blocks.val[row]? = some original)
    (inside : col ≤ original.instrs.val.length) :
    coordinates.layout run.original.mod_atom.val
        (blockPc run.original run.replacement.referenceBase row + col) =
      blockPc run.updated run.replacement.referenceBase row + coordinates.column row col := by
  obtain ⟨staged, target, _, atTarget, _, _⟩ := (coordinates.row found).code
  exact Licm.rowLayout.column run.replacement coordinates.column rfl found
    (List.getElem?_eq_some_iff.mp atTarget).1 inside

theorem PeepholeCoordinates.terminator_address (coordinates : PeepholeCoordinates run) {row : Nat}
    {original target : ssa.SsaBlock} (found : run.original.blocks.val[row]? = some original)
    (targetAt : run.updated.blocks.val[row]? = some target) :
    coordinates.layout run.original.mod_atom.val
        (blockPc run.original run.replacement.referenceBase row + original.instrs.val.length) =
      blockPc run.updated run.replacement.referenceBase row + target.instrs.val.length := by
  have geometry := coordinates.row found
  obtain ⟨staged, updated, _, atTarget, emitted, rewrite⟩ := geometry.code
  cases Option.some.inj (atTarget.symm.trans targetAt)
  rw [coordinates.address found (Nat.le_refl _), PeepholeCoordinates.column, ← geometry.sourceWidth,
    List.take_length, rewrite.code.1, emitted]

theorem PeepholeCoordinates.instruction_at (coordinates : PeepholeCoordinates run) {row column offset : Nat}
    {original target : ssa.SsaBlock} {chunk : List ssa.SsaInstr} {instruction : ssa.SsaInstr}
    (found : run.original.blocks.val[row]? = some original)
    (targetAt : run.updated.blocks.val[row]? = some target)
    (piece : (coordinates.chunks row)[column]? = some chunk)
    (atOffset : chunk[offset]? = some instruction) :
    ∃ actual, target.instrs.val[coordinates.column row column + offset]? = some actual ∧
      opt.ir.instr_subst_uses instruction run.resolved = ok actual := by
  obtain ⟨staged, updated, _, atTarget, emitted, rewritten⟩ := (coordinates.row found).code
  cases Option.some.inj (atTarget.symm.trans targetAt)
  simpa only [PeepholeCoordinates.column, List.length_nil, Nat.zero_add] using
    peephole_emitted_instruction (leading := []) (by simpa only [List.nil_append] using emitted)
      piece atOffset rewritten.code

end BeamcProofs.Opt.FullPassSound.Fold
