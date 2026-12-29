import BeamcProofs.Opt.FullPassSound.Gvn.Scan
import BeamcProofs.Opt.FullPassSound.Shared.FunctionEdit

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Extracted.CoreToFullSsa (blockPc)


open RowCompaction (rowOffset blockPc_rowOffset)

/-- Specialize row compaction to the production GVN deletion bitmap. -/
abbrev keepRows (bitmap : Nat → Option (alloc.vec.Vec Bool)) : List ssa.SsaBlock → Nat → Bool :=
  RowCompaction.keepRows (fun row => retainedAt (bitmap row))

/-- The actual final row has exactly as many instructions as retained bits
in the original row, followed by its terminator. -/
theorem GvnExecution.final_row_width {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) {row : Nat} {block : ssa.SsaBlock}
    (source : run.original.blocks.val[row]? = some block) :
    ∃ final, run.updated.blocks.val[row]? = some final ∧
      final.instrs.val.length =
        Compaction.position (retainedAt run.marks.val[row]?) block.instrs.val.length := by
  obtain ⟨scanned, compacted, mid, final, scannedAt, shape, _, compact, _, rewritten, finalAt, _, _, finstrs, _⟩ :=
    run.final_block source
  refine ⟨final, finalAt, ?_⟩
  rw [finstrs, rewritten.code.1, compact.instruction_count, scanShape_instruction_count shape scannedAt source]

/-- Relative to the respective linked function entries, the actual target
block entry is the original entry mapped by the production keep predicate. -/
theorem GvnExecution.final_block_pc {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) (base newBase row : Nat)
    (inside : row ≤ run.original.blocks.val.length) :
    blockPc run.updated newBase row = newBase +
      Compaction.position (keepRows (fun i => run.marks.val[i]?) run.original.blocks.val)
        (blockPc run.original base row - base) :=
  RowCompaction.block_pc _ _ _ (fun _ _ atRow => run.final_row_width atRow) base newBase row inside

/-- For each original instruction coordinate or terminator the address map
counts retained instructions before that coordinate in its own block. -/
theorem GvnExecution.compacted_pc {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) (base newBase : Nat)
    {row column : Nat} {block : ssa.SsaBlock} (found : run.original.blocks.val[row]? = some block)
    (within : column ≤ block.instrs.val.length) :
    newBase + Compaction.position (keepRows (fun i => run.marks.val[i]?) run.original.blocks.val)
      (blockPc run.original base row + column - base) =
    blockPc run.updated newBase row + Compaction.position (retainedAt run.marks.val[row]?) column :=
  RowCompaction.column_pc _ _ _ (fun _ _ atRow => run.final_row_width atRow) base newBase found within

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
    obtain ⟨mid, midAt, output⟩ := run.rewritten_blocks.2 row block atCompacted
    have rowBound : row < run.afterSubst.blocks.val.length :=
      (List.getElem?_eq_some_iff.mp midAt).1
    let bUsize : Usize := UScalar.ofNatCore row (by
      have hprop := run.afterSubst.blocks.property
      simp only [Usize.max, Usize.numBits, UScalar.max] at hprop
      omega)
    have hbVal : bUsize.val = row := UScalar.ofNatCore_val_eq ..
    obtain ⟨_, _, hdom⟩ := Fold.fold_dom_branches_spec run.domBranches
    obtain ⟨final, finalAt, _, _, finstrs, _⟩ :=
      hdom (b := bUsize) (by simpa [hbVal] using midAt)
    rw [hbVal] at finalAt
    have kept := (atBlock.at_retained retained).trans inputAt
    obtain ⟨rewritten, found, rewrite⟩ := output.code.2 _ instruction kept
    exact ⟨final, rewritten, finalAt, by rwa [finstrs], rewrite⟩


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
  have sameDom := (Fold.fold_dom_branches_spec run.domBranches).1
  cases h : run.updated
  rw [h] at sameDom
  dsimp only at sameDom
  rw [eq] at sameDom
  cases sameDom
  rfl

/-- GVN removes instruction slots while preserving the array of basic blocks. -/
theorem GvnExecution.block_count {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) :
    run.updated.blocks.val.length = run.original.blocks.val.length := by
  have shape := congrArg List.length run.scan_and_compaction.1
  simp only [scanShape, List.length_map] at shape
  have domLen := (Fold.fold_dom_branches_spec run.domBranches).2.1
  suffices width : run.compacted.val.length = run.scanned.val.length by
    rw [domLen, run.rewritten_blocks.1, width, shape]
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
    obtain ⟨_, _, _, final, _, _, _, _, _, _, finalAt, _, params, _, _⟩ := run.final_block found
    rw [finalAt, Option.map_some, Option.map_some, params]

private theorem scanShape_terminator {original scanned : alloc.vec.Vec ssa.SsaBlock}
    {row : Nat} {before after : ssa.SsaBlock}
    (shape : scanShape scanned = scanShape original)
    (source : original.val[row]? = some before)
    (edited : scanned.val[row]? = some after) : after.term = before.term := by
  have same := congrArg (fun blocks => blocks[row]?.map (fun b => b.2.2.1)) shape
  simp only [scanShape, List.getElem?_map, edited, source, Option.map_some] at same
  exact Option.some.inj same

/-- Compaction leaves the original terminator in its original row, substitution
rewrites its arguments through the resolved alias table, and `fold_dom_branches`
either leaves it unchanged or folds a dominated branch. -/
theorem GvnExecution.final_terminator_dom {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) {row : Nat} {block : ssa.SsaBlock}
    (source : run.original.blocks.val[row]? = some block) :
    ∃ mid final, run.afterSubst.blocks.val[row]? = some mid ∧
      run.updated.blocks.val[row]? = some final ∧
      opt.ir.term_subst_uses block.term run.resolved = Result.ok mid.term ∧
      (∀ b : Usize, b.val = row → Fold.DomBranchChange run.afterSubst b mid.term final.term) := by
  obtain ⟨scanned, compacted, mid, final, scannedAt, shape, _, compact, midAt, rewrite, finalAt, _, _, _, domCh⟩ :=
    run.final_block source
  have same : compacted.term = scanned.term := congrArg Prod.snd (congrArg Prod.snd
    (Option.some.inj compact.metadata))
  have original := scanShape_terminator shape source scannedAt
  exact ⟨mid, final, midAt, finalAt, by simpa only [same, original] using rewrite.term, domCh⟩


def GvnExecution.functionEdit {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) : FunctionEdit input optimized fi where
  original := run.original
  updated := run.updated
  sourceAt := run.sourceAt
  output := run.output
  header := by rw [run.updated_fields]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  keep := fun row => retainedAt run.marks.val[row]?
  block_count := run.block_count
  row_width := run.final_row_width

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
    run.keepPc base modAtom pc = true :=
  run.functionEdit.keepPc_other_module base modAtom pc other

theorem GvnExecution.keepPc_before {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} (run : GvnExecution input optimized fi removed) (base modAtom pc : Nat)
    (before : pc < base) :
    run.keepPc base modAtom pc = true :=
  run.functionEdit.keepPc_before base modAtom pc before

theorem GvnExecution.keepPc_after {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) (base modAtom pc : Nat)
    (after : blockPc run.original base run.original.blocks.val.length ≤ pc) :
    run.keepPc base modAtom pc = true :=
  run.functionEdit.keepPc_after base modAtom pc after

theorem GvnExecution.position_other_module {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} (run : GvnExecution input optimized fi removed) (base modAtom pc : Nat)
    (other : modAtom ≠ run.original.mod_atom.val) :
    Compaction.position (run.keepPc base modAtom) pc = pc :=
  run.functionEdit.position_other_module base modAtom pc other

theorem GvnExecution.position_before {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) (base modAtom pc : Nat) (before : pc ≤ base) :
    Compaction.position (run.keepPc base modAtom) pc = pc :=
  run.functionEdit.position_before base modAtom pc before

theorem GvnExecution.position_inside {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) (base offset : Nat) :
    Compaction.position (run.keepPc base run.original.mod_atom.val) (base + offset) =
      base + Compaction.position (keepRows (fun row => run.marks.val[row]?) run.original.blocks.val) offset :=
  run.functionEdit.position_inside base offset

/-- A retained PC in a later function is shifted only by the shrinkage of
the one edited function in that module. -/
theorem GvnExecution.position_after {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) (base pc : Nat)
    (later : blockPc run.original base run.original.blocks.val.length ≤ pc) :
    Compaction.position (run.keepPc base run.original.mod_atom.val) pc =
      blockPc run.updated base run.updated.blocks.val.length +
        (pc - blockPc run.original base run.original.blocks.val.length) :=
  run.functionEdit.position_after base pc later

theorem reference_blockPc_add_base (f : ssa.SsaFunction) (base row : Nat) :
    blockPc f base row = base + blockPc f 0 row :=
  FullPassSound.reference_blockPc_add_base f base row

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
  exact run.functionEdit.keepPc_instruction base found within

end BeamcProofs.Opt.FullPassSound.Gvn
