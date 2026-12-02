import BeamcProofs.Opt.Extracted.InstDceLive
import BeamcProofs.Opt.FullPassSound.Shared.RowCompaction

namespace BeamcProofs.Opt.FullPassSound.Dce

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open Extracted
open Extracted.InstDceLive (LiveValue Root ValueDependency)
open Extracted.CoreToFullSsa (blockPc)

/-- The definition table, incoming edges and live set used by a successful
invocation of the extracted instruction and parameter sweeps. -/
structure Selection (source target : ssa.SsaFunction) where
  entry : ssa.SsaBlock
  entryAt : source.blocks.val[0]? = some entry
  defs : alloc.vec.Vec opt.cfg.DefSite
  edges : alloc.vec.Vec (alloc.vec.Vec (U32 × U32))
  live : opt.util.BitSet
  swept : alloc.vec.Vec ssa.SsaBlock
  definitions : opt.cfg.def_sites source = ok defs
  incoming : opt.rewrite.in_edges source = ok edges
  exactLive : ∀ id, bmem live id = true ↔
    LiveValue (Root source entry) (ValueDependency source defs edges) id
  instructions : opt.rewrite.dce_loop3 source.blocks source.val_types live 0#usize
    (alloc.vec.Vec.new ssa.ValId) (alloc.vec.Vec.new Bool) = ok swept
  parameters : opt.rewrite.dce_loop4 swept edges live 1#usize (alloc.vec.Vec.new Bool) =
    ok target.blocks
  header : target = { source with blocks := target.blocks }

theorem production_selection {source target : ssa.SsaFunction} {entry : ssa.SsaBlock}
    (entryAt : source.blocks.val[0]? = some entry) (run : opt.rewrite.dce source = ok target) :
    Nonempty (Selection source target) := by
  obtain ⟨defs, edges, live, swept, definitions, incoming, exactLive, instructions, parameters,
    header⟩ := InstDceLive.dce_least_live_set entryAt run
  exact ⟨⟨entry, entryAt, defs, edges, live, swept, definitions, incoming, exactLive,
    instructions, parameters, header⟩⟩

theorem Selection.row {source target : ssa.SsaFunction} (selection : Selection source target)
    {index : Nat} {old : ssa.SsaBlock} (sourceAt : source.blocks.val[index]? = some old) :
    ∃ next : ssa.SsaBlock, target.blocks.val[index]? = some next ∧
      next.instrs.val =
        InstDce.requiredInstructions source.val_types.deref selection.live old.instrs.val ∧
      next.params.val = (if index = 0 then old.params.val
        else old.params.val.filter (fun id => bmem selection.live id.val)) := by
  obtain ⟨swept, sweptAt, sameRow, filtered⟩ :=
    (InstDce.sweep_blocks selection.instructions).2 index old sourceAt
  obtain ⟨next, nextAt, sameCode⟩ := InstDce.parameters_keep_instruction_row selection.parameters sweptAt
  have sameParams := congrArg ssa.SsaBlock.params sameRow
  change swept.params = old.params at sameParams
  refine ⟨next, nextAt, by rw [sameCode, filtered], ?_⟩
  simpa only [nextAt, Option.map_some, Option.some.injEq, sameParams] using
    InstDce.rewritten_parameter_row selection.parameters sweptAt

theorem Selection.block_count {source target : ssa.SsaFunction} (selection : Selection source target) :
    target.blocks.val.length = source.blocks.val.length := by
  have size := congrArg List.length (InstDce.parameter_rewrite_frame selection.parameters)
  change (target.blocks.val.map _).length = (selection.swept.val.map _).length at size
  rw [List.length_map, List.length_map] at size
  exact size.trans (InstDce.sweep_blocks selection.instructions).1

theorem Selection.entry_params {source target : ssa.SsaFunction} (selection : Selection source target) :
    ∃ entry, target.blocks.val[0]? = some entry ∧ entry.params.val = selection.entry.params.val := by
  obtain ⟨next, atNext, _, params⟩ := selection.row selection.entryAt
  exact ⟨next, atNext, by simpa using params⟩

private noncomputable def requiredAt (types : Slice ssa.ValType) (live : opt.util.BitSet)
    (instructions : List ssa.SsaInstr) (column : Nat) : Bool := by
  classical
  exact (instructions[column]?).any fun instr => decide (InstDce.Required types live instr)

private theorem compact_required (types : Slice ssa.ValType) (live : opt.util.BitSet)
    (instructions : List ssa.SsaInstr) :
    Compaction.compact (requiredAt types live instructions) instructions =
      InstDce.requiredInstructions types live instructions := by
  classical
  induction instructions with
  | nil => rfl
  | cons instr rest ih =>
    have shift : (fun i => requiredAt types live (instr :: rest) (i + 1)) =
        requiredAt types live rest := by
      funext i
      rfl
    rw [Compaction.compact, shift, ih]
    simp [InstDce.requiredInstructions, requiredAt, List.filter_cons]

/-- The production value marks select source columns in each block. -/
noncomputable def Selection.keep {source target : ssa.SsaFunction}
    (selection : Selection source target) (row column : Nat) : Bool :=
  (source.blocks.val[row]?).any fun old =>
    requiredAt source.val_types.deref selection.live old.instrs.val column

theorem Selection.keep_at {source target : ssa.SsaFunction} (selection : Selection source target)
    {row column : Nat} {old : ssa.SsaBlock} {instr : ssa.SsaInstr}
    (sourceAt : source.blocks.val[row]? = some old) (instrAt : old.instrs.val[column]? = some instr) :
    selection.keep row column = true ↔ InstDce.Required source.val_types.deref selection.live instr := by
  classical
  simp [Selection.keep, sourceAt, requiredAt, instrAt]

theorem Selection.compacted_row {source target : ssa.SsaFunction} (selection : Selection source target)
    {row : Nat} {old : ssa.SsaBlock} (sourceAt : source.blocks.val[row]? = some old) :
    ∃ next, target.blocks.val[row]? = some next ∧
      next.instrs.val = Compaction.compact (selection.keep row) old.instrs.val := by
  obtain ⟨next, nextAt, code, _⟩ := selection.row sourceAt
  have keep : selection.keep row = requiredAt source.val_types.deref selection.live old.instrs.val := by
    funext i
    simp [Selection.keep, sourceAt]
  exact ⟨next, nextAt, by rw [keep, compact_required, code]⟩

theorem Selection.retained_instruction {source target : ssa.SsaFunction}
    (selection : Selection source target) {row column : Nat} {old : ssa.SsaBlock} {instr : ssa.SsaInstr}
    (sourceAt : source.blocks.val[row]? = some old) (instrAt : old.instrs.val[column]? = some instr)
    (kept : selection.keep row column = true) :
    ∃ next, target.blocks.val[row]? = some next ∧
      next.instrs.val[Compaction.position (selection.keep row) column]? = some instr := by
  obtain ⟨next, nextAt, code⟩ := selection.compacted_row sourceAt
  refine ⟨next, nextAt, ?_⟩
  rw [code, Compaction.compact_lookup _ _ _ kept]
  exact instrAt

theorem Selection.row_width {source target : ssa.SsaFunction} (selection : Selection source target)
    {row : Nat} {old : ssa.SsaBlock} (sourceAt : source.blocks.val[row]? = some old) :
    ∃ next, target.blocks.val[row]? = some next ∧
      next.instrs.val.length = Compaction.position (selection.keep row) old.instrs.val.length := by
  obtain ⟨next, nextAt, code⟩ := selection.compacted_row sourceAt
  exact ⟨next, nextAt, by rw [code, Compaction.compact_length]⟩

theorem Selection.block_pc {source target : ssa.SsaFunction} (selection : Selection source target)
    (base newBase row : Nat) (inside : row ≤ source.blocks.val.length) :
    blockPc target newBase row = newBase +
      Compaction.position (RowCompaction.keepRows selection.keep source.blocks.val)
        (blockPc source base row - base) :=
  RowCompaction.block_pc source target selection.keep (fun _ _ atRow => selection.row_width atRow)
    base newBase row inside

theorem Selection.column_pc {source target : ssa.SsaFunction} (selection : Selection source target)
    (base newBase : Nat) {row column : Nat} {old : ssa.SsaBlock}
    (sourceAt : source.blocks.val[row]? = some old) (within : column ≤ old.instrs.val.length) :
    newBase + Compaction.position (RowCompaction.keepRows selection.keep source.blocks.val)
      (blockPc source base row + column - base) =
    blockPc target newBase row + Compaction.position (selection.keep row) column :=
  RowCompaction.column_pc source target selection.keep (fun _ _ atRow => selection.row_width atRow)
    base newBase sourceAt within

end BeamcProofs.Opt.FullPassSound.Dce
