import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceLowering
import BeamcProofs.Opt.FullPassSound.Gvn.RetainedAliases
import BeamcProofs.Opt.FullPassSound.Gvn.VerifierReads

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Spec FullMachine FullSsa
open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Extracted.CoreToFullSsa (blockPc)

/-- Read a compacted frame after dropping all redundant result slots. -/
def forgetRegisters (omitted : Nat → Bool) (registers : RegFile) : RegFile :=
  fun slot => if omitted slot then none else registers slot

theorem forgetRegisters_restoreAlias (omitted : Nat → Bool) (registers : RegFile)
    {removed representative : Nat} (forgotten : omitted removed = true) :
    forgetRegisters omitted (restoreAlias registers removed representative) =
      forgetRegisters omitted registers := by
  funext slot
  by_cases same : slot = removed
  · simp [forgetRegisters, same, forgotten]
  · simp [forgetRegisters, restoreAlias, same]

/-- A source instruction omitted by GVN has a successful available
representative and only writes a dropped destination slot. -/
structure DuplicateSite (runtime : Runtime World) (program : Program)
    (kept : Nat → Nat → Bool) (omitted : Nat → Bool) (source : State World)
    (body : PrimBlock) (dest representative : Nat) : Prop where
  atPoint : (program.blocks source.currentModule)[source.frame.point.pc]? = some (.prim body)
  numbered : body.op.valueNumberable = true
  output : body.replacements = [dest]
  cached : Available runtime source.currentModule source.frame.regs representative body.op body.args
  notRetained : kept source.currentModule source.frame.point.pc = false
  dropped : omitted dest = true

/-- Project the current frame to compacted code and leave only its retained
registers. Other active frames relocate using the same function layout. -/
def projectDuplicateFrame (layout : PcLayout) (omitted : Nat → Bool) (state : State World) :
    State World :=
  layout.state (state.withRegs (forgetRegisters omitted state.frame.regs))

theorem DuplicateSite.execute {runtime : Runtime World} {program : Program}
    {kept : Nat → Nat → Bool} {omitted : Nat → Bool} {source : State World}
    {body : PrimBlock} {dest representative : Nat}
    (site : DuplicateSite runtime program kept omitted source body dest representative) :
    let target := source.advance.withRegs (restoreAlias source.frame.regs dest representative)
    let layout : PcLayout := fun m => Compaction.position (kept m)
    step runtime program source = .next [] target ∧
      projectDuplicateFrame layout omitted target = projectDuplicateFrame layout omitted source := by
  rcases body with ⟨op, args, dsts, failure⟩
  obtain ⟨atPoint, numbered, outputs, cached, notRetained, dropped⟩ := site
  change dsts = [dest] at outputs
  subst dsts
  constructor
  · simpa only [step, atPoint, exec] using
      erase_duplicate runtime source op args dest representative failure numbered cached
  · change PcLayout.state (fun m => Compaction.position (kept m))
      (source.advance.withRegs (forgetRegisters omitted
        (restoreAlias source.frame.regs dest representative))) =
      projectDuplicateFrame (fun m => Compaction.position (kept m)) omitted source
    rw [forgetRegisters_restoreAlias omitted _ dropped]
    exact Compaction.omitted_advance kept (source.withRegs (forgetRegisters omitted source.frame.regs))
      notRetained

/-- A consecutive sequence of duplicate instructions in a source frame. -/
inductive DuplicatePrefix (runtime : Runtime World) (program : Program)
    (kept : Nat → Nat → Bool) (omitted : Nat → Bool) : State World → Nat → State World → Prop
  | nil (source : State World) : DuplicatePrefix runtime program kept omitted source 0 source
  | next {source target : State World} {n : Nat} {body : PrimBlock} {dest representative : Nat} :
      DuplicateSite runtime program kept omitted source body dest representative →
      DuplicatePrefix runtime program kept omitted
        (source.advance.withRegs (restoreAlias source.frame.regs dest representative)) n target →
      DuplicatePrefix runtime program kept omitted source (n + 1) target

theorem DuplicatePrefix.execute {runtime : Runtime World} {program : Program}
    {kept : Nat → Nat → Bool} {omitted : Nat → Bool} {source target : State World} {n : Nat}
    (duplicates : DuplicatePrefix runtime program kept omitted source n target) :
    let layout : PcLayout := fun m => Compaction.position (kept m)
    Segment (step runtime program) source n [] target ∧
      projectDuplicateFrame layout omitted target = projectDuplicateFrame layout omitted source ∧
      target.frame.point.pc = source.frame.point.pc + n ∧
      target.currentModule = source.currentModule ∧ target.process = source.process := by
  induction duplicates with
  | nil source => exact ⟨.nil _, rfl, by simp, rfl, rfl⟩
  | @next source target n body dest representative head _ ih =>
    obtain ⟨nextStep, same⟩ := head.execute
    obtain ⟨tail, final, pc, modAtom, process⟩ := ih
    refine ⟨Segment.cons (head := []) (tail := []) nextStep tail, final.trans same, ?_,
      modAtom, process⟩
    change target.frame.point.pc = source.frame.point.pc + 1 + n at pc
    omega


private theorem GvnExecution.marked_availability {input optimized : ssa.SsaProgram} {fi : Std.Usize}
    {removed : Std.U32} (gvn : GvnExecution input optimized fi removed)
    {row column : Std.U32} (marked : Marked gvn.marks row.val column.val) :
    ∃ (entry : opt.gvn.Entry) (block : ssa.SsaBlock),
      EntryOrigin gvn.original entry ∧
      gvn.original.blocks.val[row.val]? = some block ∧ column.val < block.instrs.val.length ∧
      gvn.segments.available gvn.original (.Instr entry.block entry.idx) row column = ok true := by
  obtain ⟨blocks, markedBlock, markedInstruction, entry, _, blockIndex, instrIndex,
    same, origin, rowAt, columnAt, blockAt, instrAt, _, available⟩ := gvn.mark_origin marked
  obtain ⟨original, instruction, originalAt, point, _, _, _⟩ :=
    scanShape_instruction same blockAt instrAt
  have rowCast : UScalar.cast .U32 blockIndex = row := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    change blockIndex.val % 2 ^ 32 = row.val
    rw [rowAt]
    exact Nat.mod_eq_of_lt (show row.val < 2 ^ 32 from row.bv.isLt)
  have columnCast : UScalar.cast .U32 instrIndex = column := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    change instrIndex.val % 2 ^ 32 = column.val
    rw [columnAt]
    exact Nat.mod_eq_of_lt (show column.val < 2 ^ 32 from column.bv.isLt)
  rw [rowCast, columnCast] at available
  exact ⟨entry, original, origin, originalAt, (List.getElem?_eq_some_iff.mp point).1, available⟩

/-- A production deletion mark identifies a representative whose
sequential definition edge occurred before the eliminated use. -/
theorem GvnExecution.marked_definition_step {input optimized : ssa.SsaProgram} {fi : Std.Usize}
    {removed : Std.U32} (gvn : GvnExecution input optimized fi removed)
    {base : Nat} {program : Program} (code : ReferenceFunctionCode program gvn.original base)
    {row column : Std.U32} (marked : Marked gvn.marks row.val column.val)
    {runtime : Runtime World} {process : Process World} {args : List FullVal}
    {callers : List Continuation} {state : State World}
    (observed : state.frame.point.pc = blockPc gvn.original base row.val + column.val)
    (run : FunctionRun code.cfg runtime program process args callers state)
    (fits : instructionCount gvn.original.blocks.val < 2 ^ 32)
    (edgesFit : ∀ starts edges : alloc.vec.Vec Std.U32,
      opt.cfg.dom_intervals (UScalar.cast .Usize gvn.segments.total) starts.deref edges.deref =
        ok (gvn.segments.dom_pre, gvn.segments.dom_last) → edges.val.length < 2 ^ 32) :
    ∃ (entry : opt.gvn.Entry) (previous continuation : State World) (writes : List Nat),
      EntryOrigin gvn.original entry ∧
      FunctionRun code.cfg runtime program process args callers previous ∧
      previous.frame.point.pc = blockPc gvn.original base entry.block.val + entry.idx.val ∧
      continuation.frame.point.pc = previous.frame.point.pc + 1 ∧
      FunctionTransfer runtime program previous continuation writes ∧
      code.cfg.edge previous.frame.point.pc continuation.frame.point.pc writes ∧
      FunctionSuffix code.cfg runtime program continuation state := by
  obtain ⟨entry, block, origin, atBlock, inBlock, available⟩ := gvn.marked_availability marked
  obtain ⟨previous, continuation, writes, reached, atPrevious, next, transfer, edge, suffix⟩ :=
    code.available_run_step gvn.segmentGraph fits edgesFit atBlock inBlock observed available run
  exact ⟨entry, previous, continuation, writes, origin, reached, atPrevious, next, transfer, edge, suffix⟩


/-- The original instruction at an entry's recorded coordinates has the
same destination and operation tag as the inserted expression. -/
theorem EntryOrigin.source_instruction {f : ssa.SsaFunction} {entry : opt.gvn.Entry}
    (origin : EntryOrigin f entry)
    (rowsFit : f.blocks.val.length < 2 ^ 32)
    (instructionsFit : instructionCount f.blocks.val < 2 ^ 32) :
    ∃ block instruction,
      f.blocks.val[entry.block.val]? = some block ∧
      block.instrs.val[entry.idx.val]? = some instruction ∧
      opt.ir.instr_defs instruction (alloc.vec.Vec.new ssa.ValId) =
        alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) entry.val ∧
      (keyOperands instruction).map Prod.fst = some entry.key.op := by
  obtain ⟨blocks, scannedBlock, scanned, row, index, same, rowAt, indexAt,
    scannedBlockAt, scannedAt, keyed⟩ := origin
  obtain ⟨block, instruction, blockAt, instructionAt, _, defines, operation⟩ :=
    scanShape_instruction same scannedBlockAt scannedAt
  have rowInside := (List.getElem?_eq_some_iff.mp blockAt).1
  have atRow : entry.block.val = row.val := by
    rw [rowAt, UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (rowInside.trans rowsFit)
  have width : block.instrs.val.length ≤ instructionCount f.blocks.val := by
    obtain ⟨before, after, layout⟩ := List.append_of_mem (List.mem_of_getElem? blockAt)
    simp only [layout, instructionCount, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega
  have indexInside := (List.getElem?_eq_some_iff.mp instructionAt).1
  have atIndex : entry.idx.val = index.val := by
    rw [indexAt, UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (indexInside.trans_le width |>.trans instructionsFit)
  refine ⟨block, instruction, by simpa only [atRow] using blockAt,
    by simpa only [atIndex] using instructionAt, defines.trans (production_key_destination keyed), ?_⟩
  rw [operation, (production_key_components keyed).1]
  rfl


/-- The representative selected for an actual deletion mark has a committed
value in the original reference frame at the eliminated use. -/
theorem GvnExecution.marked_representative_defined {input optimized : ssa.SsaProgram}
    {fi : Std.Usize} {removed : Std.U32} (gvn : GvnExecution input optimized fi removed)
    {base : Nat} {program : Program} (code : ReferenceFunctionCode program gvn.original base)
    {row column : Std.U32} (marked : Marked gvn.marks row.val column.val)
    {runtime : Runtime World} {process : Process World} {args : List FullVal}
    {callers : List Continuation} {state : State World}
    (observed : state.frame.point.pc = blockPc gvn.original base row.val + column.val)
    (run : FunctionRun code.cfg runtime program process args callers state)
    (fits : instructionCount gvn.original.blocks.val < 2 ^ 32)
    (edgesFit : ∀ starts edges : alloc.vec.Vec Std.U32,
      opt.cfg.dom_intervals (UScalar.cast .Usize gvn.segments.total) starts.deref edges.deref =
        ok (gvn.segments.dom_pre, gvn.segments.dom_last) → edges.val.length < 2 ^ 32) :
    ∃ (entry : opt.gvn.Entry) (value : FullVal), EntryOrigin gvn.original entry ∧
      state.frame.regs (Extracted.CoreToFullSsa.slot code.entry.params.val entry.val) = some value := by
  obtain ⟨entry, previous, fresh, writes, origin, _, atPrevious, advance, didWrite, edge, suffix⟩ :=
    gvn.marked_definition_step code marked observed run fits edgesFit
  obtain ⟨block, instruction, atBlock, atSource, defines, keyed⟩ :=
    origin.source_instruction (production_block_count_fits gvn.segmentGraph) fits
  obtain ⟨actual, placed, translated⟩ := code.instruction_at atBlock atSource
  obtain ⟨body, dest, rfl, _, target, implements, _, _⟩ := lowered_keyed_result keyed translated
  have equal := single_destination_injective entry.val dest (defines.symm.trans implements)
  subst dest
  have writeList := code.primitive_edge_commits atBlock atSource placed translated
    (by simpa only [advance, atPrevious] using edge)
  have member : Extracted.CoreToFullSsa.slot code.entry.params.val entry.val ∈ writes := by
    simp [writeList, target]
  obtain ⟨value, result⟩ := suffix.defined (didWrite.registers.defined _ member)
  exact ⟨entry, value, origin, result⟩

/-- At a production deletion mark, the stored representative still holds the value
of its exact reference expression on the current operands. -/
theorem GvnExecution.marked_representative_available {input optimized : ssa.SsaProgram}
    {fi : Std.Usize} {removed : Std.U32} (gvn : GvnExecution input optimized fi removed)
    {base : Nat} {program : Program} (code : ReferenceFunctionCode program gvn.original base)
    {row column : Std.U32} (marked : Marked gvn.marks row.val column.val)
    {runtime : Runtime World} {process : Process World} {args : List FullVal}
    {callers : List Continuation} {state : State World}
    (checked : ssa.verify.verify_code gvn.original = ok 0#u8)
    (observed : state.frame.point.pc = blockPc gvn.original base row.val + column.val)
    (run : ReferenceRun code.cfg runtime program process args callers state)
    (fits : instructionCount gvn.original.blocks.val < 2 ^ 32)
    (gvnEdgesFit : ∀ starts edges : alloc.vec.Vec Std.U32,
      opt.cfg.dom_intervals (UScalar.cast .Usize gvn.segments.total) starts.deref edges.deref =
        ok (gvn.segments.dom_pre, gvn.segments.dom_last) → edges.val.length < 2 ^ 32)
    (verifierEdgesFit : ∀ graph, ssa.verify.build_segments gvn.original = ok graph →
      graph.slist.val.length < 2 ^ 32) :
    ∃ (entry : opt.gvn.Entry) (body : PrimBlock),
      EntryOrigin gvn.original entry ∧
      (program.blocks gvn.original.mod_atom.val)[blockPc gvn.original base entry.block.val + entry.idx.val]? = some (.prim body) ∧
      Available runtime state.currentModule state.frame.regs
        (Extracted.CoreToFullSsa.slot code.entry.params.val entry.val) body.op body.args := by
  obtain ⟨entry, block, origin, atUse, useInside, available⟩ := gvn.marked_availability marked
  obtain ⟨defBlock, instruction, atDefinition, atSource, defines, keyed⟩ :=
    origin.source_instruction (production_block_count_fits gvn.segmentGraph) fits
  obtain ⟨actual, placed, translated⟩ := code.instruction_at atDefinition atSource
  obtain ⟨body, destination, rfl, numberable, output, writes, retained, reads⟩ := lowered_keyed_result keyed translated
  have same := single_destination_injective entry.val destination (defines.symm.trans writes)
  subst destination
  have defined : entry.val ∈ verifierDestinations instruction := by simp [retained]
  exact ⟨entry, body, origin, placed, code.cached_at_gvn_use checked gvn.segmentGraph fits
    gvnEdgesFit verifierEdgesFit atDefinition atSource translated defined output numberable reads atUse useInside
    available observed run⟩

end BeamcProofs.Opt.FullPassSound.Gvn
