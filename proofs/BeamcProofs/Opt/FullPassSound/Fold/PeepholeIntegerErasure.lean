import BeamcProofs.Opt.FullPassSound.Fold.PeepholeCanonical
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeIntegerRules
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeOriginHistory
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeRoundtripOrigins
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeValues

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand slot)

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final} {source target : Program}
  {external : Exports} {coordinates : PeepholeCoordinates run} {runtime : Runtime World}

theorem LinkedPeephole.visited_chunk (linked : LinkedPeephole run coordinates source target external)
    {state : State World} {process : Process World} {args : List FullVal}
    (history : ReferenceRun linked.original.cfg runtime source process args state.stack state)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {chunk : List ssa.SsaInstr}
    (fits : run.original.blocks.val.length < 2 ^ 32)
    (rowAt : run.original.blocks.val[row.val]? = some block) (columnAt : column ≤ block.instrs.val.length)
    (piece : (coordinates.chunks row.val)[column]? = some chunk)
    (pc : state.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column) :
    ∃ start, PeepholeRowEntry run row start ∧
      PeepholeChunkAt input.literals.deref fi block.instrs 0#usize start column
      (((coordinates.chunks row.val).take column).flatten) chunk := by
  let point : Licm.SourcePoint run.original := ⟨row, block, rowAt, column, columnAt⟩
  have visit := linked.reached_row history fits (point := point) pc.symm
  obtain ⟨start, entry, scanned⟩ := (coordinates.row rowAt).visited row rfl visit
  exact ⟨start, entry, scanned piece⟩

/-- A real boxed origin determines both register reads in a target
activation that has executed its defining instruction. -/
theorem LinkedPeephole.OriginInstruction.box_values
    {linked : LinkedPeephole run coordinates source target external}
    {row : U32} {prefixLength : Nat} {dst raw : ssa.ValId} {state : State World}
    {process : Process World} {args : List FullVal}
    (recorded : linked.OriginInstruction row prefixLength dst (.Boxed raw))
    (verified : ssa.verify.verify_code run.updated = ok 0#u8)
    (fits : instructionCount run.updated.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments run.updated = ok graph → graph.slist.val.length < 2 ^ 32)
    (history : ReferenceRun linked.updated.cfg runtime target process args state.stack state)
    (available : ReferenceValueInScope linked.updated dst state.frame.point.pc)
    (distinct : dst ≠ replacementId run.resolved raw) :
    ∃ value : Int64, (operand linked.original.entry.params.val dst).read state.frame.regs = some (.int value.toInt) ∧
      (operand linked.original.entry.params.val (replacementId run.resolved raw)).read state.frame.regs =
        some (.i64 value) := by
  obtain ⟨originRow, block, column, opcode, rewritten, compiled, established, substitute,
    atRow, atInstruction, atCode, lowers, _⟩ := recorded
  cases established
  simp only [opt.ir.instr_subst_uses, BeamcProofs.Ssa.bind_eq_ok] at substitute
  obtain ⟨newRaw, replaced, substituted⟩ := substitute
  cases Result.ok_injective substituted
  rw [production_operand_replacement replaced] at atInstruction
  have scope := linked.updated.instruction_reads_scope verified fits edgesFit atRow atInstruction
    (show CoreToFullSsa.instr run.updated run.replacement.referenceBase linked.updated.entry.params.val
      (.BoxI64 dst (replacementId run.resolved raw)) linked.updated.link = some (.prim
      ⟨.boxI64, [operand linked.updated.entry.params.val (replacementId run.resolved raw)],
        [slot linked.updated.entry.params.val dst], none⟩) from rfl)
    List.mem_cons_self
  have values := reference_integer_box_origin verified fits atRow atInstruction distinct history available scope
  simpa only [linked.entryParams] using values

/-- Recover the original boxed term of a recorded target unbox. The
same value is still present in the operand's final representative. -/
theorem LinkedPeephole.OriginInstruction.unbox_values
    {linked : LinkedPeephole run coordinates source target external}
    {row : U32} {prefixLength : Nat} {dst term : ssa.ValId} {state : State World}
    {process : Process World} {args : List FullVal}
    (recorded : linked.OriginInstruction row prefixLength dst (.Unboxed term))
    (verified : ssa.verify.verify_code run.updated = ok 0#u8)
    (fits : instructionCount run.updated.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments run.updated = ok graph → graph.slist.val.length < 2 ^ 32)
    (history : ReferenceRun linked.updated.cfg runtime target process args state.stack state)
    (available : ReferenceValueInScope linked.updated dst state.frame.point.pc)
    (distinct : dst ≠ replacementId run.resolved term) :
    ∃ value : Int64, (operand linked.original.entry.params.val dst).read state.frame.regs = some (.i64 value) ∧
      (operand linked.original.entry.params.val (replacementId run.resolved term)).read state.frame.regs =
        some (.int value.toInt) := by
  obtain ⟨originRow, block, column, opcode, rewritten, compiled, established, substitute,
    atRow, atInstruction, atCode, lowers, _⟩ := recorded
  cases established
  simp only [opt.ir.instr_subst_uses, BeamcProofs.Ssa.bind_eq_ok] at substitute
  obtain ⟨newTerm, replaced, substituted⟩ := substitute
  cases Result.ok_injective substituted
  rw [production_operand_replacement replaced] at atInstruction lowers
  rw [← linked.entryParams, ← linked.updatedLink] at lowers
  obtain ⟨exit, exitAt, decoded⟩ := Option.bind_eq_some_iff.mp lowers
  cases Option.some.inj decoded
  have scope := linked.updated.instruction_reads_scope verified fits edgesFit atRow atInstruction lowers
    List.mem_cons_self
  have values := reference_integer_unbox_origin verified fits atRow atInstruction lowers distinct history available scope
  simpa only [linked.entryParams] using values

/-- The two registers needed by an erased integer box, read at its actual origin. -/
def IntegerBoxOriginReads
    (linked : LinkedPeephole run coordinates source target external)
    (before compared : State World) (row : U32) (dst src : ssa.ValId) : Prop :=
  ∀ {scanned updated : PeepholeRowState} {used term : ssa.ValId},
  opt.fold.peephole_instr scanned.fn scanned.facts fi input.literals.deref (.BoxI64 dst src)
    scanned.origins scanned.output = ok (updated.fn, updated.facts, updated.origins, updated.output) →
  opt.ir.r src scanned.origins.subst.deref = ok used →
  linked.OriginInstruction row scanned.output.val.length used (.Unboxed term) →
  opt.fold.subst_set scanned.origins.subst dst term = ok updated.origins.subst →
  dst ≠ term ∧
  ∃ raw : Int64, (operand linked.original.entry.params.val src).read before.frame.regs = some (.i64 raw) ∧
    compared.frame.regs (slot linked.original.entry.params.val term) =
      some (.int raw.toInt)

/-- When the real scan removes a box, it did so using the recorded term
of an earlier unbox. Execute that source box in the stationary target frame. -/
theorem PairedPeephole.erase_integer_box
    {linked : LinkedPeephole run coordinates source target external}
    {before compared : State World} (paired : PairedPeephole linked runtime before compared)
    {process : Process World} {args : List FullVal}
    (history : ReferenceRun linked.original.cfg runtime source process args before.stack before)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {dst src : ssa.ValId}
    (fits : run.original.blocks.val.length < 2 ^ 32)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (within : run.rawSubstitution.val.length ≤ run.scanned.val_types.val.length)
    (fixed : ∀ (index : Nat) (representative : ssa.ValId), run.rawSubstitution.val[index]? = some representative →
      replacementId run.rawSubstitution.slice representative = representative)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some (.BoxI64 dst src))
    (piece : (coordinates.chunks row.val)[column]? = some [])
    (pc : before.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (originValue : IntegerBoxOriginReads linked before compared row dst src) :
    ∃ after, step runtime source before = .next [] after ∧
      after.currentModule = before.currentModule ∧ after.frame.point.pc = before.frame.point.pc + 1 ∧
      PairedPeephole linked runtime after compared := by
  obtain ⟨_, entry, scanned⟩ := linked.visited_chunk history fits rowAt
    (List.getElem?_eq_some_iff.mp instructionAt).1.le piece pc
  obtain ⟨old, cursor, updated, readAt, visited, rewrite, prefixAt, suffixAt⟩ := scanned.origin
  have same : old = .BoxI64 dst src := Option.some.inj (readAt.symm.trans instructionAt)
  subst old
  obtain ⟨used, read, _, _, changed | retained⟩ := peephole_box_i64 rewrite
  · obtain ⟨term, origin, assigned, _, _⟩ := changed
    have recorded := linked.origin_instruction rowAt entry visited prefixAt origin (by simp)
    obtain ⟨different, raw, operandRead, targetRead⟩ := originValue rewrite read recorded assigned
    have resolved := entry.resolved_assignment rowAt instructionAt visited rewrite List.mem_cons_self
      assigned different verified codeFit tableFit within fixed
    have removed : replacementId run.resolved dst ≠ dst := by rw [resolved]; exact Ne.symm different
    rw [← resolved] at targetRead
    obtain ⟨actual, atCode, lowered⟩ := linked.original.instruction_at rowAt instructionAt
    let prim : PrimBlock := ⟨.boxI64, [operand linked.original.entry.params.val src],
      [slot linked.original.entry.params.val dst], none⟩
    have correct : actual = .prim prim := (Option.some.inj lowered).symm
    have moduleAt : before.currentModule = run.original.mod_atom.val := history.functionRun.inModule
    have loaded : (source.blocks before.currentModule)[before.frame.point.pc]? = some (.prim prim) := by
      rw [moduleAt, pc, atCode, correct]
    exact paired.erase_primitive fits moduleAt rowAt instructionAt rfl piece pc loaded
      (args := [.i64 raw]) (by simp [prim, operandRead]) rfl rfl removed targetRead
  · have extended := retained.2.2
    rw [prefixAt, suffixAt] at extended
    have lengths := congrArg List.length extended
    simp at lengths

/-- The boxed value and raw representative used by an erased integer unbox. -/
def IntegerUnboxOriginReads
    (linked : LinkedPeephole run coordinates source target external)
    (before compared : State World) (row : U32) (dst src : ssa.ValId) (failure : ssa.BlockId) : Prop :=
  ∀ {scanned updated : PeepholeRowState} {used raw : ssa.ValId},
  opt.fold.peephole_instr scanned.fn scanned.facts fi input.literals.deref (.UnboxI64 dst src failure)
    scanned.origins scanned.output = ok (updated.fn, updated.facts, updated.origins, updated.output) →
  opt.ir.r src scanned.origins.subst.deref = ok used →
  linked.OriginInstruction row scanned.output.val.length used (.Boxed raw) →
  opt.fold.is_int scanned.facts fi raw = ok true →
  opt.fold.subst_set scanned.origins.subst dst raw = ok updated.origins.subst →
  dst ≠ raw ∧
  ∃ value : Int64, (operand linked.original.entry.params.val src).read before.frame.regs = some (.int value.toInt) ∧
    fixMin ≤ value.toInt ∧ value.toInt ≤ fixMax ∧
    compared.frame.regs (slot linked.original.entry.params.val raw) = some (.i64 value)

/-- An erased unbox was selected by a real boxed origin and the production
integer check. With that origin's fixnum value, its original failure edge
is unreachable. -/
theorem PairedPeephole.erase_integer_unbox
    {linked : LinkedPeephole run coordinates source target external}
    {before compared : State World} (paired : PairedPeephole linked runtime before compared)
    {process : Process World} {args : List FullVal}
    (history : ReferenceRun linked.original.cfg runtime source process args before.stack before)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {dst src : ssa.ValId} {failure : ssa.BlockId}
    (fits : run.original.blocks.val.length < 2 ^ 32)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (within : run.rawSubstitution.val.length ≤ run.scanned.val_types.val.length)
    (fixed : ∀ (index : Nat) (representative : ssa.ValId), run.rawSubstitution.val[index]? = some representative →
      replacementId run.rawSubstitution.slice representative = representative)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some (.UnboxI64 dst src failure))
    (piece : (coordinates.chunks row.val)[column]? = some [])
    (pc : before.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (originValue : IntegerUnboxOriginReads linked before compared row dst src failure) :
    ∃ after, step runtime source before = .next [] after ∧
      after.currentModule = before.currentModule ∧ after.frame.point.pc = before.frame.point.pc + 1 ∧
      PairedPeephole linked runtime after compared := by
  obtain ⟨_, entry, scanned⟩ := linked.visited_chunk history fits rowAt
    (List.getElem?_eq_some_iff.mp instructionAt).1.le piece pc
  obtain ⟨old, cursor, updated, readAt, visited, rewrite, prefixAt, suffixAt⟩ := scanned.origin
  have same : old = .UnboxI64 dst src failure := Option.some.inj (readAt.symm.trans instructionAt)
  subst old
  rcases updated with ⟨learned, function, nextState, nextCode⟩
  obtain ⟨used, read, _, _, selected⟩ := peephole_unbox_i64 rewrite
  cases selected with
  | «alias» origin tested assigned =>
    have recorded := linked.origin_instruction rowAt entry visited prefixAt origin (by simp)
    obtain ⟨different, value, operandRead, lo, hi, targetRead⟩ := originValue rewrite read recorded tested assigned
    have resolved := entry.resolved_assignment rowAt instructionAt visited rewrite List.mem_cons_self
      assigned different verified codeFit tableFit within fixed
    have removed : replacementId run.resolved dst ≠ dst := by rw [resolved]; exact Ne.symm different
    rw [← resolved] at targetRead
    obtain ⟨actual, atCode, lowered⟩ := linked.original.instruction_at rowAt instructionAt
    obtain ⟨exit, _, operation⟩ := Option.bind_eq_some_iff.mp lowered
    let prim : PrimBlock := ⟨.unboxI64, [operand linked.original.entry.params.val src],
      [slot linked.original.entry.params.val dst], exit⟩
    have correct : actual = .prim prim := (Option.some.inj operation).symm
    have moduleAt : before.currentModule = run.original.mod_atom.val := history.functionRun.inModule
    have loaded : (source.blocks before.currentModule)[before.frame.point.pc]? = some (.prim prim) := by
      rw [moduleAt, pc, atCode, correct]
    exact paired.erase_primitive fits moduleAt rowAt instructionAt rfl piece pc loaded
      (args := [.int value.toInt]) (by simp [prim, operandRead])
      (unbox_after_box runtime before.currentModule before.process value ⟨lo, hi⟩) rfl removed targetRead
  | literal origin emitted | preserve origin emitted =>
    rw [prefixAt, suffixAt] at emitted
    have lengths := congrArg List.length emitted
    simp at lengths

end BeamcProofs.Opt.FullPassSound.Fold
