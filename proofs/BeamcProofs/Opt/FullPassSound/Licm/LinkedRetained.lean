import BeamcProofs.Opt.FullPassSound.Licm.LinkedInsertion

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Gvn (instructionCount ReferenceFunctionCode referenceTypeReads rewriteInstructionExits)
open Extracted.CoreToFullSsa (blockPc instr term)

structure LinkedRetainedRows {p q : ssa.SsaProgram} {fi : Usize}
    {fx fx' : opt.facts.Facts} {round : HoistRound fi p q fx fx'}
    {source target : Program} {external : Exports}
    (linked : LinkedHoistRound round source target external) where
  outside : alloc.vec.Vec U32
  scanned : opt.licm.preheader_loop0 round.header round.body round.graph
    (alloc.vec.Vec.new _) 0#usize = ok outside
  arity : ∀ row, KeepsEdgeArity round.source round.result (round.redirectFrom outside.val row)
  rows : ∀ row original, round.source.blocks.val[row]? = some original →
    ∃ actual, round.result.blocks.val[row]? = some actual ∧ actual.params = original.params ∧
      actual.term = mapNormalExits (round.redirectFrom outside.val row) original.term ∧
      ∀ col opcode, original.instrs.val[col]? = some opcode →
        candidateAt round.candidates.val row col = false →
        actual.instrs.val[retainedColumn round.candidates.val row col]? =
          some (Gvn.mapInstructionExits (round.redirectFrom outside.val row) opcode)

theorem LinkedHoistRound.retained {p q : ssa.SsaProgram} {fi : Usize}
    {fx fx' : opt.facts.Facts} {round : HoistRound fi p q fx fx'}
    {source target : Program} {external : Exports}
    (linked : LinkedHoistRound round source target external)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    (rowsFit : round.source.blocks.val.length < 2 ^ 32) :
    Nonempty (LinkedRetainedRows linked) := by
  have supported := reference_term_supported linked.original
  have cols : ∀ row ∈ round.source.blocks.val, row.instrs.val.length ≤ 2 ^ 32 :=
    fun _ found => ((Gvn.block_instruction_width found).trans_lt fits).le
  obtain ⟨outside, scanned, rows⟩ := round.retained_rows supported rowsFit cols
  obtain ⟨preparedOutside, observed, preparation⟩ := round.prepared_shape supported
  have same := Result.ok_injective (observed.symm.trans scanned)
  subst preparedOutside
  obtain ⟨motion, _, _⟩ := round.motion_shape supported rowsFit cols
  have originalArity : KeepsEdgeArity round.source round.result id := by
    intro dest block found
    obtain ⟨result, compiled, params, _, _⟩ := rows dest.val block found
    exact ⟨result, compiled, congrArg (fun p : alloc.vec.Vec ssa.ValId => p.val.length) params⟩
  refine ⟨⟨outside, scanned, ?_, rows⟩⟩
  intro row
  by_cases redirected : round.preheader.val = round.source.blocks.val.length ∧
      outside.val.any (fun pred => pred.val == row) = true
  · rw [HoistRound.redirectFrom, ite_eq_left redirected]
    rcases preparation with reused | created
    · have past := reused.2
      rw [reused.1, redirected.1] at past
      exact (Nat.lt_irrefl _ past).elim
    · obtain ⟨prep⟩ := created
      exact fun _ _ => motion.target_after_redirect prep rowsFit
  · rw [HoistRound.redirectFrom, ite_eq_right redirected]
    exact originalArity

/-- The actual kept instruction has the original operands and operation
with call entries and failure destinations linked in the target module. -/
theorem LinkedRetainedRows.instruction {p q : ssa.SsaProgram} {fi : Usize}
    {fx fx' : opt.facts.Facts} {round : HoistRound fi p q fx fx'}
    {source target : Program} {external : Exports}
    {linked : LinkedHoistRound round source target external} (rows : LinkedRetainedRows linked)
    (checked : ssa.verify.verify_code round.source = ok 0#u8)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    {row col : Nat} {block : ssa.SsaBlock} {opcode : ssa.SsaInstr}
    (found : round.source.blocks.val[row]? = some block) (atOpcode : block.instrs.val[col]? = some opcode)
    (kept : candidateAt round.candidates.val row col = false) :
    ∃ old : Block,
      (source.blocks round.source.mod_atom.val)[blockPc round.source linked.edit.referenceBase row + col]? =
        some old ∧
      instr round.source linked.edit.referenceBase linked.original.entry.params.val opcode linked.original.link =
        some old ∧
      (target.blocks round.result.mod_atom.val)[blockPc round.result linked.edit.referenceBase row +
        retainedColumn round.candidates.val row col]? =
          some (rewriteInstructionExits
            (roundLayout linked.edit round.candidates.val round.source.mod_atom.val)
            (continuationPc round.result linked.edit.referenceBase (round.redirectFrom rows.outside.val row) opcode)
            old) := by
  obtain ⟨new, newAt, _, _, atRetained⟩ := rows.rows row block found
  obtain ⟨old, oldAt, oldLowered⟩ := linked.original.instruction_at found atOpcode
  obtain ⟨compiled, codeAt, compiledBy⟩ := linked.updated.instruction_at newAt
    (atRetained col opcode atOpcode kept)
  have destinations := verified_destination_bounds checked fits (List.mem_of_getElem? found)
    (List.mem_of_getElem? atOpcode)
  have layout := lower_motion_instruction (newBase := linked.edit.referenceBase) linked.linkCode
    (rows.arity row) (fun id member => round.result_types (reference_term_supported linked.original)
      (reference_type_reads_fit destinations oldLowered id member)) oldLowered
  rw [linked.entryParams, layout] at compiledBy
  refine ⟨old, oldAt, oldLowered, ?_⟩
  exact codeAt.trans (congrArg some (Option.some.inj compiledBy).symm)

/-- The actual terminators use the original branch operands and the
production edge retargeting. -/
theorem LinkedRetainedRows.terminator {p q : ssa.SsaProgram} {fi : Usize}
    {fx fx' : opt.facts.Facts} {round : HoistRound fi p q fx fx'}
    {source target : Program} {external : Exports}
    {linked : LinkedHoistRound round source target external} (rows : LinkedRetainedRows linked)
    {row : Nat} {block : ssa.SsaBlock} (found : round.source.blocks.val[row]? = some block) :
    ∃ old new : Term, ∃ result : ssa.SsaBlock,
      round.result.blocks.val[row]? = some result ∧
      (source.blocks round.source.mod_atom.val)[
        blockPc round.source linked.edit.referenceBase row + block.instrs.val.length]? = some (.control old) ∧
      (target.blocks round.result.mod_atom.val)[
        blockPc round.result linked.edit.referenceBase row + result.instrs.val.length]? = some (.control new) ∧
      term round.source linked.edit.referenceBase linked.original.entry.params.val
        (fun _ => none) block.term linked.original.link = some old ∧
      term round.result linked.edit.referenceBase linked.original.entry.params.val
        (fun _ => none) (mapNormalExits (round.redirectFrom rows.outside.val row) block.term)
        linked.updated.link = some new := by
  obtain ⟨result, atResult, _, newTerm, _⟩ := rows.rows row block found
  obtain ⟨old, sourceAt, sourceLowered⟩ := linked.original.terminator_at found
  obtain ⟨new, targetAt, targetLowered⟩ := linked.updated.terminator_at atResult
  rw [linked.originalResolve] at sourceLowered
  rw [linked.entryParams, linked.updatedResolve, newTerm] at targetLowered
  exact ⟨old, new, result, atResult, sourceAt, targetAt, sourceLowered, targetLowered⟩

end BeamcProofs.Opt.FullPassSound.Licm
