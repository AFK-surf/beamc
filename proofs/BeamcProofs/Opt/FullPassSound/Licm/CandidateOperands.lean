import BeamcProofs.Opt.FullPassSound.Licm.LoopRegisters
import BeamcProofs.Opt.FullPassSound.Licm.RoundShape
import BeamcProofs.Opt.FullPassSound.Dce.DefinitionSites
import BeamcProofs.Opt.FullPassSound.Dce.OperandFacts

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem contains_eq)
open BeamcProofs.Ssa (cast_usize)
open Spec FullSsa
open Gvn (ReferenceWriteSite instructionCount operand_of_slot)
open Compaction (blockOperands)
open Extracted.CoreToFullSsa (blockPc Link operand slot instr)

theorem CandidatesInOrder.at_index {p : ssa.SsaProgram} {fi : Usize} {fx : opt.facts.Facts}
    {f : ssa.SsaFunction} {body : opt.util.BitSet} {defs : Dce.DefinitionTable}
    {positions : List (U32 × U32)} (ordered : CandidatesInOrder p fi fx f body defs positions)
    {index : Nat} {pos : U32 × U32} (found : positions[index]? = some pos) :
    HoistCandidate p fi fx f body defs (positions.take index) pos := by
  induction ordered with
  | nil => simp at found
  | @append prior next _ valid ih =>
    by_cases earlier : index < prior.length
    · rw [List.getElem?_append_left earlier] at found
      rw [List.take_append_of_le_length earlier.le]
      exact ih found
    · have bound := (List.getElem?_eq_some_iff.mp found).1
      have exactIndex : index = prior.length := by
        simp only [List.length_append, List.length_singleton] at bound
        omega
      subst index
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at found
      cases Option.some.inj found
      rwa [List.take_append_length]

private theorem block_cast_value {row : Nat} (fits : row < 2 ^ 32) :
    (UScalar.ofNatCore (row % 2 ^ UScalarTy.U32.numBits)
      (Nat.mod_lt _ (Nat.two_pow_pos _)) : U32).val = row := by
  rw [UScalar.ofNatCore_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt fits]

/-- A production operand classified as defined outside really originates
from a parameter or instruction in an exterior source block. -/
theorem exterior_operand_writer {f : ssa.SsaFunction} {base : Nat} {defs : Dce.DefinitionTable}
    {members : opt.util.BitSet} {id : ssa.ValId} {site : opt.cfg.DefSite}
    (checked : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32) (rowsFit : f.blocks.val.length < 2 ^ 32)
    (computed : opt.cfg.def_sites f = ok defs)
    (found : defs.val[id.val]? = some site)
    (exterior : opt.licm.defined_in_loop site members = ok false) :
    ∃ point : SourcePoint f, bmem members point.row.val = false ∧ ReferenceWriteSite f base id (point.pc base) := by
  obtain ⟨_, _, _, _, _, _, numbered, collected, _⟩ := BeamcProofs.Ssa.verify_dom_checks f checked
  obtain ⟨distinct, bounded⟩ :=
    Gvn.collect_defs_layout (Gvn.verifier_definition_nodes_fit numbered fits) collected
  have defined : site ≠ .Undef := by
    intro same
    rw [same] at exterior
    exact Bool.noConfusion (Result.ok_injective exterior)
  obtain ⟨row, block, rowAt, param | instr⟩ :=
    Dce.production_definition_origin distinct bounded computed found defined
  all_goals
    let b : U32 := UScalar.ofNatCore (row % 2 ^ UScalarTy.U32.numBits)
      (Nat.mod_lt _ (Nat.two_pow_pos _))
    have bValue : b.val = row := block_cast_value ((List.getElem?_eq_some_iff.mp rowAt).1.trans rowsFit)
    have located : f.blocks.val[b.val]? = some block := by rwa [bValue]
  · obtain ⟨index, atParam, rfl⟩ := param
    have outside : bmem members b.val = false := by
      simp only [opt.licm.defined_in_loop, lift, bind_ok, contains_eq, cast_usize,
        Result.ok.injEq] at exterior
      exact exterior
    let point : SourcePoint f := ⟨b, block, located, 0, Nat.zero_le _⟩
    exact ⟨point, outside, ⟨row, 0, block, block.params.val, rowAt, rfl,
      List.mem_of_getElem? atParam, by simp only [point, SourcePoint.pc, bValue]⟩⟩
  · obtain ⟨index, op, atInstr, writes, rfl⟩ := instr
    have outside : bmem members b.val = false := by
      simp only [opt.licm.defined_in_loop, lift, bind_ok, contains_eq, cast_usize,
        Result.ok.injEq] at exterior
      exact exterior
    let point : SourcePoint f := ⟨b, block, located, index + 1, (List.getElem?_eq_some_iff.mp atInstr).1⟩
    exact ⟨point, outside, Gvn.ReferenceWriteSite.instruction located atInstr writes⟩

/-- A real operand of the lowered candidate reads either a source value
defined outside or the result of a strictly earlier hoist. -/
theorem HoistRound.reference_operand_origin {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
    (round : HoistRound fi p q fx fx')
    (accepted : ssa.verify.verify_code round.source = ok 0#u8)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    (rowsFit : round.source.blocks.val.length < 2 ^ 32)
    {base : Nat} {entry : List ssa.ValId} {link : Link}
    {index : Nat} {position : U32 × U32} {row : ssa.SsaBlock} {source : ssa.SsaInstr} {body : PrimBlock}
    (selected : round.candidates.val[index]? = some position)
    (atRow : round.source.blocks.val[position.1.val]? = some row)
    (atCol : row.instrs.val[position.2.val]? = some source)
    (lowered : instr round.source base entry source link = some (.prim body))
    {arg : Operand} (reads : arg ∈ body.args) :
    (∃ value, arg = .constant value) ∨ arg = .param 0 ∨
    ∃ id, arg = operand entry id ∧
      ((∃ earlier ∈ round.candidates.val.take index, DefinesAt round.source earlier id) ∨
       ∃ point : SourcePoint round.source, bmem round.body point.row.val = false ∧
          ReferenceWriteSite round.source base id (point.pc base)) := by
  have cols : ∀ row ∈ round.source.blocks.val, row.instrs.val.length ≤ 2 ^ 32 :=
    fun _ member => ((Gvn.block_instruction_width member).trans_lt fits).le
  obtain ⟨defs, computed, _, ordered⟩ := round.candidate_order cols
  obtain ⟨opcode, opAt, _, _, _, uses, enumerated, permitted⟩ := ordered.at_index selected
  have known : instructionAt round.source position = some source := by
    simp only [instructionAt, atRow, Option.bind_some, atCol]
  have equal := Option.some.inj (opAt.symm.trans known)
  subst opcode
  have rowFound := List.getElem?_eq_some_iff.mp atRow
  have colFound := List.getElem?_eq_some_iff.mp atCol
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, readsChecked⟩ :=
    BeamcProofs.Ssa.verify_dom_checks round.source accepted
  let rowIdx := UScalar.cast .Usize position.1
  let colIdx := UScalar.cast .Usize position.2
  have rowIn : rowIdx.val < round.source.blocks.val.length := by simpa only [rowIdx, cast_usize] using rowFound.1
  have actualRow : round.source.blocks.val[rowIdx.val] = row := by
    simpa only [rowIdx, cast_usize] using rowFound.2
  have colIn : colIdx.val < round.source.blocks.val[rowIdx.val].instrs.val.length := by
    rw [actualRow]
    simpa only [colIdx, cast_usize] using colFound.1
  have actualInstr : round.source.blocks.val[rowIdx.val].instrs.val[colIdx.val]? = some source := by
    rw [actualRow]
    simpa only [colIdx, cast_usize] using atCol
  have actualOp : round.source.blocks.val[rowIdx.val].instrs.val[colIdx.val] = source :=
    (List.getElem?_eq_some_iff.mp actualInstr).2
  obtain ⟨checked, _, _, _, computedUses, _, _, _, _⟩ := (readsChecked rowIdx rowIn).2 colIdx colIn
  rw [actualOp] at computedUses
  have bothUses : uses = checked :=
    Result.ok_injective (enumerated.symm.trans (Dce.production_instruction_uses computedUses))
  subst checked
  have rawSlots :
      (blockOperands (.prim body)).flatMap operandSlots = (uses.val.map (slot entry)) := by
    rw [Gvn.lowered_instruction_read_slots lowered, Gvn.verifierInstructionUses_eq computedUses]
  have recognize slotNumber (found : slotNumber ∈ (blockOperands (.prim body)).flatMap operandSlots) :
      ∃ id : ssa.ValId, slotNumber = slot entry id := by
    rw [rawSlots] at found
    obtain ⟨id, _, equality⟩ := List.mem_map.mp found
    exact ⟨id, equality.symm⟩
  rcases operand_of_slot (show arg ∈ blockOperands (.prim body) from reads) recognize with
      ⟨id, rfl⟩ | zero | ⟨constant, equal⟩
  · have used : slot entry id ∈ (blockOperands (.prim body)).flatMap operandSlots := by
      refine List.mem_flatMap.mpr ⟨_, reads, ?_⟩
      simp [operand, operandSlots]
    rw [rawSlots] at used
    obtain ⟨other, member, same⟩ := List.mem_map.mp used
    have identical : other = id := Extracted.CoreToFullSsa.slot_injective entry same
    subst other
    refine .inr (.inr ⟨id, rfl, ?_⟩)
    rcases permitted id member with previous | ⟨site, found, exterior⟩
    · exact .inl previous
    · exact .inr (exterior_operand_writer accepted fits rowsFit computed found exterior)
  · exact .inr (.inl zero)
  · exact .inl ⟨constant, equal⟩

end BeamcProofs.Opt.FullPassSound.Licm
