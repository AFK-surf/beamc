import BeamcProofs.Opt.FullPassSound.Licm.EntryRegisters
import BeamcProofs.Opt.FullPassSound.Licm.RetainedAddresses

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Gvn
open Extracted.CoreToFullSsa (slot blockPc operand term)

variable {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
  {round : HoistRound fi p q fx fx'} {source target : Program} {external : Exports}
  {linked : LinkedHoistRound round source target external}

theorem reference_entry_ids_bounded {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base)
    (checked : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    {id : ssa.ValId} (member : id ∈ code.entry.params.val) : id.val < f.val_types.val.length := by
  have found : f.blocks.val[0]? = some code.entry := by
    simpa only [List.head?_eq_getElem?] using code.entryRead
  have site : ReferenceWriteSite f base id base := ⟨0, 0, code.entry, code.entry.params.val,
    found, rfl, member, rfl⟩
  exact reference_write_id_bound site checked fits

/-- The actual appended row begins with the complete instruction sequence
and ends in a jump whose operands read the new parameter slots in order. -/
structure AppendedReference (insertion : LinkedInsertion linked) (outside : List U32) where
  prepared : PreparedAppend round.source round.original round.header round.preheader outside
  finalRow : ssa.SsaBlock
  atRow : round.result.blocks.val[round.preheader.val]? = some finalRow
  binders : finalRow.params = prepared.fresh
  begin : insertion.start = blockPc round.result linked.edit.referenceBase round.preheader.val
  jump :
    let destination := blockPc round.result linked.edit.referenceBase round.header.val
    let params := prepared.originalHeader.params.val.map (slot linked.original.entry.params.val)
    let args := prepared.fresh.val.map (operand linked.original.entry.params.val)
    let next : Edge := ⟨destination, params.zip args⟩
    (target.blocks round.result.mod_atom.val)[insertion.start + insertion.bodies.length]? =
      some (.control (.condBr (.constant (.bool true)) next next))

theorem LinkedInsertion.appended_reference (insertion : LinkedInsertion linked)
    (rows : LinkedRetainedRows linked)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    (rowsFit : round.source.blocks.val.length < 2 ^ 32)
    (appended : round.preheader.val = round.source.blocks.val.length) :
    Nonempty (AppendedReference insertion rows.outside.val) := by
  have supported := reference_term_supported linked.original
  have cols : ∀ b ∈ round.source.blocks.val, b.instrs.val.length ≤ 2 ^ 32 :=
    fun _ found => ((Gvn.block_instruction_width found).trans_lt fits).le
  obtain ⟨outside, scanned, reused | created⟩ := round.prepared_shape supported
  · exact False.elim ((Nat.ne_of_lt reused.2) (by rwa [reused.1]))
  have sameScan := Result.ok_injective (scanned.symm.trans rows.scanned)
  subst outside
  obtain ⟨prep⟩ := created
  obtain ⟨motion, _, _⟩ := round.motion_shape supported rowsFit cols
  obtain ⟨finalRow, finalAt, _, fresh, terminator, _⟩ := motion.rows _ _ prep.newRow
  obtain ⟨old, new, atOld, atNew, starts, ends⟩ := insertion.geometry
  have sameOld := Option.some.inj (atOld.symm.trans prep.newRow)
  have sameNew := Option.some.inj (atNew.symm.trans finalAt)
  have lengthZero : old.instrs.val.length = 0 := by rw [sameOld]; rfl
  have startsAt : insertion.start = blockPc round.result linked.edit.referenceBase round.preheader.val := by
    rw [starts, lengthZero]
    rfl
  have headerFits := (List.getElem?_eq_some_iff.mp prep.headerAt).1.trans rowsFit
  let dest : U32 := UScalar.cast .U32 round.header
  have atHeader : dest.val = round.header.val := by
    simp only [dest, UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt headerFits]
  obtain ⟨header, hdrAt, params, _, _⟩ := rows.rows _ _ prep.headerAt
  have width : header.params.val.length = prep.fresh.val.length := by
    rw [params, prep.slots.width]
  have forwarded := reference_edge_at (base := linked.edit.referenceBase)
    (entry := linked.original.entry.params.val) (dest := dest)
    (by rwa [atHeader]) width
  obtain ⟨compiled, placed, lowered⟩ := linked.updated.terminator_at finalAt
  rw [terminator, linked.entryParams, linked.updatedResolve] at lowered
  rw [show (emptyPreheader round.preheader round.header prep.fresh).term = .Jump dest prep.fresh from rfl]
    at lowered
  simp only [term, forwarded] at lowered
  have exactTerm := Option.some.inj lowered
  refine ⟨⟨prep, finalRow, finalAt, fresh, startsAt, ?_⟩⟩
  dsimp only
  rw [ends, sameNew, placed, ← exactTerm, atHeader, params]

theorem AppendedReference.fresh_bounds {insertion : LinkedInsertion linked} {outside : List U32}
    (details : AppendedReference insertion outside)
    (checked : ssa.verify.verify_code round.source = ok 0#u8)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    (typeFits : round.result.val_types.val.length ≤ 2 ^ 32) :
    let slots := details.prepared.fresh.val.map (slot linked.original.entry.params.val)
    slots.Nodup ∧
      (∀ physical ∈ slots, physical ∉ insertion.bodies.flatMap PrimBlock.replacements) ∧
      ∀ physical ∈ slots, linked.original.entry.params.val.length + round.source.val_types.val.length ≤ physical := by
  dsimp only
  have types := motion_preserves_value_types round.move
  have grown : round.original.val_types.val.length ≤ 2 ^ 32 := by rwa [types] at typeFits
  have independent := details.prepared.slots.disjoint grown linked.original.entry.params.val
  refine ⟨independent.1, ?_, ?_⟩
  · intro physical inSlots moved
    obtain ⟨body, present, writes⟩ := List.mem_flatMap.mp moved
    obtain ⟨idx, found⟩ := List.mem_iff_getElem?.mp present
    obtain ⟨_, _, _, _, ⟨chosen⟩⟩ := insertion.origin found
    have equal : physical = chosen.physical := by simpa only [chosen.replaced, List.mem_singleton] using writes
    rw [equal, chosen.slotAt] at inSlots
    exact independent.2 chosen.id (reference_write_id_bound chosen.writer checked fits) inSlots
  · exact fun physical found => details.prepared.slots.physical_range grown linked.original.entry.params.val
      (fun _ member => reference_entry_ids_bounded linked.original checked fits member) found

end BeamcProofs.Opt.FullPassSound.Licm
