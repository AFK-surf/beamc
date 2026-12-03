import BeamcProofs.Opt.FullPassSound.Fold.PeepholeRegisterScope
import BeamcProofs.Opt.FullPassSound.Licm.ReferenceWalk

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc slot slot_injective)
open Licm (SourcePoint)

private theorem reference_write_at_source_point {f : ssa.SsaFunction} {base : Nat}
    {id : ssa.ValId} (fits : f.blocks.val.length < 2 ^ 32) (point : SourcePoint f)
    (writer : ReferenceWriteSite f base id (point.pc base)) :
    ∃ outputs, (point.block.params.val :: point.block.instrs.val.map verifierDestinations)[point.column]? =
      some outputs ∧ id ∈ outputs := by
  obtain ⟨row, column, block, outputs, atRow, atColumn, member, located⟩ := writer
  have inside := (List.getElem?_eq_some_iff.mp atRow).1.trans fits
  let rowId : U32 := UScalar.ofNatCore row inside
  have rowIndex : rowId.val = row := UScalar.ofNatCore_val_eq ..
  change (block.params.val :: block.instrs.val.map verifierDestinations)[column]? = some outputs at atColumn
  have columnFit : column ≤ block.instrs.val.length := by
    have found := (List.getElem?_eq_some_iff.mp atColumn).1
    simp only [List.length_cons, List.length_map] at found
    omega
  let other : SourcePoint f := ⟨rowId, block, by simpa only [rowIndex] using atRow, column, columnFit⟩
  have address : point.pc base = other.pc base := located.trans (by simp only [other, SourcePoint.pc, rowIndex])
  have same := SourcePoint.pc_injective address
  have sameBlock : point.block = block := congrArg SourcePoint.block same
  have sameColumn : point.column = column := congrArg SourcePoint.column same
  exact ⟨outputs, by rwa [sameBlock, sameColumn], member⟩

private theorem reference_write_destinations {f : ssa.SsaFunction} {base column : Nat}
    {row : U32} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr} {id : ssa.ValId}
    (fits : f.blocks.val.length < 2 ^ 32)
    (rowAt : f.blocks.val[row.val]? = some block) (instructionAt : block.instrs.val[column]? = some instruction)
    (writer : ReferenceWriteSite f base id (blockPc f base row.val + (column + 1))) :
    id ∈ verifierDestinations instruction := by
  let point : SourcePoint f := ⟨row, block, rowAt, column + 1,
    (List.getElem?_eq_some_iff.mp instructionAt).1⟩
  obtain ⟨outputs, found, member⟩ := reference_write_at_source_point fits point writer
  change (block.params.val :: block.instrs.val.map verifierDestinations)[column + 1]? = some outputs at found
  rw [List.getElem?_cons_succ, List.getElem?_map, instructionAt, Option.map_some] at found
  exact (Option.some.inj found).symm ▸ member

/-- The production definition associated with a reference edge is among
the slots that the edge writes. -/
theorem reference_edge_writes_definition {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) (rowsFit : f.blocks.val.length < 2 ^ 32)
    (before : SourcePoint f) {next : Nat} {writes : List Nat}
    (edge : code.cfg.edge (before.pc base) next writes)
    {id : ssa.ValId} (writer : ReferenceWriteSite f base id next) :
    slot code.entry.params.val id ∈ writes := by
  obtain ⟨after, address, path⟩ := Licm.ReferenceFunctionCode.source_transfer code before edge
  obtain ⟨outputs, found, member⟩ := reference_write_at_source_point rowsFit after (address.symm ▸ writer)
  rcases path with ⟨sameRow, column, instruction, atInstruction, rfl⟩ |
      ⟨column, rfl, _, _, _, empty⟩ | ⟨column, _, _, rfl⟩
  · have sameBlock := Option.some.inj (after.atRow.symm.trans (sameRow.symm ▸ before.atRow))
    rw [sameBlock, column, List.getElem?_cons_succ, List.getElem?_map, atInstruction, Option.map_some] at found
    exact List.mem_map.mpr ⟨id, (Option.some.inj found).symm ▸ member, rfl⟩
  · simp only [column, empty] at found
    exact (List.not_mem_nil ((Option.some.inj found).symm ▸ member)).elim
  · simp only [column, List.getElem?_cons_zero] at found
    exact List.mem_map.mpr ⟨id, (Option.some.inj found).symm ▸ member, rfl⟩

/-- Matched result writes preserve both the unchanged scoped aliases and
the fixed physical slots assigned by the production control-flow edge. -/
theorem ScopedRegisterAgreement.matched_writes {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {representative : ssa.ValId → ssa.ValId}
    {s t s' t' : RegFile} {writes : List Nat} (rowsFit : f.blocks.val.length < 2 ^ 32)
    {point : SourcePoint f} {next : Nat}
    (edge : code.cfg.edge (point.pc base) next writes)
    (old : ScopedRegisterAgreement code representative (point.pc base) s t)
    (writtenSource : RegisterEffect s s' writes) (writtenTarget : RegisterEffect t t' writes)
    (sameWrites : ∀ reg ∈ writes, t' reg = s' reg)
    (fixed : ∀ id, slot code.entry.params.val id ∈ writes → representative id = id)
    (separation : ∀ id, ReferenceValueInScope code id (point.pc base) → ReferenceValueInScope code id next →
      slot code.entry.params.val (representative id) ∈ writes → slot code.entry.params.val id ∈ writes) :
    ScopedRegisterAgreement code representative next s' t' := by
  apply old.transfer edge writtenSource.unchanged writtenTarget.unchanged
  intro id valid changed
  have written : slot code.entry.params.val id ∈ writes := by
    rcases changed with write | write | moved
    · exact reference_edge_writes_definition code rowsFit point edge write
    · exact write
    · rcases scope_before_or_written edge valid with prior | write
      · exact separation id prior valid moved
      · exact reference_edge_writes_definition code rowsFit point edge write
  rw [fixed id written]
  exact sameWrites _ written

/-- A no-write instruction does not introduce any scoped register at
its next PC. The existing agreement still holds after it takes effect. -/
theorem ScopedRegisterAgreement.no_write {program : Program} {f : ssa.SsaFunction}
    {base column before : Nat} {row : U32} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {s t : RegFile} {code : ReferenceFunctionCode program f base} {representative : ssa.ValId → ssa.ValId}
    (fits : f.blocks.val.length < 2 ^ 32)
    (rowAt : f.blocks.val[row.val]? = some block) (instructionAt : block.instrs.val[column]? = some instruction)
    (destinations : verifierDestinations instruction = [])
    (edge : code.cfg.edge before (blockPc f base row.val + (column + 1)) [])
    (old : ScopedRegisterAgreement code representative before s t) :
    ScopedRegisterAgreement code representative (blockPc f base row.val + (column + 1)) s t := by
  intro id available
  rcases scope_before_or_written edge available with earlier | written
  · exact old id earlier
  · exact (List.not_mem_nil (destinations ▸ reference_write_destinations fits rowAt instructionAt written)).elim

/-- During an erased singleton write the target frame already holds the
result in the final representative. The source can advance by itself. -/
theorem ScopedRegisterAgreement.erased_write {program : Program} {f : ssa.SsaFunction}
    {base column before : Nat} {row : U32} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {dst : ssa.ValId} {value : FullVal} {s t : RegFile}
    {code : ReferenceFunctionCode program f base} {representative : ssa.ValId → ssa.ValId}
    (fits : f.blocks.val.length < 2 ^ 32)
    (rowAt : f.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some instruction)
    (destination : verifierDestinations instruction = [dst])
    (edge : code.cfg.edge before (blockPc f base row.val + (column + 1))
      [slot code.entry.params.val dst])
    (old : ScopedRegisterAgreement code representative before s t)
    (saved : t (slot code.entry.params.val (representative dst)) = some value) :
    ScopedRegisterAgreement code representative (blockPc f base row.val + (column + 1))
      (s.write (slot code.entry.params.val dst) value) t := by
  intro id available
  by_cases equal : id = dst
  · subst id
    simpa only [RegFile.write, ite_true] using saved
  rcases scope_before_or_written edge available with earlier | newlyWritten
  · have separate : slot code.entry.params.val dst ≠ slot code.entry.params.val id :=
      fun same => equal (slot_injective _ same.symm)
    simpa only [RegFile.write, ite_eq_right separate] using old id earlier
  · exact (equal (List.mem_singleton.mp (destination ▸ reference_write_destinations fits rowAt instructionAt newlyWritten))).elim

/-- The original slot retained by a singleton operation can be written on
both sides. Any other live value still reads through its own representative. -/
theorem ScopedRegisterAgreement.retained_write {program : Program} {f : ssa.SsaFunction}
    {base column before : Nat} {row : U32} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {dst : ssa.ValId} {value : FullVal} {s t : RegFile}
    {code : ReferenceFunctionCode program f base} {representative : ssa.ValId → ssa.ValId}
    (fits : f.blocks.val.length < 2 ^ 32)
    (rowAt : f.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some instruction)
    (destination : verifierDestinations instruction = [dst])
    (edge : code.cfg.edge before (blockPc f base row.val + (column + 1))
      [slot code.entry.params.val dst])
    (old : ScopedRegisterAgreement code representative before s t)
    (fixed : representative dst = dst)
    (separate : ∀ id, ReferenceValueInScope code id before → id ≠ dst → representative id ≠ dst) :
    ScopedRegisterAgreement code representative (blockPc f base row.val + (column + 1))
      (s.write (slot code.entry.params.val dst) value)
      (t.write (slot code.entry.params.val dst) value) := by
  intro id available
  by_cases same : id = dst
  · subst id
    simp only [fixed, RegFile.write, ite_true]
  rcases scope_before_or_written edge available with earlier | written
  · have keepSrc : slot code.entry.params.val dst ≠ slot code.entry.params.val id :=
      fun equal => same (slot_injective _ equal.symm)
    have keepDst : slot code.entry.params.val dst ≠ slot code.entry.params.val (representative id) :=
      fun equal => separate id earlier same (slot_injective _ equal.symm)
    simpa only [RegFile.write, ite_eq_right keepSrc, ite_eq_right keepDst] using old id earlier
  · exact (same (List.mem_singleton.mp (destination ▸ reference_write_destinations fits rowAt instructionAt written))).elim

end BeamcProofs.Opt.FullPassSound.Fold
