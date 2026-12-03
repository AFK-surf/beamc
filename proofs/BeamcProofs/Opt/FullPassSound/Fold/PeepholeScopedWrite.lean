import BeamcProofs.Opt.FullPassSound.Fold.PeepholeRegisterScope
import BeamcProofs.Opt.FullPassSound.Licm.ReferenceWalk

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc slot slot_injective)
open Licm (SourcePoint)

private theorem reference_write_destinations {f : ssa.SsaFunction} {base column : Nat}
    {row : U32} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr} {id : ssa.ValId}
    (fits : f.blocks.val.length < 2 ^ 32)
    (rowAt : f.blocks.val[row.val]? = some block) (instructionAt : block.instrs.val[column]? = some instruction)
    (writer : ReferenceWriteSite f base id (blockPc f base row.val + (column + 1))) :
    id ∈ verifierDestinations instruction := by
  let point : SourcePoint f := ⟨row, block, rowAt, column + 1,
    (List.getElem?_eq_some_iff.mp instructionAt).1⟩
  obtain ⟨otherRow, offset, otherBlock, outputs, atRow, atOffset, member, index⟩ := writer
  have inside := (List.getElem?_eq_some_iff.mp atRow).1.trans fits
  let otherId : U32 := UScalar.ofNatCore otherRow inside
  have rowIndex : otherId.val = otherRow := UScalar.ofNatCore_val_eq ..
  change (otherBlock.params.val :: otherBlock.instrs.val.map verifierDestinations)[offset]? = some outputs at atOffset
  have offsetFit : offset ≤ otherBlock.instrs.val.length := by
    have found := (List.getElem?_eq_some_iff.mp atOffset).1
    simp only [List.length_cons, List.length_map] at found
    omega
  let otherPoint : SourcePoint f := ⟨otherId, otherBlock, by simpa only [rowIndex] using atRow, offset, offsetFit⟩
  have address : point.pc base = otherPoint.pc base := by
    change blockPc f base row.val + (column + 1) = blockPc f base otherId.val + offset
    rwa [rowIndex]
  have equal := SourcePoint.pc_injective address
  have sameBlock : block = otherBlock := congrArg SourcePoint.block equal
  have sameColumn : column + 1 = offset := congrArg SourcePoint.column equal
  rw [← sameBlock, ← sameColumn, List.getElem?_cons_succ, List.getElem?_map, instructionAt, Option.map_some] at atOffset
  rw [← Option.some.inj atOffset] at member
  exact member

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
