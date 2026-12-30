import BeamcProofs.Opt.FullPassSound.Fold.CheckedActivation

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (slot)
open Licm (SourcePoint)

/-- At the sequential continuation of a lowered instruction, the source
CFG records exactly its destinations. Failure edges enter column zero. -/
theorem reference_sequential_writes
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) {site : SourcePoint f}
    {opcode : ssa.SsaInstr} {old next : Nat} {writes : List Nat}
    (found : site.block.instrs.val[site.column]? = some opcode)
    (current : old = site.pc base) (adjacent : next = site.pc base + 1)
    (edge : code.cfg.edge old next writes) :
    writes = (verifierDestinations opcode).map (slot code.entry.params.val) := by
  rw [current] at edge
  obtain ⟨after, afterPc, kind⟩ := Licm.ReferenceFunctionCode.source_transfer code site edge
  have inside := (List.getElem?_eq_some_iff.mp found).1
  let expected : SourcePoint f := { site with column := site.column + 1, inRow := inside }
  have address : expected.pc base = next := by
    simp only [expected, SourcePoint.pc, Nat.add_assoc, adjacent]
  have same := SourcePoint.pc_injective (afterPc.trans address.symm)
  rcases kind with ⟨_, _, other, atOther, written⟩ | ⟨rowEntry, _, _, _, _, _⟩ |
    ⟨_, atTerminator, _, _⟩
  · cases Option.some.inj (found.symm.trans atOther)
    exact written
  · rw [same] at rowEntry
    change site.column + 1 = 0 at rowEntry
    omega
  · omega

/-- All successful continuing instructions can read their new destinations
in the successor scope. The definition is at the successor point itself. -/
theorem reference_sequential_destination_scope
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) {site : SourcePoint f}
    {opcode : ssa.SsaInstr} {id : ssa.ValId} {next : Nat}
    (found : site.block.instrs.val[site.column]? = some opcode)
    (adjacent : next = site.pc base + 1) (defined : id ∈ verifierDestinations opcode) :
    ReferenceValueInScope code id next := by
  refine ⟨next, ?_, ?_⟩
  · refine ⟨site.row.val, site.column + 1, site.block, verifierDestinations opcode, site.atRow, ?_, defined, ?_⟩
    · change (site.block.params.val :: site.block.instrs.val.map verifierDestinations)[site.column + 1]? =
        some (verifierDestinations opcode)
      simp only [List.getElem?_cons_succ, List.getElem?_map, found, Option.map_some]
    · rw [adjacent, SourcePoint.pc, Nat.add_assoc]
  · by_cases root : next = base
    · exact .inl root
    · refine .inr fun path => ?_
      generalize endpoint : next = finish at path ⊢
      cases path with
      | refl => exact root endpoint
      | tail _ last => exact last.2 rfl

end BeamcProofs.Opt.FullPassSound.Fold
