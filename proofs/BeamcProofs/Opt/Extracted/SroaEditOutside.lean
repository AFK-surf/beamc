import BeamcProofs.Opt.Extracted.SroaEditRel
import BeamcProofs.Opt.Extracted.SroaCodeOwner
/-
  Outside the edited caller, the target holds the source's code moved by the
  edit's layout.

  Every function but the caller keeps its code at its moved base and is
  linked like before (`CallEdit.relocation`). So at a source PC with code
  outside the caller, the target holds the source block moved by the layout
  (`CallEdit.outside_block`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Specret (Values Blocks Functions)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc programLink)
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal

variable {before after : Functions} {gi fi wid : Usize} {arity : U32} {tuple : ssa.ValId}
  (edit : CallEdit before after gi fi wid arity tuple) (p0 : ssa.SsaProgram)

/-- **Every function but the caller is linked like before, at its moved
base.** -/
theorem CallEdit.relocation {src tgt : ssa.SsaFunction × Nat}
    (paired : FunctionPlacement (edit.functionEdit p0).replacement src tgt)
    (other : src ≠ (edit.caller, edit.base p0)) :
    ReferenceRelocation (edit.layout p0) src.1 tgt.1 src.2 tgt.2
      (programLink (funIndex := none) { p0 with functions := before }) (programLink (funIndex := none) { p0 with functions := after }) := by
  have same : tgt.1 = src.1 := by
    cases paired with
    | selected => exact absurd rfl other
    | otherModule => rfl
    | before => rfl
    | after => rfl
  refine ⟨(FunctionPlacement.header paired).modAtom, by rw [same], fun _ => by rw [same],
    fun row within => FunctionPlacement.block_location paired row within, (edit.functionEdit p0).linked_callee,
    (edit.functionEdit p0).linked_export_ids, ?_, (edit.functionEdit p0).linked_literals, by first | rfl | (exact moved.funIndex) | (exact relocation.funIndex)⟩
  rw [edit.linked_closures p0]
  exact (edit.functionEdit p0).pcLayout.closure_signatures _

section Code

variable {external : Exports} {source target : Program}
  (lowS : CoreToFullSsa.program (funIndex := none) { p0 with functions := before } external = some source)
  (lowT : CoreToFullSsa.program (funIndex := none) { p0 with functions := after } ((edit.layout p0).exports external) = some target)
include lowS lowT

/-- **Outside the caller, the target block is the source block moved by the
layout.** -/
theorem CallEdit.outside_block {m pc : Nat} {block : Block} (readS : (source.blocks m)[pc]? = some block)
    (outside : ¬ edit.InCaller p0 ⟨m, pc⟩) :
    ∃ (h : ssa.SsaFunction) (b : Nat) (code : ReferenceFunctionCode source h b),
      (h, b) ∈ moduleLayout { p0 with functions := before } m ∧ h.mod_atom.val = m ∧
      code.link = programLink (funIndex := none) { p0 with functions := before } ∧ code.resolve = (fun _ => none) ∧
      b ≤ pc ∧ pc < b + code.compiled.size ∧ ReferenceInstructionAt code pc block ∧
      (target.blocks m)[edit.layout p0 m pc]? = some (rewriteBlock (edit.layout p0 m) id block) := by
  obtain ⟨h, b, arr, placed, low, high, lowered, _⟩ := program_code_owner lowS readS
  have hMod := SinkLayout.moduleLayout_member placed
  obtain ⟨tgt, placedT, paired⟩ := SinkLayout.forall₂_member ((edit.functionEdit p0).located_functions m) placed
  have size := CoreToFullSsa.function_size_eq_blockPc0 lowered
  have span := CoreToFullSsa.blockPc_eq_add_zero_local h b h.blocks.val.length
  have notSelected : (h, b) ≠ (edit.caller, edit.base p0) := by
    intro same
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact outside ⟨hMod.2.symm, low, by
      show pc < blockPc edit.caller (edit.base p0) edit.caller.blocks.val.length
      rw [span, ← size]; exact high⟩
  have different : h.mod_atom.val ≠ (edit.functionEdit p0).original.mod_atom.val ∨
      b ≠ (edit.functionEdit p0).referenceBase := by
    by_cases sameModule : h.mod_atom.val = (edit.functionEdit p0).original.mod_atom.val
    · refine .inr fun sameBase => ?_
      cases paired with
      | selected => exact notSelected rfl
      | otherModule otherM => exact otherM sameModule
      | before prior =>
        change blockPc h b h.blocks.val.length ≤ (edit.functionEdit p0).referenceBase at prior
        rw [span, ← size, ← sameBase] at prior
        omega
      | after _ later =>
        change blockPc (edit.functionEdit p0).original (edit.functionEdit p0).referenceBase
          (edit.functionEdit p0).original.blocks.val.length ≤ b at later
        rw [← sameBase] at later
        have := blockPc_end_gt b (show (edit.functionEdit p0).original.blocks.val ≠ [] from by
          intro empty
          have found := edit.oldAt
          change edit.caller.blocks.val = [] at empty
          rw [empty] at found
          cases found)
        omega
    · exact .inl sameModule
  have highEnd : pc < blockPc h b h.blocks.val.length := by rw [span, ← size]; exact high
  obtain ⟨tgtFn, keepPc, movedPc⟩ := FunctionPlacement.unchanged_position (run := edit.functionEdit p0)
    (f := h) (g := tgt.1) (relocated := tgt.2) (by simpa using paired) different low highEnd
  rw [hMod.2] at movedPc
  obtain ⟨tgtF, tgtB⟩ := tgt
  simp only at tgtFn movedPc
  rw [tgtFn] at placedT paired
  obtain ⟨codeS, resolveS, linkS⟩ := linked_reference_function_at lowS hMod.1 (by rw [hMod.2]; exact placed)
  obtain ⟨codeT, resolveT, linkT⟩ := linked_reference_function_at lowT (SinkLayout.moduleLayout_member placedT).1
    (by rw [hMod.2]; exact placedT)
  have relocation := edit.relocation p0 paired notSelected
  have sizeS := CoreToFullSsa.function_size_eq_blockPc0 codeS.lowered
  have inside : codeS.cfg.contains pc := by
    change b ≤ pc ∧ pc < b + codeS.compiled.size
    omega
  obtain ⟨blockS, readS', located⟩ := codeS.instruction_location inside
  rw [hMod.2, readS] at readS'
  cases Option.some.inj readS'
  have entries : codeT.entry.params = codeS.entry.params := by
    rw [Option.some.inj (codeS.entryRead.symm.trans codeT.entryRead)]
  have moved (row col : Nat) (rowIn : row < h.blocks.val.length) (atPc : pc = blockPc h b row + col) :
      blockPc h tgtB row + col = edit.layout p0 m pc := by
    have rowLow := blockPc_ge h b row
    have rowHigh := blockPc_le_end h b row
    have location : blockPc h tgtB row = edit.layout p0 h.mod_atom.val (blockPc h b row) :=
      relocation.blockLocation row rowIn
    obtain ⟨_, _, atRow⟩ := FunctionPlacement.unchanged_position (run := edit.functionEdit p0)
      (f := h) (g := h) (relocated := tgtB) (pc := blockPc h b row) (by simpa using paired) different rowLow
      (by omega)
    rw [hMod.2] at location atRow
    change blockPc h tgtB row + col = edit.layout p0 m pc
    rw [location]
    rw [show edit.layout p0 m (blockPc h b row) = tgtB + (blockPc h b row - b) from atRow,
      show edit.layout p0 m pc = tgtB + (pc - b) from movedPc]
    omega
  refine ⟨h, b, codeS, placed, hMod.2, linkS, resolveS, low, by omega, located, ?_⟩
  cases located with
  | instruction row col blk ins actual rowAt colAt position lowered =>
    obtain ⟨actualT, readT, loweredT⟩ := codeT.instruction_at rowAt colAt
    have relocated := relocation.instruction codeS.entry.params.val ins
    rw [linkS] at lowered
    rw [linkT, entries] at loweredT
    rw [lowered, Option.map_some, loweredT] at relocated
    rw [← moved row col (List.getElem?_eq_some_iff.mp rowAt).1 position]
    rw [hMod.2] at readT relocated
    rw [readT, Option.some.inj relocated]
  | terminator row blk term rowAt position lowered =>
    obtain ⟨termT, readT, loweredT⟩ := codeT.terminator_at rowAt
    have relocated := relocation.terminator codeS.entry.params.val blk.term
    rw [linkS, resolveS] at lowered
    rw [linkT, entries, resolveT] at loweredT
    rw [lowered, Option.map_some, Option.map_some, loweredT, Option.map_some] at relocated
    rw [← moved row blk.instrs.val.length (List.getElem?_eq_some_iff.mp rowAt).1 position]
    rw [hMod.2] at readT relocated
    rw [readT, Option.some.inj relocated]

end Code

end BeamcProofs.Opt.Extracted.Sroa
