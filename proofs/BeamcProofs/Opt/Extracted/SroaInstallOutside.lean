import BeamcProofs.Opt.Extracted.SroaCodeOwner
/-
  Outside the original, the target runs the moved code.

  A function placed in the program with the worker appended, other than the
  original, keeps its code in an interval that avoids the original's, on
  which the install layout is a translation (`AppliedOne.placed_interval`).
  So at a source PC outside the original, either neither program has code
  there and at its moved PC, or the source block is a lowered block of such a
  function and the target block at the moved PC is it relocated by the
  layout (`AppliedOne.outside_block`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc programLink)
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal

variable {p q : ssa.SsaProgram} {fi : Usize} {arity : U32} (out : AppliedOne p q fi arity)

/-- The length of a function's code. -/
abbrev width (f : ssa.SsaFunction) : Nat := blockPc f 0 f.blocks.val.length

/-- **A placed function other than the original keeps an interval that
avoids the original, translated by the layout.** -/
theorem AppliedOne.placed_interval {h : ssa.SsaFunction} {m b : Nat}
    (placed : (h, b) ∈ moduleLayout out.appendedProgram m) (other : ¬ (m = out.module ∧ b = out.base))
    {x : Nat} (low : b ≤ x) (high : x ≤ b + width h) :
    (x < b + width h → ¬ out.InOriginal ⟨m, x⟩) ∧ out.layout m x = out.layout m b + (x - b) := by
  obtain ⟨target, _, paired⟩ := SinkLayout.forall₂_member (out.replacement.located_functions m) placed
  have hModule := (SinkLayout.moduleLayout_member placed).2
  have span := CoreToFullSsa.blockPc_eq_add_zero_local h b h.blocks.val.length
  have hw : width h = blockPc h 0 h.blocks.val.length := rfl
  cases paired with
  | otherModule different =>
    have notM : m ≠ out.module := fun same => different (hModule.trans same)
    refine ⟨fun _ inside => notM inside.1, ?_⟩
    rw [out.layout_other notM, out.layout_other notM]
    omega
  | before prior =>
    have below : x ≤ out.base := by
      change blockPc h b h.blocks.val.length ≤ out.base at prior
      omega
    refine ⟨fun lt inside => ?_, ?_⟩
    · obtain ⟨_, lowO, _⟩ := inside
      simp only at lowO
      change blockPc h b h.blocks.val.length ≤ out.base at prior
      omega
    · have bLow : b < out.originalEnd := by have := out.base_lt_end; omega
      have xLow : x < out.originalEnd := by have := out.base_lt_end; omega
      rw [out.layout_below _ xLow, out.layout_below _ bLow]
      omega
  | after sameModule later =>
    change out.originalEnd ≤ b at later
    refine ⟨fun _ inside => ?_, ?_⟩
    · obtain ⟨_, _, highO⟩ := inside
      simp only at highO
      omega
    · have hm : m = out.module := hModule ▸ sameModule
      subst hm
      rw [out.layout_after (later.trans low), out.layout_after later]
      omega
  | selected => exact absurd ⟨hModule ▸ rfl, rfl⟩ other

/-- A function placed at the original's base is the original or empty. -/
theorem AppliedOne.placed_at_base {h : ssa.SsaFunction} {m : Nat}
    (placed : (h, out.base) ∈ moduleLayout out.appendedProgram m) (inModule : m = out.module) :
    h = out.original ∨ width h = 0 := by
  obtain ⟨target, _, paired⟩ := SinkLayout.forall₂_member (out.replacement.located_functions m) placed
  have hModule := (SinkLayout.moduleLayout_member placed).2
  have span := CoreToFullSsa.blockPc_eq_add_zero_local h out.base h.blocks.val.length
  have hw : width h = blockPc h 0 h.blocks.val.length := rfl
  cases paired with
  | otherModule different => exact absurd (hModule.trans inModule) different
  | before prior =>
    right
    change blockPc h out.base h.blocks.val.length ≤ out.base at prior
    omega
  | after _ later =>
    have := out.base_lt_end
    change out.originalEnd ≤ out.base at later
    omega
  | selected => exact .inl rfl

theorem AppliedOne.original_width : out.originalEnd = out.base + width out.original :=
  CoreToFullSsa.blockPc_eq_add_zero_local out.original out.base _

/-- The pairing of an unchanged placed function. -/
theorem AppliedOne.placed_pair {h : ssa.SsaFunction} {m b : Nat}
    (placed : (h, b) ∈ moduleLayout out.appendedProgram m) (other : ¬ (m = out.module ∧ b = out.base)) :
    (h, out.layout m b) ∈ moduleLayout out.installedProgram m ∧
      FunctionPlacement out.replacement (h, b) (h, out.layout m b) ∧ (h, b) ≠ (out.original, out.base) := by
  obtain ⟨target, member, paired⟩ := SinkLayout.forall₂_member (out.replacement.located_functions m) placed
  have hModule := (SinkLayout.moduleLayout_member placed).2
  have notSelected : (h, b) ≠ (out.original, out.base) := by
    intro same
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact other ⟨hModule.symm, rfl⟩
  have entry := out.relocates _ _ paired
  have same : target.1 = h := by
    cases paired with
    | selected => exact absurd rfl notSelected
    | otherModule => rfl
    | before => rfl
    | after => rfl
  obtain ⟨g', b'⟩ := target
  simp only at same entry
  subst same
  rw [hModule] at entry
  subst entry
  exact ⟨member, paired, notSelected⟩

/-- An unchanged function keeps its identity. -/
theorem AppliedOne.placement_unchanged {src tgt : ssa.SsaFunction × Nat}
    (paired : FunctionPlacement out.replacement src tgt) (notSelected : src ≠ (out.original, out.base)) :
    tgt.1 = src.1 := by
  cases paired with
  | selected => exact absurd rfl notSelected
  | otherModule => rfl
  | before => rfl
  | after => rfl

/-- The install layout is injective on points outside the original. -/
theorem AppliedOne.layout_injective {m x y : Nat} (outX : ¬ out.InOriginal ⟨m, x⟩) (outY : ¬ out.InOriginal ⟨m, y⟩)
    (same : out.layout m x = out.layout m y) : x = y := by
  by_cases inModule : m = out.module
  · subst inModule
    have wrapperEnd := out.wrapper_end
    have lt := out.base_lt_end
    have xCases : x < out.base ∨ out.originalEnd ≤ x := by
      by_contra both
      exact outX ⟨rfl, show out.base ≤ x by omega, show x < out.originalEnd by omega⟩
    have yCases : y < out.base ∨ out.originalEnd ≤ y := by
      by_contra both
      exact outY ⟨rfl, show out.base ≤ y by omega, show y < out.originalEnd by omega⟩
    rcases xCases with xl | xh <;> rcases yCases with yl | yh
    · rwa [out.layout_below _ (by omega), out.layout_below _ (by omega)] at same
    · rw [out.layout_below _ (by omega), out.layout_after yh] at same
      omega
    · rw [out.layout_after xh, out.layout_below _ (by omega)] at same
      omega
    · rw [out.layout_after xh, out.layout_after yh] at same
      omega
  · rwa [out.layout_other inModule, out.layout_other inModule] at same

section Code

variable {external : Exports} {source target : Program}
  (lowS : CoreToFullSsa.program (funIndex := none) out.appendedProgram external = some source)
  (lowT : CoreToFullSsa.program (funIndex := none) out.installedProgram (out.layout.exports external) = some target)
include lowS lowT

omit lowT in
/-- A moved PC inside an unchanged function's moved interval comes from its
interval, where the source has code. -/
theorem AppliedOne.moved_has_code {h : ssa.SsaFunction} {m b pc : Nat}
    (placed : (h, b) ∈ moduleLayout out.appendedProgram m) (notSelected : (h, b) ≠ (out.original, out.base))
    (outside : ¬ out.InOriginal ⟨m, pc⟩)
    (low : out.layout m b ≤ out.layout m pc) (high : out.layout m pc < out.layout m b + width h) :
    ∃ block, (source.blocks m)[pc]? = some block := by
  have hModule := (SinkLayout.moduleLayout_member placed)
  have other : ¬ (m = out.module ∧ b = out.base) := by
    rintro ⟨inModule, rfl⟩
    rcases out.placed_at_base placed inModule with same | empty
    · exact notSelected (by rw [same])
    · omega
  obtain ⟨code, _, _⟩ := linked_reference_function_at lowS hModule.1 (by rw [hModule.2]; exact placed)
  have size := CoreToFullSsa.function_size_eq_blockPc0 code.lowered
  have hw : width h = blockPc h 0 h.blocks.val.length := rfl
  let d := out.layout m pc - out.layout m b
  have interval := out.placed_interval placed other (x := b + d) (Nat.le_add_right _ _) (by omega)
  have outX := interval.1 (by omega)
  have same : out.layout m (b + d) = out.layout m pc := by rw [interval.2]; omega
  have eq := out.layout_injective outX outside same
  have inside : d < code.compiled.size := by rw [size]; omega
  have read := code.codeRead d inside
  rw [hModule.2, eq] at read
  exact ⟨_, read.trans (Array.getElem?_eq_getElem inside)⟩

/-- **Outside the original, the target block is the source block moved by
the layout.** Either neither program has code at the PC and at its moved PC,
or the PC lies in an unchanged placed function, whose code the target holds
relocated. -/
theorem AppliedOne.outside_block (consistent : CaptureConsistent p) {m pc : Nat}
    (outside : ¬ out.InOriginal ⟨m, pc⟩) :
    ((source.blocks m)[pc]? = none ∧ (target.blocks m)[out.layout m pc]? = none) ∨
    ∃ (g : ssa.SsaFunction) (b : Nat) (code : ReferenceFunctionCode source g b) (block : Block),
      (g, b) ∈ moduleLayout out.appendedProgram m ∧ ¬ (m = out.module ∧ b = out.base) ∧ g.mod_atom.val = m ∧
      code.link = programLink (funIndex := none) out.appendedProgram ∧ code.resolve = (fun _ => none) ∧
      b ≤ pc ∧ pc < b + width g ∧ (source.blocks m)[pc]? = some block ∧
      ReferenceInstructionAt code pc block ∧
      (target.blocks m)[out.layout m pc]? = some (rewriteBlock (out.layout m) id block) := by
  cases sourceAt : (source.blocks m)[pc]? with
  | none =>
    left
    refine ⟨rfl, ?_⟩
    cases targetAt : (target.blocks m)[out.layout m pc]? with
    | none => rfl
    | some blockT =>
      exfalso
      obtain ⟨h, b1, arr, placed, low, high, lowered, _⟩ := program_code_owner lowT targetAt
      obtain ⟨h0b0, member, paired⟩ := SinkLayout.forall₂_member_right (out.replacement.located_functions m) placed
      have hModule := (SinkLayout.moduleLayout_member placed).2
      have size := CoreToFullSsa.function_size_eq_blockPc0 lowered
      obtain ⟨h0, b0⟩ := h0b0
      by_cases sel : (h0, b0) = (out.original, out.base)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj sel
        cases paired with
        | selected =>
            have wrapperEnd := out.wrapper_end
            have wrapperSize := CoreToFullSsa.blockPc_eq_add_zero_local out.wrapper out.base out.wrapper.blocks.val.length
            have inModule : m = out.module := by
              rw [← hModule, out.replacement.header.modAtom]; rfl
            change arr.size = blockPc out.wrapper 0 out.wrapper.blocks.val.length at size
            subst inModule
            change out.base ≤ out.layout out.module pc at low
            change out.layout out.module pc < out.base + arr.size at high
            have pcCases : pc < out.base ∨ out.originalEnd ≤ pc := by
              by_contra both
              exact outside ⟨rfl, show out.base ≤ pc by omega, show pc < out.originalEnd by omega⟩
            rcases pcCases with below | above
            · rw [out.layout_below _ (by have := out.base_lt_end; omega)] at low
              omega
            · rw [out.layout_after above] at high
              change out.wrapperEnd + (pc - out.originalEnd) < out.base + arr.size at high
              have e2 : out.wrapperEnd = out.base + blockPc out.wrapper 0 out.wrapper.blocks.val.length := wrapperSize
              rw [size] at high
              omega
        | otherModule different => exact absurd rfl different
        | before prior =>
          have := out.base_lt_end
          change out.originalEnd ≤ out.base at prior
          omega
        | after _ later =>
          have := out.base_lt_end
          change out.originalEnd ≤ out.base at later
          omega
      · have same := out.placement_unchanged paired sel
        simp only at same
        subst same
        have entry := out.relocates _ _ paired
        simp only at entry
        have hMod : h.mod_atom.val = m := (SinkLayout.moduleLayout_member member).2
        rw [hMod] at entry
        subst entry
        obtain ⟨_, found⟩ := out.moved_has_code lowS member sel outside low (by rw [size] at high; exact high)
        rw [sourceAt] at found
        cases found
  | some block =>
    right
    obtain ⟨g, b, arr, placed, low, high, lowered, _⟩ := program_code_owner lowS sourceAt
    have gMod := SinkLayout.moduleLayout_member placed
    have size := CoreToFullSsa.function_size_eq_blockPc0 lowered
    have hw : width g = blockPc g 0 g.blocks.val.length := rfl
    have other : ¬ (m = out.module ∧ b = out.base) := by
      rintro ⟨inModule, rfl⟩
      rcases out.placed_at_base placed inModule with same | empty
      · subst same
        have bound : pc < out.originalEnd := by rw [out.original_width]; omega
        exact outside ⟨inModule, low, bound⟩
      · omega
    obtain ⟨placedT, paired, notSelected⟩ := out.placed_pair placed other
    obtain ⟨codeS, resolveS, linkS⟩ := linked_reference_function_at lowS gMod.1 (by rw [gMod.2]; exact placed)
    obtain ⟨codeT, resolveT, linkT⟩ := linked_reference_function_at lowT (SinkLayout.moduleLayout_member placedT).1
      (by rw [gMod.2]; exact placedT)
    have relocation := out.relocation consistent paired notSelected
    have sizeS := CoreToFullSsa.function_size_eq_blockPc0 codeS.lowered
    have inside : codeS.cfg.contains pc := by
      change b ≤ pc ∧ pc < b + codeS.compiled.size
      omega
    obtain ⟨blockS, readS, located⟩ := codeS.instruction_location inside
    rw [gMod.2, sourceAt] at readS
    cases Option.some.inj readS
    have entries : codeT.entry.params = codeS.entry.params := by
      rw [Option.some.inj (codeS.entryRead.symm.trans codeT.entryRead)]
    have moved (row col : Nat) (rowIn : row < g.blocks.val.length) (atPc : pc = blockPc g b row + col) :
        blockPc g (out.layout m b) row + col = out.layout m pc := by
      have rowLow := blockPc_ge g b row
      have rowHigh := blockPc_le_end g b row
      have span := CoreToFullSsa.blockPc_eq_add_zero_local g b g.blocks.val.length
      have atRow := out.placed_interval placed other (x := blockPc g b row) rowLow (by omega)
      have atPc' := out.placed_interval placed other (x := pc) low (by omega)
      have location : blockPc g (out.layout m b) row = out.layout g.mod_atom.val (blockPc g b row) :=
        relocation.blockLocation row rowIn
      rw [gMod.2] at location
      rw [location, atRow.2, atPc'.2]
      omega
    refine ⟨g, b, codeS, _, placed, other, gMod.2, linkS, resolveS, low, by omega, by simp, located, ?_⟩
    cases located with
    | instruction row col blk ins actual rowAt colAt position lowered =>
      obtain ⟨actualT, readT, loweredT⟩ := codeT.instruction_at rowAt colAt
      have relocated := relocation.instruction codeS.entry.params.val ins
      rw [linkS] at lowered
      rw [linkT, entries] at loweredT
      rw [lowered, Option.map_some, loweredT] at relocated
      rw [← moved row col (List.getElem?_eq_some_iff.mp rowAt).1 position]
      rw [gMod.2] at readT relocated
      rw [readT, Option.some.inj relocated]
    | terminator row blk term rowAt position lowered =>
      obtain ⟨termT, readT, loweredT⟩ := codeT.terminator_at rowAt
      have relocated := relocation.terminator codeS.entry.params.val blk.term
      rw [linkS, resolveS] at lowered
      rw [linkT, entries, resolveT] at loweredT
      rw [lowered, Option.map_some, Option.map_some, loweredT, Option.map_some] at relocated
      rw [← moved row blk.instrs.val.length (List.getElem?_eq_some_iff.mp rowAt).1 position]
      rw [gMod.2] at readT relocated
      rw [readT, Option.some.inj relocated]

/-- **The install tables relate every target entry to its source entry.** -/
theorem AppliedOne.install_tables (consistent : CaptureConsistent p)
    (entries : ReferenceExternalEntries out.appendedProgram external) :
    SroaLock.ExportsRel out.rel out.inWrap source.exports target.exports ∧
      SroaLock.FunsRel out.rel out.inWrap source.funs target.funs ∧ target.atomTable = source.atomTable ∧
      target.exports = out.layout.exports source.exports := by
  obtain ⟨exports, funs, atoms⟩ := out.replacement.reference_tables out.relocates (out.linked_closures consistent)
    lowS lowT
  refine ⟨fun m n a => ⟨fun pc' found => ?_, fun found => ?_, fun found => ?_⟩, ⟨fun m i entry' found => ?_, by rw [funs]; exact PcLayout.closure_signatures _ _⟩, atoms,
    exports⟩
  · rw [exports] at found
    unfold PcLayout.exports at found
    cases sourceAt : source.exports m n a with
    | function pc =>
      rw [sourceAt] at found
      cases found
      obtain ⟨h, placed⟩ := linked_reference_function_entry lowS entries sourceAt
      exact ⟨pc, rfl, out.entry_rel placed⟩
    | builtin => rw [sourceAt] at found; cases found
    | undefined => rw [sourceAt] at found; cases found
  · rw [exports] at found
    unfold PcLayout.exports at found
    cases sourceAt : source.exports m n a <;> rw [sourceAt] at found <;> cases found
  · rw [exports] at found
    unfold PcLayout.exports at found
    cases sourceAt : source.exports m n a <;> rw [sourceAt] at found <;> cases found
  · rw [funs] at found
    unfold PcLayout.closures at found
    cases sourceAt : source.funs m i with
    | none => rw [sourceAt] at found; cases found
    | some entry =>
      rw [sourceAt] at found
      cases Option.some.inj found
      obtain ⟨h, placed⟩ := linked_reference_closure_entry lowS sourceAt
      exact ⟨entry, rfl, rfl, out.entry_rel placed⟩

end Code

end BeamcProofs.Opt.Extracted.Sroa
