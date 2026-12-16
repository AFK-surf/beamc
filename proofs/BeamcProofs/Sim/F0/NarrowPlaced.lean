/-
# `machSim`, narrow: the placement fields of `FuncCert.WellFormed`

`FuncCert.WellFormed` (`Sim/F0/CertWF.lean`) states the placement of a certified function and the
`FullSsa` rows at its points (`loweredInstr`, `loweredTerm`). Its header leaves the layout lemma
open: with `programExt p e = some code` the rows follow from `placed` by the module layout. This
file is that lemma (`lowered_of_placed`): a function of `p` placed at `base` in its module
(`ModuleFunctionAt`) reads, at the `FullSsa` row of each of its instructions and terminators, the
full-form lowering of it (`programExt_function_code`, `ExtFunctionCode.instruction_at` /
`terminator_at`).
-/
import BeamcProofs.Sim.F0.CertWF
import BeamcProofs.Opt.Extracted.CoreToFullSsaLink

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.Narrow

open BeamcProofs.Spec FullMachine FullSsa
open BeamcCore.Opt
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open MachRel

/-- **The layout lemma.** A certified function of `p`, placed at its base in its module, whose
certificate's module and entry are the function's, reads in `programExt p e` the full-form
lowering of each of its instructions and terminators: `FuncCert.WellFormed`'s `loweredInstr` and
`loweredTerm`. -/
theorem lowered_of_placed {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {p : ssa.SsaProgram} {e : Exports} {code : FullSsa.Program}
    {fc : FuncCert} (built : programExt p e funIndex = some code) (member : fc.fn ∈ p.functions.val)
    (placed : ModuleFunctionAt p fc.fn fc.base)
    (modAtom : fc.modAtom = fc.fn.mod_atom.val)
    (entryParams : ∃ blk, fc.fn.blocks.val.head? = some blk ∧ blk.params.val = fc.entry) :
    (∀ pc ins, fc.InstrAt pc ins → ∃ blk resume,
      (code.blocks fc.modAtom)[pc]? = some blk ∧
        instrExt (.ofProgram p) fc.fn fc.base fc.entry ins (programLink p funIndex) resume = some blk) ∧
    (∀ pc term, fc.TermAt pc term → ∃ blk,
      (code.blocks fc.modAtom)[pc]? = some blk ∧
        termBlockExt fc.fn fc.base fc.entry term (programLink p funIndex) pc = some blk) := by
  obtain ⟨fcode, hlink, hnames⟩ := programExt_function_code built member placed
  have hentry : fcode.entry.params.val = fc.entry := by
    obtain ⟨blk, hh, hp⟩ := entryParams
    have same : blk = fcode.entry := Option.some.inj (hh.symm.trans fcode.entryRead)
    subst same
    exact hp
  refine ⟨?_, ?_⟩
  · rintro pc ins ⟨row, blk, col, hb, hi, rfl⟩
    obtain ⟨actual, hr, ht⟩ := fcode.instruction_at hb hi
    refine ⟨actual, resumeAt fc.fn fc.base fc.entry blk col, ?_, ?_⟩
    · rw [modAtom]
      exact hr
    · rw [← hentry, ← hlink, ← hnames]
      exact ht
  · rintro pc term ⟨row, blk, hb, ht, rfl⟩
    obtain ⟨actual, hr, htr⟩ := fcode.terminator_at hb
    refine ⟨actual, ?_, ?_⟩
    · rw [modAtom]
      exact hr
    · rw [← hentry, ← hlink, ← ht]
      exact htr

end BeamcProofs.Sim.F0.Narrow
