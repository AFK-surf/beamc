import BeamcProofs.Opt.Extracted.FactCleanup

namespace BeamcProofs.Opt.Extracted.FactSoundness

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcCore.Opt.FactsCheckProofs (BlockOK CallsOK Exec calls_of_block getP valsOf)
open BeamcCore.Opt.InterfProofs (bmem)
open BeamcProofs.Ssa (cast_usize)
open FactReadScope (IndexBounds read_claim)

/-- If the production structural and fact checks succeed, the returned facts
satisfy the call obligations of every executable block in a live function.
Accepted functions also satisfy instruction, edge and terminator checks
using their actual definition sites. -/
theorem check_sound {p : ssa.SsaProgram} {w : Slice witness.FuncFactsWitness}
    {facts : opt.facts.Facts} (bounds : IndexBounds p)
    (wellFormed : opt.wf.check_program p = ok (.Ok ()))
    (checked : opt.facts.check p w = ok facts) :
    ∃ run : opt.facts.CheckRun, CheckerRun p w run facts ∧
      ∀ (id : U32) (row : Usize) f blk, bmem run.live id.val = true →
        p.functions.val[id.val]? = some f → f.blocks.val[row.val]? = some blk →
        Exec facts id.val row.val →
        CallsOK p id.val blk facts ∧
          (bmem facts.accepted id.val = true → ∃ defs, opt.cfg.def_sites f = ok defs ∧
            BlockOK p id.val blk defs.deref facts) := by
  obtain ⟨run, execution, certified, definitionRows, defaults, executableRows, sameAccepted, sameExec,
    sameRets, weak, preserved⟩ := before_cleanup bounds.functions checked
  refine ⟨run, execution, fun id row f blk live found atBlock executable => ?_⟩
  let fi := UScalar.cast .Usize id
  have funIndex : fi.val = id.val := cast_usize _
  have funAt : p.functions.val[fi.val]? = some f := by rwa [funIndex]
  obtain ⟨defs, stored, actual, storedFn, blocks⟩ := certified id live
  rw [cast_usize, found] at storedFn
  cases (Option.some.inj storedFn).symm
  have exec : Exec run.facts id.val row.val := by simpa only [Exec, sameExec] using executable
  obtain ⟨inside, atIndex⟩ := List.getElem?_eq_some_iff.mp atBlock
  have checkedBlock := blocks row.val inside (by simpa only [cast_usize] using exec)
  rw [cast_usize, atIndex] at checkedBlock
  by_cases accepted : bmem run.facts.accepted id.val = true
  · obtain ⟨actualDefs, storedDefs, exactDef⟩ :=
      definitionRows fi f (List.getElem?_eq_some_iff.mp funAt).1 funAt
    rw [funIndex, stored] at storedDefs
    cases (Option.some.inj storedDefs).symm
    have execRow := executableRows id.val f (List.getElem?_eq_some_iff.mp found).1 found accepted
    have scope : FactReadScope.Reads f defs.deref run.facts id.val := by
      have scope := FactReadScope.checked_reads bounds wellFormed funAt
        (by simpa only [funIndex] using stored) exactDef (by simpa only [funIndex] using execRow)
      simpa only [funIndex] using scope
    have kept (v : ssa.ValId) (definition : FactValidation.ExecutableDefinition run.facts id.val defs.deref v.val) :
        getP (valsOf facts id.val) v = getP (valsOf run.facts id.val) v := by
      rw [read_claim, read_claim, preserved _ _ _ stored definition]
    have sound := FactCleanup.block_after sameAccepted sameRets weak scope kept found atBlock exec
      (checkedBlock.2 accepted)
    exact ⟨calls_of_block p id.val blk defs.deref facts sound, fun _ => ⟨defs, exactDef, sound⟩⟩
  · have rejected : bmem run.facts.accepted id.val = false := Bool.eq_false_of_not_eq_true accepted
    refine ⟨FactCleanup.rejected_calls_after sameAccepted weak defaults rejected checkedBlock.1, fun marked => ?_⟩
    exact False.elim (accepted (sameAccepted ▸ marked))

end BeamcProofs.Opt.Extracted.FactSoundness
