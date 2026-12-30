import BeamcProofs.Opt.FullPassSound.Dce.Closure
import BeamcProofs.Opt.FullPassSound.Dce.ParameterSweep
import BeamcProofs.Opt.FullPassSound.Shared.FunctionEdit

namespace BeamcProofs.Opt.FullPassSound.Dce

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine

/-- One actual DCE invocation at its original function-arena position. -/
structure DceExecution (input optimized : ssa.SsaProgram) (index : Usize) where
  original : ssa.SsaFunction
  updated : ssa.SsaFunction
  sourceAt : input.functions.val[index.val]? = some original
  run : opt.rewrite.dce original = ok updated
  output : optimized = { input with functions := input.functions.set index updated }
  selection : Selection original updated

theorem dce_execution {input : ssa.SsaProgram} {index : Usize}
    {original updated : ssa.SsaFunction} {entry : ssa.SsaBlock}
    (read : input.functions.val[index.val]? = some original)
    (entryAt : original.blocks.val[0]? = some entry)
    (run : opt.rewrite.dce original = ok updated) :
    Nonempty (DceExecution input { input with functions := input.functions.set index updated } index) := by
  obtain ⟨selection⟩ := production_selection entryAt run
  exact ⟨⟨original, updated, read, run, rfl, selection⟩⟩

noncomputable def DceExecution.edit {input optimized : ssa.SsaProgram} {index : Usize}
    (run : DceExecution input optimized index) : FunctionEdit input optimized index where
  original := run.original
  updated := run.updated
  sourceAt := run.sourceAt
  output := run.output
  header := by rw [run.selection.header]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  keep := run.selection.keep
  block_count := run.selection.block_count
  row_width := run.selection.row_width

theorem DceExecution.linked_closures {input optimized : ssa.SsaProgram} {index : Usize}
    (run : DceExecution input optimized index)
    (preserves : checkClosureDeclarations input optimized = true) :
    (Extracted.CoreToFullSsa.programLink (funIndex := none) optimized).funs =
      run.edit.pcLayout.closures (Extracted.CoreToFullSsa.programLink (funIndex := none) input).funs := by
  apply reference_closures_of_preserved_counts run.edit.pcLayout
    (fun _ _ found => run.edit.paired_functions found)
    (fun _ missing => run.edit.no_function_lookup missing) run.edit.linked_entry
  exact fun _ _ found named boxed => checked_closure_count preserves found named boxed

end BeamcProofs.Opt.FullPassSound.Dce
