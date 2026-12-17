import BeamcProofs.Opt.FullPassSound.Dce.WholeExecution
import BeamcProofs.Opt.FullPassSound.Gvn.ProgramPass

namespace BeamcProofs.Opt.FullPassSound.Dce

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Extracted
open Gvn (ReferenceEditCode ReferenceExternalEntries linked_reference_function)

variable {input optimized : ssa.SsaProgram} {index : Usize}
  {run : DceExecution input optimized index} {source target : Program} {external : Exports}

/-- The whole-program pass for one real extracted DCE invocation. The
activation argument is the actual pair of linked code slices. -/
noncomputable def programPass (domain : DceInputDomain run source)
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : CoreToFullSsa.program (funIndex := none) optimized (run.edit.pcLayout.exports external) = some target)
    (entries : ReferenceExternalEntries input external)
    (code : ReferenceEditCode run.edit source target) : ProgramPass :=
  (run.reference domain external before after entries).programPass (fun _ => replay code)

theorem programPass_apply (domain : DceInputDomain run source)
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : CoreToFullSsa.program (funIndex := none) optimized (run.edit.pcLayout.exports external) = some target)
    (entries : ReferenceExternalEntries input external)
    (code : ReferenceEditCode run.edit source target) :
    (programPass domain before after entries code).apply source = target :=
  (run.reference domain external before after entries).programPass_apply (fun _ => replay code)

/-- The linked program certified here lowers the exact arena replacement
returned by `opt.rewrite.dce`. Its certificate composes via `ProgramPass`. -/
theorem production_dce_program_pass {original updated : ssa.SsaFunction}
    (read : input.functions.val[index.val]? = some original)
    (executed : opt.rewrite.dce original = .ok updated)
    (stored : optimized = { input with functions := input.functions.set index updated })
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (entries : ReferenceExternalEntries input external)
    (domain : ∀ run : DceExecution input optimized index, DceInputDomain run source) :
    ∃ (run : DceExecution input optimized index) (target : Program) (pass : ProgramPass),
      CoreToFullSsa.program (funIndex := none) optimized (run.edit.pcLayout.exports external) = some target ∧
      pass.apply source = target := by
  obtain ⟨_, code, _, _⟩ := linked_reference_function before (List.mem_of_getElem? read)
  have entryAt := code.entryRead
  rw [List.head?_eq_getElem?] at entryAt
  cases stored
  obtain ⟨run⟩ := dce_execution read entryAt executed
  have contract := domain run
  obtain ⟨target, lowered⟩ := run.reference_lowering before contract.blocksFit contract.declarations
  obtain ⟨code⟩ := run.selected_code before lowered
  exact ⟨run, target, programPass contract before lowered entries code, lowered,
    programPass_apply contract before lowered entries code⟩

end BeamcProofs.Opt.FullPassSound.Dce
