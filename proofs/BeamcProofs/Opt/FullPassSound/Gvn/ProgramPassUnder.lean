import BeamcProofs.Opt.FullPassSound.Gvn.WholeExecution
import BeamcProofs.Opt.FullPassSound.ProgramPassUnder

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted

variable {input optimized : ssa.SsaProgram} {index : Usize} {source target : Program}

/-- Link a simulation on the reference program under its explicit runtime
contract, preserving the original export identities and scheduler guarantee. -/
theorem linkedProgramSoundUnder {external : Exports} (layout : PcLayout)
    (translation : CoreToFullSsa.program (funIndex := none) optimized external = some target)
    (tables : target.exports = layout.exports source.exports ∧
      target.funs = layout.closures source.funs ∧ target.atomTable = source.atomTable)
    {runtime : Runtime World}
    (simulate : StutteringSimulation (step runtime target) (step runtime source))
    (atEntry : ∀ (call : ExportedCall) (process : Process World) {t s : Point},
      call.ValidFor source → call.entry target = some t → call.entry source = some s →
      simulate.related (State.initial t process call.args) (State.initial s process call.args)) :
    ProgramPipelineSound runtime source target := by
  refine ProgramPipelineSound.ofSimulation ?_ ?_ tables.2.2 (fun _ => simulate)
    (fun _ => atEntry) (fun _ _ => reference_preemption translation runtime)
  · intro call
    rw [layout.exportedCall_entry call tables.1]
    cases call.entry source <;> rfl
  · rw [tables.2.1]
    exact layout.closure_signatures source.funs

theorem LinkedReference.soundUnder {edit : FunctionEdit input optimized index}
    (linked : LinkedReference edit source target) {runtime : Runtime World}
    (replay : ReferenceReplay linked runtime) : ProgramPipelineSound runtime source target :=
  linkedProgramSoundUnder edit.pcLayout linked.targetTranslation
    (edit.reference_tables linked.closureRelocation linked.sourceTranslation linked.targetTranslation)
    (linked.simulationOfReplay replay) (by
      intro call process t s valid targetEntry sourceEntry
      simpa only [LinkedReference.simulationOfReplay] using
        linked.initial (runtime := runtime) call process valid sourceEntry targetEntry)

end BeamcProofs.Opt.FullPassSound.Gvn
