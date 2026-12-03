import BeamcProofs.Opt.FullPassSound.Pipeline

namespace BeamcProofs.Opt.FullPassSound

open Spec FullSsa
open FullMachine

/-- Runtime conditions are supplied by the caller of a contracted pipeline.
The transformation itself and its linked output do not inspect the runtime. -/
abbrev ProgramPassContract := ∀ {World : Type}, Runtime World → Prop

structure ProgramPassUnder (contract : ProgramPassContract) where
  apply : Program → Program
  sound : ∀ {World : Type} (runtime : Runtime World) (source : Program),
    contract runtime → ProgramPipelineSound runtime source (apply source)

def ProgramPass.withContract (pass : ProgramPass) (contract : ProgramPassContract) :
    ProgramPassUnder contract :=
  ⟨pass.apply, fun runtime source _ => pass.sound runtime source⟩

/-- Promote a certificate for one linked input to a pure program pass. -/
noncomputable def ProgramPassUnder.forProgram {contract : ProgramPassContract} {source target : Program}
    (sound : ∀ {World : Type} (runtime : Runtime World), contract runtime →
      ProgramPipelineSound runtime source target) : ProgramPassUnder contract := by
  classical
  refine ⟨fun program => if program = source then target else program, ?_⟩
  intro World runtime program valid
  by_cases selected : program = source
  · subst program
    simpa only [ite_true] using sound runtime valid
  · simpa only [ite_eq_right selected] using ProgramPipelineSound.refl runtime program

theorem ProgramPassUnder.forProgram_apply {contract : ProgramPassContract} {source target : Program}
    (sound : ∀ {World : Type} (runtime : Runtime World), contract runtime →
      ProgramPipelineSound runtime source target) :
    (ProgramPassUnder.forProgram sound).apply source = target := by
  classical
  simp [ProgramPassUnder.forProgram]

theorem ProgramPipelineSound.ofSimulation {runtime : Runtime World} {source target : Program}
    (exports : ∀ call : ExportedCall, (call.entry target).isSome = (call.entry source).isSome)
    (signatures : funSignatures target.funs = funSignatures source.funs)
    (atoms : target.atomTable = source.atomTable)
    (simulate : source.RuntimeLinked runtime → StutteringSimulation (step runtime target) (step runtime source))
    (atEntry : ∀ (linked : source.RuntimeLinked runtime) (call : ExportedCall) (process : Process World)
      {t s : Point}, call.ValidFor source → call.entry target = some t → call.entry source = some s →
      (simulate linked).related (State.initial t process call.args) (State.initial s process call.args))
    (schedule : source.RuntimeLinked runtime → PreemptionCertificate (reachableLocalStep runtime source) →
      PreemptionCertificate (reachableLocalStep runtime target)) : ProgramPipelineSound runtime source target where
  exports := exports
  signatures := signatures
  atoms := atoms
  finite := by
    intro linked call process t s valid ht hs
    exact (simulate linked).finite (atEntry linked call process valid ht hs)
  infinite := by
    intro linked call process t s valid ht hs states events run
    exact (simulate linked).infinite (atEntry linked call process valid ht hs) run
  preemption linked certificate := ⟨schedule linked certificate⟩

def optimizeProgramsUnder {contract : ProgramPassContract} (passes : List (ProgramPassUnder contract))
    (source : Program) : Program :=
  passes.foldl (fun program pass => pass.apply program) source

theorem optimizeProgramsUnder_sound {contract : ProgramPassContract}
    (passes : List (ProgramPassUnder contract)) (runtime : Runtime World) (source : Program)
    (valid : contract runtime) :
    ProgramPipelineSound runtime source (optimizeProgramsUnder passes source) := by
  induction passes generalizing source with
  | nil => exact ProgramPipelineSound.refl runtime source
  | cons pass rest ih => exact (pass.sound runtime source valid).trans (ih (pass.apply source))

theorem optimizeProgramsUnder_lift (contract : ProgramPassContract) (passes : List ProgramPass)
    (source : Program) :
    optimizeProgramsUnder (passes.map (·.withContract contract)) source = optimizePrograms passes source := by
  induction passes generalizing source with
  | nil => rfl
  | cons pass rest ih => exact ih (pass.apply source)

end BeamcProofs.Opt.FullPassSound
