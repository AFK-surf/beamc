import BeamcProofs.Opt.FullPassSound.Fold.PeepholeNonlocal
import BeamcProofs.Opt.FullPassSound.Gvn.ProgramPass
import BeamcProofs.Opt.FullPassSound.Licm.PrefixSimulation

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open Licm (BeforePairedStep simulateWithTargetPrefixes)

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final} {source target : Program} {external : Exports}
  {coordinates : PeepholeCoordinates run}

/-- At the last operation of a target chunk, the source may skip erased
instructions before matching that operation. The target can then run the
silent prefix of its next chunk. -/
structure PeepholeReplay (run : PeepholeExecution input output fi initial final)
    (runtime : Runtime World) (source target : Program) where
  ready : State World → State World → Prop
  continuing : ∀ {t s t' trace}, ready t s → step runtime target t = .next trace t' →
    ∃ n earlier s', 0 < n ∧ Segment (step runtime source) s n earlier s' ∧
      BeforePairedStep (step runtime target) ready (instructionCount run.updated.blocks.val) t' s' ∧
      eraseRuntimeEvents earlier = eraseRuntimeEvents trace
  finished : ∀ {t s trace final}, ready t s → step runtime target t = .done trace final →
    ∃ n earlier last s', Segment (step runtime source) s n earlier s' ∧
      step runtime source s' = .done last final ∧ eraseRuntimeEvents (earlier ++ last) = eraseRuntimeEvents trace
  suspended : ∀ {t s t' trace}, ready t s → step runtime target t = .blocked trace t' →
    ∃ n earlier last s' s'', Segment (step runtime source) s n earlier s' ∧
      step runtime source s' = .blocked last s'' ∧
      BeforePairedStep (step runtime target) ready (instructionCount run.updated.blocks.val) t' s'' ∧
      eraseRuntimeEvents (earlier ++ last) = eraseRuntimeEvents trace
  entry : ∀ (call : ExportedCall) (process : Process World) {t s : Point},
    call.ValidFor source → call.entry target = some t → call.entry source = some s →
    BeforePairedStep (step runtime target) ready (instructionCount run.updated.blocks.val)
      (State.initial t process call.args) (State.initial s process call.args)

noncomputable def PeepholeReplay.simulation {runtime : Runtime World}
    (replay : PeepholeReplay run runtime source target) :
    StutteringSimulation (step runtime target) (step runtime source) :=
  simulateWithTargetPrefixes replay.ready _ replay.continuing replay.finished replay.suspended

/-- Package the replay for the exact linked production result. -/
noncomputable def LinkedPeephole.programPass
    (linked : LinkedPeephole run coordinates source target external)
    (replay : ∀ {W : Type} (runtime : Runtime W), PeepholeReplay run runtime source target) : ProgramPass :=
  linkedProgramPass coordinates.layout linked.targetTranslation linked.reference_tables
    (fun runtime => (replay runtime).simulation) (fun runtime => (replay runtime).entry)

theorem LinkedPeephole.programPass_apply
    (linked : LinkedPeephole run coordinates source target external)
    (replay : ∀ {W : Type} (runtime : Runtime W), PeepholeReplay run runtime source target) :
    (linked.programPass replay).apply source = target :=
  linkedProgramPass_apply coordinates.layout linked.targetTranslation linked.reference_tables
    (fun runtime => (replay runtime).simulation) (fun runtime => (replay runtime).entry)

theorem production_peephole_program_pass
    (executed : opt.fold.peephole input fi initial = ok (output, final))
    (before : CoreToFullSsa.program input external = some source)
    (entries : ReferenceExternalEntries input external)
    (declarations : Dce.checkClosureDeclarations input output = true)
    (lowered : ∀ (run : PeepholeExecution input output fi initial final) (coordinates : PeepholeCoordinates run),
      ∃ target, CoreToFullSsa.program output (coordinates.layout.exports external) = some target)
    (replay : ∀ (run : PeepholeExecution input output fi initial final)
      (coordinates : PeepholeCoordinates run) (target : Program)
      (_linked : LinkedPeephole run coordinates source target external) {W : Type} (runtime : Runtime W),
      PeepholeReplay run runtime source target) :
    ∃ (exports : Exports) (target : Program) (pass : ProgramPass),
      ReferenceExternalEntries output exports ∧ CoreToFullSsa.program output exports = some target ∧
      pass.apply source = target := by
  obtain ⟨run⟩ := peephole_execution executed
  obtain ⟨coordinates⟩ := run.coordinates
  obtain ⟨target, after⟩ := lowered run coordinates
  obtain ⟨linked⟩ := linked_peephole coordinates before after entries declarations
  exact ⟨coordinates.layout.exports external, target, linked.programPass (replay run coordinates target linked),
    linked.external_relocation, after, linked.programPass_apply (replay run coordinates target linked)⟩

end BeamcProofs.Opt.FullPassSound.Fold
