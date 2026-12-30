import BeamcProofs.Opt.FullPassSound.All12.ProductionStage
import BeamcProofs.Sim.BeamToSsa.DecodeBridge

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result beamc_core
open Frontend Spec FullMachine
open Sim.BeamToSsa
open Sim.BeamToSsa.FullTrace (compile)

def decodeToProgramPipeline (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) :
    Result (core.result.Result (Option FullSsa.Program) CompileError) := do
  let decoded ← decodeToFullSsa link bytes
  match decoded with
  | .Err error => ok (.Err error)
  | .Ok source => ok (.Ok (source.map (optimizePrograms passes)))

structure ByteProgramPipelineSound (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (source : FullBeam.Program) (target : FullSsa.Program) : Prop where
  exports : ∀ call : ExportedCall,
    (call.entry target).isSome = (call.entry (compile source)).isSome
  signatures : funSignatures target.funs = funSignatures (compile source).funs
  atoms : target.atomTable = (compile source).atomTable
  finite : (compile source).RuntimeLinked runtime → ∀ (call : ExportedCall) (process : Process World) {t s : Point},
    call.ValidFor (compile source) →
    call.entry target = some t → call.entry (compile source) = some s →
    ObservableTraceRefines (executionTraces runtime target (State.initial t process call.args))
      (byteTraces link bytes runtime (State.initial s process call.args))
  infinite : (compile source).RuntimeLinked runtime → ∀ (call : ExportedCall) (process : Process World) {t s : Point},
    call.ValidFor (compile source) →
    call.entry target = some t → call.entry (compile source) = some s →
    ∀ states events, InfiniteRun (FullSsa.step runtime target)
        (State.initial t process call.args) states events →
      ∃ sourceStates sourceEvents,
        byteInfinite link bytes runtime (State.initial s process call.args) sourceStates sourceEvents ∧
        ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix events visible
  preemption : (compile source).RuntimeLinked runtime → PreemptionCertificate (beamLocalStep runtime source) →
    Nonempty (PreemptionCertificate (reachableLocalStep runtime target))

/-- Combine the byte semantics with a certificate for this particular target
program. The optimizer can supply the certificate after linking its output. -/
theorem ByteProgramPipelineSound.ofProgramPipeline {link bytes} {runtime : Runtime World}
    {source : FullBeam.Program} {target : FullSsa.Program}
    (byteProgram : ByteProgram link bytes source)
    (sound : ProgramPipelineSound runtime (compile source) target) :
    ByteProgramPipelineSound link bytes runtime source target := by
  refine ⟨sound.exports, sound.signatures, sound.atoms, ?_, ?_, ?_⟩
  · intro linked call process t s valid ht hs
    let initial := State.initial s process call.args
    have decoded : TraceRefines (executionTraces runtime (compile source) initial)
        (byteTraces link bytes runtime initial) := by
      intro trace run
      exact ⟨source, byteProgram, FullTrace.trace_refines runtime source initial trace run⟩
    exact TraceRefines.trans (sound.finite linked call process valid ht hs)
      (ObservableTraceRefines.of_traceRefines decoded)
  · intro linked call process t s valid ht hs states events execution
    obtain ⟨sourceStates, sourceEvents, replay, prefixes⟩ :=
      sound.infinite linked call process valid ht hs states events execution
    have original := (FullTrace.infinite_execution_simulates runtime source _
      sourceStates sourceEvents).mp replay
    exact ⟨sourceStates, sourceEvents, ⟨source, byteProgram, original⟩, prefixes⟩
  · intro linked cert
    rw [← compile_localStep runtime source] at cert
    exact sound.preemption linked (cert.restrict (ProgramReachable runtime (compile source)))

theorem beam_bytes_to_program_pipeline_refines (passes : List ProgramPass) (link : Linkage)
    (bytes : Slice U8) (runtime : Runtime World) (m : beam.BeamModule)
    (decoded : beam.decode_module bytes = ok (.Ok m)) (supported : Representable link m) :
    ∃ source, ByteProgram link bytes source ∧
      decodeToProgramPipeline passes link bytes =
        ok (.Ok (some (optimizePrograms passes (compile source)))) ∧
      ByteProgramPipelineSound link bytes runtime source (optimizePrograms passes (compile source)) := by
  obtain ⟨source, hbytes, decodeSsa, _⟩ :=
    beam_bytes_to_full_ssa_refines link bytes runtime m decoded supported
  have sound := optimizePrograms_sound passes runtime (compile source)
  refine ⟨source, hbytes, ?_, .ofProgramPipeline hbytes sound⟩
  simp only [decodeToProgramPipeline, decodeSsa, bind_ok, Option.map_some]


theorem decodeToProgramPipeline_of_first (pass : ProgramPass) (passes : List ProgramPass)
    (link : Linkage) (bytes : Slice U8) {source target : FullSsa.Program}
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source)))
    (transformed : pass.apply source = target) :
    decodeToProgramPipeline (pass :: passes) link bytes =
      ok (.Ok (some (optimizePrograms passes target))) := by
  simp only [decodeToProgramPipeline, decodedSource, bind_ok, Option.map_some,
    optimizePrograms, List.foldl_cons, transformed]

def decodeToProgramPipelineUnder {contract : ProgramPassContract} (passes : List (ProgramPassUnder contract))
    (link : Linkage) (bytes : Slice U8) : Result (core.result.Result (Option FullSsa.Program) CompileError) := do
  let decoded ← decodeToFullSsa link bytes
  match decoded with
  | .Err error => ok (.Err error)
  | .Ok source => ok (.Ok (source.map (optimizeProgramsUnder passes)))

theorem ProductionPipeline.decode {contract : ProgramPassContract}
    {source target : FullSsa.Program} (pipeline : ProductionPipeline contract source target)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source))) :
    decodeToProgramPipelineUnder (pipeline.toProgramPassUnder :: passes.map (·.withContract contract)) link bytes =
      ok (.Ok (some (optimizePrograms passes target))) := by
  have combined :
      optimizeProgramsUnder (pipeline.toProgramPassUnder :: passes.map (·.withContract contract)) source =
        optimizePrograms passes target := by
    simp only [optimizeProgramsUnder, List.foldl_cons, pipeline.toProgramPassUnder_apply]
    exact optimizeProgramsUnder_lift contract passes target
  simp only [decodeToProgramPipelineUnder, decodedSource, bind_ok, Option.map_some, combined]

/-- End-to-end byte-to-SSA soundness for any sequentially composed
`ProductionPipeline` (combining GVN, LICM, Fold, Peephole, DCE, and any
extracted production pass stages) followed by trailing certified passes. -/
theorem beam_bytes_to_production_pipeline {contract : ProgramPassContract}
    {source target : FullSsa.Program} (pipeline : ProductionPipeline contract source target)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (validRuntime : contract runtime)
    (m : beam.BeamModule) (decoded : beam.decode_module bytes = ok (.Ok m))
    (supported : Representable link m)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source))) :
    ∃ original, ByteProgram link bytes original ∧
      decodeToProgramPipelineUnder
          (pipeline.toProgramPassUnder :: passes.map (·.withContract contract)) link bytes =
        ok (.Ok (some (optimizePrograms passes target))) ∧
      ByteProgramPipelineSound link bytes runtime original (optimizePrograms passes target) := by
  obtain ⟨original, originates, found, _⟩ :=
    beam_bytes_to_full_ssa_refines link bytes runtime m decoded supported
  have equal := Option.some.inj (core.result.Result.Ok.inj (Result.ok_injective (found.symm.trans decodedSource)))
  have sound := pipeline.sound runtime validRuntime
  exact ⟨original, originates, pipeline.decode passes link bytes decodedSource,
    .ofProgramPipeline originates (equal.symm ▸ sound.trans (optimizePrograms_sound passes runtime target))⟩

end BeamcProofs.Opt.FullPassSound
