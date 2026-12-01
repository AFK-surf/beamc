import BeamcProofs.Opt.FullPassSound.Unbox
import BeamcProofs.Sim.BeamToSsa.DecodeBridge

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result beamc_core
open Frontend Spec FullMachine
open Sim.BeamToSsa
open Sim.BeamToSsa.FullTrace (compile step_simulates)

def legacyProgramPasses : List ProgramPass :=
  [foldPass.toProgramPass (fun _ => rfl),
    selfCopyPass.toProgramPass (fun _ => rfl),
    localTailCallPass.toProgramPass (fun _ => rfl),
    forwardBranchPass.toProgramPass (fun _ => rfl),
    literalUnboxPass.toProgramPass (fun _ => rfl)]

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
  finite : ∀ (call : ExportedCall) (process : Process World) {t s : Point},
    call.entry target = some t → call.entry (compile source) = some s →
    ObservableTraceRefines (executionTraces runtime target (State.initial t process call.args))
      (byteTraces link bytes runtime (State.initial s process call.args))
  infinite : ∀ (call : ExportedCall) (process : Process World) {t s : Point},
    call.entry target = some t → call.entry (compile source) = some s →
    ∀ states events, InfiniteRun (FullSsa.step runtime target)
        (State.initial t process call.args) states events →
      ∃ sourceStates sourceEvents,
        byteInfinite link bytes runtime (State.initial s process call.args) sourceStates sourceEvents ∧
        ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix events visible
  preemption : PreemptionCertificate (FullBeam.step runtime source) →
    Nonempty (PreemptionCertificate (FullSsa.step runtime target))

theorem beam_bytes_to_program_pipeline_refines (passes : List ProgramPass) (link : Linkage)
    (bytes : Slice U8) (runtime : Runtime World) (m : beam.BeamModule)
    (decoded : beam.decode_module bytes = ok (.Ok m)) (supported : Representable link m) :
    ∃ source, ByteProgram link bytes source ∧
      decodeToProgramPipeline passes link bytes =
        ok (.Ok (some (optimizePrograms passes (compile source)))) ∧
      ByteProgramPipelineSound link bytes runtime source (optimizePrograms passes (compile source)) := by
  obtain ⟨source, hbytes, decodeSsa, frontend⟩ :=
    beam_bytes_to_full_ssa_refines link bytes runtime m decoded supported
  have sound := optimizePrograms_sound passes runtime (compile source)
  refine ⟨source, hbytes, ?_, ⟨sound.exports, ?_, ?_, ?_⟩⟩
  · simp only [decodeToProgramPipeline, decodeSsa, bind_ok, Option.map_some]
  · intro call process t s ht hs
    exact TraceRefines.trans (sound.finite call process ht hs)
      (ObservableTraceRefines.of_traceRefines (frontend.finite _))
  · intro call process t s ht hs states events execution
    obtain ⟨sourceStates, sourceEvents, sourceExecution, prefixes⟩ :=
      sound.infinite call process ht hs states events execution
    exact ⟨sourceStates, sourceEvents, (frontend.infinite _ _ _).mp sourceExecution, prefixes⟩
  · intro cert
    have same : FullSsa.step runtime (compile source) = FullBeam.step runtime source :=
      funext (step_simulates runtime source)
    rw [← same] at cert
    exact sound.preemption cert

end BeamcProofs.Opt.FullPassSound
