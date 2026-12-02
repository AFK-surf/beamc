import BeamcProofs.Opt.FullPassSound.Unbox
import BeamcProofs.Sim.BeamToSsa.DecodeBridge

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result beamc_core
open Frontend Spec FullMachine
open Sim.BeamToSsa
open Sim.BeamToSsa.FullTrace (compile)

private theorem localQuietOfStepEq {runtime : Runtime World}
    {target source : FullSsa.Program}
    (steps : FullSsa.step runtime target = FullSsa.step runtime source)
    (points : (ssaLocalPoint target : State World → Bool) = ssaLocalPoint source) :
    QuietRunRefines (ssaLocalStep runtime target) (ssaLocalStep runtime source) := by
  rw [ssaLocalStep_congr steps points]
  exact QuietRunRefines.refl _

private theorem fold_localQuiet (runtime : Runtime World) (program : FullSsa.Program) :
    QuietRunRefines (ssaLocalStep runtime (foldIntegers program)) (ssaLocalStep runtime program) :=
  localQuietOfStepEq (funext (foldIntegers_step runtime program))
    (ssaLocalPoint_map foldIntBlock (fun _ => rfl) (by intro block; cases block <;> rfl))

private theorem selfCopy_localQuiet (runtime : Runtime World) (program : FullSsa.Program) :
    QuietRunRefines (ssaLocalStep runtime (eliminateSelfCopies program)) (ssaLocalStep runtime program) :=
  localQuietOfStepEq (funext (eliminateSelfCopies_step runtime program))
    (ssaLocalPoint_map eliminateSelfCopy (fun _ => rfl) (by
      intro block
      unfold eliminateSelfCopy
      split
      · split <;> rfl
      · rfl))

private theorem tco_localQuiet (runtime : Runtime World) (program : FullSsa.Program) :
    QuietRunRefines (ssaLocalStep runtime (eliminateLocalTailCalls program)) (ssaLocalStep runtime program) :=
  localQuietOfStepEq (funext (eliminateLocalTailCalls_step runtime program))
    (ssaLocalPoint_map tcoBlock (fun _ => rfl) (by
      intro block
      unfold tcoBlock
      split <;> rfl))

private theorem forward_localQuiet (runtime : Runtime World) (program : FullSsa.Program) :
    QuietRunRefines (ssaLocalStep runtime (threadForwardBranches program)) (ssaLocalStep runtime program) := by
  intro pointId edges checks _ _ _ run
  exact threadForwardBranches_localQuietRun runtime program pointId edges checks run

private theorem unbox_localQuiet (runtime : Runtime World) (program : FullSsa.Program) :
    QuietRunRefines (ssaLocalStep runtime (unboxLiterals program)) (ssaLocalStep runtime program) :=
  localQuietOfStepEq (funext (unboxLiterals_step runtime program)) (unboxLiterals_localPoint program)

noncomputable def legacyProgramPasses : List ProgramPass :=
  [foldPass.toProgramPass (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fold_localQuiet (fun _ _ => by intro _ _ h; exact h),
    selfCopyPass.toProgramPass (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) selfCopy_localQuiet (fun _ _ => by intro _ _ h; exact h),
    localTailCallPass.toProgramPass (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) tco_localQuiet (fun _ _ => by intro _ _ h; exact h),
    forwardBranchPass.toProgramPass (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) forward_localQuiet (fun _ _ => by intro _ _ h; exact h),
    literalUnboxPass.toProgramPass (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) unbox_localQuiet (fun _ _ => by intro _ _ h; exact h)]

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

end BeamcProofs.Opt.FullPassSound
