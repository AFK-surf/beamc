import BeamcProofs.Opt.FullPassSound.All12.Decode
import BeamcProofs.Opt.FullPassSound.All12.ExtractedStages
import BeamcProofs.Opt.FullPassSound.Gvn.PreemptionCounterexample
import BeamcProofs.Sim.EndToEnd.FullTrace

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result beamc_core
open Frontend Spec FullMachine
open Sim (EventABI EventReductionRun EventState RedsBackend redsNat)
open Sim.BeamToSsa (byteTraces byteInfinite decodeToFullSsa)
open Sim.BeamToSsa.FullTrace (compile)
open Sim.EndToEnd (TraceSelection SelectedTrace selected_backend_trace)

private theorem ByteProgramPipelineSound.sourceExport
    {link bytes} {runtime : Runtime World} {source : FullBeam.Program} {target : FullSsa.Program}
    (sound : ByteProgramPipelineSound link bytes runtime source target)
    (call : ExportedCall) (linked : target.RuntimeLinked runtime) (valid : call.ValidFor target)
    {targetEntry : Point} (entry : call.entry target = some targetEntry) :
    ∃ sourceEntry, call.entry (compile source) = some sourceEntry ∧
      (compile source).RuntimeLinked runtime ∧ call.ValidFor (compile source) := by
  have sameEntry := sound.exports call
  rw [entry] at sameEntry
  have linkedSource : (compile source).RuntimeLinked runtime :=
    FullSsa.Program.runtimeLinked_of_atoms sound.atoms.symm linked
  have validSource : call.ValidFor (compile source) := by
    simpa only [ExportedCall.ValidFor, sound.signatures] using valid
  cases lookup : call.entry (compile source) with
  | none => simp [lookup] at sameEntry
  | some point => exact ⟨point, rfl, linkedSource, validSource⟩

/-- Native traces at selected instruction-group boundaries refine the
input bytes through the optimized program. Both entries resolve the
same exported call in their respective layout. -/
theorem ByteProgramPipelineSound.selected_native_finite
    {link bytes} {runtime : Runtime World} {source : FullBeam.Program} {target : FullSsa.Program}
    (sound : ByteProgramPipelineSound link bytes runtime source target)
    {isa : Mach.LTS} {abi : EventABI isa.St World} {reds : RedsBackend isa.St} {costs layout}
    (selected : TraceSelection isa abi runtime reds costs
      (Sim.SsaToMach.FullTrace.step runtime target layout))
    (call : ExportedCall) (process : Process World)
    (linked : target.RuntimeLinked runtime) (valid : call.ValidFor target)
    {targetEntry : Point} (entry : call.entry target = some targetEntry)
    {native} (initial : selected.represents (State.initial targetEntry process call.args) native) :
    ∃ sourceEntry, call.entry (compile source) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces link bytes runtime (State.initial sourceEntry process call.args)) := by
  obtain ⟨sourceEntry, original, linkedSource, validSource⟩ :=
    sound.sourceExport call linked valid entry
  have nativeToSsa :=
    ObservableTraceRefines.of_externalTraceRefines (selected_backend_trace selected initial)
  exact ⟨sourceEntry, original,
    TraceRefines.trans nativeToSsa (sound.finite linkedSource call process validSource entry original)⟩

/-- The optimized SSA and the native code each carry a bound for their
own scheduling steps. The native bound uses that ISA's counter and costs. -/
theorem ByteProgramPipelineSound.selected_native_finite_bounded
    {link bytes} {runtime : Runtime World} {source : FullBeam.Program} {target : FullSsa.Program}
    (sound : ByteProgramPipelineSound link bytes runtime source target)
    {isa : Mach.LTS} {abi : EventABI isa.St World} {reds : RedsBackend isa.St} {costs layout}
    (selected : TraceSelection isa abi runtime reds costs
      (Sim.SsaToMach.FullTrace.step runtime target layout))
    (call : ExportedCall) (process : Process World)
    (linked : target.RuntimeLinked runtime) (valid : call.ValidFor target)
    {targetEntry : Point} (entry : call.entry target = some targetEntry)
    {native} (initial : selected.represents (State.initial targetEntry process call.args) native)
    (sourceCert : PreemptionCertificate (beamLocalStep runtime source))
    (positive : ∀ pc cost, costs pc = some cost → 1 ≤ cost) {R}
    (nativeCert : Mach.ReductionCertificate (reds.machine costs) R) :
    (∃ sourceEntry, call.entry (compile source) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces link bytes runtime (State.initial sourceEntry process call.args))) ∧
      Nonempty (PreemptionCertificate (reachableLocalStep runtime target)) ∧
      ∀ n before trace after, EventReductionRun reds costs n before trace after →
        Event.evYield ∉ trace → n ≤ redsNat (reds.counter before) * (R + 1) + R :=
  ⟨sound.selected_native_finite selected call process linked valid entry initial,
    sound.preemption (FullSsa.Program.runtimeLinked_of_atoms sound.atoms.symm linked) sourceCert,
    fun _ _ _ _ run noYield => run.bounded noYield positive nativeCert⟩

private theorem selected_infinite_run
    {runtime : Runtime World} {target : FullSsa.Program}
    {isa : Mach.LTS} {abi : EventABI isa.St World} {reds : RedsBackend isa.St} {costs layout}
    (selected : TraceSelection isa abi runtime reds costs
      (Sim.SsaToMach.FullTrace.step runtime target layout))
    {start : State World} {native} (initial : selected.represents start native)
    (nativeStates : Nat → EventState isa.St World) (nativeEvents : Nat → Trace)
    (starts : nativeStates 0 = native)
    (groups : ∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) :
    ∃ states events, InfiniteRun (FullSsa.step runtime target) start states events ∧
      ∀ visible, VisiblePrefix events visible ↔ VisiblePrefix nativeEvents visible := by
  let advance := fun (state : State World) =>
    match FullSsa.step runtime target state with
    | .next _ after => after
    | _ => state
  let states : Nat → State World := Nat.rec start (fun _ prior => advance prior)
  let events := fun n =>
    match FullSsa.step runtime target (states n) with
    | .next trace _ => trace
    | _ => []
  have aligned (n : Nat) : selected.represents (states n) (nativeStates n) := by
    induction n with
    | zero =>
      change selected.represents start (nativeStates 0)
      rw [starts]
      exact initial
    | succ n ih =>
      obtain ⟨after, trace, lowered, represents, _⟩ := selected.step _ _ _ _ ih (groups n)
      have takes := (Sim.SsaToMach.FullTrace.step_correct runtime target layout (states n)).symm.trans lowered
      change selected.represents (advance (states n)) (nativeStates (n + 1))
      simpa only [advance, takes] using represents
  have matchesStep (n : Nat) :
      FullSsa.step runtime target (states n) = .next (events n) (states (n + 1)) ∧
        eraseYields (events n) = eraseYields (nativeEvents n) := by
    obtain ⟨after, trace, lowered, _, observed⟩ := selected.step _ _ _ _ (aligned n) (groups n)
    have takes := (Sim.SsaToMach.FullTrace.step_correct runtime target layout (states n)).symm.trans lowered
    change FullSsa.step runtime target (states n) = .next (events n) (advance (states n)) ∧ _
    simp only [advance, events, takes, observed, true_and]
  refine ⟨states, events, ⟨rfl, fun n => (matchesStep n).1⟩, ?_⟩
  have prefixAgreement (n : Nat) :
      eraseRuntimeEvents (accumulated events n) = eraseRuntimeEvents (accumulated nativeEvents n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have agrees : eraseRuntimeEvents (events n) = eraseRuntimeEvents (nativeEvents n) := by
        rw [← eraseRuntimeEvents_eraseYields (events n), ← eraseRuntimeEvents_eraseYields (nativeEvents n),
          (matchesStep n).2]
      simp only [accumulated, eraseRuntimeEvents_append, ih, agrees]
  intro visible
  constructor
  · rintro ⟨n, suffix, prefixEq⟩
    exact ⟨n, suffix, (prefixAgreement n).symm.trans prefixEq⟩
  · rintro ⟨n, suffix, prefixEq⟩
    exact ⟨n, suffix, (prefixAgreement n).trans prefixEq⟩

/-- Every infinite sequence of selected groups replays into actual
continuing BEAM steps with the same visible prefixes. -/
theorem ByteProgramPipelineSound.selected_native_infinite
    {link bytes} {runtime : Runtime World} {source : FullBeam.Program} {target : FullSsa.Program}
    (sound : ByteProgramPipelineSound link bytes runtime source target)
    {isa : Mach.LTS} {abi : EventABI isa.St World} {reds : RedsBackend isa.St} {costs layout}
    (selected : TraceSelection isa abi runtime reds costs
      (Sim.SsaToMach.FullTrace.step runtime target layout))
    (call : ExportedCall) (process : Process World)
    (linked : target.RuntimeLinked runtime) (valid : call.ValidFor target)
    {targetEntry : Point} (entry : call.entry target = some targetEntry)
    {native} (initial : selected.represents (State.initial targetEntry process call.args) native)
    (nativeStates : Nat → EventState isa.St World) (nativeEvents : Nat → Trace)
    (starts : nativeStates 0 = native)
    (groups : ∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) :
    ∃ sourceEntry sourceStates sourceEvents, call.entry (compile source) = some sourceEntry ∧
      byteInfinite link bytes runtime (State.initial sourceEntry process call.args) sourceStates sourceEvents ∧
      ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible := by
  obtain ⟨sourceEntry, original, linkedSource, validSource⟩ :=
    sound.sourceExport call linked valid entry
  obtain ⟨states, events, run, nativePrefixes⟩ :=
    selected_infinite_run selected initial nativeStates nativeEvents starts groups
  obtain ⟨sourceStates, sourceEvents, run, sourcePrefixes⟩ :=
    sound.infinite linkedSource call process validSource entry original states events run
  exact ⟨sourceEntry, sourceStates, sourceEvents, original, run,
    fun visible => (sourcePrefixes visible).trans (nativePrefixes visible)⟩

/-- One exported call supplies the source entry for finite traces, infinite
executions, and the two scheduling bounds of the linked optimizer output. -/
theorem ByteProgramPipelineSound.selected_native_refines
    {link bytes} {runtime : Runtime World} {source : FullBeam.Program} {target : FullSsa.Program}
    (sound : ByteProgramPipelineSound link bytes runtime source target)
    {isa : Mach.LTS} {abi : EventABI isa.St World} {reds : RedsBackend isa.St} {costs layout}
    (selected : TraceSelection isa abi runtime reds costs
      (Sim.SsaToMach.FullTrace.step runtime target layout))
    (call : ExportedCall) (process : Process World)
    (linked : target.RuntimeLinked runtime) (valid : call.ValidFor target)
    {targetEntry : Point} (entry : call.entry target = some targetEntry)
    {native} (initial : selected.represents (State.initial targetEntry process call.args) native) :
    ∃ sourceEntry, call.entry (compile source) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces link bytes runtime (State.initial sourceEntry process call.args)) ∧
      (∀ (nativeStates : Nat → EventState isa.St World) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite link bytes runtime (State.initial sourceEntry process call.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep runtime source) →
        Nonempty (PreemptionCertificate (reachableLocalStep runtime target))) ∧
      (∀ R, (∀ pc cost, costs pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate (reds.machine costs) R →
        ∀ n before trace after, EventReductionRun reds costs n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (reds.counter before) * (R + 1) + R) := by
  obtain ⟨sourceEntry, starts, refines⟩ :=
    sound.selected_native_finite selected call process linked valid entry initial
  refine ⟨sourceEntry, starts, refines, ?_, ?_, ?_⟩
  · intro nativeStates nativeEvents atStart groups
    obtain ⟨original, sourceStates, sourceEvents, originalEntry, runs, prefixes⟩ :=
      sound.selected_native_infinite selected call process linked valid entry initial
        nativeStates nativeEvents atStart groups
    have samePoint := Option.some.inj (originalEntry.symm.trans starts)
    exact ⟨sourceStates, sourceEvents, samePoint ▸ runs, prefixes⟩
  · exact sound.preemption (FullSsa.Program.runtimeLinked_of_atoms sound.atoms.symm linked)
  · intro R positive nativeCert n before trace after run noYield
    exact run.bounded noYield positive nativeCert

/-- Connect an extracted byte decode and the selected optimized output
to the backend relation used by both native architectures. The chosen
source export is shared by the finite and infinite replay guarantees. -/
theorem beam_bytes_to_selected_native_refines
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (beamModule : beam.BeamModule) (decoded : beam.decode_module bytes = ok (.Ok beamModule))
    (supported : Representable link beamModule) {target : FullSsa.Program}
    (optimized : decodeToProgramPipeline passes link bytes = ok (.Ok (some target)))
    {isa : Mach.LTS} {abi : EventABI isa.St World} {reds : RedsBackend isa.St} {costs layout}
    (selected : TraceSelection isa abi runtime reds costs
      (Sim.SsaToMach.FullTrace.step runtime target layout))
    (call : ExportedCall) (process : Process World)
    (linked : target.RuntimeLinked runtime) (valid : call.ValidFor target)
    {targetEntry : Point} (entry : call.entry target = some targetEntry)
    {native} (initial : selected.represents (State.initial targetEntry process call.args) native) :
    ∃ source sourceEntry, Sim.BeamToSsa.ByteProgram link bytes source ∧
      call.entry (compile source) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces link bytes runtime (State.initial sourceEntry process call.args)) ∧
      (∀ (nativeStates : Nat → EventState isa.St World) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite link bytes runtime (State.initial sourceEntry process call.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep runtime source) →
        Nonempty (PreemptionCertificate (reachableLocalStep runtime target))) ∧
      (∀ R, (∀ pc cost, costs pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate (reds.machine costs) R →
        ∀ n before trace after, EventReductionRun reds costs n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (reds.counter before) * (R + 1) + R) := by
  obtain ⟨source, byteProgram, fromBytes, sound⟩ :=
    beam_bytes_to_program_pipeline_refines passes link bytes runtime beamModule decoded supported
  have same := Result.ok_injective (fromBytes.symm.trans optimized)
  have targetEq := Option.some.inj (core.result.Result.Ok.inj same)
  subst target
  obtain ⟨sourceEntry, replay⟩ :=
    sound.selected_native_refines selected call process linked valid entry initial
  exact ⟨source, sourceEntry, byteProgram, replay⟩


/-- Select native code following the linked production GVN result and
the remaining certified passes, preserving the byte-level specification. -/
theorem beam_bytes_after_production_gvn_to_native
    {input optimized : BeamcCore.Opt.ssa.SsaProgram} {index : Usize} {removed : U32}
    {run : Gvn.GvnExecution input optimized index removed} {source target : FullSsa.Program}
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (beamModule : beam.BeamModule) (decoded : beam.decode_module bytes = ok (.Ok beamModule))
    (supported : Representable link beamModule)
    (reference : Gvn.LinkedGvn run source target) (domain : Gvn.GvnInputDomain run)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source)))
    {isa : Mach.LTS} {abi : EventABI isa.St World} {reds : RedsBackend isa.St} {costs layout}
    (selected : TraceSelection isa abi runtime reds costs
      (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes target) layout))
    (call : ExportedCall) (process : Process World)
    (linked : (optimizePrograms passes target).RuntimeLinked runtime)
    (valid : call.ValidFor (optimizePrograms passes target))
    {targetEntry : Point} (entry : call.entry (optimizePrograms passes target) = some targetEntry)
    {native} (initial : selected.represents (State.initial targetEntry process call.args) native) :
    ∃ original sourceEntry, Sim.BeamToSsa.ByteProgram link bytes original ∧
      call.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces link bytes runtime (State.initial sourceEntry process call.args)) ∧
      (∀ (nativeStates : Nat → EventState isa.St World) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite link bytes runtime (State.initial sourceEntry process call.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep runtime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep runtime (optimizePrograms passes target)))) ∧
      (∀ R, (∀ pc cost, costs pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate (reds.machine costs) R →
        ∀ n before trace after, EventReductionRun reds costs n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (reds.counter before) * (R + 1) + R) :=
  beam_bytes_to_selected_native_refines (reference.programPass domain :: passes)
    link bytes runtime beamModule decoded supported
    (decodeToProgramPipeline_production_gvn reference domain passes link bytes decodedSource)
    selected call process linked valid entry initial


/-- Select native code following the linked production DCE result and
the remaining certified passes, preserving the byte-level specification. -/
theorem beam_bytes_after_production_dce_to_native
    {input optimized : BeamcCore.Opt.ssa.SsaProgram} {index : Usize}
    {run : Dce.DceExecution input optimized index} {source target : FullSsa.Program} {external : Exports}
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (beamModule : beam.BeamModule) (decoded : beam.decode_module bytes = ok (.Ok beamModule))
    (supported : Representable link beamModule)
    (domain : Dce.DceInputDomain run source)
    (before : Opt.Extracted.CoreToFullSsa.program input external = some source)
    (after : Opt.Extracted.CoreToFullSsa.program optimized (run.edit.pcLayout.exports external) = some target)
    (entries : Gvn.ReferenceExternalEntries input external)
    (code : Gvn.ReferenceEditCode run.edit source target)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source)))
    {isa : Mach.LTS} {abi : EventABI isa.St World} {reds : RedsBackend isa.St} {costs layout}
    (selected : TraceSelection isa abi runtime reds costs
      (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes target) layout))
    (call : ExportedCall) (process : Process World)
    (linked : (optimizePrograms passes target).RuntimeLinked runtime)
    (valid : call.ValidFor (optimizePrograms passes target))
    {targetEntry : Point} (entry : call.entry (optimizePrograms passes target) = some targetEntry)
    {native} (initial : selected.represents (State.initial targetEntry process call.args) native) :
    ∃ original sourceEntry, Sim.BeamToSsa.ByteProgram link bytes original ∧
      call.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces link bytes runtime (State.initial sourceEntry process call.args)) ∧
      (∀ (nativeStates : Nat → EventState isa.St World) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite link bytes runtime (State.initial sourceEntry process call.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep runtime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep runtime (optimizePrograms passes target)))) ∧
      (∀ R, (∀ pc cost, costs pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate (reds.machine costs) R →
        ∀ n before trace after, EventReductionRun reds costs n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (reds.counter before) * (R + 1) + R) :=
  beam_bytes_to_selected_native_refines (Dce.programPass domain before after entries code :: passes)
    link bytes runtime beamModule decoded supported
    (decodeToProgramPipeline_production_dce passes link bytes domain before after entries code decodedSource)
    selected call process linked valid entry initial

/-- Select native code after the linked GVN, LICM and DCE outputs
have passed through the ordinary byte-to-FullSSA pipeline. -/
theorem beam_bytes_after_production_gvn_licm_dce_to_native
    {source target : FullSsa.Program} (pipeline : GvnLicmDcePipeline source target)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (beamModule : beam.BeamModule) (decoded : beam.decode_module bytes = ok (.Ok beamModule))
    (supported : Representable link beamModule)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source)))
    {isa : Mach.LTS} {abi : EventABI isa.St World} {reds : RedsBackend isa.St} {costs layout}
    (selected : TraceSelection isa abi runtime reds costs
      (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes target) layout))
    (call : ExportedCall) (process : Process World)
    (linked : (optimizePrograms passes target).RuntimeLinked runtime)
    (valid : call.ValidFor (optimizePrograms passes target))
    {targetEntry : Point} (entry : call.entry (optimizePrograms passes target) = some targetEntry)
    {native} (initial : selected.represents (State.initial targetEntry process call.args) native) :
    ∃ original sourceEntry, Sim.BeamToSsa.ByteProgram link bytes original ∧
      call.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces link bytes runtime (State.initial sourceEntry process call.args)) ∧
      (∀ (nativeStates : Nat → EventState isa.St World) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite link bytes runtime (State.initial sourceEntry process call.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep runtime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep runtime (optimizePrograms passes target)))) ∧
      (∀ R, (∀ pc cost, costs pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate (reds.machine costs) R →
        ∀ n before trace after, EventReductionRun reds costs n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (reds.counter before) * (R + 1) + R) :=
  beam_bytes_to_selected_native_refines (pipeline.passes ++ passes)
    link bytes runtime beamModule decoded supported
    (pipeline.decode passes link bytes decodedSource)
    selected call process linked valid entry initial

/-- Select native code after the linked GVN, LICM, Fold, Peephole and DCE
outputs have passed through the ordinary byte-to-FullSSA pipeline. -/
theorem beam_bytes_after_production_gvn_licm_fold_peephole_dce_to_native
    {atoms : Slice String} {source target : FullSsa.Program}
    (pipeline : GvnLicmFoldPeepholeDcePipeline (Fold.BuiltinReturns atoms) source target)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (validRuntime : (Fold.BuiltinReturns atoms) runtime)
    (beamModule : beam.BeamModule) (decoded : beam.decode_module bytes = ok (.Ok beamModule))
    (supported : Representable link beamModule)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source)))
    {isa : Mach.LTS} {abi : EventABI isa.St World} {reds : RedsBackend isa.St} {costs layout}
    (selected : TraceSelection isa abi runtime reds costs
      (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes target) layout))
    (call : ExportedCall) (process : Process World)
    (linked : (optimizePrograms passes target).RuntimeLinked runtime)
    (valid : call.ValidFor (optimizePrograms passes target))
    {targetEntry : Point} (entry : call.entry (optimizePrograms passes target) = some targetEntry)
    {native} (initial : selected.represents (State.initial targetEntry process call.args) native) :
    ∃ original sourceEntry, Sim.BeamToSsa.ByteProgram link bytes original ∧
      call.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces link bytes runtime (State.initial sourceEntry process call.args)) ∧
      (∀ (nativeStates : Nat → EventState isa.St World) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite link bytes runtime (State.initial sourceEntry process call.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep runtime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep runtime (optimizePrograms passes target)))) ∧
      (∀ R, (∀ pc cost, costs pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate (reds.machine costs) R →
        ∀ n before trace after, EventReductionRun reds costs n before trace after →
        Event.evYield ∉ trace → n ≤ redsNat (reds.counter before) * (R + 1) + R) := by
  obtain ⟨original, byteProgram, _, sound⟩ := beam_bytes_to_production_gvn_licm_fold_peephole_dce_pipeline
    pipeline passes link bytes runtime validRuntime beamModule decoded supported decodedSource
  obtain ⟨sourceEntry, replay⟩ := sound.selected_native_refines selected call process linked valid entry initial
  exact ⟨original, sourceEntry, byteProgram, replay⟩

/-- End-to-end byte-to-native theorem for any sequentially composed
`ProductionPipeline` (combining GVN, LICM, Fold, Peephole, DCE, and all
extracted production pass stages) followed by trailing certified passes:
establishes finite observable trace refinement, infinite visible-prefix
equivalence, reachable local preemption preservation, and the native ISA
soft-realtime preemption step bound. -/
theorem beam_bytes_after_production_pipeline_to_native {contract : ProgramPassContract}
    {source target : FullSsa.Program} (pipeline : ProductionPipeline contract source target)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (validRuntime : contract runtime)
    (beamModule : beam.BeamModule) (decoded : beam.decode_module bytes = ok (.Ok beamModule))
    (supported : Representable link beamModule)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source)))
    {isa : Mach.LTS} {abi : EventABI isa.St World} {reds : RedsBackend isa.St} {costs layout}
    (selected : TraceSelection isa abi runtime reds costs
      (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes target) layout))
    (call : ExportedCall) (process : Process World)
    (linked : (optimizePrograms passes target).RuntimeLinked runtime)
    (valid : call.ValidFor (optimizePrograms passes target))
    {targetEntry : Point} (entry : call.entry (optimizePrograms passes target) = some targetEntry)
    {native} (initial : selected.represents (State.initial targetEntry process call.args) native) :
    ∃ original sourceEntry, Sim.BeamToSsa.ByteProgram link bytes original ∧
      call.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces link bytes runtime (State.initial sourceEntry process call.args)) ∧
      (∀ (nativeStates : Nat → EventState isa.St World) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite link bytes runtime (State.initial sourceEntry process call.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep runtime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep runtime (optimizePrograms passes target)))) ∧
      (∀ R, (∀ pc cost, costs pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate (reds.machine costs) R →
        ∀ n before trace after, EventReductionRun reds costs n before trace after →
        Event.evYield ∉ trace → n ≤ redsNat (reds.counter before) * (R + 1) + R) := by
  obtain ⟨original, byteProgram, _, sound⟩ := beam_bytes_to_production_pipeline
    pipeline passes link bytes runtime validRuntime beamModule decoded supported decodedSource
  obtain ⟨sourceEntry, replay⟩ := sound.selected_native_refines selected call process linked valid entry initial
  exact ⟨original, sourceEntry, byteProgram, replay⟩

/-- End-to-end multi-stage composition theorem demonstrating zero-friction
chaining of identity/projection-invariant stages (`ofEscapeApply`) and fully
closed extracted stages (`ofRemoveUnreachableClosed` + `ofMergeBlocksClosed`,
with `StageBoundary.ofCorePrograms` and automatic infinite/preemption discharge)
directly through `beam_bytes_after_production_pipeline_to_native` to native ISA
(x86-64 / AArch64) finite/infinite trace refinement and soft-realtime preemption
bounds. -/
theorem beam_bytes_after_multi_stage_extracted_pipeline_to_native
    {contract : ProgramPassContract}
    {p₀ p₁ p₂ p₃ : BeamcCore.Opt.ssa.SsaProgram}
    {fx : BeamcCore.Opt.opt.facts.Facts}
    {hints : Slice BeamcCore.Opt.witness.EscapeWitness}
    {claims : Slice BeamcCore.Opt.witness.NoEscapeParam}
    {stats : BeamcCore.Opt.opt.escape.EscapeStats}
    {ruIn ruOut mbIn mbOut : BeamcCore.Opt.ssa.SsaFunction} {mbCount : U32}
    {ext₀ ext₂ ext₃ : Exports} {source mid₁ mid₂ target : FullSsa.Program}
    (escapeRun : BeamcCore.Opt.opt.escape.apply p₀ fx hints claims = ok (stats, p₁))
    (lower₀ : Opt.Extracted.CoreToFullSsa.program p₀ ext₀ = some source)
    (lower₁ : Opt.Extracted.CoreToFullSsa.program p₁ ext₀ = some mid₁)
    (ruRun : BeamcCore.Opt.opt.rewrite.remove_unreachable ruIn = ok ruOut)
    (lower₂ : Opt.Extracted.CoreToFullSsa.program p₂ ext₂ = some mid₂)
    (ruAtoms : p₂.atom_table = p₁.atom_table)
    (ruSigs : funSignatures (Opt.Extracted.CoreToFullSsa.programLink p₂).funs =
      funSignatures (Opt.Extracted.CoreToFullSsa.programLink p₁).funs)
    (ruExports : ∀ call : ExportedCall, (call.entry mid₂).isSome = (call.entry mid₁).isSome)
    (ruLinks : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → mid₁.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor mid₁ → call.entry mid₂ = some t → call.entry mid₁ = some s →
        ∃ relocation : Opt.Extracted.ProgramSimulation.Relocation,
          Opt.Extracted.ProgramSimulation.StateAgreement relocation
            (State.initial s process call.args) (State.initial t process call.args) ∧
          (ruOut = ruIn →
            mid₁ = mid₂ ∧ State.initial s process call.args = State.initial t process call.args) ∧
          ∀ (_layout : Opt.Extracted.RemoveUnreachable.Layout ruIn ruOut) u v,
            Opt.Extracted.ProgramSimulation.PairedReachable (FullSsa.step runtime mid₁) (FullSsa.step runtime mid₂)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            Opt.Extracted.ProgramSimulation.StateAgreement relocation u v →
            Opt.Extracted.ProgramSimulation.Site runtime mid₁ mid₂ relocation u v)
    (mbRun : BeamcCore.Opt.opt.rewrite.merge_blocks mbIn = ok (mbCount, mbOut))
    (lower₃ : Opt.Extracted.CoreToFullSsa.program p₃ ext₃ = some target)
    (mbAtoms : p₃.atom_table = p₂.atom_table)
    (mbSigs : funSignatures (Opt.Extracted.CoreToFullSsa.programLink p₃).funs =
      funSignatures (Opt.Extracted.CoreToFullSsa.programLink p₂).funs)
    (mbExports : ∀ call : ExportedCall, (call.entry target).isSome = (call.entry mid₂).isSome)
    (mbLinks : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → mid₂.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor mid₂ → call.entry target = some t → call.entry mid₂ = some s →
        ∃ layout : Opt.Extracted.ProgramSimulation.Relocation,
          Opt.Extracted.ProgramSimulation.StateAgreement layout
            (State.initial s process call.args) (State.initial t process call.args) ∧
          ∀ (outputRows : Opt.Extracted.MergeBlocks.Output mbIn mbOut mbCount) u v,
            Opt.Extracted.ProgramSimulation.PairedReachable (FullSsa.step runtime mid₂) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            Opt.Extracted.ProgramSimulation.StateAgreement layout u v →
            Opt.Extracted.MergeBlocks.Site runtime mid₂ target layout outputRows u v)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (validRuntime : contract runtime)
    (beamModule : beam.BeamModule) (decoded : beam.decode_module bytes = ok (.Ok beamModule))
    (supported : Representable link beamModule)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source)))
    {isa : Mach.LTS} {abi : EventABI isa.St World} {reds : RedsBackend isa.St} {costs layout}
    (selected : TraceSelection isa abi runtime reds costs
      (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes target) layout))
    (call : ExportedCall) (process : Process World)
    (linked : (optimizePrograms passes target).RuntimeLinked runtime)
    (valid : call.ValidFor (optimizePrograms passes target))
    {targetEntry : Point} (entry : call.entry (optimizePrograms passes target) = some targetEntry)
    {native} (initial : selected.represents (State.initial targetEntry process call.args) native) :
    ∃ original sourceEntry, Sim.BeamToSsa.ByteProgram link bytes original ∧
      call.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces link bytes runtime (State.initial sourceEntry process call.args)) ∧
      (∀ (nativeStates : Nat → EventState isa.St World) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite link bytes runtime (State.initial sourceEntry process call.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep runtime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep runtime (optimizePrograms passes target)))) ∧
      (∀ R, (∀ pc cost, costs pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate (reds.machine costs) R →
        ∀ n before trace after, EventReductionRun reds costs n before trace after →
        Event.evYield ∉ trace → n ≤ redsNat (reds.counter before) * (R + 1) + R) := by
  let stage₁ : ProductionOptStage contract source mid₁ :=
    .ofEscapeApply contract escapeRun lower₀ lower₁
  let stage₂ : ProductionOptStage contract mid₁ mid₂ :=
    .ofRemoveUnreachableClosed ruRun lower₂
      (.ofCorePrograms lower₁ lower₂ ruAtoms ruSigs ruExports) ruLinks
  let stage₃ : ProductionOptStage contract mid₂ target :=
    .ofMergeBlocksClosed mbRun lower₃
      (.ofCorePrograms lower₂ lower₃ mbAtoms mbSigs mbExports) mbLinks
  let pipeline : ProductionPipeline contract source target :=
    .cons stage₁ (.cons stage₂ (.cons stage₃ (.nil target)))
  exact beam_bytes_after_production_pipeline_to_native pipeline passes link bytes runtime validRuntime
    beamModule decoded supported decodedSource selected call process linked valid entry initial

end BeamcProofs.Opt.FullPassSound
