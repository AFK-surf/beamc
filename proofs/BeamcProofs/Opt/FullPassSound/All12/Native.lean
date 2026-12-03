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

/-- End-to-end 5-stage composition theorem combining every family of closed
extracted stages — projection-invariant (`ofEscapeApply`), `ForwardRewrite`-based
(`ofSroaClosed`), multi-sweep `Sink` (`ofSinkClosed`), lockstep `Site`
(`ofRemoveUnreachableClosed`), and non-empty `Site` (`ofMergeBlocksClosed`) —
directly into `beam_bytes_after_production_pipeline_to_native` for x86-64 /
AArch64 native ISA finite/infinite trace refinement and soft-realtime preemption
bounds. -/
theorem beam_bytes_after_full_family_extracted_pipeline_to_native
    {contract : ProgramPassContract}
    {p₀ p₁ p₂ p₃ p₄ p₅ : BeamcCore.Opt.ssa.SsaProgram}
    {fx sroaFx sroaUpdated : BeamcCore.Opt.opt.facts.Facts}
    {hints : Slice BeamcCore.Opt.witness.EscapeWitness}
    {claims : Slice BeamcCore.Opt.witness.NoEscapeParam}
    {stats : BeamcCore.Opt.opt.escape.EscapeStats}
    {plans : Slice BeamcCore.Opt.witness.SroaReturnPlan}
    {visited marked : BeamcCore.Opt.opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {sroaCount : U32}
    (sroaProg : BeamcCore.Opt.ssa.SsaProgram → FullSsa.Program)
    {sinkIn sinkOut ruIn ruOut mbIn mbOut : BeamcCore.Opt.ssa.SsaFunction}
    {sinkMoves mbCount : U32}
    (sinkProg : BeamcCore.Opt.ssa.SsaFunction → FullSsa.Program)
    {ext₀ ext₂ ext₃ ext₄ ext₅ : Exports}
    {source mid₁ mid₂ mid₃ mid₄ target : FullSsa.Program}
    (escapeRun : BeamcCore.Opt.opt.escape.apply p₀ fx hints claims = ok (stats, p₁))
    (lower₀ : Opt.Extracted.CoreToFullSsa.program p₀ ext₀ = some source)
    (lower₁ : Opt.Extracted.CoreToFullSsa.program p₁ ext₀ = some mid₁)
    (hSroaP : sroaProg p₁ = mid₁) (hSroaQ : sroaProg p₂ = mid₂)
    (sroaRun : BeamcCore.Opt.opt.sroa.sroa p₁ sroaFx plans visited wrappers =
      ok (sroaCount, p₂, sroaUpdated, marked, more))
    (lower₂ : Opt.Extracted.CoreToFullSsa.program p₂ ext₂ = some mid₂)
    (sroaAtoms : p₂.atom_table = p₁.atom_table)
    (sroaSigs : funSignatures (Opt.Extracted.CoreToFullSsa.programLink p₂).funs =
      funSignatures (Opt.Extracted.CoreToFullSsa.programLink p₁).funs)
    (sroaExports : ∀ call : ExportedCall, (call.entry mid₂).isSome = (call.entry mid₁).isSome)
    (sroaLinks : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (sroaProg p₁).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (sroaProg p₁) →
        call.entry (sroaProg p₂) = some t → call.entry (sroaProg p₁) = some s →
        ∃ (initial : BeamcCore.Opt.ssa.SsaProgram → State World)
          (related : State World → State World → Prop) (rank : State World → State World → Nat),
          initial p₁ = State.initial s process call.args ∧
          initial p₂ = State.initial t process call.args ∧
          (∀ {before after fi arity} (out : Opt.Extracted.Sroa.AppliedOne before after fi arity),
            Nonempty (Opt.Extracted.Sroa.ApplicationLink runtime (sroaProg before) (sroaProg after)
              (initial before) (initial after) out)) ∧
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (sroaProg p₁) (sroaProg p₂) related rank
            (State.initial s process call.args) (State.initial t process call.args))
    (hSinkBefore : sinkProg sinkIn = mid₂) (hSinkAfter : sinkProg sinkOut = mid₃)
    (sinkRun : BeamcCore.Opt.opt.sink.sink_boxes sinkIn = ok (sinkMoves, sinkOut))
    (lower₃ : Opt.Extracted.CoreToFullSsa.program p₃ ext₃ = some mid₃)
    (sinkAtoms : p₃.atom_table = p₂.atom_table)
    (sinkSigs : funSignatures (Opt.Extracted.CoreToFullSsa.programLink p₃).funs =
      funSignatures (Opt.Extracted.CoreToFullSsa.programLink p₂).funs)
    (sinkExports : ∀ call : ExportedCall, (call.entry mid₃).isSome = (call.entry mid₂).isSome)
    (sinkLinks : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (sinkProg sinkIn).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (sinkProg sinkIn) →
        call.entry (sinkProg sinkOut) = some t → call.entry (sinkProg sinkIn) = some s →
        ∃ root : BeamcCore.Opt.ssa.SsaFunction → State World,
          root sinkIn = State.initial s process call.args ∧
          root sinkOut = State.initial t process call.args ∧
          ∀ {input output : BeamcCore.Opt.ssa.SsaFunction} {count : U32}
            (sweep : Opt.Extracted.SinkLayout.Sweep input output count),
            ∃ (layout : Opt.Extracted.ProgramSimulation.Relocation)
              (rank : State World → State World → Nat),
              Opt.Extracted.ProgramSimulation.StateAgreement layout (root input) (root output) ∧
              (∀ u v, Opt.Extracted.ProgramSimulation.PairedReachable
                  (FullSsa.step runtime (sinkProg input)) (FullSsa.step runtime (sinkProg output))
                  (root input) (root output) u v →
                Opt.Extracted.ProgramSimulation.StateAgreement layout u v →
                Opt.Extracted.SinkSimulation.Site runtime (sinkProg input) (sinkProg output)
                  layout sweep u v) ∧
              (∀ {sCur tCur : State World}
                  (atDest : Opt.Extracted.SinkSimulation.ProjectedSite sweep output (sinkProg output) tCur)
                  (value : FullVal),
                rank (atDest.advance value) sCur < rank tCur sCur))
    (ruRun : BeamcCore.Opt.opt.rewrite.remove_unreachable ruIn = ok ruOut)
    (lower₄ : Opt.Extracted.CoreToFullSsa.program p₄ ext₄ = some mid₄)
    (ruAtoms : p₄.atom_table = p₃.atom_table)
    (ruSigs : funSignatures (Opt.Extracted.CoreToFullSsa.programLink p₄).funs =
      funSignatures (Opt.Extracted.CoreToFullSsa.programLink p₃).funs)
    (ruExports : ∀ call : ExportedCall, (call.entry mid₄).isSome = (call.entry mid₃).isSome)
    (ruLinks : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → mid₃.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor mid₃ → call.entry mid₄ = some t → call.entry mid₃ = some s →
        ∃ relocation : Opt.Extracted.ProgramSimulation.Relocation,
          Opt.Extracted.ProgramSimulation.StateAgreement relocation
            (State.initial s process call.args) (State.initial t process call.args) ∧
          (ruOut = ruIn →
            mid₃ = mid₄ ∧ State.initial s process call.args = State.initial t process call.args) ∧
          ∀ (_layout : Opt.Extracted.RemoveUnreachable.Layout ruIn ruOut) u v,
            Opt.Extracted.ProgramSimulation.PairedReachable (FullSsa.step runtime mid₃) (FullSsa.step runtime mid₄)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            Opt.Extracted.ProgramSimulation.StateAgreement relocation u v →
            Opt.Extracted.ProgramSimulation.Site runtime mid₃ mid₄ relocation u v)
    (mbRun : BeamcCore.Opt.opt.rewrite.merge_blocks mbIn = ok (mbCount, mbOut))
    (lower₅ : Opt.Extracted.CoreToFullSsa.program p₅ ext₅ = some target)
    (mbAtoms : p₅.atom_table = p₄.atom_table)
    (mbSigs : funSignatures (Opt.Extracted.CoreToFullSsa.programLink p₅).funs =
      funSignatures (Opt.Extracted.CoreToFullSsa.programLink p₄).funs)
    (mbExports : ∀ call : ExportedCall, (call.entry target).isSome = (call.entry mid₄).isSome)
    (mbLinks : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → mid₄.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor mid₄ → call.entry target = some t → call.entry mid₄ = some s →
        ∃ layout : Opt.Extracted.ProgramSimulation.Relocation,
          Opt.Extracted.ProgramSimulation.StateAgreement layout
            (State.initial s process call.args) (State.initial t process call.args) ∧
          ∀ (outputRows : Opt.Extracted.MergeBlocks.Output mbIn mbOut mbCount) u v,
            Opt.Extracted.ProgramSimulation.PairedReachable (FullSsa.step runtime mid₄) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            Opt.Extracted.ProgramSimulation.StateAgreement layout u v →
            Opt.Extracted.MergeBlocks.Site runtime mid₄ target layout outputRows u v)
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
  let stage₂ : ProductionOptStage contract mid₁ mid₂ := by
    rw [← hSroaP, ← hSroaQ]
    exact .ofSroaClosed sroaRun sroaProg (hSroaQ.symm ▸ lower₂)
      (hSroaP.symm ▸ hSroaQ.symm ▸ .ofCorePrograms lower₁ lower₂ sroaAtoms sroaSigs sroaExports)
      sroaLinks
  let stage₃ : ProductionOptStage contract mid₂ mid₃ := by
    rw [← hSinkBefore, ← hSinkAfter]
    exact .ofSinkClosed sinkRun sinkProg (hSinkAfter.symm ▸ lower₃)
      (hSinkBefore.symm ▸ hSinkAfter.symm ▸ .ofCorePrograms lower₂ lower₃ sinkAtoms sinkSigs sinkExports)
      sinkLinks
  let stage₄ : ProductionOptStage contract mid₃ mid₄ :=
    .ofRemoveUnreachableClosed ruRun lower₄
      (.ofCorePrograms lower₃ lower₄ ruAtoms ruSigs ruExports) ruLinks
  let stage₅ : ProductionOptStage contract mid₄ target :=
    .ofMergeBlocksClosed mbRun lower₅
      (.ofCorePrograms lower₄ lower₅ mbAtoms mbSigs mbExports) mbLinks
  let pipeline : ProductionPipeline contract source target :=
    .cons stage₁ (.cons stage₂ (.cons stage₃ (.cons stage₄ (.cons stage₅ (.nil target)))))
  exact beam_bytes_after_production_pipeline_to_native pipeline passes link bytes runtime validRuntime
    beamModule decoded supported decodedSource selected call process linked valid entry initial

end BeamcProofs.Opt.FullPassSound
