import BeamcProofs.Opt.FullPassSound.All12.Decode
import BeamcProofs.Opt.FullPassSound.All12.NativeRefinement
import BeamcProofs.Opt.FullPassSound.Gvn.PreemptionCounterexample

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result beamc_core
open Frontend Spec FullMachine
open Sim (EventABI EventReductionRun EventState RedsBackend redsNat)
open Sim.BeamToSsa (byteTraces byteInfinite decodeToFullSsa)
open Sim.BeamToSsa.FullTrace (compile)
open Sim.EndToEnd (TraceSelection SelectedTrace selected_backend_trace)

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
    (before : Opt.Extracted.CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : Opt.Extracted.CoreToFullSsa.program (funIndex := none) optimized (run.edit.pcLayout.exports external) = some target)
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

end BeamcProofs.Opt.FullPassSound
