import BeamcProofs.Spec.FullSsaSpec

namespace BeamcProofs.Opt.FullPassSound

open Spec

/-- Project away scheduler yields. Keep every other event, including GC safepoints. -/
def eraseYields (trace : Trace) : Trace :=
  trace.filter fun
    | .evYield => false
    | _ => true

theorem eraseYields_append (left right : Trace) :
    eraseYields (left ++ right) = eraseYields left ++ eraseYields right := by
  simp [eraseYields]

def externalTraces (traces : Trace → Prop) (visible : Trace) : Prop :=
  ∃ trace, traces trace ∧ eraseYields trace = visible

def ExternalTraceRefines (target source : Trace → Prop) : Prop :=
  TraceRefines (externalTraces target) (externalTraces source)

theorem ExternalTraceRefines.of_traceRefines {target source : Trace → Prop}
    (refines : TraceRefines target source) : ExternalTraceRefines target source := by
  rintro visible ⟨trace, valid, projection⟩
  exact ⟨trace, refines trace valid, projection⟩

/-- Language-level observations omit scheduler yields and internal GC checks.
The remaining events retain their payloads, including caller provenance. -/
def eraseRuntimeEvents (trace : Trace) : Trace :=
  trace.filter fun
    | .evYield | .evGcSafepoint _ => false
    | _ => true

theorem eraseRuntimeEvents_append (left right : Trace) :
    eraseRuntimeEvents (left ++ right) = eraseRuntimeEvents left ++ eraseRuntimeEvents right := by
  simp [eraseRuntimeEvents]

theorem eraseRuntimeEvents_eraseYields (trace : Trace) :
    eraseRuntimeEvents (eraseYields trace) = eraseRuntimeEvents trace := by
  induction trace with
  | nil => rfl
  | cons event rest ih =>
    cases event <;> simp [eraseYields, eraseRuntimeEvents] at ih ⊢ <;> rw [ih]

def observableTraces (traces : Trace → Prop) (visible : Trace) : Prop :=
  ∃ trace, traces trace ∧ eraseRuntimeEvents trace = visible

def ObservableTraceRefines (target source : Trace → Prop) : Prop :=
  TraceRefines (observableTraces target) (observableTraces source)

theorem ObservableTraceRefines.of_traceRefines {target source : Trace → Prop}
    (refines : TraceRefines target source) : ObservableTraceRefines target source := by
  rintro visible ⟨trace, valid, projection⟩
  exact ⟨trace, refines trace valid, projection⟩

theorem ObservableTraceRefines.of_externalTraceRefines {target source : Trace → Prop}
    (refines : ExternalTraceRefines target source) : ObservableTraceRefines target source := by
  rintro visible ⟨trace, valid, projection⟩
  obtain ⟨origin, originValid, same⟩ := refines (eraseYields trace) ⟨trace, valid, rfl⟩
  refine ⟨origin, originValid, ?_⟩
  rw [← eraseRuntimeEvents_eraseYields origin, same, eraseRuntimeEvents_eraseYields, projection]

/-- All finite trace prefixes, including a prefix before suspension or divergence. -/
def executionTraces (runtime : Runtime World) (program : FullSsa.Program)
    (initial : FullMachine.State World) (trace : Trace) : Prop :=
  ∃ fuel, (TracedStep.run (FullSsa.step runtime program) fuel initial).1 = trace

end BeamcProofs.Opt.FullPassSound
