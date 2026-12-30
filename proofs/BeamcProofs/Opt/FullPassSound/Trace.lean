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

/-- **The observation: world interactions and results only** (V5's APPLY-CALLEE-AGREE v3 §7 after
review, 12-14). Language-level observations omit the events that record how the program runs rather
than what it does to the world: scheduler yields, internal GC checks, and the call-path markers of
dynamic calls (`evApply`, the `apply` dispatch, and `evFunCall`, a fun call): a call through `apply`
or a fun resolves and enters its callee on the call path, and only the callee's effects are
observed, as for an external call (`callExt` emits no event of its own). The remaining events (BIF
requests and outcomes, sends, receives, exit and return) retain their payloads, including caller
provenance. The erasure filters the previous one (yields and GC checks only) once more, so equality
of the previously erased traces implies equality of these. -/
def eraseInternalEvents (trace : Trace) : Trace :=
  trace.filter fun
    | .evYield | .evGcSafepoint _ | .evApply _ _ _ | .evFunCall _ _ => false
    | _ => true

/-- A scheduler charge is unobservable. -/
theorem eraseInternalEvents_charge (slice budget cost : Nat) :
    eraseInternalEvents (charge slice budget cost).1 = [] := by
  unfold charge
  split <;> simp [yieldTrace, eraseInternalEvents]

theorem eraseInternalEvents_append (left right : Trace) :
    eraseInternalEvents (left ++ right) = eraseInternalEvents left ++ eraseInternalEvents right := by
  simp [eraseInternalEvents]

theorem eraseInternalEvents_eraseYields (trace : Trace) :
    eraseInternalEvents (eraseYields trace) = eraseInternalEvents trace := by
  induction trace with
  | nil => rfl
  | cons event rest ih =>
    cases event <;> simp [eraseYields, eraseInternalEvents] at ih ⊢ <;> rw [ih]

def observableTraces (traces : Trace → Prop) (visible : Trace) : Prop :=
  ∃ trace, traces trace ∧ eraseInternalEvents trace = visible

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
  rw [← eraseInternalEvents_eraseYields origin, same, eraseInternalEvents_eraseYields, projection]

/-- All finite trace prefixes, including a prefix before suspension or divergence. -/
def executionTraces (runtime : Runtime World) (program : FullSsa.Program)
    (initial : FullMachine.State World) (trace : Trace) : Prop :=
  ∃ fuel, (TracedStep.run (FullSsa.step runtime program) fuel initial).1 = trace

end BeamcProofs.Opt.FullPassSound
