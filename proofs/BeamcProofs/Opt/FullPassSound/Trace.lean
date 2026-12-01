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

/-- All finite trace prefixes, including a prefix before suspension or divergence. -/
def executionTraces (runtime : Runtime World) (program : FullSsa.Program)
    (initial : FullMachine.State World) (trace : Trace) : Prop :=
  ∃ fuel, (TracedStep.run (FullSsa.step runtime program) fuel initial).1 = trace

end BeamcProofs.Opt.FullPassSound
