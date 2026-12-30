import BeamcProofs.Sim.EndToEnd.TraceSelection
import BeamcProofs.Sim.MachToIsa.A64Reds
import BeamcProofs.Sim.MachToIsa.X86Reds

namespace BeamcProofs.Sim.EndToEnd

open Aeneas.Std (U8)
open BeamcProofs.Spec
open Spec.Mach (ReductionCertificate)
open Opt.FullPassSound (ExternalTraceRefines executionTraces)

/-- x86-64 observable refinement together with the reduction-check bound on
the same decoded text. The certificate accounts for the linked CFG edges. -/
theorem x86_selected_trace
    {World : Type} {code : List U8} {abi : EventABI X86St World}
    {runtime : Runtime World} {costs program layout}
    (selected : TraceSelection (x86LTS code) abi runtime (x86RedsBackend code) costs
      (SsaToMach.FullTrace.step runtime program layout))
    {src native} (initial : selected.represents src native)
    (positive : ∀ p c, costs p = some c → 1 ≤ c) {R}
    (cert : ReductionCertificate ((x86RedsBackend code).machine costs) R) :
    ExternalTraceRefines (SelectedTrace selected.group selected.stops native)
      (executionTraces runtime program src) ∧
    ∀ n s tr t, EventReductionRun (x86RedsBackend code) costs n s tr t → Event.evYield ∉ tr →
      n ≤ redsNat (s.r 14) * (R + 1) + R :=
  ⟨selected_backend_trace selected initial, fun _ _ _ _ run hn => run.bounded hn positive cert⟩

/-- AArch64 observable refinement with the same bound, using the x27
counter and the byte-addressed AArch64 reduction certificate. -/
theorem a64_selected_trace
    {World : Type} {code : List U8} {abi : EventABI A64St World}
    {runtime : Runtime World} {costs program layout}
    (selected : TraceSelection (a64LTS code) abi runtime (a64RedsBackend code) costs
      (SsaToMach.FullTrace.step runtime program layout))
    {src native} (initial : selected.represents src native)
    (positive : ∀ p c, costs p = some c → 1 ≤ c) {R}
    (cert : ReductionCertificate ((a64RedsBackend code).machine costs) R) :
    ExternalTraceRefines (SelectedTrace selected.group selected.stops native)
      (executionTraces runtime program src) ∧
    ∀ n s tr t, EventReductionRun (a64RedsBackend code) costs n s tr t → Event.evYield ∉ tr →
      n ≤ redsNat (s.x 27) * (R + 1) + R :=
  ⟨selected_backend_trace selected initial, fun _ _ _ _ run hn => run.bounded hn positive cert⟩

end BeamcProofs.Sim.EndToEnd
