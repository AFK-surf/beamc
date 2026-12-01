/- Observable backend traces at the selected instruction-group boundaries. -/
import BeamcProofs.Sim.SsaToMach.FullTrace
import BeamcProofs.Sim.BeamToSsa.DecodeBridge
import BeamcProofs.Sim.MachToIsa.EventTrace
import BeamcProofs.Sim.MachToIsa.A64Reds
import BeamcProofs.Sim.MachToIsa.X86Reds

namespace BeamcProofs.Sim.EndToEnd

open Aeneas.Std (U8)
open BeamcProofs.Spec
open Spec.Mach (LTS ReductionCertificate)
open Opt.FullPassSound (eraseYields eraseYields_append ExternalTraceRefines executionTraces)

/-- An effect group is delimited by the selection map. Native executions
follow raw bytes and runtime helpers between group boundaries. -/
structure TraceSelection (I : LTS) (abi : EventABI I.St World) (runtime : Runtime World)
    (reds : RedsBackend I.St) (costs : Nat → Option Nat)
    (machStep : FullMachine.State World → TracedStep (FullMachine.State World)) where
  represents : FullMachine.State World → EventState I.St World → Prop
  group : EventState I.St World → Trace → EventState I.St World → Prop
  stops : EventState I.St World → Trace → Final → Prop
  groupPath : ∀ s tr t, group s tr t → EventPath (EventEdge I abi runtime reds costs) s tr t
  stopPath : ∀ s tr final, stops s tr final →
    ∃ middle first last, EventPath (EventEdge I abi runtime reds costs) s first middle ∧
      EventFinal abi middle last final ∧ tr = first ++ last
  step : ∀ src s tr t, represents src s → group s tr t →
    ∃ src' events, machStep src = .next events src' ∧ represents src' t ∧
      eraseYields tr = eraseYields events
  finish : ∀ src s tr final, represents src s → stops s tr final →
    ∃ events, machStep src = .done events final ∧ eraseYields tr = eraseYields events

/-- A finite trace ending at a synchronization point or a terminal boundary. -/
inductive SelectedTrace {S : Type} (group : S → Trace → S → Prop)
    (stops : S → Trace → Final → Prop) : S → Trace → Prop where
  | empty (s) : SelectedTrace group stops s []
  | step {s t first rest} : group s first t → SelectedTrace group stops t rest →
      SelectedTrace group stops s (first ++ rest)
  | final {s tr final} : stops s tr final → SelectedTrace group stops s tr

theorem TraceSelection.refines
    {I : LTS} {abi : EventABI I.St World} {runtime : Runtime World}
    {reds : RedsBackend I.St} {costs machStep}
    (selected : TraceSelection I abi runtime reds costs machStep)
    {src native} (initial : selected.represents src native) :
    ExternalTraceRefines (SelectedTrace selected.group selected.stops native)
      (fun tr => ∃ fuel, (TracedStep.run machStep fuel src).1 = tr) := by
  rintro visible ⟨actual, path, projected⟩
  have lift {cpu tr} (path : SelectedTrace selected.group selected.stops cpu tr) :
      ∀ ref, selected.represents ref cpu →
        ∃ fuel, eraseYields (TracedStep.run machStep fuel ref).1 = eraseYields tr := by
    induction path with
    | empty => exact fun _ _ => ⟨0, rfl⟩
    | step hg _ ih =>
      intro ref related
      obtain ⟨ref', events, hstep, hrel, hfirst⟩ := selected.step _ _ _ _ related hg
      obtain ⟨fuel, hrest⟩ := ih ref' hrel
      refine ⟨fuel + 1, ?_⟩
      simp only [TracedStep.run, hstep, eraseYields_append]
      rw [hrest, hfirst]
    | final hf =>
      intro ref related
      obtain ⟨events, hfinal, hprojection⟩ := selected.finish _ _ _ _ related hf
      exact ⟨1, by simpa only [TracedStep.run, hfinal] using hprojection.symm⟩
  obtain ⟨fuel, hrun⟩ := lift path src initial
  exact ⟨(TracedStep.run machStep fuel src).1, ⟨fuel, rfl⟩, hrun.trans projected⟩

theorem selected_backend_trace
    {I : LTS} {abi : EventABI I.St World} {runtime : Runtime World}
    {reds : RedsBackend I.St} {costs} {program : FullSsa.Program}
    {layout : SsaToMach.FullTrace.Placement}
    (selected : TraceSelection I abi runtime reds costs
      (SsaToMach.FullTrace.step runtime program layout))
    {src native} (initial : selected.represents src native) :
    ExternalTraceRefines (SelectedTrace selected.group selected.stops native)
      (executionTraces runtime program src) := by
  intro visible target
  obtain ⟨tr, ⟨fuel, source⟩, projection⟩ := selected.refines initial visible target
  refine ⟨tr, ⟨fuel, ?_⟩, projection⟩
  rw [show SsaToMach.FullTrace.step runtime program layout = FullSsa.step runtime program
    from funext (SsaToMach.FullTrace.step_correct runtime program layout)] at source
  exact source

/-- The backend simulation composes with the extracted decoder for any
input admitted by the frontend's representability relation. -/
theorem selected_decoded_trace
    {I : LTS} {abi : EventABI I.St World} {runtime : Runtime World}
    {reds : RedsBackend I.St} {costs} {program : FullBeam.Program}
    {layout : SsaToMach.FullTrace.Placement} {link bytes}
    (decoded : BeamToSsa.ByteProgram link bytes program)
    (selected : TraceSelection I abi runtime reds costs
      (SsaToMach.FullTrace.step runtime (BeamToSsa.FullTrace.compile program) layout))
    {src native} (initial : selected.represents src native) :
    ExternalTraceRefines (SelectedTrace selected.group selected.stops native)
      (BeamToSsa.byteTraces link bytes runtime src) := by
  intro visible target
  obtain ⟨tr, hsource, projection⟩ := selected_backend_trace selected initial visible target
  exact ⟨tr, ⟨program, decoded, BeamToSsa.FullTrace.trace_refines runtime program src tr hsource⟩,
    projection⟩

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
