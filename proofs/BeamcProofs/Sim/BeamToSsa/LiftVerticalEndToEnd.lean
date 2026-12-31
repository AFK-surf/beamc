import BeamcProofs.Sim.BeamToSsa.LiftVertical
import BeamcProofs.Sim.EndToEnd.FullTrace

namespace BeamcProofs.Sim.BeamToSsa.LiftVertical

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (LTS)
open BeamcProofs.Opt.FullPassSound (ExternalTraceRefines)

/-- The selected native backend trace refines the actual linked lifter
semantics whenever that program uses representable standard SSA rows. -/
theorem selected_backend_trace
    {I : LTS} {abi : EventABI I.St World} {runtime : Runtime World}
    {reds : RedsBackend I.St} {costs} {program : LiftSsaExt.Program}
    {layout : SsaToMach.FullTrace.Placement}
    (coverage : Representable program)
    (selected : EndToEnd.TraceSelection I abi runtime reds costs
      (SsaToMach.FullTrace.step runtime (project program) layout))
    {src native} (initial : selected.represents src native) :
    ExternalTraceRefines (EndToEnd.SelectedTrace selected.group selected.stops native)
      (executionTraces runtime program src) :=
  backend_refines coverage (EndToEnd.selected_backend_trace selected initial)

end BeamcProofs.Sim.BeamToSsa.LiftVertical
