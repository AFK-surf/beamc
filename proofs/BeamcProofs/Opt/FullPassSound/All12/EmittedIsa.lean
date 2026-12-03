import BeamcProofs.Opt.FullPassSound.All12.Native
import BeamcProofs.Sim.EndToEnd.A64
import BeamcProofs.Sim.EndToEnd.X86

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result beamc_core
open Frontend Spec FullMachine
open Sim (EventABI EventReductionRun EventState RedsBackend redsNat
  a64LTS a64RedsBackend x86LTS x86RedsBackend)
open Sim.BeamToSsa (byteTraces byteInfinite decodeToFullSsa)
open Sim.BeamToSsa.FullTrace (compile)
open Sim.EndToEnd (TraceSelection SelectedTrace)

/-- CompCert-style end-to-end AArch64 theorem connecting raw `.beam` bytes
(`beam.decode_module`), any sequentially composed `ProductionPipeline` (all 25
closed extracted production pass stages + GVN/LICM/Fold/Peephole/DCE), and the
real extracted AArch64 byte emitter (`encode.aarch64.emit_ops`):
produces the exact emitted AArch64 machine-code buffer `e.buf.val`, forward
simulation `A64FusedMatch`, finite observable trace refinement, infinite
visible-prefix equivalence, reachable local preemption preservation, and the
AArch64 `x27` soft-realtime preemption step bound. -/
theorem beam_bytes_after_production_pipeline_to_a64 {contract : ProgramPassContract}
    {source target : FullSsa.Program} (pipeline : ProductionPipeline contract source target)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (validRuntime : contract runtime)
    (beamModule : beam.BeamModule) (decoded : beam.decode_module bytes = ok (.Ok beamModule))
    (supported : Representable link beamModule)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source)))
    (e0 : encode.aarch64.A64Emitter) (ops : Slice mach.MachOp)
    (labels : U32) (safepoints : Usize) (pb : U32)
    (hf : ∀ (i : Nat) (op : mach.MachOp), ops.val[i]? = some op → Sim.FragA64 op)
    (hl : Sim.LocalLabels ops.val labels.val)
    (hbuf : e0.buf.val.length + 20 * ops.val.length < U32.max)
    (hsize : 20 * ops.val.length < 1048576)
    (abi : EventABI Sim.A64St World) (costs : Nat → Option Nat)
    (layout : Sim.SsaToMach.FullTrace.Placement)
    (call : ExportedCall) (process : Process World)
    (linked : (optimizePrograms passes target).RuntimeLinked runtime)
    (valid : call.ValidFor (optimizePrograms passes target))
    {targetEntry : Point} (entry : call.entry (optimizePrograms passes target) = some targetEntry)
    (selectedOf : ∀ (e : encode.aarch64.A64Emitter) (addr : Nat → Nat) pending,
      addr 0 = e0.buf.val.length →
      pending 0 = none →
      pending ops.val.length = none →
      Mach.ForwardSim (Sim.machLTS ops.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) →
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi runtime (a64RedsBackend e.buf.val) costs
          (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes target) layout))
        (native : EventState Sim.A64St World),
        selected.represents (State.initial targetEntry process call.args) native) :
    ∃ out e addr pending original sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi runtime (a64RedsBackend e.buf.val) costs
          (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes target) layout))
        (native : EventState Sim.A64St World),
      encode.aarch64.emit_ops e0 ops labels safepoints pb = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      pending 0 = none ∧
      pending ops.val.length = none ∧
      Mach.ForwardSim (Sim.machLTS ops.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram link bytes original ∧
      call.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces link bytes runtime (State.initial sourceEntry process call.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.A64St World) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite link bytes runtime (State.initial sourceEntry process call.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep runtime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep runtime (optimizePrograms passes target)))) ∧
      (∀ R, (∀ pc cost, costs pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine costs) R →
        ∀ n before trace after, EventReductionRun (a64RedsBackend e.buf.val) costs n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) := by
  obtain ⟨out, e, addr, pending, he, hb, hzero, hfirst, hlast, hsim⟩ :=
    Sim.a64_emit_ops_sim e0 ops labels safepoints pb hf hl hbuf hsize
  obtain ⟨selected, native, initial⟩ := selectedOf e addr pending hzero hfirst hlast hsim
  obtain ⟨original, sourceEntry, byteProgram, sourceExport, finite, infinite, preemption, bound⟩ :=
    beam_bytes_after_production_pipeline_to_native pipeline passes link bytes runtime validRuntime
      beamModule decoded supported decodedSource selected call process linked valid entry initial
  exact ⟨out, e, addr, pending, original, sourceEntry, selected, native,
    he, hb, hzero, hfirst, hlast, hsim, byteProgram, sourceExport, finite, infinite, preemption,
    fun R pos cert n before trace after run noYield => bound R pos cert n before trace after run noYield⟩

/-- CompCert-style end-to-end x86-64 theorem connecting raw `.beam` bytes
(`beam.decode_module`), any sequentially composed `ProductionPipeline` (all 25
closed extracted production pass stages + GVN/LICM/Fold/Peephole/DCE), and the
real extracted x86-64 byte emitter (`encode.x86_64.emit_ops`):
produces the exact emitted x86-64 machine-code buffer `e.buf.val`, forward
simulation `X86Match`, finite observable trace refinement, infinite
visible-prefix equivalence, reachable local preemption preservation, and the
x86-64 `r14` soft-realtime preemption step bound. -/
theorem beam_bytes_after_production_pipeline_to_x86 {contract : ProgramPassContract}
    {source target : FullSsa.Program} (pipeline : ProductionPipeline contract source target)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (validRuntime : contract runtime)
    (beamModule : beam.BeamModule) (decoded : beam.decode_module bytes = ok (.Ok beamModule))
    (supported : Representable link beamModule)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source)))
    (e0 : encode.x86_64.X86Emitter) (ops : Slice mach.MachOp)
    (labels : U32) (safepoints : Usize) (pb : U32)
    (hf : ∀ (i : Nat) (op : mach.MachOp), ops.val[i]? = some op → Sim.FragX86 op)
    (hl : Sim.LocalLabels ops.val labels.val)
    (hbuf : e0.buf.val.length + 10 * ops.val.length < U32.max)
    (hsize : 10 * ops.val.length < 2147483648)
    (abi : EventABI Sim.X86St World) (costs : Nat → Option Nat)
    (layout : Sim.SsaToMach.FullTrace.Placement)
    (call : ExportedCall) (process : Process World)
    (linked : (optimizePrograms passes target).RuntimeLinked runtime)
    (valid : call.ValidFor (optimizePrograms passes target))
    {targetEntry : Point} (entry : call.entry (optimizePrograms passes target) = some targetEntry)
    (selectedOf : ∀ (e : encode.x86_64.X86Emitter) (addr : Nat → Nat),
      addr 0 = e0.buf.val.length →
      Mach.ForwardSim (Sim.machLTS ops.val) (x86LTS e.buf.val) (Sim.X86Match addr) →
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi runtime (x86RedsBackend e.buf.val) costs
          (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes target) layout))
        (native : EventState Sim.X86St World),
        selected.represents (State.initial targetEntry process call.args) native) :
    ∃ out e addr original sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi runtime (x86RedsBackend e.buf.val) costs
          (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes target) layout))
        (native : EventState Sim.X86St World),
      encode.x86_64.emit_ops e0 ops labels safepoints pb = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      Mach.ForwardSim (Sim.machLTS ops.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram link bytes original ∧
      call.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces link bytes runtime (State.initial sourceEntry process call.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.X86St World) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite link bytes runtime (State.initial sourceEntry process call.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep runtime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep runtime (optimizePrograms passes target)))) ∧
      (∀ R, (∀ pc cost, costs pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine costs) R →
        ∀ n before trace after, EventReductionRun (x86RedsBackend e.buf.val) costs n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) := by
  obtain ⟨out, e, addr, he, hb, hzero, hsim⟩ :=
    Sim.x86_emit_ops_sim e0 ops labels safepoints pb hf hl hbuf hsize
  obtain ⟨selected, native, initial⟩ := selectedOf e addr hzero hsim
  obtain ⟨original, sourceEntry, byteProgram, sourceExport, finite, infinite, preemption, bound⟩ :=
    beam_bytes_after_production_pipeline_to_native pipeline passes link bytes runtime validRuntime
      beamModule decoded supported decodedSource selected call process linked valid entry initial
  exact ⟨out, e, addr, original, sourceEntry, selected, native,
    he, hb, hzero, hsim, byteProgram, sourceExport, finite, infinite, preemption,
    fun R pos cert n before trace after run noYield => bound R pos cert n before trace after run noYield⟩

end BeamcProofs.Opt.FullPassSound
