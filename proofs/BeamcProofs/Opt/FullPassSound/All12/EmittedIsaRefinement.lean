import BeamcProofs.Opt.FullPassSound.All12.NativeRefinement
import BeamcProofs.Sim.EndToEnd.A64
import BeamcProofs.Sim.EndToEnd.X86
import BeamcProofs.Sim.MachToIsa.A64Reds
import BeamcProofs.Sim.MachToIsa.X86Reds

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result beamc_core
open Frontend Spec FullMachine
open Sim (EventABI EventEdge EventFinal EventPath EventReductionRun EventState RedsBackend redsNat
  a64LTS a64RedsBackend x86LTS x86RedsBackend)
open Sim.BeamToSsa (byteTraces byteInfinite decodeToFullSsa)
open Sim.BeamToSsa.FullTrace (compile)
open Sim.EndToEnd (TraceSelection SelectedTrace a64Init a64Init_match x86Init x86Init_match)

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

section DirectSelection

/-- Pure, ISA-independent `MachOp`-level selection certificate relating
`SsaToMach.FullTrace.step` to `Sim.machLTS ops`. Composed automatically with
either `a64_emit_ops_sim` or `x86_emit_ops_sim` into a full `TraceSelection`
on the emitted native bytes, eliminating manual `selectedOf` callbacks. -/
structure MachOpSelection {World : Type} (ops : List mach.MachOp) (runtime : Runtime World)
    (machStep : FullMachine.State World → TracedStep (FullMachine.State World)) where
  represents : FullMachine.State World → Sim.MState × World → Prop
  group : Sim.MState × World → Trace → Sim.MState × World → Prop
  stops : Sim.MState × World → Trace → Final → Prop
  groupPath : ∀ s tr t, group s tr t →
    tr = [] ∧ s.2 = t.2 ∧ Mach.Star (Sim.machLTS ops) s.1 [] t.1
  stopFinal : ∀ s tr final, stops s tr final →
    (∃ v, tr = [.evReturn v] ∧ final = .returned v) ∨
    (∃ e, tr = [.evExit e] ∧ final = .exited e)
  step : ∀ src s tr t, represents src s → group s tr t →
    ∃ src' events, machStep src = .next events src' ∧ represents src' t ∧
      eraseYields tr = eraseYields events
  finish : ∀ src s tr final, represents src s → stops s tr final →
    ∃ events, machStep src = .done events final ∧ eraseYields tr = eraseYields events

private theorem star_to_zeroCost_eventPath {World : Type} {I : Mach.LTS}
    {abi : EventABI I.St World} {runtime : Runtime World} {reds : RedsBackend I.St}
    {s t : I.St} {w : World} (h : Mach.Star I s [] t) :
    EventPath (EventEdge I abi runtime reds (fun _ => none)) ⟨s, w⟩ [] ⟨t, w⟩ := by
  have go : ∀ {a b : I.St} {tr : List Mach.Obs}, Mach.Star I a tr b → tr = [] →
      EventPath (EventEdge I abi runtime reds (fun _ => none)) ⟨a, w⟩ [] ⟨b, w⟩ := by
    intro a b tr hrun
    induction hrun with
    | refl => intro _; exact .refl _
    | @step x y z ev rest hstep _ ih =>
      intro htr
      cases ev with
      | some _ => simp at htr
      | none =>
        have hedge : EventEdge I abi runtime reds (fun _ => none) ⟨x, w⟩ [] ⟨y, w⟩ :=
          EventEdge.instruction rfl hstep
        simpa only [List.nil_append] using EventPath.step hedge (ih htr)
  exact go h rfl

/-- Compose any ISA-independent `MachOpSelection` with a byte-emitter
`Mach.ForwardSim` (`a64_emit_ops_sim` or `x86_emit_ops_sim`) into a full
`TraceSelection` over the emitted native LTS. -/
noncomputable def MachOpSelection.toTraceSelection {World : Type} {ops : List mach.MachOp}
    {runtime : Runtime World} {machStep : FullMachine.State World → TracedStep (FullMachine.State World)}
    {I : Mach.LTS} {abi : EventABI I.St World} {reds : RedsBackend I.St}
    {matchIsa : Sim.MState → I.St → Prop}
    (sel : MachOpSelection ops runtime machStep)
    (matchGroup : ∀ m₀ m₁ m₂ cpu tr w₁ w₂, matchIsa m₀ cpu → matchIsa m₁ cpu →
      sel.group (m₁, w₁) tr (m₂, w₂) →
      ∀ src, sel.represents src (m₀, w₁) → sel.represents src (m₁, w₁))
    (matchStop : ∀ m₀ m₁ cpu tr final w, matchIsa m₀ cpu → matchIsa m₁ cpu →
      sel.stops (m₁, w) tr final →
      ∀ src, sel.represents src (m₀, w) → sel.represents src (m₁, w))
    (abiReturn : ∀ m cpu w v, matchIsa m cpu →
      sel.stops (m, w) [.evReturn v] (.returned v) → abi.returnAt cpu v)
    (abiExit : ∀ m cpu w e, matchIsa m cpu →
      sel.stops (m, w) [.evExit e] (.exited e) → abi.exitAt cpu e) :
    TraceSelection I abi runtime reds (fun _ => none) machStep where
  represents src cpu := ∃ m, sel.represents src (m, cpu.world) ∧ matchIsa m cpu.cpu
  group a tr b :=
    ∃ m₁ m₂, sel.group (m₁, a.world) tr (m₂, b.world) ∧
      matchIsa m₁ a.cpu ∧ matchIsa m₂ b.cpu ∧ Mach.Star I a.cpu [] b.cpu
  stops a tr final :=
    ∃ m, sel.stops (m, a.world) tr final ∧ matchIsa m a.cpu
  groupPath := by
    rintro a tr b ⟨m₁, m₂, hgrp, _, _, hstar⟩
    obtain ⟨rfl, hw, _⟩ := sel.groupPath _ _ _ hgrp
    cases a; cases b; simp only at hw; subst hw
    exact star_to_zeroCost_eventPath hstar
  stopPath := by
    rintro a tr final ⟨m, hstop, hmatch⟩
    rcases sel.stopFinal _ _ _ hstop with ⟨v, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · exact ⟨a, [], [.evReturn v], .refl _, EventFinal.returned (abiReturn m a.cpu a.world v hmatch hstop), rfl⟩
    · exact ⟨a, [], [.evExit e], .refl _, EventFinal.exited (abiExit m a.cpu a.world e hmatch hstop), rfl⟩
  step := by
    rintro src a tr b ⟨m₀, hrep, hmatch₀⟩ ⟨m₁, m₂, hgrp, hmatch₁, hmatch₂, _⟩
    have hrep₁ := matchGroup m₀ m₁ m₂ a.cpu tr a.world b.world hmatch₀ hmatch₁ hgrp src hrep
    obtain ⟨src', events, hstep, hrep', hobs⟩ := sel.step src _ tr _ hrep₁ hgrp
    exact ⟨src', events, hstep, ⟨m₂, hrep', hmatch₂⟩, hobs⟩
  finish := by
    rintro src a tr final ⟨m₀, hrep, hmatch₀⟩ ⟨m₁, hstop, hmatch₁⟩
    have hrep₁ := matchStop m₀ m₁ a.cpu tr final a.world hmatch₀ hmatch₁ hstop src hrep
    exact sel.finish src _ tr final hrep₁ hstop

/-- Direct CompCert-style AArch64 end-to-end theorem: takes an ISA-independent
`MachOpSelection` (no abstract `selectedOf` callback!) and automatically
composes it with `encode.aarch64.emit_ops` (`a64_emit_ops_sim`) into a full
`TraceSelection` on `a64LTS e.buf.val`. -/
theorem beam_bytes_after_production_pipeline_to_a64_direct {contract : ProgramPassContract}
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
    (abi : EventABI Sim.A64St World) (layout : Sim.SsaToMach.FullTrace.Placement)
    (call : ExportedCall) (process : Process World)
    (linked : (optimizePrograms passes target).RuntimeLinked runtime)
    (valid : call.ValidFor (optimizePrograms passes target))
    {targetEntry : Point} (entry : call.entry (optimizePrograms passes target) = some targetEntry)
    (machSel : MachOpSelection ops.val runtime
      (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes target) layout))
    (m0 : Sim.MState)
    (hm0Pc : m0.pc = 0) (hm0Ov : m0.mulOverflow = none)
    (hm0Rep : machSel.represents (State.initial targetEntry process call.args) (m0, process.world))
    (matchGroup : ∀ addr pending m₀ m₁ m₂ cpu tr w₁ w₂,
      pending 0 = none → pending ops.val.length = none →
      Sim.A64FusedMatch addr pending m₀ cpu → Sim.A64FusedMatch addr pending m₁ cpu →
      machSel.group (m₁, w₁) tr (m₂, w₂) →
      ∀ src, machSel.represents src (m₀, w₁) → machSel.represents src (m₁, w₁))
    (matchStop : ∀ addr pending m₀ m₁ cpu tr final w,
      pending 0 = none → pending ops.val.length = none →
      Sim.A64FusedMatch addr pending m₀ cpu → Sim.A64FusedMatch addr pending m₁ cpu →
      machSel.stops (m₁, w) tr final →
      ∀ src, machSel.represents src (m₀, w) → machSel.represents src (m₁, w))
    (abiReturn : ∀ addr pending m cpu w v,
      pending ops.val.length = none →
      Sim.A64FusedMatch addr pending m cpu →
      machSel.stops (m, w) [.evReturn v] (.returned v) → abi.returnAt cpu v)
    (abiExit : ∀ addr pending m cpu w e,
      pending ops.val.length = none →
      Sim.A64FusedMatch addr pending m cpu →
      machSel.stops (m, w) [.evExit e] (.exited e) → abi.exitAt cpu e) :
    ∃ out e addr pending original sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi runtime (a64RedsBackend e.buf.val)
          (fun _ => none)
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
      (∀ R, (∀ pc cost, (fun _ : Nat => (none : Option Nat)) pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine (fun _ => none)) R →
        ∀ n before trace after,
          EventReductionRun (a64RedsBackend e.buf.val) (fun _ => none) n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) :=
  beam_bytes_after_production_pipeline_to_a64 pipeline passes link bytes runtime validRuntime
    beamModule decoded supported decodedSource e0 ops labels safepoints pb hf hl hbuf hsize
    abi (fun _ => none) layout call process linked valid entry
    (fun _ addr pending _ hfirst hlast _ =>
      let selected := machSel.toTraceSelection
        (fun m₀ m₁ m₂ cpu tr w₁ w₂ hm₀ hm₁ hg src hr =>
          matchGroup addr pending m₀ m₁ m₂ cpu tr w₁ w₂ hfirst hlast hm₀ hm₁ hg src hr)
        (fun m₀ m₁ cpu tr fin w hm₀ hm₁ hs src hr =>
          matchStop addr pending m₀ m₁ cpu tr fin w hfirst hlast hm₀ hm₁ hs src hr)
        (fun m cpu w v hm hs => abiReturn addr pending m cpu w v hlast hm hs)
        (fun m cpu w ex hm hs => abiExit addr pending m cpu w ex hlast hm hs)
      let i0 := a64Init addr m0
      have hmatch0 : Sim.A64FusedMatch addr pending m0 i0 :=
        (Sim.a64_fused_match_boundary (hm0Pc ▸ hfirst)).mpr (a64Init_match addr m0 hm0Ov)
      ⟨selected, ⟨i0, process.world⟩, ⟨m0, hm0Rep, hmatch0⟩⟩)

/-- Direct CompCert-style x86-64 end-to-end theorem: takes an ISA-independent
`MachOpSelection` (no abstract `selectedOf` callback!) and automatically
composes it with `encode.x86_64.emit_ops` (`x86_emit_ops_sim`) into a full
`TraceSelection` on `x86LTS e.buf.val`. -/
theorem beam_bytes_after_production_pipeline_to_x86_direct {contract : ProgramPassContract}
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
    (abi : EventABI Sim.X86St World) (layout : Sim.SsaToMach.FullTrace.Placement)
    (call : ExportedCall) (process : Process World)
    (linked : (optimizePrograms passes target).RuntimeLinked runtime)
    (valid : call.ValidFor (optimizePrograms passes target))
    {targetEntry : Point} (entry : call.entry (optimizePrograms passes target) = some targetEntry)
    (machSel : MachOpSelection ops.val runtime
      (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes target) layout))
    (m0 : Sim.MState) (hm0Ov : m0.mulOverflow = none)
    (hm0Rep : machSel.represents (State.initial targetEntry process call.args) (m0, process.world))
    (matchGroup : ∀ addr m₀ m₁ m₂ cpu tr w₁ w₂,
      Sim.X86Match addr m₀ cpu → Sim.X86Match addr m₁ cpu →
      machSel.group (m₁, w₁) tr (m₂, w₂) →
      ∀ src, machSel.represents src (m₀, w₁) → machSel.represents src (m₁, w₁))
    (matchStop : ∀ addr m₀ m₁ cpu tr final w,
      Sim.X86Match addr m₀ cpu → Sim.X86Match addr m₁ cpu →
      machSel.stops (m₁, w) tr final →
      ∀ src, machSel.represents src (m₀, w) → machSel.represents src (m₁, w))
    (abiReturn : ∀ addr m cpu w v,
      Sim.X86Match addr m cpu →
      machSel.stops (m, w) [.evReturn v] (.returned v) → abi.returnAt cpu v)
    (abiExit : ∀ addr m cpu w e,
      Sim.X86Match addr m cpu →
      machSel.stops (m, w) [.evExit e] (.exited e) → abi.exitAt cpu e) :
    ∃ out e addr original sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi runtime (x86RedsBackend e.buf.val)
          (fun _ => none)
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
      (∀ R, (∀ pc cost, (fun _ : Nat => (none : Option Nat)) pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine (fun _ => none)) R →
        ∀ n before trace after,
          EventReductionRun (x86RedsBackend e.buf.val) (fun _ => none) n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) :=
  beam_bytes_after_production_pipeline_to_x86 pipeline passes link bytes runtime validRuntime
    beamModule decoded supported decodedSource e0 ops labels safepoints pb hf hl hbuf hsize
    abi (fun _ => none) layout call process linked valid entry
    (fun _ addr _ _ =>
      let selected := machSel.toTraceSelection (matchGroup addr) (matchStop addr)
        (abiReturn addr) (abiExit addr)
      let i0 := x86Init addr m0
      have hmatch0 : Sim.X86Match addr m0 i0 := x86Init_match addr m0 hm0Ov
      ⟨selected, ⟨i0, process.world⟩, ⟨m0, hm0Rep, hmatch0⟩⟩)

end DirectSelection

end BeamcProofs.Opt.FullPassSound
