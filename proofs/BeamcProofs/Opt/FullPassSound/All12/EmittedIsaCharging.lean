import BeamcProofs.Opt.FullPassSound.All12.EmittedIsaRefinement

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result beamc_core
open Frontend Spec FullMachine
open Sim (EventABI EventEdge EventFinal EventPath EventReductionRun EventState RedsBackend redsNat
  a64LTS a64RedsBackend x86LTS x86RedsBackend)
open Sim.BeamToSsa (byteTraces byteInfinite decodeToFullSsa)
open Sim.BeamToSsa.FullTrace (compile)
open Sim.EndToEnd (TraceSelection SelectedTrace a64Init a64Init_match x86Init x86Init_match)

section ChargingSelection

/-- ISA-independent `MachOp`-level selection certificate supporting general
non-zero reduction charging (`costs : Nat → Option Nat`), including real
`RedsCheck` counter decrements and `Event.evYield` preemption branches. -/
structure ChargingMachOpSelection {World : Type} (ops : List mach.MachOp) (runtime : Runtime World)
    (machStep : FullMachine.State World → TracedStep (FullMachine.State World)) where
  represents : FullMachine.State World → Sim.MState × World → Prop
  group : Sim.MState × World → Trace → Sim.MState × World → Prop
  stops : Sim.MState × World → Trace → Final → Prop
  groupWorld : ∀ s tr t, group s tr t → s.2 = t.2
  stopFinal : ∀ s tr final, stops s tr final →
    (∃ v, tr = [.evReturn v] ∧ final = .returned v) ∨
    (∃ e, tr = [.evExit e] ∧ final = .exited e)
  step : ∀ src s tr t, represents src s → group s tr t →
    ∃ src' events, machStep src = .next events src' ∧ represents src' t ∧
      eraseYields tr = eraseYields events
  finish : ∀ src s tr final, represents src s → stops s tr final →
    ∃ events, machStep src = .done events final ∧ eraseYields tr = eraseYields events

/-- Every zero-cost `MachOpSelection` embeds into `ChargingMachOpSelection`. -/
def MachOpSelection.toCharging {World : Type} {ops : List mach.MachOp}
    {runtime : Runtime World} {machStep : FullMachine.State World → TracedStep (FullMachine.State World)}
    (sel : MachOpSelection ops runtime machStep) :
    ChargingMachOpSelection ops runtime machStep where
  represents := sel.represents
  group := sel.group
  stops := sel.stops
  groupWorld s tr t hg := (sel.groupPath s tr t hg).2.1
  stopFinal := sel.stopFinal
  step := sel.step
  finish := sel.finish

/-- Lift any `EventReductionRun` (arbitrary mix of ordinary instructions and
reduction-charging checks, both quiet decrements and `evYield` branches) into an
`EventPath` under the same general `costs : Nat → Option Nat`. -/
theorem eventReductionRun_to_eventPath {World : Type} {I : Mach.LTS}
    {abi : EventABI I.St World} {runtime : Runtime World} {reds : RedsBackend I.St}
    {costs : Nat → Option Nat}
    (ordinaryStep : ∀ s s', reds.ordinary s s' → I.step s none s')
    {n : Nat} {s t : I.St} {tr : Trace} {w : World}
    (run : EventReductionRun reds costs n s tr t) :
    EventPath (EventEdge I abi runtime reds costs) ⟨s, w⟩ tr ⟨t, w⟩ := by
  induction run with
  | nil s => exact .refl _
  | @cons s mid t n taken tr hstep _ ih =>
    generalize hev : Sim.redsEvent taken = ev at hstep
    cases hstep with
    | ordinary hnone hord =>
      cases taken with
      | false =>
        exact EventPath.step (EventEdge.instruction hnone (ordinaryStep _ _ hord)) ih
      | true =>
        simp [Sim.redsEvent] at hev
    | @check _ cost taken' hsome hchk =>
      have ht : taken = taken' := by
        cases taken <;> cases taken' <;> simp [Sim.redsEvent] at hev ⊢
      subst ht
      exact EventPath.step (EventEdge.reduction hsome hchk) ih

/-- Compose any ISA-independent `ChargingMachOpSelection` with a byte-emitter
match relation and a general reduction-charging cost map `costs : Nat → Option Nat`
into a full `TraceSelection` over the emitted native LTS. -/
noncomputable def ChargingMachOpSelection.toTraceSelection {World : Type} {ops : List mach.MachOp}
    {runtime : Runtime World} {machStep : FullMachine.State World → TracedStep (FullMachine.State World)}
    {I : Mach.LTS} {abi : EventABI I.St World} {reds : RedsBackend I.St}
    {costs : Nat → Option Nat} {matchIsa : Sim.MState → I.St → Prop}
    (sel : ChargingMachOpSelection ops runtime machStep)
    (ordinaryStep : ∀ s s', reds.ordinary s s' → I.step s none s')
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
    TraceSelection I abi runtime reds costs machStep where
  represents src cpu := ∃ m, sel.represents src (m, cpu.world) ∧ matchIsa m cpu.cpu
  group a tr b :=
    ∃ m₁ m₂ n, sel.group (m₁, a.world) tr (m₂, b.world) ∧
      matchIsa m₁ a.cpu ∧ matchIsa m₂ b.cpu ∧ EventReductionRun reds costs n a.cpu tr b.cpu
  stops a tr final :=
    ∃ m, sel.stops (m, a.world) tr final ∧ matchIsa m a.cpu
  groupPath := by
    rintro a tr b ⟨m₁, m₂, n, hgrp, _, _, hrun⟩
    have hw := sel.groupWorld _ _ _ hgrp
    cases a; cases b; simp only at hw; subst hw
    exact eventReductionRun_to_eventPath ordinaryStep hrun
  stopPath := by
    rintro a tr final ⟨m, hstop, hmatch⟩
    rcases sel.stopFinal _ _ _ hstop with ⟨v, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · exact ⟨a, [], [.evReturn v], .refl _, EventFinal.returned (abiReturn m a.cpu a.world v hmatch hstop), rfl⟩
    · exact ⟨a, [], [.evExit e], .refl _, EventFinal.exited (abiExit m a.cpu a.world e hmatch hstop), rfl⟩
  step := by
    rintro src a tr b ⟨m₀, hrep, hmatch₀⟩ ⟨m₁, m₂, _, hgrp, hmatch₁, hmatch₂, _⟩
    have hrep₁ := matchGroup m₀ m₁ m₂ a.cpu tr a.world b.world hmatch₀ hmatch₁ hgrp src hrep
    obtain ⟨src', events, hstep, hrep', hobs⟩ := sel.step src _ tr _ hrep₁ hgrp
    exact ⟨src', events, hstep, ⟨m₂, hrep', hmatch₂⟩, hobs⟩
  finish := by
    rintro src a tr final ⟨m₀, hrep, hmatch₀⟩ ⟨m₁, hstop, hmatch₁⟩
    have hrep₁ := matchStop m₀ m₁ a.cpu tr final a.world hmatch₀ hmatch₁ hstop src hrep
    exact sel.finish src _ tr final hrep₁ hstop

private theorem a64Ordinary_step (code : List U8) (s s' : Sim.A64St)
    (h : (a64RedsBackend code).ordinary s s') : (a64LTS code).step s none s' := by
  rcases h with ⟨_, _, hf, hd, _, he⟩
  exact Sim.a64_step hf hd he

private theorem x86Ordinary_step (code : List U8) (s s' : Sim.X86St)
    (h : (x86RedsBackend code).ordinary s s') : (x86LTS code).step s none s' := by
  rcases h with ⟨_, _, hf, hd, _, he⟩
  exact Sim.x86_step hf hd he

/-- Direct CompCert-style AArch64 end-to-end theorem with general non-zero
reduction charging `costs : Nat → Option Nat`: takes an ISA-independent
`ChargingMachOpSelection` (no abstract `selectedOf` callback!) and activates
the full AArch64 `x27` soft-realtime preemption bound under `costs`. -/
theorem beam_bytes_after_production_pipeline_to_a64_charging {contract : ProgramPassContract}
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
    (machSel : ChargingMachOpSelection ops.val runtime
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
        ∀ n before trace after,
          EventReductionRun (a64RedsBackend e.buf.val) costs n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) :=
  beam_bytes_after_production_pipeline_to_a64 pipeline passes link bytes runtime validRuntime
    beamModule decoded supported decodedSource e0 ops labels safepoints pb hf hl hbuf hsize
    abi costs layout call process linked valid entry
    (fun e addr pending _ hfirst hlast _ =>
      let selected := machSel.toTraceSelection (a64Ordinary_step e.buf.val)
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

/-- Direct CompCert-style x86-64 end-to-end theorem with general non-zero
reduction charging `costs : Nat → Option Nat`: takes an ISA-independent
`ChargingMachOpSelection` (no abstract `selectedOf` callback!) and activates
the full x86-64 `r14` soft-realtime preemption bound under `costs`. -/
theorem beam_bytes_after_production_pipeline_to_x86_charging {contract : ProgramPassContract}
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
    (machSel : ChargingMachOpSelection ops.val runtime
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
        ∀ n before trace after,
          EventReductionRun (x86RedsBackend e.buf.val) costs n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) :=
  beam_bytes_after_production_pipeline_to_x86 pipeline passes link bytes runtime validRuntime
    beamModule decoded supported decodedSource e0 ops labels safepoints pb hf hl hbuf hsize
    abi costs layout call process linked valid entry
    (fun e addr _ _ =>
      let selected := machSel.toTraceSelection (x86Ordinary_step e.buf.val)
        (matchGroup addr) (matchStop addr) (abiReturn addr) (abiExit addr)
      let i0 := x86Init addr m0
      have hmatch0 : Sim.X86Match addr m0 i0 := x86Init_match addr m0 hm0Ov
      ⟨selected, ⟨i0, process.world⟩, ⟨m0, hm0Rep, hmatch0⟩⟩)

end ChargingSelection

end BeamcProofs.Opt.FullPassSound
