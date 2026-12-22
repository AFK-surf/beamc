import BeamcProofs.Top
import BeamcProofs.Sim.F0.Hop
import BeamcProofs.Sim.F0.NoStackExit

/-!
# F0: the backend composition from the two hops

`BACKEND-COMPOSE` on F0 (B6): the `BackendSim` deliverables (`simulates`, `progress`) of the
lowered program, built from

* the **second hop** (V2, `Sim/F0/Hop.lean`): `MachEv` into the resumed lowered program,
  `f0_simulates` / `f0_progress`, under its premises `HopOk`, `TraceReprTotal` (x86-64: `FrameEnterTotal` from `HopOk.fits`, `frameEnterTotal_x86`);
* the **first hop** (native edges into `MachEv`, Front B / K2), as three premises:
  - `outer`: a `RankedSimulationRel` of the native edges into `MachEv` whose guard is the call-site
    guard `MachEv.Guard`;
  - `bootStart` (F0-BOOT): every booted native state is related, with nothing owed, to a `MachEv`
    boot state (`MachEv.Init`, `BootOk`) of the function the lowered entry starts;
  - `local_`: its local progress. A native state related to a `MachEv` state with no `fault` ahead
    (`NoFaultAhead`) that steps, ends or is an instance-level fail-stop (`MachEv.Halts`) or a kill (`MachEv.Killed`) steps, ends,
    or is at `failStopAt` or `envEndAt` (where a kill goes).

**Terminals.** The finals are the same on all three levels (`Final`): `outer.finished` maps a native
`EventFinal` to a `MachEv.Ends` with the same final, the second hop maps that to the source's. The
middle terminals without a final are `MachEv.Halts` and `MachEv.Killed` (mapped by `local_`) and
`MachEv.StackExit`, which F0 never reaches: its selected functions contain no `GrowStack`
(`f0_stackExit_absent`, from `prog.funcs = f0Funcs`). So `local_` needs no `StackExit` case and
the top level no `StackExit` slot on F0.

**`compose`'s antecedents.** `OpenObligations.compose` takes `DriverAgrees obj img` and
`model.Coherent`; `f0_end_to_end` builds it as `fun _ _ => …` and hands them to none of the
premises here. That is on purpose and loses nothing: in `f0_end_to_end` both are in the scope of
the first hop's parameters, given by the caller who supplies them (`DriverAgrees obj img` is
`trace.agrees`, `RunTrace.agrees`; `model.Coherent` is the theorem's `coherent`). The first hop on x86-64 uses the first two (the prefix
`obj.text = img.text ++ pad` with the image's relocations, and `Coherent` for `evApply`); the
second hop (`HopOk`, `TraceReprTotal`) is about `prog` / `cert` only and
uses none of them. The generic `compose` takes them because the generic theorem has no `trace`.
-/

namespace BeamcProofs.Top.F0

open Aeneas Aeneas.Std
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (Arch Abi Prog ThunkKind abiTable Init Halts StackExit Guard Ends)
open BeamcProofs.Sim.MachRel (Cert)
open BeamcProofs.Sim.F0 (HopOk BootOk TraceReprTotal MidStop f0Funcs
  f0_stackExit_absent f0_simulates f0_progress frameEnterTotal_x86)
open BeamcProofs.Opt.FullPassSound (ExportedCall StepFn)

variable {World : Type} {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
  {model : NativeModel isa.St World} {obj : Image} {abi : Abi} {prog : Prog} {cert : Cert}
  {p : BeamcCore.Opt.ssa.SsaProgram} {lowered : FullSsa.Program}
  {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
  {exportOf : Nat → Nat → Nat → Option (BitVec 64)}

/-- The first hop's relation: native edges into `MachEv` on x86-64, guarded by the call-site
guard. -/
abbrev FirstHop (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World) (obj : Image) (abi : Abi) (prog : Prog)
    (thunkOf : Nat → Option ThunkKind) (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) :=
  RankedSimulationRel (NativeEdge isa reds model obj) (EventFinal model.abi)
    (MachEvStep Arch.x86 abi prog (abiTable (W := World) Arch.x86 thunkOf unpack exportOf)
      model.runtime)
    (Ends Arch.x86 abi prog (abiTable (W := World) Arch.x86 thunkOf unpack exportOf))
    (Guard Arch.x86 abi prog (abiTable (W := World) Arch.x86 thunkOf unpack exportOf))

/-- **F0-BOOT**: a booted native state is related to a `MachEv` boot state of the function the
lowered entry of the call starts. -/
abbrev BootStart (model : NativeModel isa.St World) (obj : Image) (abi : Abi) (prog : Prog)
    (cert : Cert) (lowered : FullSsa.Program) (thunkOf : Nat → Option ThunkKind)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64))
    (outer : FirstHop isa reds model obj abi prog thunkOf unpack exportOf) : Prop :=
  ∀ call process native, model.boot obj call process native → ∀ point,
    call.entry lowered = some point →
    ∃ s0 f fc, outer.related native s0 [] ∧ Init Arch.x86 abi prog f s0 ∧
      cert.funcs s0.func = some fc ∧ BootOk Arch.x86 abi prog model.runtime s0 fc process call.args ∧
      point = ⟨fc.modAtom, fc.base⟩

/-- **The first hop's local progress** on F0: the middle terminals are the instance-level
fail-stops `MachEv.Halts` and the kill `MachEv.Killed` (no `StackExit`, `f0_stackExit_absent`). The `MachEv` state has
no `fault` ahead (`NoFaultAhead`, lead ruling 12-11 08:56, `ud2` (ii)), in every case: the
second hop supplies it (`hop_noBadAhead` with `fault_dead`, in `progress_of_hops_avoid`), so a
target state whose middle state is only silent steps before a `Trap` needs no first-hop progress. -/
abbrev FirstHopLocal (outer : FirstHop isa reds model obj abi prog thunkOf unpack exportOf) : Prop :=
  ∀ {t m owed}, outer.related t m owed →
    Guard Arch.x86 abi prog (abiTable (W := World) Arch.x86 thunkOf unpack exportOf) m →
    Sim.F0.NoFaultAhead Arch.x86 abi prog (abiTable (W := World) Arch.x86 thunkOf unpack exportOf)
      model.runtime m →
    ((∃ trace m', MachEvStep Arch.x86 abi prog (abiTable (W := World) Arch.x86 thunkOf unpack
        exportOf) model.runtime m trace m') ∨
      (∃ last final, Ends Arch.x86 abi prog (abiTable (W := World) Arch.x86 thunkOf unpack
        exportOf) m last final) ∨
      Halts Arch.x86 abi prog (abiTable (W := World) Arch.x86 thunkOf unpack exportOf) m ∨
      (∃ trace, MachEv.Killed Arch.x86 abi prog (abiTable (W := World) Arch.x86 thunkOf unpack
        exportOf) m trace)) →
    (∃ events t', NativeEdge isa reds model obj t events t') ∨
      (∃ last final, EventFinal model.abi t last final) ∨ model.abi.failStopAt t.cpu ∨
        ∃ e, model.abi.envEndAt t.cpu t.world e

/-- A native simulation whose source ends are up to exit stack traces (the first hop composed with
the template hop, `TemplateSim.sim`) gives one between the stripped semantics, as
`NativeSimulation.strip` does for an exact one. -/
noncomputable def _root_.BeamcProofs.Top.NativeSimulation.stripUpTo {St W : Type}
    {edge : EventState St W → Trace → EventState St W → Prop} {abi : EventABI St W}
    {middle : StepFn (State W)}
    (sim : RankedSimulationRel edge (EventFinal abi) (stepEdge (resumeStep middle))
      (EndsUpTo (stepEnds (resumeStep middle)))) :
    NativeSimulation (stripEdge edge) (EventFinal abi.strip) (resumeStep (stripStep middle)) :=
  (RankedSimulationRel.stripUpTo sim).mono (fun h => h)
    (fun ended => by rw [eventFinal_strip] at ended; exact ended) (fun h => h) (fun h => h)

theorem _root_.BeamcProofs.Top.NativeSimulation.stripUpTo_related {St W : Type}
    {edge : EventState St W → Trace → EventState St W → Prop} {abi : EventABI St W}
    {middle : StepFn (State W)}
    (sim : RankedSimulationRel edge (EventFinal abi) (stepEdge (resumeStep middle))
      (EndsUpTo (stepEnds (resumeStep middle)))) {native : EventState St W}
    {s : State W} (related : sim.related native s []) :
    (NativeSimulation.stripUpTo sim).related native s [] :=
  ⟨[], related, rfl⟩

/-- **`BackendSim.simulates` on F0**, from the two hops (ends up to exit stack traces). -/
theorem f0_backend_simulates
    {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    (ok : HopOk World Arch.x86 abi prog cert p funIndex lowered thunkOf unpack exportOf)
    (applyFree : Sim.F0.F0ApplyFree model.runtime prog)
    (exportsFree : Sim.F0.ExportsApplyFree model.runtime lowered)
    (outer : FirstHop isa reds model obj abi prog thunkOf unpack exportOf)
    (bootStart : BootStart model obj abi prog cert lowered thunkOf unpack exportOf outer)
    (arr : model.runtime.ArrivalsOk prog.f0Adm) :
    ∀ call process native, model.boot obj call process native → ∀ point,
      call.entry lowered = some point →
      SafeFrom (FullSsa.step model.runtime lowered) (State.initial point process call.args) →
      ∃ sim : RankedSimulationRel (NativeEdge isa reds model obj) (EventFinal model.abi)
          (stepEdge (resumeStep (FullSsa.step model.runtime lowered)))
          (EndsUpTo (stepEnds (resumeStep (FullSsa.step model.runtime lowered)))),
        sim.related native (State.initial point process call.args) [] := by
  intro call process native booted point entry safe
  obtain ⟨s0, f, fc, related, init, hfc, boot, rfl⟩ := bootStart call process native booted point entry
  exact f0_simulates ok applyFree exportsFree (frameEnterTotal_x86 ok.fits) outer related init hfc boot arr safe

/-- **`BackendSim.progress` on F0** (in the shape of `simulates`: from the lowered entry, under the
lowered program's safety), from the two hops. -/
theorem f0_backend_progress
    {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    (ok : HopOk World Arch.x86 abi prog cert p funIndex lowered thunkOf unpack exportOf)
    (applyFree : Sim.F0.F0ApplyFree model.runtime prog)
    (exportsFree : Sim.F0.ExportsApplyFree model.runtime lowered)
    (traces : TraceReprTotal abi)
    (funcs : prog.funcs = f0Funcs)
    (outer : FirstHop isa reds model obj abi prog thunkOf unpack exportOf)
    (bootStart : BootStart model obj abi prog cert lowered thunkOf unpack exportOf outer)
    (local_ : FirstHopLocal outer) (arr : model.runtime.ArrivalsOk prog.f0Adm) :
    ∀ call process native, model.boot obj call process native → ∀ point,
      call.entry lowered = some point →
      SafeFrom (FullSsa.step model.runtime lowered) (State.initial point process call.args) →
      ∀ trace reached, EventPath (NativeEdge isa reds model obj) native trace reached →
        (∃ events next, NativeEdge isa reds model obj reached events next) ∨
          (∃ last final, EventFinal model.abi reached last final) ∨
          model.abi.failStopAt reached.cpu ∨ ∃ e, model.abi.envEndAt reached.cpu reached.world e := by
  intro call process native booted point entry safe
  obtain ⟨s0, f, fc, related, init, hfc, boot, rfl⟩ := bootStart call process native booted point entry
  refine f0_progress (fun t => model.abi.failStopAt t.cpu ∨ ∃ e, model.abi.envEndAt t.cpu t.world e)
    ok applyFree exportsFree traces
    (frameEnterTotal_x86 ok.fits) outer ?_ related init hfc boot arr safe
  intro t m owed rel guard noFault live
  refine local_ rel guard noFault ?_
  rcases live with step | ended | halts | ⟨trace, exit⟩ | killed
  · exact .inl step
  · exact .inr (.inl ended)
  · exact .inr (.inr (.inl halts))
  · exact absurd exit (f0_stackExit_absent funcs)
  · exact .inr (.inr (.inr killed))

end BeamcProofs.Top.F0
