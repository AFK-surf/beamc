import BeamcProofs.Top.General
import BeamcProofs.Top.MachEvInst
import BeamcProofs.Sim.F0.Hop
import BeamcProofs.Refine.EndsUpTo
import BeamcProofs.Refine.Compose

/-!
# `BACKEND-COMPOSE` on linux-x86_64, narrow (LV, for V5's top assembly)

`Stmt.compose`'s conclusion `BackendSim` from the two hops through `MachEv`, for one run:

* the **first hop** (K2, `Stmt.nativeMachEv`, `NativeMachEvConcl` on `feat/k2-statement`): an
  instance `i` of the run (`InstanceOf .LinuxX86_64 st img i`), a ranked simulation `outer` of the
  native edges into `MachEvStep` in `i`, with ends up to exit stack traces (`EndsUpTo`) and the
  guard `guardOf i` (K2's `GuardLC`: `GuardL`, the collector's walk `ChainHere` over the object's
  rows, `InMem`; a parameter here, the composition reads nothing of it), related at every boot to a `MachBoot` state (`boot`), with its
  local progress (`FirstLocal`);
* the **second hop** (V2's narrow `machSim`, `Sim/F0/Narrow.lean` `machSim_narrow_live`, #1360),
  read at the boot split point (`MachSimAtBoot`): from a `MachBoot` state and the lowered entry
  the lowered program is safe from, a ranked simulation of `MachEv` into the resumed lowered
  program, related there with nothing owed, whose related states satisfy the same guard (G4-try / P1: `LandingVal`, `ChainHere`, `InMem`), and whose
  dead ends are matched by stuck lowered runs. From `machSim_narrow_live` it takes the boot bridge:
  `MachBoot` to `Init` / `BootOk` / the entry point `⟨fc.modAtom, fc.base⟩` (`OffInMem` /
  `OffSeparated` from G1, `BinsInMem` / `BinsSeparated` from G1's `binsMem` / `binsSep`, V5 on #1405)
  and `Checked` from the certified run (P2, P1, V2).

The composition (`backendSim_of_hops`) strips exit stack traces on all three levels (`Refine/Strip`,
`SCOPE-STACKTRACE`): the stripped first hop's ends up to stack traces are stripped ends
(`stripEnds_endsUpTo`), so it composes with the stripped second hop (`composeAt`); progress goes
through `progress_of_hops_avoid` with `fault` as the dead middle state (`fault_dead`), the second
hop supplying `NoFaultAhead`.

Named premises of `compose_x86_narrow`, each a stage still on its way:
* `native` (K2, `Stmt.nativeMachEv` at x86-64 for this run; its `BootsAtExports` and
  `MarksRuntime` are `env`'s fields);
* `mach` (V2 `machSim_narrow_live` + the boot bridge above).
-/

namespace BeamcProofs.Top.ComposeX86

variable {dataAddr : String → Option (BitVec 64)}

open Aeneas Aeneas.Std
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top BeamcProofs.Top.General
open BeamcProofs.Sim.F0 (MidStop fault_dead)
open BeamcProofs.Opt.FullPassSound (StepFn Segment)

variable {World : Type} {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
  {model : NativeModel isa.St World} {obj : Image} {st : Stages} {lowered : FullSsa.Program}

/-- K2's first hop in instance `i` (`NativeHopAt`). -/
abbrev FirstHopI (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World) (obj : Image) (i : MachEvInst)
    (guard : MachEv.State World → Prop) :=
  RankedSimulationRel (NativeEdge isa reds model obj) (EventFinal model.abi)
    (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime)
    (EndsUpTo (Ends i.arch i.abi i.prog (i.tbl World)))
    guard

/-- K2's local progress (`NativeMachEvConcl`'s second clause). -/
def FirstLocal {i : MachEvInst} {guard : MachEv.State World → Prop}
    (outer : FirstHopI isa reds model obj i guard) : Prop :=
  ∀ {t m owed}, outer.related t m owed →
    guard m →
    (∀ k tr m', RelSeg (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime) m k tr m' →
      m'.outcome ≠ .fault) →
    ((∃ trace m', MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime m trace m') ∨
      (∃ last final, Ends i.arch i.abi i.prog (i.tbl World) m last final) ∨
      Halts i.arch i.abi i.prog (i.tbl World) m ∨
      (∃ trace, StackExit i.arch i.abi i.prog (i.tbl World) m trace) ∨
      (∃ trace, MachEv.Killed i.arch i.abi i.prog (i.tbl World) m trace)) →
    (∃ events t', NativeEdge isa reds model obj t events t') ∨
      (∃ last final, EventFinal model.abi t last final) ∨ model.abi.failStopAt t.cpu ∨
        ∃ e, model.abi.envEndAt t.cpu t.world e

/-- **The selection hop from one start** `s0` of the machine to one start `σ0` of the lowered program, under the
guard: related there with nothing owed, the guard on every related state, and dead ends matched by stuck lowered runs. -/
def HopFrom (i : MachEvInst) (guard : MachEv.State World → Prop) (runtime : Runtime World) (lowered : FullSsa.Program)
    (s0 : MachEv.State World) (σ0 : FullMachine.State World) : Prop :=
  ∃ hop : RankedSimulationRel (MachEvStep i.arch i.abi i.prog (i.tbl World) runtime)
      (Ends i.arch i.abi i.prog (i.tbl World))
      (stepEdge (resumeStep (FullSsa.step runtime lowered)))
      (EndsUpTo (stepEnds (resumeStep (FullSsa.step runtime lowered)))),
    hop.related s0 σ0 [] ∧
    (∀ {m s owed}, hop.related m s owed → guard m) ∧
    ∀ {m s owed}, hop.related m s owed →
      (¬ ∃ trace m', MachEvStep i.arch i.abi i.prog (i.tbl World) runtime m trace m') →
      (¬ ∃ last final, Ends i.arch i.abi i.prog (i.tbl World) m last final) →
      ¬ MidStop i.arch i.abi i.prog (i.tbl World) m →
      ∃ n trace s', Segment (resumeStep (FullSsa.step runtime lowered)) s n trace s' ∧
        FullSsa.step runtime lowered s' = .stuck

/-- The selection hop read at the boot split points of the processes `Pr`. The composition needs only the
processes the model boots (`backendSim_of_hops`): a law of the runtime stated at the calling process's pid
(R-RT-FETCH-COMMUTE) is a premise at these, not at every pid. The CUT build takes it there; the certified
build proves it for all (`MachSimAtBoot`). -/
def MachSimAtBootOf (i : MachEvInst) (guard : MachEv.State World → Prop) (st : Stages)
    (runtime : Runtime World) (lowered : FullSsa.Program) (Pr : Process World → Prop) : Prop :=
  ∀ call (process : Process World) s0, MachBoot i st call process s0 → Pr process → ∀ point,
    call.entry lowered = some point →
    -- SIGNAL-FETCH-COMMUTE, message half (named premise): no exit signal arrives, and the
    -- admitted BIFs commute with early fetches (FETCH-LOCAL)
    runtime.ArrivalsOk i.prog.f0Adm →
    SafeFrom (FullSsa.step runtime lowered) (State.initial point process call.args) →
    HopFrom i guard runtime lowered s0 (State.initial point process call.args)

/-- V2's narrow `machSim` read at the boot split point (`machSim_narrow_live`'s conclusion), for every
process. -/
def MachSimAtBoot (i : MachEvInst) (guard : MachEv.State World → Prop) (st : Stages)
    (runtime : Runtime World) (lowered : FullSsa.Program) : Prop :=
  MachSimAtBootOf i guard st runtime lowered fun _ => True

/-- Fewer processes ask less. -/
theorem MachSimAtBootOf.mono {i : MachEvInst} {guard : MachEv.State World → Prop} {st : Stages}
    {runtime : Runtime World} {lowered : FullSsa.Program} {Pr Pr' : Process World → Prop}
    (h : MachSimAtBootOf i guard st runtime lowered Pr) (fewer : ∀ process, Pr' process → Pr process) :
    MachSimAtBootOf i guard st runtime lowered Pr' :=
  fun call process s0 boot pr => h call process s0 boot (fewer process pr)

theorem eventPath_strip {S : Type} {edge : S → Trace → S → Prop} {a b : S} {trace : Trace}
    (path : EventPath edge a trace b) : EventPath (stripEdge edge) a (trace.map Event.strip) b := by
  induction path with
  | refl => exact .refl _
  | step first _ ih =>
    rw [List.map_append]
    exact .step ⟨_, first, rfl⟩ ih

/-- The second hop (source ends up to exit stack traces, `TemplateSim.ends`), stripped, into the
stripped resumed lowered program (`RankedSimulationRel.stripUpTo`). -/
noncomputable def stripHop {M S : Type} {midEdge : M → Trace → M → Prop}
    {midEnds : M → Trace → Final → Prop} {low : StepFn S}
    (hop : RankedSimulationRel midEdge midEnds (stepEdge (resumeStep low))
      (EndsUpTo (stepEnds (resumeStep low)))) :
    RankedSimulationRel (stripEdge midEdge) (stripEnds midEnds)
      (stepEdge (resumeStep (stripStep low))) (stepEnds (resumeStep (stripStep low))) :=
  RankedSimulationRel.stripUpTo hop

/-- **A native simulation and native progress from one start** (any ISA): the first hop related at `native` and `s0`,
the second hop from `s0` to `σ0`, where the lowered program is safe. What starts the process does not matter: an exported
call (`backendSim_of_hops`) or a local fun. -/
theorem simulates_of_hops (i : MachEvInst) {guard : MachEv.State World → Prop}
    (outer : FirstHopI isa reds model obj i guard) (local_ : FirstLocal outer) {native : EventState isa.St World}
    {s0 : MachEv.State World} {σ0 : FullMachine.State World} (rel0 : outer.related native s0 [])
    (second : HopFrom i guard model.runtime lowered s0 σ0) (safe : SafeFrom (FullSsa.step model.runtime lowered) σ0) :
    (∃ sim : NativeSimulation (stripEdge (NativeEdge isa reds model obj)) (EventFinal model.abi.strip)
        (resumeStep (stripStep (FullSsa.step model.runtime lowered))), sim.related native σ0 []) ∧
      ∀ trace reached, EventPath (NativeEdge isa reds model obj) native trace reached →
        (∃ events next, NativeEdge isa reds model obj reached events next) ∨
          (∃ last final, EventFinal model.abi reached last final) ∨ model.abi.failStopAt reached.cpu ∨
            ∃ e, model.abi.envEndAt reached.cpu reached.world e := by
  obtain ⟨hop, relH, hg, dead⟩ := second
  let outerS : RankedSimulationRel (stripEdge (NativeEdge isa reds model obj))
      (stripEnds (EventFinal model.abi))
      (stripEdge (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime))
      (stripEnds (Ends i.arch i.abi i.prog (i.tbl World)))
      guard :=
    (RankedSimulationRel.strip outer).mono (fun h => h) (fun h => h) (fun h => h)
      (fun h => stripEnds_endsUpTo h)
  refine ⟨?_, ?_⟩
  · obtain ⟨sim, related⟩ := composeAt outerS (stripHop hop)
      (fun {m s owed} related => by obtain ⟨raw, r, -⟩ := related; exact hg r)
      (show outerS.related native s0 [] from ⟨[], rel0, rfl⟩)
      (show (stripHop hop).related s0 σ0 [] from ⟨[], relH, rfl⟩)
    rw [eventFinal_strip]
    exact ⟨sim, related⟩
  · intro trace reached path
    have prog := progress_of_hops_avoid (low := stripStep (FullSsa.step model.runtime lowered))
      (fun t => model.abi.failStopAt t.cpu ∨ ∃ e, model.abi.envEndAt t.cpu t.world e) (MidStop i.arch i.abi i.prog (i.tbl World))
      (fun m => m.outcome = .fault)
      (fun {m} bad => by
        obtain ⟨noStep, noEnd, noMid⟩ :=
          fault_dead (arch := i.arch) (abi := i.abi) (prog := i.prog) (runtime := model.runtime)
            (tbl := i.tbl World) bad
        refine ⟨fun ⟨tr, m', raw, step, _⟩ => noStep ⟨raw, m', step⟩,
          fun ⟨l, f, raw, f', e, _, _⟩ => noEnd ⟨raw, f', e⟩, noMid⟩)
      outerS (stripHop hop)
      (fun {m s owed} related => by obtain ⟨raw, r, -⟩ := related; exact hg r)
      (fun {t m owed} related guard noBad live => by
        obtain ⟨raw, rel, -⟩ := related
        have live' : (∃ trace m', MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime
              m trace m') ∨
            (∃ last final, Ends i.arch i.abi i.prog (i.tbl World) m last final) ∨
            Halts i.arch i.abi i.prog (i.tbl World) m ∨
            (∃ trace, StackExit i.arch i.abi i.prog (i.tbl World) m trace) ∨
            (∃ trace, MachEv.Killed i.arch i.abi i.prog (i.tbl World) m trace) := by
          rcases live with ⟨tr, m', raw', step, _⟩ | ⟨l, f, raw', f', e, _, _⟩ | (halts | exit | killed)
          · exact .inl ⟨raw', m', step⟩
          · exact .inr (.inl ⟨raw', f', e⟩)
          · exact .inr (.inr (.inl halts))
          · exact .inr (.inr (.inr (.inl exit)))
          · exact .inr (.inr (.inr (.inr killed)))
        rcases local_ rel guard (fun k tr m' path => noBad k _ m' path.strip) live' with
          ⟨e, t', step⟩ | ⟨l, f, ended⟩ | stop
        · exact .inl ⟨_, t', e, step, rfl⟩
        · exact .inr (.inl ⟨_, _, l, f, ended, rfl, rfl⟩)
        · exact .inr (.inr stop))
      (fun {m s owed} related noStep noEnd noMid => by
        obtain ⟨raw, rel, -⟩ := related
        obtain ⟨n, tr, s', seg, stuck⟩ := dead rel
          (fun ⟨tr, m', step⟩ => noStep ⟨_, m', tr, step, rfl⟩)
          (fun ⟨l, f, e⟩ => noEnd ⟨_, _, l, f, e, rfl, rfl⟩) noMid
        refine ⟨n, tr.map Event.strip, s', ?_, stripStep_stuck.mpr stuck⟩
        rw [resumeStep_stripStep]
        exact seg.strip)
      (show outerS.related native s0 [] from ⟨[], rel0, rfl⟩)
      (show (stripHop hop).related s0 σ0 [] from
        ⟨[], relH, rfl⟩)
      (SafeFrom.stripStep safe)
    rcases prog _ _ (eventPath_strip path) with ⟨e, t', raw, step, -⟩ | ⟨l, f, raw, f', ended, -, -⟩ | stop
    · exact .inl ⟨raw, t', step⟩
    · exact .inr (.inl ⟨raw, f', ended⟩)
    · exact .inr (.inr stop)

/-- **`BackendSim` from the two hops** (any ISA). -/
theorem backendSim_of_hops (i : MachEvInst) {guard : MachEv.State World → Prop}
    (outer : FirstHopI isa reds model obj i guard)
    (boot : ∀ call process native, model.boot obj call process native → ∀ point,
      call.entry lowered = some point →
      SafeFrom (FullSsa.step model.runtime lowered) (State.initial point process call.args) →
      ∃ s0, outer.related native s0 [] ∧ MachBoot i st call process s0)
    (local_ : FirstLocal outer) {Pr : Process World → Prop}
    (mach : MachSimAtBootOf i guard st model.runtime lowered Pr)
    (isBooted : ∀ call process native, model.boot obj call process native → Pr process)
    (one : model.runtime.ArrivalsOk i.prog.f0Adm) :
    BackendSim isa reds model obj lowered := by
  have both := fun call process native (booted : model.boot obj call process native) point entry safe => by
    obtain ⟨s0, rel0, mb⟩ := boot call process native booted point entry safe
    exact simulates_of_hops i outer local_ rel0
      (mach call process s0 mb (isBooted call process native booted) point entry one safe) safe
  exact ⟨fun call process native booted point entry safe => (both call process native booted point entry safe).1,
    fun call process native booted point entry safe => (both call process native booted point entry safe).2⟩

/-- **`BACKEND-COMPOSE` on linux-x86_64, narrow**: `Stmt.composeAt .LinuxX86_64`'s conclusion
for one run, from K2's first hop (`native`) and V2's narrow `machSim` at the boot split point
(`mach`). `run`, `parts`, `env`, `DriverAgrees` and `Coherent` are `Stmt.compose`'s
antecedents; K2's `Stmt.nativeMachEv` at x86-64, applied to `run`, `DriverAgrees` and `Coherent`,
is `native`, whose `BootsAtExports` / `MarksRuntime` come from `env`. `guardOf i` is the guard the
first hop asks and the second hop gives, K2's `GuardLC i.arch i.abi i.prog (i.tbl W) (objRows
i.arch obj)` (`GuardL ∧ ChainHere ∧ InMem`, `Sim/MachEvFrameChain.lean`; `ChainHere` includes
`RootsInStack` / `CurRootsInStack` at the call op). -/
theorem compose_x86_narrow {prod : Production} {raw : List (Slice Std.U8)}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {img : Image}
    {model : NativeModel (X86StOf obj.text obj.relocs) World}
    (_run : CertifiedRun prod raw .LinuxX86_64 witness st img)
    (parts : BackendParts (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model x86Block
      st img obj (linkExternal model.link))
    {funs : FunSignatures} {bootRet : BitVec 64} {literals : ConstArea}
    (guardOf : MachEvInst → MachEv.State World → Prop)
    (env : LoadsImageX86 model funs bootRet literals)
    (_agrees : DriverAgrees obj img) (_coherent : model.Coherent)
    (native : model.BootsAtExports (x86RedsBackend obj.text).pc x86BootRet funs bootRet
        (fun _ args process s =>
          BootEntered.BootEnteredX86 Sim.F0.AbiWitness.abiReal literals args process s)
        obj.text.length →
      model.MarksRuntime x86View (RelocAtX86 obj.relocs) Arch.x86 Sim.F0.AbiWitness.abiReal
        literals obj.text.length bootRet.toNat →
      ∃ i : MachEvInst, InstanceOf .LinuxX86_64 st img i ∧ i.prog.entryRet = bootRet ∧
        ProgOfImage i.arch obj literals bootRet i.prog (i.tbl World) ∧ LitSees st i.prog ∧
      ∃ outer : FirstHopI (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model obj i
        (guardOf i),
        (∀ call process native, model.boot obj call process native →
          ∀ (lowered : FullSsa.Program) point,
            Opt.Extracted.CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
              (linkExternal model.link) (some st.funIndex) = some lowered →
            call.entry lowered = some point →
            SafeFrom (FullSsa.step model.runtime lowered) (State.initial point process call.args) →
          ∃ s0, outer.related native s0 [] ∧ MachBoot i st call process s0) ∧
        FirstLocal outer)
    (mach : ∀ i : MachEvInst, InstanceOf .LinuxX86_64 st img i → i.prog.entryRet = bootRet →
      ProgOfImage i.arch obj literals bootRet i.prog (i.tbl World) → LitSees st i.prog →
      MachSimAtBoot i (guardOf i) st model.runtime parts.lowered)
    -- SIGNAL-FETCH-COMMUTE, message half (named premise; `LoadsImage.arrivals`)
    (arr : model.runtime.ArrivalsOk (BeamcProofs.Sim.MachEv.linkF0Adm model.link.names))
    (loads : model.link.names = obj.atoms) :
    BackendSim (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model obj parts.lowered := by
  obtain ⟨i, inst, ret, progOf, litSees, outer, boot, local_⟩ := native env.booting env.marks
  exact backendSim_of_hops i outer
    (fun call process native booted point entry safe =>
      boot call process native booted parts.lowered point parts.lowLinks entry safe)
    local_ (mach i inst ret progOf litSees) (fun _ _ _ _ => trivial)
    (by rw [BeamcProofs.Sim.MachEv.Prog.f0Adm_eq_link (names := model.link.names) (fun n => by rw [loads]; exact progOf.atomName n)]; exact arr)

end BeamcProofs.Top.ComposeX86
