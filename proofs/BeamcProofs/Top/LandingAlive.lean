import BeamcProofs.Top.Closure
import BeamcProofs.Top.CertifiedRtCalls

/-!
# A certified x86-64 program reaches the return landing alive (`SCOPE-LANDING-PENDING`)

`Runtime.fetchedExit` says which exit signal a process has fetched and not yet died of (beamrt's
`Process.pending_exit`), and `ReturnLanding.killed` marks the process killed at the landing exactly
when there is one. The headline says nothing about the result of a run so marked
(`EventFinal` excludes it; `progress` covers it by `envEndAt`).

`landing_alive_x86`: a run of a certified x86-64 program from a world without a fetched exit never
gets there with one, so its landing is an end with a result. The premises are the headline's and
two more. One is trusted (`TCB-ORACLE`): a call an argument row admits (`ARG_ADMITTED`) moves no
fetched exit (`F0ArgKeepsExit`; the headline's `ArrivalsOk.bifKeepsExit` speaks of the builtins
admitted by name). The other is about the start (`fetchedExit process.world = none`). In beamrt
every entry into compiled code has it: `call_xentry` (`exports.rs`) fetches the signals and ends a
process with a pending exit (`exit_helper`) before it enters (`BootEntered.lean`, `noExit`, per path).

The proof keeps, along the machine run (`MachEvStep`), that no exit is pending and none is fetched
(`Unkilled`): every runtime row returns with no exit pending (`RowSat`'s exit clause, #2649),
the world moves only by an admitted BIF, a send and fetches (`Runtime.ArrivalsOk`,
`F0ArgKeepsExit`), and an empty-mailbox look (`Runtime.LookKeepsExit`, trusted under `TCB-ORACLE`)
in `RecvPeek`'s and `RecvWait`'s rows. Neither `certified_noPeek` nor `certified_noWait` is needed.

A CUT build has the same theorem (`LandingAliveCut.lean`, `landing_alive_x86_cut`). AArch64 is not
covered (its first hop is not proved; the certified build refuses the target).
-/

namespace BeamcProofs.Sim.MachEv

open BeamcProofs.Spec

variable {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime W}

/-- No exit is pending in the machine state, and none is fetched in its world. -/
def Unkilled (runtime : Runtime W) (s : State W) : Prop :=
  s.proc.pendingExit = none ∧ runtime.fetchedExit s.proc.world = none

/-- `F0ArgKeepsExit` reads the atom names' values only. -/
theorem F0ArgKeepsExit.of_names {names names' : Nat → String} (kept : F0ArgKeepsExit names' runtime)
    (same : ∀ n, names n = names' n) : F0ArgKeepsExit names runtime := by
  rw [show names = names' from funext same]
  exact kept

/-- The world an admitted BIF call leaves holds no fetched exit when the caller's holds none: by
`ArrivalsOk.bifKeepsExit` for a builtin admitted by name, by `F0ArgKeepsExit` for a call an argument
row admits. -/
theorem bifStep_unkilled (arr : runtime.ArrivalsOk prog.f0Adm)
    (argExit : F0ArgKeepsExit prog.atomName runtime) {w w₁ : W} {self : EntityId}
    {callerMod modAtom funAtom : Nat} {vals : List FullVal} {outcome : BifOutcome} {tr : Trace}
    (admitted : F0BifCall prog self modAtom funAtom vals)
    (step : runtime.bifStep w callerMod modAtom funAtom vals = (outcome, w₁, tr))
    (none_ : runtime.fetchedExit w = none) : runtime.fetchedExit w₁ = none := by
  have kept : runtime.fetchedExit (runtime.bifStep w callerMod modAtom funAtom vals).2.1 =
      runtime.fetchedExit w := by
    rcases admitted with named | byArgs
    · exact arr.bifKeepsExit w callerMod modAtom funAtom vals named
    · exact argExit self w callerMod modAtom funAtom vals byArgs
  rw [step] at kept
  exact kept.trans none_

theorem resolveMfa_unkilled (arr : runtime.ArrivalsOk prog.f0Adm)
    (argExit : F0ArgKeepsExit prog.atomName runtime)
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {s : State W} {tr : Trace} {w₁ : W}
    {s' : State W} {modAtom funAtom arity : Nat}
    (h : resolveMfa arch abi prog runtime exportOf s tr w₁ s' modAtom funAtom arity)
    (none_ : runtime.fetchedExit s.proc.world = none) : runtime.fetchedExit w₁ = none := by
  obtain ⟨-, -, h⟩ := h
  split at h
  · obtain ⟨_, _, -, admitted, step, -⟩ := h
    exact bifStep_unkilled arr argExit admitted step none_
  · split at h
    · obtain ⟨-, rfl, -⟩ := h
      exact none_
    · obtain ⟨-, rfl, -⟩ := h
      exact none_

/-- `resolveMfa_unkilled` of the call `erlang:apply/2,3` unwraps to. -/
theorem resolveUnwrapped_unkilled (arr : runtime.ArrivalsOk prog.f0Adm)
    (argExit : F0ArgKeepsExit prog.atomName runtime)
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {s : State W} {tr : Trace} {w₁ : W}
    {s' : State W} {u : FullMachine.Unwrapped}
    (h : resolveUnwrapped arch abi prog runtime exportOf s tr w₁ s' u)
    (none_ : runtime.fetchedExit s.proc.world = none) : runtime.fetchedExit w₁ = none := by
  cases u with
  | call m f xs evs cost =>
    obtain ⟨-, -, h⟩ := h
    split at h
    · obtain ⟨_, admitted, step, -⟩ := h
      exact bifStep_unkilled arr argExit admitted step none_
    · split at h
      · obtain ⟨-, rfl, -⟩ := h
        exact none_
      · obtain ⟨-, rfl, -⟩ := h
        exact none_
  | localFun fv m index arity caps xs evs cost =>
    simp only [resolveUnwrapped, resolveLocal] at h
    split at h
    · split at h
      · obtain ⟨-, rfl, -⟩ := h
        exact none_
      · obtain ⟨-, rfl, -⟩ := h
        exact none_
    · obtain ⟨-, rfl, -⟩ := h
      exact none_
  | raise e evs cost =>
    obtain ⟨-, rfl, -⟩ := h
    exact none_

/-- **The row's own effect fetches no exit** and returns, for every row. -/
theorem holds_unkilled (arr : runtime.ArrivalsOk prog.f0Adm)
    (argExit : F0ArgKeepsExit prog.atomName runtime)
    (lookExit : runtime.LookKeepsExit)
    {sem : RowSem} {s : State W} {tr : Trace} {w₁ : W} {s' : State W}
    (h : RowSem.holds arch abi prog runtime sem s tr w₁ s')
    (alive : Unkilled runtime s) : runtime.fetchedExit w₁ = none := by
  obtain ⟨-, hw⟩ := alive
  cases sem with
  | yield =>
    obtain ⟨-, rfl⟩ := h
    exact hw
  | raise =>
    obtain ⟨-, rfl, -⟩ := h
    exact hw
  | bifDirect =>
    obtain ⟨_, _, _, _, _, -, -, admitted, -, step, -⟩ := h
    exact bifStep_unkilled arr argExit admitted step hw
  | applyMfa src exportOf =>
    cases src with
    | packed unpack =>
      obtain ⟨_, _, _, -, h⟩ := h
      split at h
      · exact resolveMfa_unkilled arr argExit h hw
      · obtain ⟨-, rfl, -⟩ := h
        exact hw
    | terms =>
      obtain ⟨vm, vf, -, -, h⟩ := h
      split at h
      · split at h
        · split at h
          · obtain ⟨-, _, -, h⟩ := h
            exact resolveUnwrapped_unkilled arr argExit h hw
          · exact resolveMfa_unkilled arr argExit h.2 hw
        · obtain ⟨-, rfl, -⟩ := h
          exact hw
      · obtain ⟨-, rfl, -⟩ := h
        exact hw
  | grow =>
    obtain ⟨-, rfl, -⟩ := h
    exact hw
  | makeFun =>
    obtain ⟨-, rfl, -⟩ := h
    exact hw
  | applyFun exportOf =>
    obtain ⟨fv, vals, -, -, -, -, h⟩ := h
    split at h
    · simp only [resolveLocal] at h
      split at h
      · split at h
        · obtain ⟨-, rfl, -⟩ := h
          exact hw
        · obtain ⟨-, rfl, -⟩ := h
          exact hw
      · obtain ⟨-, rfl, -⟩ := h
        exact hw
    · split at h
      · exact resolveUnwrapped_unkilled arr argExit h.2 hw
      · obtain ⟨-, rfl, -⟩ := h
        exact hw
    · exact h.elim
    · obtain ⟨-, rfl, -⟩ := h
      exact hw
  | gcAlloc =>
    obtain ⟨-, rfl, -⟩ := h
    exact hw
  | termCmp =>
    obtain ⟨-, rfl, -⟩ := h
    exact hw
  | arith op =>
    obtain ⟨-, rfl, -⟩ := h
    exact hw
  | recvPeek =>
    obtain ⟨msgs, ws, wE, fetches, hlook, -⟩ := h
    have afterE : runtime.fetchedExit wE = none := by
      have hfe := fetches.fetchedExit arr
      rw [hw] at hfe
      exact hfe
    exact (lookExit fetches hlook).trans afterE
  | recvNext =>
    obtain ⟨-, rfl, -⟩ := h
    exact hw
  | recvRemove =>
    obtain ⟨rfl, -⟩ := h
    exact hw
  | recvWait =>
    obtain ⟨_, _, msgs, wE, ws, fetches, -, -, -, rest⟩ := h
    have afterE : runtime.fetchedExit wE = none := by
      have hfe := fetches.fetchedExit arr
      rw [hw] at hfe
      exact hfe
    split at rest
    · obtain ⟨-, rfl, -⟩ := rest
      exact afterE
    · cases hlook : runtime.look wE s.proc.pid with
      | none =>
        rw [hlook] at rest
        obtain ⟨-, rfl, -⟩ := rest
        exact afterE
      | some p =>
        rw [hlook] at rest
        obtain ⟨later, w⟩ := p
        obtain ⟨hlater, rfl, -⟩ := rest
        subst hlater
        exact (lookExit fetches hlook).trans afterE
  | send =>
    obtain ⟨dest, msg, outcome, -, -, step, -⟩ := h
    have kept := arr.sendKeepsExit s.proc.world s.proc.pid dest msg
    rw [step] at kept
    exact kept.trans hw
  | prim =>
    obtain ⟨-, rfl, -⟩ := h
    exact hw
  | bsStartMatch =>
    obtain ⟨-, rfl, -⟩ := h
    exact hw
  | bsMatch =>
    obtain ⟨-, rfl, -⟩ := h
    exact hw
  | unmodeled => exact h.elim

/-- **A runtime call returns with no exit fetched**, for every row. -/
theorem rowSat_unkilled {thunkOf unpack exportOf} (arr : runtime.ArrivalsOk prog.f0Adm)
    (argExit : F0ArgKeepsExit prog.atomName runtime)
    (lookExit : runtime.LookKeepsExit)
    {row : AbiRow} {s s' : State W} {tr : Trace}
    (h : RowSat arch abi prog runtime (abiTable (W := W) arch thunkOf unpack exportOf).signals row s tr s')
    (alive : Unkilled runtime s) : Unkilled runtime s' := by
  unfold RowSat at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, holds, arrive, ⟨-, -, exits⟩, -⟩ := h
  have pending := exits alive.1
  have own := holds_unkilled arr argExit lookExit holds alive
  refine ⟨pending, ?_⟩
  split at arrive
  · obtain ⟨msgs, exit, fetches, -, -, -, left⟩ := arrive
    rw [alive.1] at left
    have noExit : exit = none :=
      (show s'.proc.pendingExit = exit from left).symm.trans pending
    have after :=
      (show runtime.Fetches s.proc.pid w₁ msgs exit s'.proc.world from fetches).fetchedExit arr
    rw [own, noExit] at after
    exact after
  · rw [arrive.1]
    exact own

/-- **No machine step fetches an exit**. -/
theorem machEvStep_unkilled {thunkOf unpack exportOf} (arr : runtime.ArrivalsOk prog.f0Adm)
    (argExit : F0ArgKeepsExit prog.atomName runtime)
    (lookExit : runtime.LookKeepsExit)
    {s s' : State W} {tr : Trace}
    (step : MachEvStep arch abi prog (abiTable arch thunkOf unpack exportOf) runtime s tr s')
    (alive : Unkilled runtime s) : Unkilled runtime s' := by
  cases step with
  | rtCall _ _ _ sat => exact rowSat_unkilled arr argExit lookExit sat alive
  | _ => exact alive

theorem relSeg_unkilled {thunkOf unpack exportOf} (arr : runtime.ArrivalsOk prog.f0Adm)
    (argExit : F0ArgKeepsExit prog.atomName runtime)
    (lookExit : runtime.LookKeepsExit)
    {s s' : State W} {n : Nat} {tr : Trace}
    (path : Top.RelSeg (MachEvStep arch abi prog (abiTable arch thunkOf unpack exportOf) runtime)
      s n tr s')
    (alive : Unkilled runtime s) : Unkilled runtime s' := by
  induction path with
  | nil => exact alive
  | cons first _ ih => exact ih (machEvStep_unkilled arr argExit lookExit first alive)

end BeamcProofs.Sim.MachEv

namespace BeamcProofs.Top.General

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top

/-- **Every native path has its machine path**: through a simulation whose guard a second hop from
the middle supplies, a state reached from a related one is related to a state the middle reaches. -/
theorem machPath_of_native {T M S : Type} {edge : T → Trace → T → Prop}
    {ends : T → Trace → Final → Prop} {midEdge : M → Trace → M → Prop}
    {midEnds : M → Trace → Final → Prop} {srcEdge : S → Trace → S → Prop}
    {srcEnds : S → Trace → Final → Prop} {guard : M → Prop}
    (outer : RankedSimulationRel edge ends midEdge midEnds guard)
    {midEnds' : M → Trace → Final → Prop}
    (hop : RankedSimulationRel midEdge midEnds' srcEdge srcEnds)
    (guarded : ∀ {m s owed}, hop.related m s owed → guard m)
    {t t' : T} {trace : Trace} (path : EventPath edge t trace t') :
    ∀ {m : M} {s : S} {owed owed₂ : Trace}, outer.related t m owed → hop.related m s owed₂ →
      ∃ m' n tr owed', RelSeg midEdge m n tr m' ∧ outer.related t' m' owed' := by
  induction path with
  | refl => exact fun related _ => ⟨_, 0, [], _, .nil _, related⟩
  | step first _ ih =>
    intro m s owed owed₂ related below
    obtain ⟨n, tr, m₁, owed₁, seg, related₁, -, -⟩ := outer.continuing related (guarded below) first
    obtain ⟨_, _, s₁, owed₃, -, below₁, -⟩ := hop.replay seg below
    obtain ⟨m', k, rest, owed', tail, final⟩ := ih related₁ below₁
    exact ⟨m', n + k, tr ++ rest, owed', seg.append tail, final⟩

/-- Decoding is a function: two readings of the same raw modules are the same modules. -/
theorem decoded_unique {raw : List (Slice Std.U8)} :
    ∀ {ms ms' : List beamc_core.beam.BeamModule},
      List.Forall₂ (fun r m => ∃ decoded, beamc_core.beam.decode_module r = ok (.Ok decoded) ∧
        m = stripReflection decoded) raw ms →
      List.Forall₂ (fun r m => ∃ decoded, beamc_core.beam.decode_module r = ok (.Ok decoded) ∧
        m = stripReflection decoded) raw ms' → ms = ms' := by
  induction raw with
  | nil =>
    intro ms ms' h h'
    cases h
    cases h'
    rfl
  | cons r rs ih =>
    intro ms ms' h h'
    obtain _ | ⟨⟨d, hd, rfl⟩, tail⟩ := h
    obtain _ | ⟨⟨d', hd', rfl⟩, tail'⟩ := h'
    have same := core.result.Result.Ok.inj (Result.ok_injective (hd.symm.trans hd'))
    subst same
    rw [ih tail tail']

theorem beamProgram_ext {a b : BeamcCore.Lift.beam.BeamProgram}
    (h : a.modules.val = b.modules.val) : a = b := by
  cases a
  cases b
  congr 1
  exact (alloc.vec.Vec.eq_iff _ _).mpr h

/-- **The lowered program starts where the source does, and is safe there**: the front half of a run
at any build mode, from its obligations. -/
theorem lowBoot_of_source {World : Type} {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
    {model : NativeModel isa.St World} {block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop}
    {mode : Std.U64} {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    {img obj : Image} (spec : CompileSpec mode raw target witness extra st)
    (interned : model.InternedAtomsAgree) (names : model.link.names = st.core.atom_table.val)
    (obligations : OpenObligations isa reds model block mode st witness img obj)
    {source : LiftGuard.SourceProgram} (sourceOf : SourceOfModules model.link raw source)
    {call : Opt.FullPassSound.ExportedCall} {process : Process World} {native : EventState isa.St World}
    (booted : model.boot obj call process native) {start : FullMachine.State World}
    (entry : SourceBoot source call process start)
    (safe : SafeFrom (LiftGuard.sourceStep model.runtime source) start) :
    ∃ point, call.entry obligations.backend.lowered = some point ∧
      SafeFrom (FullSsa.step model.runtime obligations.backend.lowered)
        (FullMachine.State.initial point process call.args) := by
  obtain ⟨beam, decoded, plan, rawSource, srcNames, prepared, projected, rfl⟩ := sourceOf
  have beamEq : beam = st.beam :=
    beamProgram_ext ((decoded_unique decoded spec.decoded).trans spec.program.symm)
  subst beamEq
  obtain ⟨point, lowEntry, chain⟩ := obligations.chain spec.optimized interned names booted
  have lift := obligations.liftHop plan rawSource srcNames prepared projected call process native start
    booted entry
  obtain ⟨hop⟩ := SafeHop.trans lift chain safe
  exact ⟨point, lowEntry, hop.safe safe⟩

/-- **A native run that lands is alive**, from its two hops through the machine (`second`, read at the
machine's boot state `s0`, gives the first hop's guard), when no call site has `RecvPeek`'s row. The
certified and the CUT build differ in the hops alone. -/
theorem landing_alive_of_hops {World : Type} {obj : Image}
    {model : NativeModel (X86StOf obj.text obj.relocs) World} {funs : FunSignatures}
    {bootRet : BitVec 64} {literals : ConstArea} (env : LoadsImageX86 model funs bootRet literals)
    {st : Stages} {i : MachEvInst} {guard : MachEv.State World → Prop}
    (arr : model.runtime.ArrivalsOk i.prog.f0Adm) (argExit : F0ArgKeepsExit i.prog.atomName model.runtime)
    (lookExit : model.runtime.LookKeepsExit)
    (outer : NativeHopAt (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model obj i
      guard)
    (worlds : ∀ {t m owed}, outer.related t m owed → t.world = m.proc.world)
    {S : Type} {midEnds : MachEv.State World → Trace → Final → Prop} {srcEdge : S → Trace → S → Prop}
    {srcEnds : S → Trace → Final → Prop}
    (second : RankedSimulationRel (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime) midEnds
      srcEdge srcEnds)
    (guarded : ∀ {m s owed}, second.related m s owed → guard m)
    {call : Opt.FullPassSound.ExportedCall} {process : Process World}
    {native reached : EventState (X86StOf obj.text obj.relocs) World} {s0 : MachEv.State World} {σ0 : S}
    {owed owed₂ : Trace} (rel0 : outer.related native s0 owed) (relH : second.related s0 σ0 owed₂)
    (mb : MachBoot i st call process s0) (fresh : model.runtime.fetchedExit process.world = none)
    {trace : Trace}
    (path : EventPath (NativeEdge (x86LTSR obj.text obj.relocs model.link.dataAddr)
      (x86RedsBackend obj.text) model obj) native trace reached)
    (landed : x86View.pc reached.cpu = bootRet.toNat) :
    ¬ model.abi.envEndAt reached.cpu reached.world .killed ∧
      ∃ last final, EventFinal model.abi reached last final := by
  -- the machine reaches the landing's state without fetching an exit
  obtain ⟨m, _, _, _, seg, related⟩ := machPath_of_native outer second guarded path rel0 relH
  have alive0 : Unkilled model.runtime s0 := by
    obtain ⟨_, -, init⟩ := mb.init
    exact ⟨init.2.2.2.2.2.2.2.2.1, by rw [mb.world]; exact fresh⟩
  have alive : Unkilled model.runtime m := relSeg_unkilled arr argExit lookExit seg alive0
  have notKilled : ¬ model.abi.envEndAt reached.cpu reached.world .killed := fun killed => by
    have held := (env.marks.landing.killed _ _ landed).mp killed
    rw [worlds related, alive.2] at held
    cases held
  refine ⟨notKilled, ?_⟩
  rcases env.marks.landing.done _ reached.world landed with ⟨v, h⟩ | ⟨e, h⟩ | h
  · exact ⟨_, _, .returned h notKilled⟩
  · exact ⟨_, _, .exited h notKilled⟩
  · exact absurd h notKilled

/-- **The landing of a certified run is alive (x86-64; `SCOPE-LANDING-PENDING`).** Under the
headline's premises (`Stmt.endToEndStrict`, its x86-64 half): for the source program `source` the
raw modules denote, take a process the loader starts in a world where no exit has been fetched
(`fetchedExit process.world = none`), at a source entry with defined behavior. Whenever its native
run reaches the return landing `bootRet`, the process is not marked killed there, and the run ends
with a result (`EventFinal`: the returned value or the exception), which the headline's
`NativeRefines.terminal` compares with the source.

The hypothesis on the start is needed: no law of the runtime says which worlds a process starts in,
and where a fetched exit is already held the landing is marked `killed` (`ReturnLanding.killed`). -/
theorem landing_alive_x86 {World : Type} {obj : Image}
    (model : NativeModel (X86StOf obj.text obj.relocs) World) (prod : Production)
    {raw : List (Slice Std.U8)} {witness : BeamcCore.Opt.witness.ProgramWitness}
    {bootRet : BitVec 64} {literals : ConstArea}
    (fixed : FixedModel prod .LinuxX86_64) (env : LoadsImageX86 model obj.funs bootRet literals)
    (ran : prod.driver raw .LinuxX86_64 witness = some obj)
    {source : LiftGuard.SourceProgram}
    (sourceOf : SourceOfModules model.link (prod.canonicalOrder raw) source)
    {call : Opt.FullPassSound.ExportedCall} {process : Process World}
    {native : EventState (X86StOf obj.text obj.relocs) World}
    (booted : model.boot obj call process native)
    (fresh : model.runtime.fetchedExit process.world = none)
    (argExit : F0ArgKeepsExit (fun n => model.link.names.getD n "") model.runtime)
    (lookExit : model.runtime.LookKeepsExit)
    {start : FullMachine.State World} (entry : SourceBoot source call process start)
    (safe : SafeFrom (LiftGuard.sourceStep model.runtime source) start)
    {trace : Trace} {reached : EventState (X86StOf obj.text obj.relocs) World}
    (path : EventPath (NativeEdge (x86LTSR obj.text obj.relocs model.link.dataAddr)
      (x86RedsBackend obj.text) model obj) native trace reached)
    (landed : x86View.pc reached.cpu = bootRet.toNat) :
    ¬ model.abi.envEndAt reached.cpu reached.world .killed ∧
      ∃ last final, EventFinal model.abi reached last final := by
  -- the compilation behind the object, as in `endToEnd_x86`
  obtain ⟨img, compiledImg, agrees⟩ := fixed.driverChecked raw witness obj ran
  obtain ⟨st, eR, extra, e1, spec, hextra, hfinish⟩ :=
    Orch.compileProgram_spec prod certifiedMode (prod.canonicalOrder raw) .LinuxX86_64 witness img compiledImg
  have run : CertifiedRun prod raw .LinuxX86_64 witness st img := ⟨eR, extra, e1, spec, hextra, hfinish⟩
  have names : model.link.names = st.core.atom_table.val :=
    env.loads.trans (agrees.2.2.2.1.trans (imageAtoms_general generalObligations run))
  obtain ⟨obligations⟩ := openObligations_general (model := model) generalObligations run agrees names env
  -- the source is safe, so the lowered program is
  obtain ⟨point, lowEntry, lowSafe⟩ :=
    lowBoot_of_source spec env.interned names obligations sourceOf booted entry safe
  -- the two hops through the machine, as in `compose_all`
  have litRun := litSeesOfRun_all World prod raw witness st img obj model obj.funs bootRet literals run
    agrees env
  obtain ⟨i, inst, ret, -, progOf, litSees, outer, boot, -, worlds⟩ :=
    nativeMachEv_all World obj model prod raw witness st img obj.funs bootRet literals run agrees
      env.coherent env.booting env.marks env.loads env.otpBifTableN env.interned env.thunkReturn litRun
      env.arrivals
  have arr : model.runtime.ArrivalsOk i.prog.f0Adm := by
    rw [Prog.f0Adm_eq_link (names := model.link.names)
      (fun n => by rw [env.loads]; exact progOf.atomName n)]
    exact env.arrivals
  have argKept : F0ArgKeepsExit i.prog.atomName model.runtime :=
    argExit.of_names fun n => by rw [env.loads]; exact progOf.atomName n
  obtain ⟨s0, rel0, mb⟩ := boot call process native booted obligations.backend.lowered point
    obligations.backend.lowLinks lowEntry lowSafe
  obtain ⟨second, relH, guarded, -⟩ :=
    machSimAtBoot_ofRun run obligations.backend env agrees i inst ret progOf litSees call process s0 mb
      trivial point lowEntry arr lowSafe
  exact landing_alive_of_hops env arr argKept lookExit
    outer worlds second guarded rel0 relH mb fresh path landed

end BeamcProofs.Top.General
