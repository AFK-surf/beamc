import BeamcProofs.Top.CutLocalBoot
import BeamcProofs.Top.CutSelHop
import BeamcProofs.Top.LiftHopLocal
import BeamcProofs.Top.LinkDataWitness

/-!
# A process started at a local fun, end to end (`BOOT-CLOSURE`)

The headlines start a process at an exported function (`EndToEndRefines`, `NativeModel.boot`). beamrt also starts one at
the x-entry of a lambda: `spawn(fun () -> ... end)` names no export, only a closure, whose module, FunT index, arity and
capture count the object's lambda table (`Image.lambdaCode`) turns into a code address.

`localStartsCut_all` is the CUT headline's conclusion for these starts, under the premises of `Stmt.endToEndCut`, and
R-RT-FETCH-COMMUTE at the started process's pid (`LocalStartsRefine`; `FetchCommuteAtBoot` asks it only at the
processes `model.boot` starts): the source program has the fun, and every native execution from its x-entry, with the arguments and
then the captured values, refines the source from the fun's label. What such a start is (`LocalBoot`): the entry state
beamrt builds (`ExportBoot.entered`, `META-LOAD`) at the lambda's address in place of an export's.

The strict build has no such theorem and needs none: it refuses every program that makes a closure. This one says nothing
of the call that starts the process: `spawn` is no admitted BIF.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.CutLocalEnd

open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.EndToEnd
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt)
open BeamcProofs.RouteB.Checker.CutGuard (GuardRuns)
open BeamcProofs.Top BeamcProofs.Top.General BeamcProofs.Top.ComposeX86
open BeamcProofs.Top.CutCtxOf (certCut)
open BeamcProofs.Top.CutGuardX86 (guardRuns_instX86)
open BeamcProofs.Top.CutHeapAhead (x86HeapAhead_of_followed)
open BeamcProofs.Top.CutHeapRow
open BeamcProofs.Top.CutLocalBoot
open BeamcProofs.Top.CutSelHop (hopFrom_of_followed)

variable {World : Type}

/-- The entry states of the x86-64 headlines (`LoadsImageX86`'s `booting`). -/
abbrev BootX86 (World : Type) (obj : Image) (bootRet : BitVec 64) (literals : ConstArea) :=
  ExportBoot (X86StOf obj.text obj.relocs) World (x86RedsBackend obj.text).pc x86BootRet obj.funs bootRet
    (fun _ args process s => BootEntered.BootEnteredX86 F0.AbiWitness.abiReal literals args process s)

/-- **beamrt starts `process` at a lambda of `obj`**: the lambda of module `mod` with FunT index `index`, `arity`
arguments and `n` captured values, both in `args`, in this order. `spawn(Fun)` starts a fun of no argument only;
`spawn(erlang, apply, [Fun, Args])` starts one of any arity. -/
def LocalBoot {obj : Image} {bootRet : BitVec 64} {literals : ConstArea} (b : BootX86 World obj bootRet literals)
    (mod index arity n : Nat) (args : List FullVal) (process : Process World)
    (native : EventState (X86StOf obj.text obj.relocs) World) : Prop :=
  ∃ code, obj.lambdaCode mod index arity n = some code ∧ args.length = arity + n ∧
    b.entered code.toNat args process native.cpu ∧ native.world = process.world

/-- beamrt can start a process at every lambda, for the arguments the boot promise covers. -/
theorem LocalBoot.nonempty {obj : Image} {bootRet : BitVec 64} {literals : ConstArea}
    (b : BootX86 World obj bootRet literals) {mod index arity n : Nat} {args : List FullVal} {process : Process World}
    {code : UInt64} (found : obj.lambdaCode mod index arity n = some code) (width : args.length = arity + n)
    (covered : BootArgs obj.funs args process) : ∃ native, LocalBoot b mod index arity n args process native := by
  obtain ⟨s, entered⟩ := b.nonempty code.toNat args process covered
  exact ⟨⟨s, process.world⟩, code, found, width, entered, rfl⟩

/-- **Every process started at a lambda refines the source** from the fun's label: the source program has the fun, with
the lambda's signature, and where the source is safe from there the native execution refines it. `b` is any description
of beamrt's entry states, the one `model.boot` is made of among them. -/
def LocalStartsRefine {obj : Image} (model : NativeModel (X86StOf obj.text obj.relocs) World) (bootRet : BitVec 64)
    (literals : ConstArea) (source : BeamToSsa.LiftGuard.SourceProgram) : Prop :=
  ∀ b : BootX86 World obj bootRet literals,
    ∀ mod index arity n args process native, LocalBoot b mod index arity n args process native →
      model.runtime.F0FetchCommute process.pid model.link.names →
      ∃ entry, source.tables.funs mod index = some entry ∧ entry.signature = ⟨arity, n⟩ ∧
        (SafeFrom (BeamToSsa.LiftGuard.sourceStep model.runtime source) (State.initial ⟨mod, entry.pc⟩ process args) →
          NativeRefinesObs
            (NativeEdge (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model obj)
            model.abi native (BeamToSsa.LiftGuard.sourceStep model.runtime source)
              (State.initial ⟨mod, entry.pc⟩ process args))

section

variable {prod : Production} {raw : List (Slice Std.U8)} {wit : witness.ProgramWitness} {st : Stages}
  {img obj : Image} {model : NativeModel (X86StOf obj.text obj.relocs) World} {bootRet : BitVec 64}
  {literals : ConstArea}

/-- **The backend from a lambda's x-entry**: native execution and the lowered program, from the entry the lowered fun
table gives. As `composeCut_all`, whose two hops it takes at this start. -/
theorem backend_local (run : CertifiedRunCut prod raw .LinuxX86_64 wit st img)
    (env : LoadsImageX86 model obj.funs bootRet literals) (agrees : DriverAgrees obj img)
    (law : FetchCommuteAtBoot model) {lowered : FullSsa.Program}
    (built : programExt (lowOf st) (linkExternal model.link) (some st.funIndex) = some lowered)
    (b : BootX86 World obj bootRet literals) {mod index arity n g : Nat} {code : UInt64}
    (rows : LambdaRows st obj mod index arity n code g) {entry : LocalFunEntry}
    (at' : lowered.funs mod index = some entry) {args : List FullVal} (width : args.length = arity + n)
    {process : Process World} {native : EventState (X86StOf obj.text obj.relocs) World}
    (entered : b.entered code.toNat args process native.cpu) (world : native.world = process.world)
    (commute : model.runtime.F0FetchCommute process.pid model.link.names)
    (safe : SafeFrom (FullSsa.step model.runtime lowered) (State.initial ⟨mod, entry.pc⟩ process args)) :
    (∃ sim : NativeSimulation
          (stripEdge (NativeEdge (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model obj))
          (EventFinal model.abi.strip) (resumeStep (stripStep (FullSsa.step model.runtime lowered))),
        sim.related native (State.initial ⟨mod, entry.pc⟩ process args) []) ∧
      ∀ trace reached,
        EventPath (NativeEdge (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model obj)
          native trace reached →
        (∃ events next, NativeEdge (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model obj
          reached events next) ∨
          (∃ last final, EventFinal model.abi reached last final) ∨ model.abi.failStopAt reached.cpu ∨
            ∃ e, model.abi.envEndAt reached.cpu reached.world e := by
  have B := bootFacts_of_run run
  obtain ⟨final, out, w, sites, steps, rets, enc, -, -, -, -, -, outer, -, start, local_, -⟩ :=
    nativeMachEv_x86_cut run (selStructX86_of_run run) (guardRunsX86_cut run env agrees law)
      (heapAheadX86_cut run env agrees law) (fun call _ native b => ⟨call, native, b⟩) agrees env.booting env.marks
      env.thunkReturn (litSeesOfRun_of_cut run agrees env.linkData env.litLoaded) env.arrivals
  obtain ⟨mf, hmf, params⟩ := rows.mach
  have hg : g < st.mach.functions.val.length := (List.getElem?_eq_some_iff.mp hmf).1
  obtain ⟨P, row, sigs, F, walk⟩ := followed_of_run run env agrees final out w sites steps rets enc lowered built
    (Nat.zero_lt_of_lt hg)
  have accepted : args.all (CallRep.accepts .term) = true :=
    List.all_eq_true.mpr fun v mem => EntriesRun.accepts_term_of_valid (b.entered_valid entered v mem)
  -- the wiring, the guard along the runs, and the heap register's bound, at every machine state of this start
  have wired := fun s0 (mb : MachBootAt (instX86 st (Image.ofProgram final) out w steps bootRet literals
    (directBifKey obj) model.link.dataAddr) g args process s0) =>
    wired_local (runtime := model.runtime) B rows built at' width accepted mb
  have guard : ∀ s0, MachBootAt (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)
      model.link.dataAddr) g args process s0 →
      GuardRuns Arch.x86 F0.AbiWitness.abiReal
        (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).prog
        ((instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)
          model.link.dataAddr).tbl World) (objRows Arch.x86 obj) model.runtime s0 := by
    intro s0 mb
    have owed := walk s0 (State.initial ⟨mod, entry.pc⟩ process args)
      (CutFollowBoot.boot_of_machBoot F.arch F.prog mb (by rw [F.runtime]; exact wired s0 mb)
        (by rw [F.runtime, F.code]; exact safe)) commute
    obtain ⟨_, _, _, cs, -, -⟩ := run
    exact guardRuns_instX86 cs certified_cutMode cutSwitch_cutMode enc.layout enc.text enc.stackMaps enc.agrees
      enc.landing enc.progOf (CutGuardX86.xentries_inst cs certified_cutMode cutSwitch_cutMode enc)
      (CutGuardX86.xentry_of_funcAt cs certified_cutMode cutSwitch_cutMode) hg mb.init
      owed.1 owed.2
  obtain ⟨s0, related, mb⟩ := start g args process native
    { entered := b.entered_isa entered
      ret := b.entered_ret entered
      world := world
      at' := ⟨code.toNat, b.entered_pc entered, enc.progOf.funcAt g _ (by rw [rows.xentry]; rfl), by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt code.toNat_lt⟩
      nparams := by
        show ((st.mach.functions.val[g]?).map (·.nparams.val)).getD 0 = args.length
        rw [hmf, width, ← params]; rfl
      fits := Nat.le_succ_of_le (b.entered_args entered)
      ahead := fun s0 mb k tr m' path => (guard s0 mb m' ⟨k, tr, path⟩).1.1
      heapAhead := fun s0 mb => x86HeapAhead_of_followed F rfl commute mb (wired s0 mb) safe }
  exact simulates_of_hops _ outer local_ related
    (hopFrom_of_followed F BeamcProofs.RouteB.Checker.RecvTotal.retApart_x86 commute mb (wired s0 mb) (guard s0 mb)
      safe) safe

/-- **A CUT run's object refines the source from every lambda's x-entry**, for the run's own source program. -/
theorem localStarts_of_run (run : CertifiedRunCut prod raw .LinuxX86_64 wit st img)
    (env : LoadsImageX86 model obj.funs bootRet literals) (agrees : DriverAgrees obj img)
    (law : FetchCommuteAtBoot model) :
    ∃ source, SourceProgramOf model.link st.beam source ∧ LocalStartsRefine model bootRet literals source := by
  have run' := run.run
  have names : model.link.names = st.core.atom_table.val :=
    env.loads.trans (agrees.2.2.2.1.trans (imageAtoms_general generalObligations run'))
  have inFragment := inFragment_general (isa := x86LTSR obj.text obj.relocs model.link.dataAddr) (model := model)
    generalObligations run' names
  obtain ⟨_, _, _, spec, _, _⟩ := id run'
  have narrow : BeamcCore.Lift.ssa.program.check_narrow st.beam st.core true = ok (.Ok ()) := by
    have h := spec.narrow
    rw [certified_cutMode] at h
    exact h
  obtain ⟨plan, prepared, -⟩ := BeamToSsa.LiftProgram.lift_program_tables spec.lifted
  obtain ⟨rawSource, nms, projected⟩ := sourceProjects_general
    (isa := x86LTSR obj.text obj.relocs model.link.dataAddr) (model := model) generalObligations run' names plan
    prepared inFragment
  let real := realLiftOfRun run' model.link names inFragment plan rawSource nms prepared projected
  have table : real.funTable = some st.funIndex := realLiftOfRun_funTable run' ..
  have shape : LiftFamilySites.ProgramShape real.beam := LiftFamilySites.programShape_of_narrow narrow real.lifts
  obtain ⟨lifted, linked⟩ := liftLinks_all World (x86LTSR obj.text obj.relocs model.link.dataAddr) model prod raw _ wit
    st img cutMode run'
  obtain ⟨input, full⟩ := inputLinks_all World (x86LTSR obj.text obj.relocs model.link.dataAddr) model prod raw _ wit
    st img cutMode run'
  have linked' : BeamToSsa.LiftSsaExt.program st.core (linkExternal real.link) real.funTable = some lifted := by
    rw [table]; exact linked
  have full' : programExt st.core (linkExternal real.link) real.funTable = some input := by rw [table]; exact full
  -- `lower_rt` from the lambda's entry
  have hopt := run'.optimized_eq
  obtain ⟨A, lowered, hA, built, same, lowHop⟩ := lowHop_local model.runtime cutMode_lowerRt spec.lowered
    (external := linkExternal model.link) (funIndex := some st.funIndex) (by rw [hopt]; exact full)
    (fun f _ n arity pc found => by
      unfold linkExternal at found
      split at found <;> cases found) spec.optimizedIds
  rw [hopt, full] at hA
  obtain rfl := Option.some.inj hA
  refine ⟨BeamToSsa.LiftSourceNames.canonicalModules nms rawSource,
    ⟨plan, rawSource, nms, prepared, projected, rfl⟩, ?_⟩
  intro b mod index arity n args process native ⟨code, found, width, entered, world⟩ commute
  obtain ⟨g, rows⟩ := lambda_rows (bm := cutMode) run' agrees found
  obtain ⟨inputEntry, inputAt, inputSig⟩ := input_entry rows full
  obtain ⟨sourceEntry, sourceAt, sourceSig⟩ :=
    LiftHopLocal.localFuns_of_shape real shape env.bifTable linked' full' model.runtime env.interned inputAt
  obtain ⟨lowEntry, lowAt, -⟩ := funEntry_of_signatures same inputAt
  refine ⟨sourceEntry, sourceAt, sourceSig.trans inputSig, fun safe => ?_⟩
  have lift := LiftHopLocal.liftHop_local_of_shape real shape env.bifTable linked' full' model.runtime env.interned
    sourceAt inputAt process args (by rw [inputSig]; exact width)
  obtain ⟨hop⟩ := SafeHop.trans lift (lowHop mod index inputEntry lowEntry process args inputAt lowAt) safe
  have native := backend_local run env agrees law built b rows lowAt width entered world commute
  exact resumable_refines_safe_obs hop safe (fun safeMid => (native safeMid).1) (fun safeMid => (native safeMid).2)

end

/-- **`BOOT-CLOSURE` for the CUT build**: under the premises of `Stmt.endToEndCut` (and R-RT-FETCH-COMMUTE at each
started process's pid, in `LocalStartsRefine`), the source program the driver's raw
modules denote is refined by every process beamrt starts at a lambda of the object. -/
theorem localStartsCut_all {obj : Image} (model : NativeModel (X86StOf obj.text obj.relocs) World) (prod : Production)
    (raw : List (Slice Std.U8)) (wit : witness.ProgramWitness) (bootRet : BitVec 64) (literals : ConstArea)
    (fixed : FixedModelCut prod .LinuxX86_64) (env : LoadsImageX86 model obj.funs bootRet literals)
    (law : FetchCommuteAtBoot model) (ran : prod.driver raw .LinuxX86_64 wit = some obj) :
    ∃ source, SourceOfModules model.link (prod.canonicalOrder raw) source ∧
      LocalStartsRefine model bootRet literals source := by
  obtain ⟨img, compiledImg, agrees⟩ := fixed.driverChecked raw wit obj ran
  obtain ⟨st, eR, extra, e1, spec, hextra, hfinish⟩ :=
    Orch.compileProgram_spec prod cutMode (prod.canonicalOrder raw) .LinuxX86_64 wit img compiledImg
  have run : CertifiedRunCut prod raw .LinuxX86_64 wit st img := ⟨eR, extra, e1, spec, hextra, hfinish⟩
  obtain ⟨source, sourceOf, refines⟩ := localStarts_of_run run env agrees law
  exact ⟨source, ⟨st.beam, spec.program ▸ spec.decoded, sourceOf⟩, refines⟩

/-! ## A start at a lambda exists -/

section Witness

open BeamcProofs.Top.LinkDataWitness BeamcProofs.Top.LoadsImageWitness

/-- A small integer is an immediate. -/
theorem immediate_int42 : ImmediateValue (.int 42) :=
  ⟨BitVec.ofNat 64 (encodeSmall 42).toNat, fun _ => .legacy ⟨.int 42, by
    rw [wordU_ofNat_toNat]; exact .small (by unfold IsFixnum; decide), rfl⟩ rfl⟩

/-- **`LocalBoot` is not empty (R10)**: on the witness of `loadsImage_lam`, whose lambda (no argument, one capture) is
made up, beamrt starts a process at it with the captured value 42. A certified CUT build makes objects with lambdas; no
object of one is in Lean yet. -/
theorem localBoot_lam : ∃ native, LocalBoot (obj := objF0Lam) (literals := litsOf objF0Lam.lambdaCode)
    (exportBootF0L objF0Lam.lambdaCode) 31 0 0 1 [.int 42] process0 native :=
  LocalBoot.nonempty (obj := objF0Lam) (exportBootF0L objF0Lam.lambdaCode) objF0Lam_lambdaCode rfl
    (BootArgs.of_immediate (by decide) (fun v mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨.int 42, immediate_int42, fun _ => nofun⟩) rfl rfl rfl)

end Witness

end BeamcProofs.Top.CutLocalEnd
