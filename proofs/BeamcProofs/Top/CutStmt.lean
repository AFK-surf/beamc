import BeamcProofs.Spec.FetchCommute
import BeamcProofs.Top.General

/-!
# The headline for the CUT build (`SCOPE-CUTSWITCH`; statement and `CUT-FRONT` V5, `CUT-NATIVE` / `CUT-COMPOSE` LV)

`Stmt.endToEnd` speaks about `certifiedMode` only, whose `CUT_SWITCH` bit is 0
(`cutSwitch_certifiedMode`): a build with `--certified --cut-switch` (selection accepted by Route B,
`certcheck_mach::check_program_cut`, instead of the strict linear checker) is outside it
(SCOPE `SCOPE-CUTSWITCH`). This file states the same conclusion for that build, `Stmt.endToEndCut`,
and proves it from two stage interfaces, `CutObligations`:

* `front` (`Stmt.openCut`, `CUT-FRONT`, V5): every stage obligation of a CUT run but the backend composition,
  i.e. what `openObligations_general` gives a certified run, at `cutMode`. Every one of those stages
  except the selection does the same in both modes: `CompileSpec`'s fields but `strictChecked` /
  `cutChecked` read the mode only through `CertMode`'s tests, which `cutMode` passes
  (`Top/CutFront.lean`; for the lifter's `export_shadowed_mode`, `cutMode_lifts`). The one front-end
  fact a certified-run proof reads from the strict checker's acceptance, the selected function's
  header (`ImageFuns.sel_header`), the CUT run reads from `cutChecked`'s header check (`CutHeader`).
  Proved: `openCut_all` (`Top/CutFront.lean`).
* `compose` (`Stmt.composeCut`): `Stmt.compose` at a CUT run, the whole `BackendSim`. On the
  certified build `compose_all` composes two hops, and **neither is reusable as is**:
  - **`CUT-NATIVE`** (the native hop, `Stmt.nativeMachEv` at a CUT run): `Stmt.nativeMachEv`
    (`Top/NativeMachEv.lean:110`) takes a `CertifiedRun`, and its proof reads the strict checker's
    acceptance (`NativeStmtX86.lean:62`, `EncodedOpsRunX86.lean:29`, `NativeAheadInstX86.lean:111`,
    `RegLtStrict.lean:44`): restated over `CertifiedRunCut` and re-proved from `cutChecked`
    (`LitKindsCut` gives the literals' kinds, `LitSees.litAt_of_spec` their values), each fact the CUT run
    cannot give yet a named premise. Owner LV (lead 12-18 05:30; a sub-item of `CUT-COMPOSE`, through a `SelFacts` interface in `Top/`), after V1b's common structure check `CUT-STRUCT-UNCHECKED`.
  - **`CUT-COMPOSE`** (LV, the selection hop): `machSim_run` (the F0 narrow hop) replaced by Route B's
    function-level soundness, which takes `CompileSpec.cutChecked` (#1663);
    proved with no premise beyond `Stmt.composeCut`'s own (`composeCut_all`).
  `front` does not widen the front end: `check_narrow` reads only `certified mode`, and the lifter's
  output is the certified build's (`LiftExportShadowed.lift_program_mode_certified`).

Both are proved (`openCut_all`, `Top/CutFront.lean`; `composeCut_all`, `Top/CutSelHop.lean`), and so is
`Stmt.endToEndCut` (`endToEndCut_all`, `Top/CutSelHop.lean`). `Stmt.endToEnd` (the pinned headline) does not mention this file.
`CutObligations` is proved, and V1b's `CUT-STRUCT-UNCHECKED` is closed (`check_function_cut` refuses on failure, no
structural premise left). `SCOPE-CUTSWITCH` closes when `Stmt.endToEnd` takes
`Stmt.endToEndCut` as a conjunct (new pin, statement review, closure diff), and, since a CUT image
reaches rows the strict route never does (framed calls, collecting rows, `ProgOfImage`'s stack-map and
saved-register clauses) under the same `ThunkReturnAllX86` / `LoadsImage` premises:
1. `CUT-RT-EVIDENCE` (SF): the trusted runtime rows those premises use have their evidence on a CUT
   image (machev-probe / xprobe runs on a `--cut-switch` build);
2. `CUT-WITNESS` (LV): a CUT build has a non-vacuity witness (a real `--cut-switch` object satisfying
   the premises);
3. `SCOPE-LANDING-PENDING` (3) (V5): the CUT versions of `certified_noPeek`, `certified_noWait` and `landing_alive_x86`
   (`Top/LandingAlive.lean`), before the conjunct or with it: until then the CUT headline does not say
   that a run started without a fetched exit has a result at the landing.
With `Stmt.endToEndCut` as a conjunct, `FetchCommuteAtBoot` enters the pinned headline, and the `TCB-ORACLE` row, which says
it is not in it, changes in the same PR.
The premises of `Stmt.endToEndCut` are those of `Stmt.endToEnd`'s x86-64 conjunct, with
`FixedModelCut` (the `--cut-switch` driver returns what `compile_program_with` returns at `cutMode`)
for `FixedModel`, and one more, `FetchCommuteAtBoot` (R-RT-FETCH-COMMUTE): on this build a BIF call may
return into compiled code, on the strict one every BIF call is a tail call.
-/

namespace BeamcProofs.Top.General

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.EndToEnd
open BeamcProofs.Top
open BeamcProofs.Opt.Extracted

variable {World : Type}

/-- **The CUT build mode**, `build_mode::CERTIFIED_BUILD | build_mode::CUT_SWITCH`: the mode
`compile_program_certified_cut` (`crates/beamc-core/src/lib.rs`) passes; the driver
calls it for `--certified --cut-switch` only. -/
def cutMode : Std.U64 :=
  BeamcCore.Orch.build_mode.CERTIFIED_BUILD ||| BeamcCore.Orch.build_mode.CUT_SWITCH

theorem certified_cutMode : certified cutMode = true := by
  unfold certified cutMode BeamcCore.Orch.build_mode.CERTIFIED_BUILD
    BeamcCore.Orch.build_mode.CERTIFIED BeamcCore.Orch.build_mode.OPT_VERIFY
    BeamcCore.Orch.build_mode.CUT_SWITCH
  decide

theorem cutSwitch_cutMode : cutSwitch cutMode = true := by
  unfold cutSwitch cutMode BeamcCore.Orch.build_mode.CERTIFIED_BUILD
    BeamcCore.Orch.build_mode.CERTIFIED BeamcCore.Orch.build_mode.OPT_VERIFY
    BeamcCore.Orch.build_mode.CUT_SWITCH
  decide

/-- **The fixed premise of the CUT build** (`META-DRIVER`, as `FixedModel.driverChecked`): when the
driver run with `--certified --cut-switch` returns an object, it is what the certified orchestration
returns at `cutMode`, as loaded (`witness` holds the Route B certificates the driver put in). Satisfiable
as `FixedModel` is (the driver that
returns exactly `compileProgram cutMode`). -/
structure FixedModelCut (prod : Production) (target : Target) : Prop where
  driverChecked : ∀ raw witness obj, prod.driver raw target witness = some obj →
    ∃ img, prod.compileProgram cutMode (prod.canonicalOrder raw) target witness = some img ∧
      DriverAgrees obj img

/-- The driver that returns exactly what the certified orchestration returns at `cutMode`. -/
noncomputable def checkedDriverCut (prod : Production) : Production :=
  { prod with driver := fun raw target witness =>
      prod.compileProgram cutMode (prod.canonicalOrder raw) target witness }

theorem fixedModelCut_checkedDriverCut (prod : Production) (target : Target) :
    FixedModelCut (checkedDriverCut prod) target :=
  ⟨fun _ _ obj ran => ⟨obj, ran, DriverAgrees.refl obj⟩⟩

/-- A CUT build's run below the driver, as `CertifiedRun` at `cutMode`. -/
def CertifiedRunCut (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : witness.ProgramWitness) (st : Stages) (img : Image) : Prop :=
  ∃ (eR : prod.Ends) (extra : alloc.vec.Vec ssa.FuncId) (e1 : prod.Ends),
    CompileSpec cutMode (prod.canonicalOrder raw) target witness
      (alloc.vec.Vec.deref extra) st ∧
    prod.ends.extra_external eR st.low = ok extra ∧
    prod.Finished cutMode eR st.beam st.mach target img e1

/-- A CUT run's selection was accepted by Route B (`CompileSpec.cutChecked`). -/
theorem CertifiedRunCut.cutChecked {prod : Production} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {st : Stages} {img : Image}
    (run : CertifiedRunCut prod raw target witness st img) :
    ∃ extra, CompileSpec cutMode (prod.canonicalOrder raw) target witness extra st ∧
      ∃ fi code, BeamcCore.Orch.certcheck_mach.path_check.check_program_cut st.low target st.mach
        (alloc.vec.Vec.deref witness.cut_certs) = ok (fi, code) ∧
        (code != BeamcCore.Orch.opt_verify.VALID) = false := by
  obtain ⟨_, extra, _, spec, _, _⟩ := run
  exact ⟨_, spec, spec.cutChecked certified_cutMode cutSwitch_cutMode⟩

/-- **R-RT-FETCH-COMMUTE where the CUT statement takes it**: `Runtime.F0FetchCommute` at the pid of every
process the model boots, under the linked atom names. Not at every pid: the clause speaks of the caller's own
queue and may be false of another's (`Spec/FetchCommute.lean`). The strict statement does not take it. -/
def FetchCommuteAtBoot {obj : Image} (model : NativeModel (X86StOf obj.text obj.relocs) World) : Prop :=
  ∀ call process native, model.boot obj call process native →
    model.runtime.F0FetchCommute process.pid model.link.names

/-- **The CUT backend composition** (`CUT-NATIVE` + `CUT-COMPOSE`, owner LV): `Stmt.compose` at a CUT
run, without its `LitSeesOfRun` premise: the prover derives that fact from the run itself
(`litSees_of_spec`, `Top/LitSees.lean`, holds at any certified mode), and with one premise more,
`FetchCommuteAtBoot` (R-RT-FETCH-COMMUTE), which `Stmt.compose` does not take. The certified
build's `compose_all` composes `nativeMachEv_all` with the F0 narrow hop `machSim_run`; neither applies to a CUT run as is: the native hop is re-proved over `CertifiedRunCut`
(`CUT-NATIVE`), and the selection hop is Route B's function-level soundness from
`CertifiedRunCut.cutChecked` (`CUT-COMPOSE`, #1663). -/
def Stmt.composeCut : Prop :=
  ∀ (World : Type) (prod : Production) (raw : List (Slice Std.U8))
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img obj : Image)
    (model : NativeModel (X86StOf obj.text obj.relocs) World)
    (funs : FunSignatures) (bootRet : BitVec 64) (literals : ConstArea),
    ∀ (_run : CertifiedRunCut prod raw .LinuxX86_64 witness st img)
    (parts : BackendParts (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model x86Block st img obj
      (linkExternal model.link)),
    LoadsImageX86 model funs bootRet literals →
    DriverAgrees obj img → model.Coherent → FetchCommuteAtBoot model →
      BackendSim (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model obj parts.lowered

/-- **Every other stage obligation of a CUT run** (`CUT-FRONT`, owner V5): given the backend
composition at every backend interface, a CUT run on linux-x86_64 has the runtime's atom table, is
in the fragment, and meets `OpenObligations` at `cutMode`, as `imageAtoms_general`,
`inFragment_general` and `openObligations_general` give a certified run. -/
def Stmt.openCut : Prop :=
  ∀ (World : Type) (prod : Production) (raw : List (Slice Std.U8))
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img obj : Image)
    (model : NativeModel (X86StOf obj.text obj.relocs) World)
    (bootRet : BitVec 64) (literals : ConstArea),
    CertifiedRunCut prod raw .LinuxX86_64 witness st img →
    DriverAgrees obj img →
    LoadsImageX86 model obj.funs bootRet literals →
    (∀ parts : BackendParts (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model x86Block st img
        obj (linkExternal model.link),
      DriverAgrees obj img → model.Coherent →
        BackendSim (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model obj parts.lowered) →
    model.link.names = st.core.atom_table.val ∧
    (∀ i m, st.beam.modules.val[i]? = some m →
      Fragment.InFragment model.link m (moduleLiterals model.link st.beam.modules.val i)) ∧
    Nonempty (OpenObligations (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model x86Block
      cutMode st witness img obj)

/-- **The stage interfaces of the CUT build.** Both proved: `openCut_all`, `composeCut_all`. -/
structure CutObligations : Prop where
  /-- `CUT-FRONT` (V5): `Stmt.openCut`. -/
  front : Stmt.openCut
  /-- `CUT-NATIVE` + `CUT-COMPOSE` (LV): `Stmt.composeCut`, the native hop and Route B's
  selection hop at a CUT run. -/
  compose : Stmt.composeCut

/-- `compilation_sound` at any build mode: its proof reads no fact of `certifiedMode`. -/
theorem compilation_sound_at {World : Type} (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop) {mode : Std.U64}
    {raw : List (Slice Std.U8)} {target : Target} {witness : witness.ProgramWitness}
    {extra : Slice ssa.FuncId} {st : Stages} {img obj : Image}
    (compiled : CompileSpec mode raw target witness extra st) (agrees : DriverAgrees obj img)
    (coherent : model.Coherent)
    (inFragment : ∀ i m, st.beam.modules.val[i]? = some m →
      Fragment.InFragment model.link m (moduleLiterals model.link st.beam.modules.val i))
    (interned : model.InternedAtomsAgree)
    (linkTable : model.link.names = st.core.atom_table.val)
    (obligations : OpenObligations isa reds model block mode st witness img obj) :
    ∃ source, SourceProgramOf model.link st.beam source ∧ EndToEndRefines isa reds model obj source := by
  obtain ⟨plan, prepared, _, _⟩ := LiftProgram.lift_program_tables compiled.lifted
  obtain ⟨rawSource, names, projected⟩ := obligations.sourceProjects plan prepared inFragment
  have sourceOf : SourceProgramOf model.link st.beam (LiftSourceNames.canonicalModules names rawSource) :=
    ⟨plan, rawSource, names, prepared, projected, rfl⟩
  refine ⟨_, sourceOf, fun call process native booted => ⟨obligations.bootExported _ sourceOf call process
    native booted, fun start entry safe => ?_⟩⟩
  have sim := obligations.compose agrees coherent
  obtain ⟨point, lowEntry, chain⟩ := obligations.chain compiled.optimized interned linkTable booted
  have lift := obligations.liftHop plan rawSource names prepared projected call process native start
    booted entry
  obtain ⟨hop⟩ := SafeHop.trans lift chain safe
  exact resumable_refines_safe_obs hop safe
    (sim.simulates call process native booted point lowEntry)
    (sim.progress call process native booted point lowEntry)

/-- **The headline for the CUT build** (`SCOPE-CUTSWITCH`): `Stmt.endToEnd`'s x86-64 conjunct with
`FixedModelCut` for `FixedModel` and R-RT-FETCH-COMMUTE at the booted processes (`FetchCommuteAtBoot`). AArch64 is refused by the certified orchestration in both modes
(`CERT-X86-ONLY`). -/
def Stmt.endToEndCut : Prop :=
  ∀ (World : Type) (obj : Image) (model : NativeModel (X86StOf obj.text obj.relocs) World)
      (prod : Production) (raw : List (Slice Std.U8)) (witness : BeamcCore.Opt.witness.ProgramWitness)
      (bootRet : BitVec 64) (literals : ConstArea),
    FixedModelCut prod .LinuxX86_64 →
    model.LoadsImage obj (x86RedsBackend obj.text).pc x86BootRet obj.funs bootRet
      (fun _ args process s => BootEntered.BootEnteredX86 F0.AbiWitness.abiReal literals args process s)
      x86View (RelocAtX86 obj.relocs) .x86 literals (ThunkReturnAllX86 model bootRet literals) →
    FetchCommuteAtBoot model →
    prod.driver raw .LinuxX86_64 witness = some obj →
    (∀ call process entry, BootArgs obj.funs call.args process →
      obj.entries call.modAtom call.funAtom call.args.length = some entry →
      ∃ native, model.boot obj call process native) ∧
    ∃ source, SourceOfModules model.link (prod.canonicalOrder raw) source ∧
      EndToEndRefines (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model obj source

/-- linux-x86_64, CUT build: a `--cut-switch` driver run refines the source. -/
theorem endToEndCut_x86 {obj : Image} (model : NativeModel (X86StOf obj.text obj.relocs) World)
    (prod : Production) {raw : List (Slice Std.U8)} {witness : BeamcCore.Opt.witness.ProgramWitness}
    (C : CutObligations) (fixed : FixedModelCut prod .LinuxX86_64)
    {bootRet : BitVec 64} {literals : ConstArea} (env : LoadsImageX86 model obj.funs bootRet literals)
    (law : FetchCommuteAtBoot model)
    (ran : prod.driver raw .LinuxX86_64 witness = some obj) :
    ∃ source, SourceOfModules model.link (prod.canonicalOrder raw) source ∧
      EndToEndRefines (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model obj source := by
  obtain ⟨img, compiledImg, agrees⟩ := fixed.driverChecked raw witness obj ran
  obtain ⟨st, eR, extra, e1, spec, hextra, hfinish⟩ :=
    Orch.compileProgram_spec prod cutMode (prod.canonicalOrder raw) .LinuxX86_64 witness img compiledImg
  have run : CertifiedRunCut prod raw .LinuxX86_64 witness st img := ⟨eR, extra, e1, spec, hextra, hfinish⟩
  obtain ⟨names, inFragment, ⟨obligations⟩⟩ :=
    C.front World prod raw witness st img obj model bootRet literals run agrees env
      (fun parts agrees coherent =>
        C.compose World prod raw witness st img obj model obj.funs bootRet literals run parts env agrees coherent law)
  obtain ⟨source, sourceOf, refines⟩ :=
    compilation_sound_at (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model x86Block spec agrees
      env.coherent inFragment env.interned names obligations
  exact ⟨source, ⟨st.beam, spec.program ▸ spec.decoded, sourceOf⟩, refines⟩

/-- **The CUT headline from its stage interfaces.** `endToEndCut_all`
(`Top/CutSelHop.lean`) is this at `openCut_all` and `composeCut_all`. -/
theorem endToEndCut_of_obligations (C : CutObligations) : Stmt.endToEndCut :=
  fun _ _ model prod _ _ _ _ fixed env law ran =>
    ⟨fun _ process _ covered found => by
        obtain ⟨⟨b, booted⟩, _⟩ := env.booting
        rw [booted]
        exact b.boot_nonempty covered found,
      endToEndCut_x86 model prod C fixed env law ran⟩

end BeamcProofs.Top.General
