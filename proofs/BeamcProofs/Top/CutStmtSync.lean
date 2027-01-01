import BeamcProofs.Top.SyncRefines

/-!
# CUT-route top-level interfaces (`Wall 1 A2`, Option 1)

Parallel, zero-`sorry` `Sync`-aware analogue of `Top/CutStmt.lean`, decoupled from the local
pre-sync `CutStmt.lean:208` seam so it compiles directly on top of `Top.SyncRefines` (GREEN).

* `Stmt.composeCutSync`: CUT backend composition producing `BackendSimCut` (explicit `drainPrefix`
  and `SyncAtBoot model drainPrefix`).
* `OpenObligationsCut`: parallel to `OpenObligations` with `BackendSimCut`, `StageResumableSync`,
  and `SafeHopSyncAt` (explicit `drainPrefix`).
* `Stmt.openCutSync` / `CutObligationsSync`: stage interfaces for the CUT build.
* `compilation_sound_cut`: assembles `EndToEndRefinesCut` via `sourceStepCutResumed_eq_addSyncEdge`
  and `NativeRefinesCut.congr_srcEdge` without touching `Stmt.endToEndStrict` or `OpenObligations`.
-/

namespace BeamcProofs.Top.CutStmtSync

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.EndToEnd
open BeamcProofs.Top
open BeamcProofs.Top.General
open BeamcProofs.Opt.Extracted

variable {World : Type}

/-- The `F0Commutes` predicate specialized to a link atom table's names. -/
def commutesOf (names : List String) (m f a : Nat) : Prop :=
  F0Commutes (names.getD m "") (names.getD f "") a

/-- A CUT build's run below the driver (`CertifiedRun` at `cutMode`). -/
def CertifiedRunCutSync (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : witness.ProgramWitness) (st : Stages) (img : Image) : Prop :=
  ∃ (eR : prod.Ends) (extra : alloc.vec.Vec ssa.FuncId) (e1 : prod.Ends),
    CompileSpec cutMode (prod.canonicalOrder raw) target witness
      (alloc.vec.Vec.deref extra) st ∧
    prod.ends.extra_external eR st.low = ok extra ∧
    prod.Finished cutMode eR st.beam st.mach target img e1

/-- **CUT backend composition with explicit `drainPrefix` and `SyncAtBoot`** producing
`BackendSimCut` (targeting `addSyncEdge` over the stripped, resumed `FullSsa.step`). -/
def Stmt.composeCutSync : Prop :=
  ∀ (World : Type) (prod : Production) (raw : List (Slice Std.U8))
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img obj : Image)
    (model : NativeModel (X86StOf obj.text obj.relocs) World)
    (funs : FunSignatures) (bootRet : BitVec 64) (literals : ConstArea)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop),
    CertifiedRunCutSync prod raw .LinuxX86_64 witness st img →
    ∀ (parts : BackendParts (x86LTSR obj.text obj.relocs model.link.dataAddr)
      (x86RedsBackend obj.text) model x86Block st img obj (linkExternal model.link)),
    LoadsImageX86 model funs bootRet literals →
    DriverAgrees obj img → model.Coherent → FetchApartAtBoot model →
    SyncAtBoot model drainPrefix →
      BackendSimCut (x86LTSR obj.text obj.relocs model.link.dataAddr)
        (x86RedsBackend obj.text) model obj drainPrefix parts.lowered

/-- **Parallel CUT-route stage obligations** with explicit `drainPrefix`, `StageResumableSync`,
`SafeHopSyncAt`, and `BackendSimCut`. Leaves `OpenObligations` and `Stmt.endToEndStrict` untouched. -/
structure OpenObligationsCut {World : Type} (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (st : Stages) (img obj : Image) : Type where
  sourceProjects : ∀ plan, BeamcCore.Lift.ssa.program.lift_prepare st.beam = ok (.Ok plan) →
    (∀ i m, st.beam.modules.val[i]? = some m →
      Fragment.InFragment model.link m (moduleLiterals model.link st.beam.modules.val i)) →
    ∃ raw names, LiftSourceNames.projectModules model.link plan
      (moduleLiterals model.link st.beam.modules.val) = some (raw, names)
  bootExported : ∀ source, SourceProgramOf model.link st.beam source →
    ∀ call process native, model.boot obj call process native →
      ∃ start, SourceBoot source call process start
  lifted : LiftSsaExt.Program
  liftLinks : LiftSsaExt.program st.core (linkExternal model.link) (some st.funIndex) = some lifted
  input : FullSsa.Program
  inputLinks : CoreToFullSsa.programExt st.core (linkExternal model.link) (some st.funIndex) = some input
  parts : BackendParts isa reds model block st img obj (linkExternal model.link)
  canSyncCore : State World → Prop
  canSyncSrc : State World → Prop
  lowSync : StageResumableSync model.runtime (commutesOf model.link.names) drainPrefix
    (linkExternal model.link) (some st.funIndex) st.optimized (loweredProgram st.optimized st.low)
  optEq : st.optimized = st.core
  liftHopSync : ∀ plan raw names, BeamcCore.Lift.ssa.program.lift_prepare st.beam = ok (.Ok plan) →
    LiftSourceNames.projectModules model.link plan (moduleLiterals model.link st.beam.modules.val) =
      some (raw, names) →
    ∀ call process native start point, model.boot obj call process native →
      call.entry input = some point →
      SourceBoot (LiftSourceNames.canonicalModules names raw) call process start →
      SafeHopSyncAt model.runtime (commutesOf model.link.names) drainPrefix
        canSyncCore canSyncSrc
        (FullSsa.step model.runtime input)
        (LiftGuard.sourceStep model.runtime (LiftSourceNames.canonicalModules names raw))
        (State.initial point process call.args) start
  composeSync : DriverAgrees obj img → model.Coherent →
    BackendSimCut isa reds model obj drainPrefix parts.lowered

/-- **Front half of the CUT headline** producing `OpenObligationsCut` with explicit `drainPrefix`
and `SyncAtBoot model drainPrefix`. -/
def Stmt.openCutSync : Prop :=
  ∀ (World : Type) (prod : Production) (raw : List (Slice Std.U8))
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img obj : Image)
    (model : NativeModel (X86StOf obj.text obj.relocs) World)
    (bootRet : BitVec 64) (literals : ConstArea)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop),
    CertifiedRunCutSync prod raw .LinuxX86_64 witness st img →
    DriverAgrees obj img →
    LoadsImageX86 model obj.funs bootRet literals →
    SyncAtBoot model drainPrefix →
    (∀ parts : BackendParts (x86LTSR obj.text obj.relocs model.link.dataAddr)
        (x86RedsBackend obj.text) model x86Block st img obj (linkExternal model.link),
      DriverAgrees obj img → model.Coherent →
        BackendSimCut (x86LTSR obj.text obj.relocs model.link.dataAddr)
          (x86RedsBackend obj.text) model obj drainPrefix parts.lowered) →
    model.link.names = st.core.atom_table.val ∧
    (∀ i m, st.beam.modules.val[i]? = some m →
      Fragment.InFragment model.link m (moduleLiterals model.link st.beam.modules.val i)) ∧
    Nonempty (OpenObligationsCut (x86LTSR obj.text obj.relocs model.link.dataAddr)
      (x86RedsBackend obj.text) model x86Block drainPrefix st img obj)

/-- **Stage interfaces of the CUT build** (`Stmt.openCutSync` + `Stmt.composeCutSync`). -/
structure CutObligationsSync : Prop where
  front : Stmt.openCutSync
  compose : Stmt.composeCutSync

/-- Convert `EndToEndRefinesCut` stated over `addSyncEdge` into `EndToEndRefinesCut` stated over
`sourceStepCutResumed` via `sourceStepCutResumed_eq_addSyncEdge`. -/
theorem refinesCut_of_addSyncEdge {World : Type} (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World) (obj : Image)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (source : BeamToSsa.LiftGuard.SourceProgram)
    (_call : Opt.FullPassSound.ExportedCall) (_process : Process World)
    (native : EventState isa.St World) (start : State World)
    (h : NativeRefinesCut
      (stripEdge (NativeEdge isa reds model obj))
      model.abi.strip
      native
      (addSyncEdge model.runtime (commutesOf model.link.names) drainPrefix
        (resumeStep (stripStep (BeamToSsa.LiftGuard.sourceStep model.runtime source))))
      (sourceDoneCut model.runtime source)
      (fun s tr s' => stripStep (BeamToSsa.LiftGuard.sourceStep model.runtime source) s = .blocked tr s')
      start) :
    NativeRefinesCut
      (stripEdge (NativeEdge isa reds model obj))
      model.abi.strip
      native
      (sourceStepCutResumed model.runtime model.link.names drainPrefix source)
      (sourceDoneCut model.runtime source)
      (fun s tr s' => stripStep (BeamToSsa.LiftGuard.sourceStep model.runtime source) s = .blocked tr s')
      start :=
  NativeRefinesCut.congr_srcEdge (sourceStepCutResumed_eq_addSyncEdge model.runtime model.link.names
    drainPrefix source).symm h

/-- **`compilation_sound_cut` skeleton** parameterized by the final `RankedSimulationRel` →
`NativeRefinesCut` combiner on `addSyncEdge`, so `OpenObligationsCut` directly yields
`SourceProgramOf` and `EndToEndRefinesCut`. -/
theorem compilation_sound_cut {World : Type} (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId}
    {st : Stages} {img obj : Image}
    (compiled : CompileSpec mode raw target witness extra st)
    (agrees : DriverAgrees obj img)
    (coherent : model.Coherent)
    (inFragment : ∀ i m, st.beam.modules.val[i]? = some m →
      Fragment.InFragment model.link m (moduleLiterals model.link st.beam.modules.val i))
    (obligations : OpenObligationsCut isa reds model block drainPrefix st img obj)
    (combine : ∀ (source : BeamToSsa.LiftGuard.SourceProgram),
      SourceProgramOf model.link st.beam source →
      BackendSimCut isa reds model obj drainPrefix obligations.parts.lowered →
      ∀ call process native start, model.boot obj call process native →
        SourceBoot source call process start →
        SafeFromCut (sourceStepCutResumed model.runtime model.link.names drainPrefix source)
          (BeamToSsa.LiftGuard.sourceStep model.runtime source) start →
        NativeRefinesCut
          (stripEdge (NativeEdge isa reds model obj))
          model.abi.strip
          native
          (addSyncEdge model.runtime (commutesOf model.link.names) drainPrefix
            (resumeStep (stripStep (BeamToSsa.LiftGuard.sourceStep model.runtime source))))
          (sourceDoneCut model.runtime source)
          (fun s tr s' => stripStep (BeamToSsa.LiftGuard.sourceStep model.runtime source) s = .blocked tr s')
          start) :
    ∃ source, SourceProgramOf model.link st.beam source ∧
      EndToEndRefinesCut isa reds model obj drainPrefix source := by
  obtain ⟨plan, prepared, _, _⟩ := LiftProgram.lift_program_tables compiled.lifted
  obtain ⟨rawSource, names, projected⟩ := obligations.sourceProjects plan prepared inFragment
  have sourceOf : SourceProgramOf model.link st.beam
      (LiftSourceNames.canonicalModules names rawSource) :=
    ⟨plan, rawSource, names, prepared, projected, rfl⟩
  have sim := obligations.composeSync agrees coherent
  refine ⟨_, sourceOf, fun call process native booted =>
    ⟨obligations.bootExported _ sourceOf call process native booted, fun start entry safe => ?_⟩⟩
  exact refinesCut_of_addSyncEdge isa reds model obj drainPrefix _ call process native start
    (combine _ sourceOf sim call process native start booted entry safe)

end BeamcProofs.Top.CutStmtSync
