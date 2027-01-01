import BeamcProofs.Top.SyncRefines
import BeamcProofs.Top.LowHop
import BeamcProofs.Top.LiftSyncCaught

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

/-- **Close `compilation_sound_cut` from a `NativeRefinesCut` on `lowered` and a
`SafeHopSyncAt` from `lowered` to `source`.** Uses `NativeRefinesCut.composeHopSyncAt`,
`NativeRefinesCut.mono_srcEdge`, and `refinesCut_of_addSyncEdge`. -/
theorem refinesCut_of_lowered_and_hop {World : Type} (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World) (obj : Image)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    {canSyncLow canSyncSrc : State World → Prop}
    {lowered : FullSsa.Program} {source : BeamToSsa.LiftGuard.SourceProgram}
    {native : EventState isa.St World} {lowStart srcStart : State World}
    (hLow : NativeRefinesCut
      (stripEdge (NativeEdge isa reds model obj))
      model.abi.strip
      native
      (addSyncEdgeAt model.runtime (commutesOf model.link.names) drainPrefix canSyncLow
        (resumeStep (stripStep (FullSsa.step model.runtime lowered))))
      (stepEnds (resumeStep (stripStep (FullSsa.step model.runtime lowered))))
      (fun s tr s' => stripStep (FullSsa.step model.runtime lowered) s = .blocked tr s')
      lowStart)
    (hop : SafeHopSyncAt model.runtime (commutesOf model.link.names) drainPrefix
      canSyncLow canSyncSrc
      (FullSsa.step model.runtime lowered)
      (BeamToSsa.LiftGuard.sourceStep model.runtime source)
      lowStart srcStart)
    (hsusp : ∀ (hs : ResumableHopSyncAt model.runtime (commutesOf model.link.names) drainPrefix
        canSyncLow canSyncSrc
        (stripStep (FullSsa.step model.runtime lowered))
        (stripStep (BeamToSsa.LiftGuard.sourceStep model.runtime source))
        lowStart srcStart)
      {t s tr t'}, hs.hop.sim.related t s →
      stripStep (FullSsa.step model.runtime lowered) t = .blocked tr t' →
      ∃ m midTr s' srcTr s'',
        Opt.FullPassSound.Segment (resumeStep (stripStep (BeamToSsa.LiftGuard.sourceStep model.runtime source)))
          s m midTr s' ∧
        stripStep (BeamToSsa.LiftGuard.sourceStep model.runtime source) s' = .blocked srcTr s'' ∧
        Opt.FullPassSound.eraseInternalEvents (midTr ++ srcTr) =
          Opt.FullPassSound.eraseInternalEvents tr)
    (safe : SafeFromCut (sourceStepCutResumed model.runtime model.link.names drainPrefix source)
      (BeamToSsa.LiftGuard.sourceStep model.runtime source) srcStart) :
    NativeRefinesCut
      (stripEdge (NativeEdge isa reds model obj))
      model.abi.strip
      native
      (sourceStepCutResumed model.runtime model.link.names drainPrefix source)
      (sourceDoneCut model.runtime source)
      (fun s tr s' => stripStep (BeamToSsa.LiftGuard.sourceStep model.runtime source) s = .blocked tr s')
      srcStart := by
  have safeSrc : ∀ n tr s,
      RelSeg (addSyncEdgeAt model.runtime (commutesOf model.link.names) drainPrefix canSyncSrc
        (resumeStep (BeamToSsa.LiftGuard.sourceStep model.runtime source))) srcStart n tr s →
      BeamToSsa.LiftGuard.sourceStep model.runtime source s ≠ .stuck := by
    intro n tr s seg
    have segStripped : RelSeg (addSyncEdge model.runtime (commutesOf model.link.names) drainPrefix
        (resumeStep (stripStep (BeamToSsa.LiftGuard.sourceStep model.runtime source)))) srcStart n
        (tr.map Event.strip) s := by
      have go : ∀ {a b : State World} {m : Nat} {t : Trace},
          RelSeg (addSyncEdgeAt model.runtime (commutesOf model.link.names) drainPrefix canSyncSrc
            (resumeStep (BeamToSsa.LiftGuard.sourceStep model.runtime source))) a m t b →
          RelSeg (addSyncEdge model.runtime (commutesOf model.link.names) drainPrefix
            (resumeStep (stripStep (BeamToSsa.LiftGuard.sourceStep model.runtime source)))) a m
            (t.map Event.strip) b := by
        intro a b m t hs
        induction hs with
        | nil => exact .nil _
        | @cons x y z len hd tl step rest ih =>
          rw [List.map_append]
          rcases step with base | ⟨_, rfl, pending, w', hsync, rfl⟩
          · refine .cons (.inl ?_) ih
            rw [resumeStep_stripStep]
            exact stripStep_next.mpr ⟨hd, base, rfl⟩
          · refine .cons (.inr ⟨rfl, pending, w', hsync, rfl⟩) ih
      exact go seg
    have segCut : RelSeg (sourceStepCutResumed model.runtime model.link.names drainPrefix source)
        srcStart n (tr.map Event.strip) s := by
      rw [sourceStepCutResumed_eq_addSyncEdge]
      exact segStripped
    exact safe n (tr.map Event.strip) s segCut
  obtain ⟨hs⟩ := hop safeSrc
  have hs' := hs.strip
  have composed := NativeRefinesCut.composeHopSyncAt hLow hs' (hsusp hs')
  have widened : NativeRefinesCut
      (stripEdge (NativeEdge isa reds model obj))
      model.abi.strip
      native
      (addSyncEdge model.runtime (commutesOf model.link.names) drainPrefix
        (resumeStep (stripStep (BeamToSsa.LiftGuard.sourceStep model.runtime source))))
      (sourceDoneCut model.runtime source)
      (fun s tr s' => stripStep (BeamToSsa.LiftGuard.sourceStep model.runtime source) s = .blocked tr s')
      srcStart :=
    NativeRefinesCut.mono_srcEdge addSyncEdgeAt_le_addSyncEdge composed
  exact NativeRefinesCut.congr_srcEdge
    (sourceStepCutResumed_eq_addSyncEdge model.runtime model.link.names drainPrefix source).symm
    widened

end BeamcProofs.Top.CutStmtSync

/-!
# `lowHop_sync_all` for the CUT build (`Wall 1 A2`)

Exact `SyncStep`-preserving analogue of `Top/General.lean:lowHop_all`, proving
`StageResumableSync` for `lower_rt` in `cutMode` directly from `Top.LowHop.lowHop_generic_sync`.
-/

namespace BeamcProofs.Top.CutLowHopSync

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Top
open BeamcProofs.Top.General
open BeamcProofs.Top.CutStmtSync
open BeamcProofs.Opt.Extracted

/-- The CUT mode passes `lower_rt`'s certified test (`mode & build_mode::CERTIFIED != 0`). -/
theorem cutMode_lowerRt' : cutMode &&& BeamcCore.LowerRt.build_mode.CERTIFIED ≠ 0#u64 := by
  unfold cutMode BeamcCore.Orch.build_mode.CERTIFIED_BUILD BeamcCore.Orch.build_mode.CERTIFIED
    BeamcCore.Orch.build_mode.OPT_VERIFY BeamcCore.Orch.build_mode.CUT_SWITCH
    BeamcCore.LowerRt.build_mode.CERTIFIED
  decide

/-- **`lowHop` for every CUT run, preserving explicit `SyncStep`** (`StageResumableSync`). -/
theorem lowHop_sync_all {World : Type} (isa : Spec.Mach.LTS) (model : NativeModel isa.St World)
    (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (run : CertifiedRunCutSync prod raw target witness st img)
    (input : FullSsa.Program)
    (inLinks : CoreToFullSsa.programExt st.core (linkExternal model.link) (some st.funIndex) = some input) :
    StageResumableSync model.runtime (commutesOf model.link.names) drainPrefix
      (linkExternal model.link) (some st.funIndex) st.optimized (loweredProgram st.optimized st.low) := by
  obtain ⟨_, _, _, spec, _, _⟩ := run
  have hcert : certified cutMode = true := by
    unfold certified cutMode BeamcCore.Orch.build_mode.CERTIFIED_BUILD BeamcCore.Orch.build_mode.CERTIFIED
      BeamcCore.Orch.build_mode.OPT_VERIFY BeamcCore.Orch.build_mode.CUT_SWITCH
    decide
  have hlifts :
      cutMode &&& BeamcCore.Lift.build_mode.CERTIFIED_BUILD =
        BeamcCore.Lift.build_mode.CERTIFIED_BUILD := by
    unfold cutMode BeamcCore.Orch.build_mode.CERTIFIED_BUILD BeamcCore.Orch.build_mode.CERTIFIED
      BeamcCore.Orch.build_mode.OPT_VERIFY BeamcCore.Orch.build_mode.CUT_SWITCH
      BeamcCore.Lift.build_mode.CERTIFIED_BUILD BeamcCore.Lift.build_mode.CERTIFIED
      BeamcCore.Lift.build_mode.OPT_VERIFY
    decide
  letI : CertMode cutMode := ⟨hcert, cutMode_lowerRt', hlifts⟩
  have hopt : st.optimized = st.core := by
    have h := spec.optimized
    unfold OptimizeStep at h
    rw [if_pos hcert] at h
    exact h.2
  refine lowHop_generic_sync model.runtime cutMode_lowerRt' spec.lowered (hopt ▸ inLinks) ?_
    spec.optimizedIds
  intro f _ n arity pc found
  unfold linkExternal at found
  split at found <;> cases found

end BeamcProofs.Top.CutLowHopSync

/-!
# Composing the CUT `liftHopSync` and `lowHop_sync_all` chain (`Wall 1 A2`)

Combines `OpenObligationsCut.liftHopSync` (`SafeHopSyncAt`) with `CutLowHopSync.lowHop_sync_all`
(`StageResumableSync` embedded via `ResumableHopSync.toAt`) using `SafeHopSyncAt.trans`, yielding a
single `SafeHopSyncAt` from the lowered program (`loweredProgram st.optimized st.low`) to the
canonical BEAM source.
-/

namespace BeamcProofs.Top.CutChainSync

open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.FullPassSound (StepFn ExportedCall)
open BeamcProofs.Top
open BeamcProofs.Top.General
open BeamcProofs.Top.CutStmtSync
open BeamcProofs.Opt.Extracted

/-- Compose `SafeHopSyncAt` (lift → core) with `ResumableHopSync` (core → lowered) into a single
`SafeHopSyncAt` (lowered → source), requiring only that `lowSync` maps `canSyncLow` back to
`canSyncCore`. -/
theorem chainSyncAt {World : Type} {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {canSyncLow canSyncCore canSyncSrc : State World → Prop}
    {lowered core source : StepFn (State World)}
    {lowStart coreStart srcStart : State World}
    (lift : SafeHopSyncAt runtime commutes drainPrefix canSyncCore canSyncSrc core source coreStart srcStart)
    (low : ResumableHopSync runtime commutes drainPrefix lowered core lowStart coreStart)
    (hcs : ∀ {t s}, low.hop.sim.related t s → canSyncLow t → canSyncCore s) :
    SafeHopSyncAt runtime commutes drainPrefix canSyncLow canSyncSrc lowered source lowStart srcStart :=
  SafeHopSyncAt.trans lift fun _ => ⟨low.toAt canSyncLow canSyncCore hcs⟩

/-- Unpack a `StageResumableSync` hop into `SafeHopSyncAt` when `low` is `SafeFrom` on the
unrestricted `addSyncEdge` relation. -/
theorem chainSyncAt_of_stage {World : Type} {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {external : Exports} {funIndex : Option CoreToFullSsa.FunIndexTable}
    {a b : ssa.SsaProgram} {A B : FullSsa.Program}
    (linkedA : CoreToFullSsa.programExt a external funIndex = some A)
    (linkedB : CoreToFullSsa.programExt b external funIndex = some B)
    (stage : StageResumableSync runtime commutes drainPrefix external funIndex a b)
    {canSyncLow canSyncCore canSyncSrc : State World → Prop}
    {source : StepFn (State World)} {srcStart : State World}
    (call : ExportedCall) (process : Process World) (s t : Point)
    (valid : call.ValidFor A)
    (runtimeLinked : A.RuntimeLinked runtime)
    (hs : call.entry A = some s) (ht : call.entry B = some t)
    (lift : SafeHopSyncAt runtime commutes drainPrefix canSyncCore canSyncSrc
      (FullSsa.step runtime A) source (State.initial s process call.args) srcStart)
    (safeLow : SafeFromCut (addSyncEdge runtime commutes drainPrefix (resumeStep (FullSsa.step runtime A)))
      (FullSsa.step runtime A) (State.initial s process call.args))
    (hcs : ∀ (low : ResumableHopSync runtime commutes drainPrefix
        (FullSsa.step runtime B) (FullSsa.step runtime A)
        (State.initial t process call.args) (State.initial s process call.args))
      {u v}, low.hop.sim.related u v → canSyncLow u → canSyncCore v) :
    SafeHopSyncAt runtime commutes drainPrefix canSyncLow canSyncSrc
      (FullSsa.step runtime B) source (State.initial t process call.args) srcStart := by
  obtain ⟨A', B', hA', hB', _, _, _, hop⟩ := stage
  rw [linkedA] at hA'; cases hA'
  rw [linkedB] at hB'; cases hB'
  obtain ⟨low⟩ := hop call process s t runtimeLinked valid hs ht safeLow
  exact chainSyncAt lift low (hcs low)

end BeamcProofs.Top.CutChainSync

/-!
# End-to-end CUT `lowered → source` `SafeHopSyncAt` assembly (`Wall 1 A2`)

Combines:
* `CutLiftChainSync.liftHopSyncAt_of_mid` (`input → source`)
* `CutChainSync.chainSyncAt_of_stage` (`lowered → input` via `CutLowHopSync.lowHop_sync_all`)

into a single `SafeHopSyncAt` from the lowered program (`loweredProgram st.optimized st.low`) to the
canonical BEAM source (`source`), with explicit `drainPrefix` and zero `sorry`.
-/

namespace BeamcProofs.Top.CutComposeAllSync

open Aeneas Aeneas.Std
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.FullPassSound (ExportedCall)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top
open BeamcProofs.Top.General
open BeamcProofs.Top.CutStmtSync
open BeamcProofs.Top.CutLowHopSync
open BeamcProofs.Top.CutChainSync
open BeamcProofs.Top.CutLiftChainSync
open BeamcProofs.Opt.Extracted

/-- Assemble the full `lowered → source` `SafeHopSyncAt` chain for a `CertifiedRunCutSync`. -/
theorem lowered_to_source_syncAt {World : Type} (isa : Spec.Mach.LTS)
    (model : NativeModel isa.St World)
    (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (run : CertifiedRunCutSync prod raw target witness st img)
    (selected : Point → Bool) (source : LiftGuard.SourceProgram)
    {lifted : LiftSsaExt.Program} {input lowered : FullSsa.Program}
    (linked : LiftSsaExt.program st.core (linkExternal model.link) (some st.funIndex) = some lifted)
    (inLinks : CoreToFullSsa.programExt st.core (linkExternal model.link) (some st.funIndex) = some input)
    (hopt : st.optimized = st.core)
    (lowLinks : CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
      (linkExternal model.link) (some st.funIndex) = some lowered)
    (call : ExportedCall) (process : Process World) (s t : Point)
    (args : List FullVal) (srcStart : State World)
    (hargs : call.args = args)
    (valid : call.ValidFor input)
    (runtimeLinked : input.RuntimeLinked model.runtime)
    (hs : call.entry input = some s) (ht : call.entry lowered = some t)
    (safeLow : SafeFromCut
      (addSyncEdge model.runtime (commutesOf model.link.names) drainPrefix
        (resumeStep (FullSsa.step model.runtime input)))
      (FullSsa.step model.runtime input) (State.initial s process call.args))
    {canSyncLow canSyncIn canSyncLifted canSyncFolded canSyncSrc : State World → Prop}
    (hcsFold : ∀ {u v},
      (Classical.choice (LiftTailSource.folded_resumableHop_sync
        (commutes := commutesOf model.link.names) (drainPrefix := drainPrefix)
        model.runtime selected source srcStart)).hop.sim.related u v →
      canSyncFolded u → canSyncSrc v)
    (hcsProj : ∀ {u v},
      (Classical.choice (LiftProjectStep.projectHopSync
        (commutes := commutesOf model.link.names) (drainPrefix := drainPrefix)
        model.runtime linked inLinks s process call.args)).hop.sim.related u v →
      canSyncIn u → canSyncLifted v)
    (mid : ResumableHopSyncAt model.runtime (commutesOf model.link.names) drainPrefix
      canSyncLifted canSyncFolded
      (LiftSsaExt.step model.runtime lifted)
      (LiftGuard.sourceStep model.runtime (LiftIndirect.foldClosureTails selected source))
      (State.initial s process call.args) srcStart)
    (hcsLow : ∀ (low : ResumableHopSync model.runtime (commutesOf model.link.names) drainPrefix
        (FullSsa.step model.runtime lowered) (FullSsa.step model.runtime input)
        (State.initial t process call.args) (State.initial s process call.args))
      {u v}, low.hop.sim.related u v → canSyncLow u → canSyncIn v) :
    SafeHopSyncAt model.runtime (commutesOf model.link.names) drainPrefix canSyncLow canSyncSrc
      (FullSsa.step model.runtime lowered) (LiftGuard.sourceStep model.runtime source)
      (State.initial t process call.args) srcStart := by
  have _ := hargs
  have lift : SafeHopSyncAt model.runtime (commutesOf model.link.names) drainPrefix
      canSyncIn canSyncSrc
      (FullSsa.step model.runtime input) (LiftGuard.sourceStep model.runtime source)
      (State.initial s process call.args) srcStart := fun _ =>
    liftHopSyncAt_of_mid model.runtime selected source linked inLinks s process call.args srcStart
      hcsFold hcsProj mid
  have stage := lowHop_sync_all isa model prod raw target witness st img drainPrefix run input inLinks
  exact chainSyncAt_of_stage (hopt.symm ▸ inLinks) lowLinks stage call process s t
    valid runtimeLinked hs ht lift safeLow hcsLow

end BeamcProofs.Top.CutComposeAllSync
