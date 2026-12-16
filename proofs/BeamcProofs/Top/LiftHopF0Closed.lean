import BeamcProofs.Top.NarrowRegisters
import BeamcProofs.Top.LiftHopF0FrameLayout
import BeamcProofs.Top.LiftHopF0Assembly
import BeamcProofs.Sim.BeamToSsa.LiftF0ExtLink
import BeamcProofs.Top.LiftHopF0EntryAgree
import BeamcProofs.Top.LiftHopF0EntryLift
import BeamcProofs.Top.LiftHopF0ExportEntry
import BeamcProofs.Top.LiftHopF0JumpPlaced
import BeamcProofs.Top.LiftHopF0AtStop
import BeamcProofs.Top.LiftEdgeLabelLanding
import BeamcProofs.Top.LiftHopF0Jump
import BeamcProofs.Top.LiftHopF0Decodes
import BeamcProofs.Top.LiftHopF0Fetch
import BeamcProofs.Top.LiftHopF0Layout
import BeamcProofs.Top.LiftHopF0PlacedOrLabel
import BeamcProofs.Top.LiftHopF0FuncInfo
import BeamcProofs.Top.LiftF0Sites
import BeamcProofs.Top.LiftApplyF0
import BeamcProofs.Top.LiftAdmitPlacedAll
import BeamcProofs.Top.LiftLineSite
import BeamcProofs.Top.LiftAtomMap
import BeamcProofs.Top.LiftAtomSite
import BeamcProofs.Top.LiftHopSharedFacts
import BeamcProofs.Top.Narrow
import BeamcProofs.Top.NarrowApply
import BeamcProofs.Frontend.LabelsUnique
import BeamcProofs.Top.LiftHopF0EntryExists
import BeamcProofs.Top.LiftHopF0Inside
import BeamcProofs.Sim.BeamToSsa.LiftVisibleExports
import BeamcProofs.Top.LiftHopF0Reference
import BeamcProofs.Top.LiftHopReads
import BeamcProofs.Top.LiftF0Import
import BeamcProofs.Top.NarrowFacts
import BeamcProofs.Top.NarrowLiterals
import BeamcProofs.Top.ExportOrigin
import BeamcProofs.Top.LiftCalleeEntry
import BeamcProofs.Top.LiftLocalEntry
import BeamcProofs.Top.DirectImports
import BeamcProofs.Top.LiftDirectTails
import BeamcProofs.Top.LiftMakeFunRows
import BeamcProofs.Top.LiftMakeFunPlaced
import BeamcProofs.Top.LiftClosureTables
import BeamcProofs.Top.LiftLocalCallSite
import BeamcProofs.Top.LiftLiteralSite
import BeamcProofs.Top.NarrowLiterals
import BeamcProofs.Top.NarrowRegisters

/-! **`liftHop_f0_closed` (Front C, the narrow closure of the lift hop).** `liftHop_f0` with every
F0 coverage input that is proved plugged in, and the allowlist facts (`F0Only`, `F0NoApply`,
`F0CodeFits`) read off the narrow certified build's `check_narrow` (E1).
It takes only the narrow build's success (`narrow`), the runtime's exact BIF-first table (`exactTable`) and
the runtime's atom agreement (`atoms`). -/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- The allowlist facts of a real lifter output the narrow certified build accepted. -/
theorem narrow_facts {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow real.beam core true = ok (.Ok ())) :
    F0Only real ∧ F0NoApply real ∧ F0CodeFits real := by
  obtain ⟨modules, kept, _⟩ := Narrow.check_narrow_ok narrow
  refine ⟨?_, fun _ built => Narrow.no_applyFetch kept built, ?_⟩
  · intro m mem ins insMem
    exact Narrow.narrow_instr_true ((modules m mem).1 ins insMem)
  · intro m mem
    exact (modules m mem).2

/-- `MOVE-DST-PLAIN` on F0 from the admission table's `move` shape (`LiftAdmit.Admitted.moveDst`) and `F0Placed`. -/
theorem moveDstPlain_of_placed (placed : F0Placed) : LiftF0Sites.MoveDstPlain := by
  intro World runtime core _ real lifted folded s t ins a b setting allowed site found opcode args r isY ty eq
  obtain ⟨x, hx⟩ := (placed runtime core real lifted folded s t ins setting allowed site found).moveDst
    (UScalar.eq_of_val_eq (by simpa using opcode)) a b args
  rcases hx with hx | hx <;> rw [hx] at eq <;> cases eq

/-- `LABEL-DEFS-F0` from E1's `check_labels_defs`. -/
theorem labelDefsF0 : LabelDefsF0 :=
  fun _ _ h => Frontend.check_labels_defs h

/-- `READ-IMM-LINK` on F0 from G4-try's `RealLift.atomMap_linked`. -/
theorem atomMapLinkedF0 : AtomMapLinkedF0 :=
  fun _ real _ _ _ _ _ atModule atCtx mapped => real.atomMap_linked real.linkNames atModule atCtx mapped

/-- `EntryFitsF0` from F-A's `LinkedLift.rows`. -/
theorem entryFitsF0 : EntryFitsF0 :=
  fun _ _ _ _ _ _ _ _ _ _ linked => linked.rows

/-- G3b `PlacementFits` from F-A's `LinkedLift.rows`. -/
theorem placementFits : PlacementFits :=
  fun _ _ _ _ _ _ _ _ _ site => site.lifted.rows

/-- `EntryTypesF0` from F-A's `LinkedLift.fits`. -/
theorem entryTypesF0 : EntryTypesF0 := by
  intro core _ f linked
  have h := linked.fits.1
  have m : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  omega

/-- The constant-move inputs (F-A READ-KEPT / READ-WIDTH / READ-BIND-ALLOC) from the linked lift, and
DECODE-LIT's atom field from C2's `LiftAtomSite.constAtoms` (#1417) with `RealLift.linkNames`. -/
theorem constInputs :
    LiftF0Sites.ConstInputs where
  kept := fun _ _ _ _ _ _ _ _ _ site _ stopAt within _ _ dispatch =>
    LiftMixed.types_kept_of_prefix (dispatch_kept site.lifted site.emission site.active stopAt within dispatch).1
  valuesFit := fun _ _ _ _ _ _ _ _ _ site => by
    have kept := (site.lifted.emitsIn_kept site.emission).1
    rw [← site.lifted.types] at kept
    exact site.lifted.values_fit kept
  bound := fun _ _ _ _ _ _ _ _ _ site => site.lifted.emitsIn_bindings site.emission
  atoms := LiftAtomSite.constAtoms

/-- **`ENTRY-ARITY-F0`** (frames switch): a linked lift's arity is its `func_info`'s third operand,
which the narrow check bounds by 255 (`LiftAdmit.funcInfoShape`). -/
theorem entryArityF0 : EntryArityF0 := by
  intro World runtime core _ real lifted folded setting f0 f linked
  obtain ⟨plan, info, prepared, infoMem, atM, -, readyFi⟩ := linked.origin _ setting.prog
  obtain ⟨mi, m', rows, fn, hf, atM', moduleIs, scanned, startIs, infoIs, -, -, localName, operands⟩ :=
    BeamcProofs.Sim.BeamToSsa.LiftFuncRows.prepared_rows prepared info infoMem
  obtain ⟨ins, w, atIns, -, arg2, arityEq⟩ := PrepareExports.func_info_operands_ok operands
  have marker := BeamcProofs.Sim.BeamToSsa.LiftScan.scanned_function_marker scanned (List.getElem_mem hf)
  rw [← infoIs] at marker
  have opcode : ins.opcode = beamc_core.beam.opcodes.OP_FUNC_INFO := by
    unfold BeamcProofs.Sim.BeamToSsa.LiftScan.opcodeAt at marker
    rw [atIns] at marker
    exact Option.some.inj marker
  have admitted := f0 _ (List.mem_of_getElem? atM') ins (List.mem_of_getElem? atIns)
  have op2 : ins.opcode.val = LiftAdmit.specFuncInfo.opcode := by
    rw [opcode]; simp [beamc_core.beam.opcodes.OP_FUNC_INFO, LiftAdmit.specFuncInfo]
  obtain ⟨a, b, n, hargs, le⟩ : LiftAdmit.funcInfoShape ins := admitted.shape_of LiftAdmit.mem_funcInfo op2
  rw [hargs] at arg2
  have wn : w = n := by simpa using arg2.symm
  subst wn
  rw [readyFi, arityEq, UScalar.cast_val_eq]
  simp only [UScalarTy.U32_numBits_eq]
  omega

/-- `compute_layout` caps the Y area at `MAX_REG + 2 = 1026`. -/
theorem compute_layout_ny_le {self : BeamcCore.Lift.ssa.lift.FnLift} {input : BeamcCore.Lift.ssa.lift.LiftInput}
    {out : BeamcCore.Lift.ssa.lift.FnLift} (run : BeamcCore.Lift.ssa.lift.FnLift.compute_layout self input = ok out) : out.lay.ny.val ≤ 1026 := by
  unfold BeamcCore.Lift.ssa.lift.FnLift.compute_layout at run
  obtain ⟨mx, -, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨⟨mx1, my, mf⟩, -, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨cap, capRun, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  have capV : cap.val = 1026 := by
    have e := UScalar.add_equiv beamc_core.beam.MAX_REG 2#u32
    rw [capRun] at e
    simp [beamc_core.beam.MAX_REG] at e
    omega
  obtain ⟨nx, -, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨ny, nyRun, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  have nyLe : ny.val ≤ 1026 := by
    split at nyRun <;> obtain rfl := (Result.ok_injective nyRun).symm <;> scalar_tac
  split at run <;> obtain rfl := (Result.ok_injective run).symm <;> exact nyLe

/-- **`F0NyNarrow`** (frames switch): the Y area of every placement is at most `MAX_REG + 2`. -/
theorem f0NyNarrow : LiftF0Sites.F0NyNarrow := by
  intro _ _ _ _ _ _ _ _ _ _ _ site
  obtain ⟨_, _, _, -, -, layoutRun, siteLay⟩ := placement_lay site
  rw [siteLay]
  exact compute_layout_ny_le layoutRun

/-- **The narrow lift hop, closed.** Every real lifter output the narrow certified build accepts
refines its canonical source from every booted export. -/
theorem liftHop_f0_closed
    {World : Type} (runtime : Runtime World) {core : BeamcCore.Opt.ssa.SsaProgram}
    (real : RealLift core)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow real.beam core true = ok (.Ok ()))
    (exactTable : LiftVisibleExports.BifFirstExactN real.link real.link.names)
    (atoms : RuntimeAtomsAgree real.link.names runtime) :
    ∃ input, Opt.Extracted.CoreToFullSsa.programExt core (linkExternal real.link) real.funTable = some input ∧
      ∃ lifted, LiftSsaExt.program core (linkExternal real.link) real.funTable = some lifted ∧
        LiftVertical.project lifted = input ∧
        ∀ call (process : Process World) start,
          SourceBoot real.canonical call process start →
          call.args.all (CallRep.accepts .term) = true →
          ∃ s, call.entry input = some s ∧
            SafeHop (FullSsa.step runtime input) (LiftGuard.sourceStep runtime real.canonical)
              (State.initial s process call.args) start := by
  obtain ⟨allowed, noApply, codeFits⟩ := narrow_facts real narrow
  have bifTable : LiftVisibleExports.OtpBifTable real.link (alloc.vec.Vec.deref core.atom_table) := by
    apply LiftVisibleExports.otpBifTable_of_n
    rw [BeamcProofs.Ssa.deref_val, ← real.linkNames]
    exact LiftVisibleExports.otpBifTableN_of_exact exactTable
  have noApplyBif := NarrowFacts.noApplyBif_of_narrow narrow
  have noErlang : NoErlangModuleF0 real := NarrowFacts.noErlang_of_narrow real real.linkNames narrow
  have tailBif : F0TailBif real := ⟨bifTable, NarrowFacts.noTailApply_of_narrow narrow, noApplyBif,
    DirectImports.directImports_of_lift real, exportsNotBuiltin_real real uniqueIds narrow exactTable, codeFits, narrow,
    NarrowLiterals.recordFreeLiterals_of_narrow narrow,
    noErlang, NarrowFacts.noApplyCall_of_narrow narrow,
    fun m mem => ((Narrow.check_narrow_ok' narrow).1.1 m mem).1,
    fun runtime lifted folded s t setting site =>
      LiftLiteralSite.constLiterals runtime core real lifted folded s t setting
        (NarrowLiterals.recordFreeLiterals_of_narrow narrow) site,
    fun _runtime _lifted _folded _s _t setting site => NarrowRegisters.xNarrow_of_narrow setting narrow site⟩
  have f0Functions : F0Functions real := NarrowFacts.f0Functions_of_narrow real narrow
  have constTyped : ConstTyped core := NarrowFacts.constTyped_of_narrow narrow
  have inputs : LiftF0Sites.F0Inputs :=
    { placed := f0Placed
      inside := placementInsideF0
      inBlock := inBlockF0
      below := registersBelow
      nyNarrow := f0NyNarrow
      dstPlain := moveDstPlain_of_placed f0Placed
      uniqueIds := uniqueIds
      fits := placementFits
      wide := layoutWide
      arity := callArityBelow_frames
      importResolves := LiftF0Import.importResolvesF0
      calleeEntry := fun _ _ _ _ _ _ setting _ narrowTail _ _ _ _ _ _ resolves values width =>
        calleeEntry_real (exportEntryF0_of atomMapLinkedF0 BootExportNarrow.labelsUniqueF0) uniqueIds setting
          narrowTail.codeFits resolves values width
      localEntry := localCalleeEntryF0 (entryLiftF0_of entryArityF0 labelDefsF0 entryFitsF0 entryTypesF0) uniqueIds
        BootExportNarrow.labelsUniqueF0
      xArgs := xArgsBelow_frames
      localCall := localCallSiteF0_of placementInsideF0 inBlockF0 uniqueIds placementFits layoutWide entryTypesF0
        (localCalleeEntryF0 (entryLiftF0_of entryArityF0 labelDefsF0 entryFitsF0 entryTypesF0) uniqueIds
          BootExportNarrow.labelsUniqueF0) xArgsBelow_frames
      applyTail := applyTailF0 uniqueIds placementFits entryTypesF0 }
  have jumpSites : JumpPlacedF0 := jumpPlacedF0_of (LiftLineSite.linePlacedF0 uniqueIds placementFits)
    (fallthroughSiteF0 edgeArgsRead placementEntered)
  have placedInputs : LiftF0Sites.PlacedInputs :=
    ⟨inputs, constInputs, placementDecodesF0, jumpSites, LiftF0Sites.funcInfoStopF0 inputs constInputs,
      immediatesF0, makeFunLinkedF0, closureTablesF0,
      exportEntryF0_of atomMapLinkedF0 BootExportNarrow.labelsUniqueF0⟩
  have families : ∀ fam, FamilySitesF0 fam := LiftF0Sites.familySitesF0_of_placed placedInputs f0PlacedOrLabel
  have entries : EntryAgreeF0 := entryAgreeF0_of (exportEntryF0_of atomMapLinkedF0 BootExportNarrow.labelsUniqueF0)
    (entryLiftF0_of entryArityF0 labelDefsF0 entryFitsF0 entryTypesF0) uniqueIds
  have coverage : CoverageF0 := coverageF0_of placementDecodesF0 pendingDecodesF0 families entries
    (LiftF0Sites.stopsF0_of_placed placedInputs f0PlacedOrLabel) neverBlocksF0
  obtain ⟨input, lifted, full, linked, covered, projected⟩ :=
    LiftF0ExtLink.f0_ext_link (external := linkExternal real.link) (funIndex := real.funTable)
      (referenceF0 core real f0Functions (directTailsLinked_of_real real narrow)
        (directCallsLinked_of_real real narrow)
        (makeFunsLinked_of_lift real.lifts real.prepares real.decoded narrow) constTyped
        (NarrowLiterals.literalsLinked_of_narrow narrow))
  subst projected
  exact liftHop_f0 coverage runtime real allowed noApply tailBif codeFits atoms linked covered full
    (fun call process start boot terms => entryF0_of BootExportNarrow.labelsUniqueF0 uniqueIds core real allowed
      tailBif noErlang _ full call process start boot terms)

end BeamcProofs.Top.LiftHopGeneric
