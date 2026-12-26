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

/-! **Inputs of the lift hop on programs of admitted instructions (Front C)**: the F0 coverage inputs
that `LinkedLift` and the lifter's layout give. The certified build's own lift hop is the general one
(`Top/LiftHopGeneral.lean`, `General.liftHop_all`). -/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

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

end BeamcProofs.Top.LiftHopGeneric
