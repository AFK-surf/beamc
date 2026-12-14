import BeamcProofs.Top.LiftHopF0Assembly
import BeamcProofs.Top.LiftHopF0EntryAgree
import BeamcProofs.Top.LiftHopF0EntryLift
import BeamcProofs.Top.LiftHopF0ExportEntry
import BeamcProofs.Top.LiftHopF0JumpPlaced
import BeamcProofs.Top.LiftHopF0Jump
import BeamcProofs.Top.LiftHopF0Decodes
import BeamcProofs.Top.LiftHopF0Fetch
import BeamcProofs.Top.LiftHopF0Layout
import BeamcProofs.Top.LiftHopF0PlacedOrLabel
import BeamcProofs.Top.LiftHopF0FuncInfo
import BeamcProofs.Top.LiftF0Sites
import BeamcProofs.Top.LiftApplyF0
import BeamcProofs.Top.LiftLineSite
import BeamcProofs.Top.LiftAtomMap
import BeamcProofs.Top.LiftAtomSite
import BeamcProofs.Top.LiftHopSharedFacts
import BeamcProofs.Top.Narrow
import BeamcProofs.Top.NarrowApply
import BeamcProofs.Frontend.LabelsUnique
import BeamcProofs.Top.LiftHopF0EntryExists
import BeamcProofs.Top.LiftHopF0Inside
import BeamcProofs.Top.LiftHopF0Try
import BeamcProofs.Sim.BeamToSsa.LiftVisibleExports
import BeamcProofs.Top.LiftHopF0Reference
import BeamcProofs.Top.LiftHopReads
import BeamcProofs.Top.LiftF0Import
import BeamcProofs.Top.NarrowFacts
import BeamcProofs.Top.ExportOrigin
import BeamcProofs.Top.LiftCalleeEntry
import BeamcProofs.Top.LiftLocalEntry
import BeamcProofs.Top.DirectImports
import BeamcProofs.Top.LiftDirectTails
import BeamcProofs.Top.LiftLocalCallSite

/-! **`liftHop_f0_closed` (Front C, the narrow closure of the lift hop).** `liftHop_f0` with every
F0 coverage input that is proved plugged in, and the allowlist facts (`F0Only`, `F0NoApply`,
`F0NoFallthrough`, `F0CodeFits`) read off the narrow certified build's `check_narrow` (E1).
It takes only the narrow build's success (`narrow`), the runtime's exact BIF-first table (`exactTable`) and
the runtime's atom agreement (`atoms`). -/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa

/-- E1's operand conjunct: an F0 operand is a `SimpleArg`. -/
theorem f0_plain : ∀ ins, LiftF0Rows.F0Instr ins → ∀ a ∈ ins.args.val, SimpleArg a := by
  intro ins h a mem
  have arg := LiftF0Rows.F0Instr.args h a mem
  cases a <;> simp_all [LiftF0Rows.F0Arg, SimpleArg]

/-- The allowlist facts of a real lifter output the narrow certified build accepted. -/
theorem narrow_facts {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow real.beam core true = ok (.Ok ()))
    (pending : Narrow.SwitchPending real.beam core) :
    F0Only real ∧ F0NoApply real ∧ F0NoFallthrough real ∧ F0CodeFits real := by
  obtain ⟨modules, _, _⟩ := Narrow.check_narrow_ok narrow
  have f0 : F0Only real := fun m mem ins insMem =>
    Narrow.narrow_instr_f0 ((modules m mem).2.1 ins insMem) (pending.opsFree m mem ins insMem)
  refine ⟨f0, fun _ built => Narrow.no_applyFetch pending.ssaFree built, ?_, ?_⟩
  · intro m mem k labelled
    have closed := (modules m mem).2.2.1
    unfold LiftF0Split.opAt at labelled
    rcases e : m.code.val[k + 1]? with _ | next
    · rw [e] at labelled; cases labelled
    · rw [e] at labelled
      have lab : next.opcode = beamc_core.beam.opcodes.OP_LABEL := Option.some.inj labelled
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp e
      have c := closed k hk (Or.inl lab)
      obtain ⟨no5, no6⟩ := pending.localTailNotLast m mem k hk lab
      have inF0 := (f0 m mem _ (List.getElem_mem (l := m.code.val) (n := k) (by omega))).opcode
      refine ⟨_, List.getElem?_eq_getElem (by omega), ?_⟩
      unfold Narrow.Closes at c
      rcases c with c | c | c | c | c | c
      · exact Or.inl c
      · exact absurd c no5
      · exact absurd c no6
      · exact Or.inr (Or.inl c)
      · exact Or.inr (Or.inr c)
      · exfalso; rw [c] at inF0; revert inF0; decide
  · intro m mem
    exact (modules m mem).2.2.2

/-- `MOVE-DST-PLAIN` on F0 from E1's `F0Instr` move clause (`F0Instr.moveDst`) and `F0Placed`. -/
theorem moveDstPlain_of_placed (placed : F0Placed) : LiftF0Sites.MoveDstPlain := by
  intro World runtime core _ real lifted folded s t ins a b setting allowed site found opcode args r isY ty eq
  obtain ⟨x, hx⟩ := (placed runtime core real lifted folded s t ins setting allowed site found).moveDst
    (UScalar.eq_of_val_eq (by simpa using opcode)) a b args
  rw [hx] at eq; cases eq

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

/-- **The narrow lift hop, closed.** Every real lifter output the narrow certified build accepts
refines its canonical source from every booted export. -/
theorem liftHop_f0_closed
    {World : Type} (runtime : Runtime World) {core : BeamcCore.Opt.ssa.SsaProgram}
    (real : RealLift core)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow real.beam core true = ok (.Ok ()))
    (exactTable : LiftVisibleExports.BifFirstExactN real.link real.link.names)
    (atoms : RuntimeAtomsAgree real.link.names runtime)
    (pending : Narrow.SwitchPending real.beam core) :
    ∃ input, Opt.Extracted.CoreToFullSsa.programExt core (linkExternal real.link) = some input ∧
      ∃ lifted, LiftSsaExt.program core (linkExternal real.link) = some lifted ∧
        LiftVertical.project lifted = input ∧
        ∀ call (process : Process World) start,
          SourceBoot real.canonical call process start →
          call.args.all (CallRep.accepts .term) = true →
          ∃ s, call.entry input = some s ∧
            SafeHop (FullSsa.step runtime input) (LiftGuard.sourceStep runtime real.canonical)
              (State.initial s process call.args) start := by
  obtain ⟨allowed, noApply, noFall, codeFits⟩ := narrow_facts real narrow pending
  have bifTable : LiftVisibleExports.OtpBifTable real.link (alloc.vec.Vec.deref core.atom_table) := by
    apply LiftVisibleExports.otpBifTable_of_n
    rw [BeamcProofs.Ssa.deref_val, ← real.linkNames]
    exact LiftVisibleExports.otpBifTableN_of_exact exactTable
  have noApplyBif := pending.noApplyBif
  have tailBif : F0TailBif real := ⟨bifTable, NarrowFacts.noTailApply_of_free pending.ssaFree, noApplyBif,
    DirectImports.directImports_of_lift real, exportsNotBuiltin_real real uniqueIds narrow exactTable, codeFits⟩
  have f0Functions : F0Functions real := NarrowFacts.f0Functions_of_narrow real narrow pending.opsFree
  have constTyped : ConstTyped core := NarrowFacts.constTyped_of_narrow narrow
  have noErlang : NoErlangModuleF0 real := NarrowFacts.noErlang_of_narrow real real.linkNames narrow
  have inputs : LiftF0Sites.F0Inputs :=
    { placed := f0Placed
      inside := placementInsideF0
      inBlock := inBlockF0
      below := registersBelow
      noY := f0NoY_of f0_plain
      dstPlain := moveDstPlain_of_placed f0Placed
      uniqueIds := uniqueIds
      fits := placementFits
      wide := layoutWide
      arity := callArityBelow_of f0_plain
      importResolves := LiftF0Import.importResolvesF0
      calleeEntry := fun _ _ _ real _ _ setting allowed narrowTail _ _ _ _ _ _ resolves values width =>
        calleeEntry_f0 (exportEntryF0_of atomMapLinkedF0 BootExportNarrow.labelsUniqueF0)
          (entryLiftF0_of f0_plain labelDefsF0 entryFitsF0 entryTypesF0) uniqueIds setting allowed
          narrowTail.codeFits resolves values width
      localEntry := localCalleeEntryF0 (entryLiftF0_of f0_plain labelDefsF0 entryFitsF0 entryTypesF0) uniqueIds
        BootExportNarrow.labelsUniqueF0
      xArgs := xArgsBelow_of f0_plain
      localCall := localCallSiteF0_of placementInsideF0 inBlockF0 uniqueIds placementFits layoutWide entryTypesF0
        (localCalleeEntryF0 (entryLiftF0_of f0_plain labelDefsF0 entryFitsF0 entryTypesF0) uniqueIds
          BootExportNarrow.labelsUniqueF0) (xArgsBelow_of f0_plain)
      applyTail := applyTailF0 uniqueIds placementFits entryTypesF0 }
  have jumpSites : JumpPlacedF0 := jumpPlacedF0_of (LiftLineSite.linePlacedF0 uniqueIds placementFits)
  have families : ∀ fam, FamilySitesF0 fam := by
    intro fam
    cases fam
    case jump => exact jump_f0 f0PlacedOrLabel f0Placed jumpSites
    case arith => exact LiftF0Sites.arith_f0 inputs constInputs f0PlacedOrLabel
    case call => exact LiftF0Sites.call_f0 inputs f0PlacedOrLabel
    case «try» => exact try_f0 f0PlacedOrLabel f0Placed
    all_goals exact vacuous_f0 f0PlacedOrLabel f0Placed (by decide) (by decide) (by decide) (by decide)
  have entries : EntryAgreeF0 := entryAgreeF0_of (exportEntryF0_of atomMapLinkedF0 BootExportNarrow.labelsUniqueF0)
    (entryLiftF0_of f0_plain labelDefsF0 entryFitsF0 entryTypesF0) uniqueIds
  have coverage : CoverageF0 := coverageF0_of placementDecodesF0 pendingDecodesF0 families entries
    (LiftF0Sites.stopsF0 inputs constInputs f0PlacedOrLabel) neverBlocksF0
  obtain ⟨std, accepted⟩ := referenceF0 core real f0Functions
    (directTailsLinked_of_real real narrow pending.opsFree) (directCallsLinked_of_real real narrow pending.opsFree) constTyped
  have linked := LiftSsaExt.program_reference accepted
  have full := Opt.Extracted.CoreToFullSsa.programExt_of_program accepted
  exact liftHop_f0 coverage runtime real allowed noApply noFall tailBif codeFits atoms linked
    (LiftVertical.reference_representable std) full
    (fun call process start boot terms => entryF0_of BootExportNarrow.labelsUniqueF0 uniqueIds core real allowed
      tailBif noErlang std full call process start boot terms)

end BeamcProofs.Top.LiftHopGeneric
