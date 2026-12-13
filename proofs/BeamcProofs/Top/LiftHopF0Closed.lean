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
import BeamcProofs.Top.LiftLineSite
import BeamcProofs.Top.LiftAtomMap
import BeamcProofs.Top.Narrow
import BeamcProofs.Top.NarrowApply
import BeamcProofs.Frontend.LabelsUnique
import BeamcProofs.Top.LiftHopF0EntryExists
import BeamcProofs.Top.LiftHopF0Inside
import BeamcProofs.Top.LiftHopF0Try
import BeamcProofs.Sim.BeamToSsa.LiftVisibleExports
import BeamcProofs.Top.LiftHopF0Reference
import BeamcProofs.Top.LiftHopReads

/-! **`liftHop_f0_closed` (Front C, the narrow closure of the lift hop).** `liftHop_f0` with every
F0 coverage input that is proved plugged in, and the allowlist facts (`F0Only`, `F0NoApply`,
`F0NoFallthrough`, `F0CodeFits`) read off the narrow certified build's `check_narrow` (E1).
What is not proved yet is one field of `ClosedInputsF0`, each with its owner. -/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa

/-- **The lift-hop inputs the narrow closure still takes** (one row each in `LIFTHOP_OPEN`). -/
structure ClosedInputsF0 : Prop where
  /-- G3b `RegistersBelow` (C2). -/
  below : RegistersBelow
  /-- G3b `UniqueIds` (C2). -/
  uniqueIds : UniqueIds
  /-- G3b `LayoutWide` (C2). -/
  wide : LayoutWide
  /-- `IMPORT-RESOLVES-F0` (Front C; narrow: the builtin / undefined branch). -/
  importResolves : LiftF0Sites.ImportResolvesF0
  /-- DECODE-LIT atoms at a placement (C2 `LiftAtomSite.constAtoms`, Ready 10:00). -/
  atoms : ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram)
      [LiftMixed.ProgOf core] (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
      (s t : FullMachine.Frame), Setting runtime core real lifted folded → (site : LiftMixed.FramePlacement core s t) →
      ∀ (i : Nat) (g : U32), site.lifted.input.mc.atom_map.val[i]? = some g →
        Frontend.atomId site.context.link site.context.module i = some g.val

/-- E1's operand conjunct: an F0 operand is a `SimpleArg`. -/
theorem f0_plain : ∀ ins, LiftF0Rows.F0Instr ins → ∀ a ∈ ins.args.val, SimpleArg a := by
  intro ins h a mem
  have arg := LiftF0Rows.F0Instr.args h a mem
  cases a <;> simp_all [LiftF0Rows.F0Arg, SimpleArg]

/-- The allowlist facts of a real lifter output the narrow certified build accepted. -/
theorem narrow_facts {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow real.beam core true = ok (.Ok ())) :
    F0Only real ∧ F0NoApply real ∧ F0NoFallthrough real ∧ F0CodeFits real := by
  obtain ⟨modules, kept, _⟩ := Narrow.check_narrow_ok narrow
  refine ⟨?_, fun _ built => Narrow.no_applyFetch kept built, ?_, ?_⟩
  · intro m mem ins insMem
    exact Narrow.narrow_instr_true ((modules m mem).2.1 ins insMem)
  · intro m mem k labelled
    have closed := (modules m mem).2.2.1
    unfold LiftF0Split.opAt at labelled
    rcases e : m.code.val[k + 1]? with _ | next
    · rw [e] at labelled; cases labelled
    · rw [e] at labelled
      have lab : next.opcode = beamc_core.beam.opcodes.OP_LABEL := Option.some.inj labelled
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp e
      exact ⟨_, List.getElem?_eq_getElem (by omega), closed k hk (Or.inl lab)⟩
  · intro m mem
    exact (modules m mem).2.2.2

/-- `LABELS-UNIQUE-F0` from E1's `check_labels_label_of_unique`. -/
theorem labelsUniqueF0 : LabelsUniqueF0 :=
  fun _ _ h _ _ _ hi hj => Frontend.check_labels_label_of_unique h hi hj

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
  fun _ _ _ _ _ _ _ _ _ linked => linked.rows

/-- G3b `PlacementFits` from F-A's `LinkedLift.rows`. -/
theorem placementFits : PlacementFits :=
  fun _ _ _ _ _ _ _ _ site => site.lifted.rows

/-- `EntryTypesF0` from F-A's `LinkedLift.fits`. -/
theorem entryTypesF0 : EntryTypesF0 := by
  intro core _ f linked
  have h := linked.fits.1
  have m : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  omega

/-- The constant-move inputs (F-A READ-KEPT / READ-WIDTH / READ-BIND-ALLOC) from the linked lift, given
DECODE-LIT's atom field (C2 `constAtoms`). -/
theorem constInputs_of (atoms : ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram)
      [LiftMixed.ProgOf core] (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
      (s t : FullMachine.Frame), Setting runtime core real lifted folded → (site : LiftMixed.FramePlacement core s t) →
      ∀ (i : Nat) (g : U32), site.lifted.input.mc.atom_map.val[i]? = some g →
        Frontend.atomId site.context.link site.context.module i = some g.val) :
    LiftF0Sites.ConstInputs where
  kept := fun _ _ _ _ _ _ _ _ _ site _ stopAt within _ _ dispatch =>
    LiftMixed.types_kept_of_prefix (dispatch_kept site.lifted site.emission site.active stopAt within dispatch).1
  valuesFit := fun _ _ _ _ _ _ _ _ _ site => by
    have kept := (site.lifted.emitsIn_kept site.emission).1
    rw [← site.lifted.types] at kept
    exact site.lifted.values_fit kept
  bound := fun _ _ _ _ _ _ _ _ _ site => site.lifted.emitsIn_bindings site.emission
  atoms := atoms

/-- **The narrow lift hop, closed.** Every real lifter output the narrow certified build accepts
refines its canonical source from every booted export, given `ClosedInputsF0`. -/
theorem liftHop_f0_closed (closed : ClosedInputsF0)
    {World : Type} (runtime : Runtime World) {core : BeamcCore.Opt.ssa.SsaProgram}
    (real : RealLift core)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow real.beam core true = ok (.Ok ()))
    (tailBif : ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val,
      (∀ c args, b.term ≠ .TailCallDirect c args) ∧ ∀ m f args, b.term ≠ .TailCallApply m f args)
    (bifTable : LiftVisibleExports.OtpBifTable real.link (alloc.vec.Vec.deref core.atom_table))
    (noApplyBif : ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, ∀ m fn args, b.term = .TailCallBif m fn args →
      ¬ ((alloc.vec.Vec.deref core.atom_table).val[m.val]? = some "erlang" ∧
         (alloc.vec.Vec.deref core.atom_table).val[fn.val]? = some "apply" ∧
         (args.val.length = 2 ∨ args.val.length = 3)))
    (f0Functions : F0Functions real) (constTyped : ConstTyped core)
    (atoms : RuntimeAtomsAgree real.link.names runtime) :
    ∃ input, Opt.Extracted.CoreToFullSsa.programExt core (linkExternal real.link) = some input ∧
      ∃ lifted, LiftSsaExt.program core (linkExternal real.link) = some lifted ∧
        LiftVertical.project lifted = input ∧
        ∀ call (process : Process World) start,
          SourceBoot real.canonical call process start →
          ∃ s, call.entry input = some s ∧
            SafeHop (FullSsa.step runtime input) (LiftGuard.sourceStep runtime real.canonical)
              (State.initial s process call.args) start := by
  obtain ⟨allowed, noApply, noFall, codeFits⟩ := narrow_facts real narrow
  have inputs : LiftF0Sites.F0Inputs :=
    { placed := f0Placed
      inside := placementInsideF0
      inBlock := inBlockF0
      below := closed.below
      noY := f0NoY_of f0_plain
      dstPlain := moveDstPlain_of_placed f0Placed
      uniqueIds := closed.uniqueIds
      fits := placementFits
      wide := closed.wide
      arity := callArityBelow_of f0_plain
      importResolves := closed.importResolves }
  have jumpSites := jumpPlacedF0_of (LiftLineSite.linePlacedF0 closed.uniqueIds placementFits)
  have families : ∀ fam, FamilySitesF0 fam := by
    intro fam
    cases fam
    case jump => exact jump_f0 f0PlacedOrLabel f0Placed jumpSites
    case arith => exact LiftF0Sites.arith_f0 inputs (constInputs_of closed.atoms) f0PlacedOrLabel
    case call => exact LiftF0Sites.call_f0 inputs f0PlacedOrLabel
    case try => exact try_f0 f0PlacedOrLabel f0Placed
    all_goals exact vacuous_f0 f0PlacedOrLabel f0Placed (by decide) (by decide) (by decide) (by decide)
  have entries := entryAgreeF0_of (exportEntryF0_of atomMapLinkedF0 labelsUniqueF0)
    (entryLiftF0_of f0_plain labelDefsF0 entryFitsF0 entryTypesF0) closed.uniqueIds
  have coverage := coverageF0_of placementDecodesF0 pendingDecodesF0 families entries
    (LiftF0Sites.stopsF0 inputs (constInputs_of closed.atoms) f0PlacedOrLabel) neverBlocksF0
  obtain ⟨std, accepted⟩ := referenceF0 core real f0Functions (fun f fMem b bMem => (tailBif f fMem b bMem).1) constTyped
  have linked := LiftSsaExt.program_reference accepted
  have full := Opt.Extracted.CoreToFullSsa.programExt_of_program accepted
  exact liftHop_f0 coverage runtime real allowed noApply noFall ⟨bifTable, tailBif, noApplyBif⟩ codeFits atoms linked
    (LiftVertical.reference_representable std) full
    (fun call process start boot => entryF0_of labelsUniqueF0 closed.uniqueIds core real allowed std full call process start boot)

end BeamcProofs.Top.LiftHopGeneric
