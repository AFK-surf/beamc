import BeamcProofs.Opt.Extracted.CanonCmpsRefinement
import BeamcProofs.Opt.Extracted.CleanupStaticStage
import BeamcProofs.Opt.Extracted.FinishRematConsts
import BeamcProofs.Opt.Extracted.FoldLiteralStage
import BeamcProofs.Opt.Extracted.SroaPhisProduction
import BeamcProofs.Opt.Extracted.UnboxStaticReplay

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.ScalarPre

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec FullMachine FullSsa FullPassSound Gvn Fold UnboxScalar
open Pipeline (replaceFunction function_writeback)

structure Execution (p q : ssa.SsaProgram) (fi : Usize) (facts next : opt.facts.Facts) where
  compared : ssa.SsaProgram
  comparisonInput : opt.facts.Facts
  comparisonFacts : opt.facts.Facts
  comparisons : U32
  reset : opt.facts.Facts.reset_exec_one facts p fi = ok comparisonInput
  compare : opt.fold.canon_cmps p fi comparisonInput = ok (comparisons, compared, comparisonFacts)
  foldInput : opt.facts.Facts
  progress : Bool
  fixpoint : opt.fold.local_fixpoint compared fi comparisonFacts = ok (progress, foldInput)
  folded : ssa.SsaProgram
  foldFacts : opt.facts.Facts
  fold : opt.fold.fold_function compared fi foldInput false = ok (folded, foldFacts)
  firstOriginal : ssa.SsaFunction
  firstClean : ssa.SsaFunction
  firstSelected : folded.functions.val[fi.val]? = some firstOriginal
  cleanupFirst : opt.rewrite.cleanup firstOriginal = ok firstClean
  phiProgram : ssa.SsaProgram
  phiFacts : opt.facts.Facts
  phiCount : U32
  phis : opt.sroa.sroa_phis (replaceFunction folded fi firstClean) fi foldFacts =
    ok (phiCount, phiProgram, phiFacts)
  unboxed : ssa.SsaProgram
  unboxCount : U32
  unbox : opt.unbox.unbox phiProgram fi phiFacts = ok (unboxCount, unboxed, next)
  secondOriginal : ssa.SsaFunction
  secondClean : ssa.SsaFunction
  secondSelected : unboxed.functions.val[fi.val]? = some secondOriginal
  cleanupSecond : opt.rewrite.cleanup secondOriginal = ok secondClean
  install : q = replaceFunction unboxed fi secondClean

theorem execution {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    {stats final : opt.OptStats} (ran : opt.scalar_pre p facts fi stats = ok (q, next, final)) :
    Nonempty (Execution p q fi facts next) := by
  unfold opt.scalar_pre at ran
  obtain ⟨_, reset, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _, _⟩, compare, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _⟩, fixed, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _⟩, folded, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _⟩, read, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨firstSelected, rfl⟩ := function_writeback read
  obtain ⟨_, firstClean, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _, _⟩, phis, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _, _⟩, unbox, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _⟩, read, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨secondSelected, rfl⟩ := function_writeback read
  obtain ⟨_, secondClean, saved⟩ := (bind_eq_ok _ _ _).mp ran
  cases ok_injective saved
  exact ⟨⟨_, _, _, _, reset, compare, _, _, fixed, _, _, folded, _, _, firstSelected, firstClean,
    _, _, _, phis, _, _, unbox, _, _, secondSelected, secondClean, rfl⟩⟩

private theorem no_phi_edit {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (ran : opt.sroa.sroa_phis p fi facts = ok (0#u32, q, next)) : q = p := by
  have history := SroaPhis.production ran
  cases history with
  | start => rfl
  | @append _ _ _ _ priorCount _ _ _ advanced =>
    have impossible := UScalar.add_equiv priorCount 1#u32
    rw [advanced] at impossible
    simp at impossible

structure FoldChecks (p q : ssa.SsaProgram) (fi : Usize) (facts : opt.facts.Facts) where
  original : ssa.SsaFunction
  selected : p.functions.val[fi.val]? = some original
  witnesses : Slice witness.FuncFactsWitness
  declarations : Dce.checkClosureDeclarations p q = true
  checked : opt.facts.check p witnesses = ok facts
  structural : opt.wf.check_program p = ok (.Ok ())
  bounds : FactReadScope.IndexBounds p
  shapes : FoldEntryShapes p
  static : StaticReplayProgram p
  ranges : FactsWellFormed facts
  literal : LiteralFoldInput original

structure UnboxChecks (p : ssa.SsaProgram) (fi : Usize) (facts : opt.facts.Facts)
    (external : Exports) where
  original : ssa.SsaFunction
  selected : p.functions.val[fi.val]? = some original
  mid : ssa.SsaProgram
  middle : ssa.SsaFunction
  middleSelected : mid.functions.val[fi.val]? = some middle
  midFacts : opt.facts.Facts
  middleCode : Program
  lowered : CoreToFullSsa.program mid external = some middleCode
  ints : U32
  conv : U32
  sqrt : U32
  trunc : U32
  integerRun : opt.unbox.unbox_ints p fi facts = ok (ints, mid, midFacts)
  conversion : opt.unbox.unbox_float_conv mid fi midFacts = ok (conv, mid, midFacts)
  squareRoot : opt.unbox.unbox_sqrt mid fi midFacts = ok (sqrt, mid, midFacts)
  truncation : opt.unbox.unbox_trunc mid fi midFacts = ok (trunc, mid, midFacts)
  initial : VerifiedLayout p fi original external
  intermediate : VerifiedLayout mid fi middle external
  verified : ssa.verify.verify_code middle = ok 0#u8
  indices : FunctionIds mid
  bounds : FactReadScope.IndexBounds p
  structural : opt.wf.check_program p = ok (.Ok ())
  witnesses : Slice witness.FuncFactsWitness
  checked : opt.facts.check p witnesses = ok facts
  static : StaticReplayProgram p
  noBitOrFix : NoBitOrFix original facts fi

structure ReturnChecks (result : ssa.SsaProgram) (external : Exports) (source : Program) where
  code : Program
  lowered : CoreToFullSsa.program result external = some code
  rows : FinishRematConsts.Checked source code

private theorem ReturnChecks.stage {contract : ProgramPassContract}
    {p : ssa.SsaProgram} {external : Exports} {source target : Program}
    (checked : ReturnChecks p external source)
    (after : CoreToFullSsa.program p external = some target) :
    ProductionOptStage contract source target := by
  cases Option.some.inj (checked.lowered.symm.trans after)
  exact ⟨fun runtime _ => checked.rows.sound runtime checked.lowered⟩

inductive PhiChecks {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (phases : Execution p q fi facts next) (external : Exports) (source : Program) : Prop where
  | unchanged (zero : phases.phiCount = 0#u32)
  | split (positive : phases.phiCount ≠ 0#u32)
      (checked : ReturnChecks phases.phiProgram external source)

inductive CleanupChecks (p : ssa.SsaProgram) (fi : Usize)
    (f g : ssa.SsaFunction) (external : Exports) (source : Program) : Prop where
  | phases (checked : ∀ run : Cleanup.Execution f g, Cleanup.StaticInput p fi run external source)
  | returns (checked : ReturnChecks (replaceFunction p fi g) external source)

/-- Static checks for each phase in the recorded pre-pass. The phi check
starts at the lowering produced by the first cleanup. -/
structure StaticInput {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (phases : Execution p q fi facts next) (external : Exports) where
  foldedCode : Program
  firstCleanCode : Program
  unboxedCode : Program
  foldedLowered : CoreToFullSsa.program phases.folded external = some foldedCode
  firstCleanLowered : CoreToFullSsa.program (replaceFunction phases.folded fi phases.firstClean)
    external = some firstCleanCode
  unboxedLowered : CoreToFullSsa.program phases.unboxed external = some unboxedCode
  fold : phases.compared ≠ phases.folded → FoldChecks phases.compared phases.folded fi phases.foldInput
  cleanupFirst : phases.firstOriginal ≠ phases.firstClean →
    CleanupChecks phases.folded fi phases.firstOriginal phases.firstClean external foldedCode
  phis : PhiChecks phases external firstCleanCode
  unbox : phases.phiProgram ≠ phases.unboxed → UnboxChecks phases.phiProgram fi phases.phiFacts external
  cleanupSecond : phases.secondOriginal ≠ phases.secondClean →
    CleanupChecks phases.unboxed fi phases.secondOriginal phases.secondClean external unboxedCode

private theorem clean_stage {contract : ProgramPassContract}
    {p : ssa.SsaProgram} {fi : Usize} {f g : ssa.SsaFunction} {external : Exports}
    {source target : Program} (selected : p.functions.val[fi.val]? = some f)
    (run : opt.rewrite.cleanup f = ok g)
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program (replaceFunction p fi g) external = some target)
    (outside : (∀ m n a pc, external m n a ≠ .function pc))
    (checks : f ≠ g → CleanupChecks p fi f g external source) :
    ProductionOptStage contract source target := by
  by_cases same : f = g
  · subst g
    rw [Cleanup.replace_self selected, before] at after
    exact .ofIdentity contract (Option.some.inj after)
  · cases checks same with
    | phases checked => exact .ofCleanupStatic run selected before after outside checked
    | returns checked => exact checked.stage after

theorem stage {contract : ProgramPassContract} {p q : ssa.SsaProgram} {fi : Usize}
    {external : Exports} {source target : Program} {facts next : opt.facts.Facts}
    (phases : Execution p q fi facts next) (checks : StaticInput phases external)
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program q external = some target)
    (outside : (∀ m n a pc, external m n a ≠ .function pc)) :
    ProductionOptStage contract source target := by
  have compared := (CanonCmps.unchanged_on_projection phases.compare before).1
  have comparedLowered : CoreToFullSsa.program phases.compared external = some source :=
    compared.symm ▸ before
  have fold : ProductionOptStage contract source checks.foldedCode := by
    by_cases same : phases.compared = phases.folded
    · exact .ofIdentity contract (Option.some.inj ((same ▸ comparedLowered).symm.trans checks.foldedLowered))
    · let domain := checks.fold same
      exact .ofFoldLiteralInputs phases.fold domain.selected comparedLowered checks.foldedLowered
        outside domain.declarations domain.checked domain.structural domain.bounds domain.shapes
        domain.static domain.ranges domain.literal
  have first : ProductionOptStage contract checks.foldedCode checks.firstCleanCode :=
    clean_stage phases.firstSelected phases.cleanupFirst checks.foldedLowered checks.firstCleanLowered
      outside checks.cleanupFirst
  obtain ⟨phiCode, phiLowered, phis⟩ :
      ∃ code, CoreToFullSsa.program phases.phiProgram external = some code ∧
        ProductionOptStage contract checks.firstCleanCode code := by
    cases checks.phis with
    | unchanged zero =>
      have phiSame := no_phi_edit (zero ▸ phases.phis)
      exact ⟨checks.firstCleanCode, phiSame.symm ▸ checks.firstCleanLowered, .ofIdentity contract rfl⟩
    | split _ checked => exact ⟨checked.code, checked.lowered, checked.stage checked.lowered⟩
  have unbox : ProductionOptStage contract phiCode checks.unboxedCode := by
    by_cases same : phases.phiProgram = phases.unboxed
    · exact .ofIdentity contract (Option.some.inj ((same ▸ phiLowered).symm.trans checks.unboxedLowered))
    · let domain := checks.unbox same
      exact .ofUnboxStaticReplay phases.unbox domain.selected domain.integerRun domain.middleSelected
        domain.conversion domain.squareRoot domain.truncation phiLowered domain.lowered checks.unboxedLowered
        domain.initial domain.intermediate domain.verified domain.indices domain.bounds domain.structural
        domain.checked (fun m n a pc found => (outside m n a pc found).elim) domain.static domain.noBitOrFix
  have second : ProductionOptStage contract checks.unboxedCode target :=
    clean_stage phases.secondSelected phases.cleanupSecond checks.unboxedLowered (phases.install ▸ after)
      outside checks.cleanupSecond
  exact ⟨fun runtime valid => (fold.sound runtime valid).trans
    ((first.sound runtime valid).trans
      ((phis.sound runtime valid).trans ((unbox.sound runtime valid).trans (second.sound runtime valid))))⟩

/-- A positive tuple-phi split on a forward return region. The checked
return expression is preserved across the split and the trailing cleanup. -/
structure PhiReturnChecks {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (phases : Execution p q fi facts next) (external : Exports) where
  beforePhis : replaceFunction phases.folded fi phases.firstClean = p
  positive : phases.phiCount ≠ 0#u32
  changed : phases.phiProgram ≠ p
  unboxUnchanged : phases.unboxed = phases.phiProgram
  sourceCode : Program
  splitCode : Program
  resultCode : Program
  sourceLowered : CoreToFullSsa.program p external = some sourceCode
  splitLowered : CoreToFullSsa.program phases.phiProgram external = some splitCode
  resultLowered : CoreToFullSsa.program q external = some resultCode
  splitReturns : FinishRematConsts.Checked sourceCode splitCode
  cleanupReturns : FinishRematConsts.Checked splitCode resultCode

inductive RecordedChecks {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (phases : Execution p q fi facts next) (external : Exports) : Prop where
  | full (checks : StaticInput phases external)
  | phis (checks : PhiReturnChecks phases external)

theorem RecordedChecks.stage {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    {phases : Execution p q fi facts next} {external : Exports}
    (checked : RecordedChecks phases external) {source target : Program}
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program q external = some target)
    (outside : ∀ m n a pc, external m n a ≠ .function pc) :
    ProductionOptStage contract source target := by
  cases checked with
  | full checks => exact ScalarPre.stage phases checks before after outside
  | phis checks =>
    have sourceEq := Option.some.inj (checks.sourceLowered.symm.trans before)
    have targetEq := Option.some.inj (checks.resultLowered.symm.trans after)
    exact sourceEq ▸ targetEq ▸ ⟨fun runtime _ =>
      (checks.splitReturns.sound runtime checks.splitLowered).trans
        (checks.cleanupReturns.sound runtime checks.resultLowered)⟩

end BeamcProofs.Opt.Extracted.ScalarPre
