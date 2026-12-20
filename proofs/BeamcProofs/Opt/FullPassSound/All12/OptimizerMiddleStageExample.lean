import BeamcProofs.Opt.Extracted.OptimizerMiddleStage
import BeamcProofs.Opt.FullPassSound.All12.OptimizerMiddleCleanupExample
import BeamcProofs.Opt.FullPassSound.All12.OptimizerPrefixStageExample
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.FinalCheck

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.FullPassSound.OptimizerMiddleExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open InlineAndTco InlineAndTco.TailCall
open InlineTcoExample (external)
open RealOptimizeProgram (emptyProgramWitness)
open BeamcProofs.Ssa (add1_ok)

private theorem settled_round (round : U32) : opt.scalar_round stable round = ok stable :=
  OptimizerFixture.singleStableRound stable round rfl preStable (fun _ => specStable)
    postStable (endStable round)

private theorem start_of_round {start : opt.OptRun} {round : U32}
    (history : ScalarRounds.History prepared start round) :
    (start = prepared ∧ round = 0#u32) ∨ start = stable := by
  induction history with
  | start => exact .inl ⟨rfl, rfl⟩
  | @step before after round _ _ _ ran _ ih =>
    rcases ih with ⟨rfl, rfl⟩ | rfl
    · exact .inr (ok_injective (ran.symm.trans firstRound))
    · exact .inr (ok_injective (ran.symm.trans (settled_round round)))

private theorem actual_pre {before : opt.OptRun} {round : U32}
    (known : (before = prepared ∧ round = 0#u32) ∨ before = stable) :
    opt.scalar_pre before.p before.fx 0#usize before.st = ok (stable.p, stable.fx, stable.st) :=
  known.elim (fun ⟨same, _⟩ => same.symm ▸ preFirst) (fun same => same.symm ▸ preStable)

private theorem actual_spec {before : opt.OptRun} {round : U32}
    (known : (before = prepared ∧ round = 0#u32) ∨ before = stable) :
    (let pre := { before with p := stable.p, fx := stable.fx, st := stable.st }
     if round = 1#u32 then opt.scalar_spec pre 0#usize else ok pre) = ok stable := by
  rcases known with ⟨rfl, rfl⟩ | rfl
  · rw [ite_eq_right (by scalar_tac)]
    rfl
  · split
    · exact specStable
    · rfl

private theorem row_after {before after : opt.OptRun} {round : U32}
    (known : (before = prepared ∧ round = 0#u32) ∨ before = stable)
    (row : ScalarRounds.Row round before after 0#usize) : after = stable := by
  rcases row with ⟨p, fx, stats, spec, pre, specRun, post, install⟩
  obtain ⟨rfl, rest⟩ := Prod.mk.inj (ok_injective (pre.symm.trans (actual_pre known)))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
  have specSame := ok_injective (specRun.symm.trans (actual_spec known))
  subst spec
  obtain ⟨pEq, rest⟩ := Prod.mk.inj (ok_injective (post.symm.trans postStable))
  obtain ⟨factsEq, statsEq⟩ := Prod.mk.inj rest
  rw [install, pEq, factsEq, statsEq]

private theorem cursor {start before : opt.OptRun} {round : U32} {fi : Usize}
    (known : (start = prepared ∧ round = 0#u32) ∨ start = stable)
    (sweep : ScalarRounds.Sweep start round before fi) :
    (before = start ∧ fi = 0#usize) ∨ (before = stable ∧ fi = 1#usize) := by
  induction sweep with
  | start => exact .inl ⟨rfl, rfl⟩
  | @step _ _ _ next _ inBounds row advance ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr ⟨row_after known row, UScalar.eq_of_val_eq (add1_ok _ next advance)⟩
    · change 1 < 1 at inBounds
      omega

private theorem row_checks {contract : ProgramPassContract} {source target : Program}
    (beforeCode : CoreToFullSsa.program (funIndex := none) prepared.p external = some source)
    (resultCode : CoreToFullSsa.program (funIndex := none) stable.p external = some target)
    {before after : opt.OptRun} {round : U32}
    (known : (before = prepared ∧ round = 0#u32) ∨ before = stable)
    (row : ScalarRounds.Row round before after 0#usize) :
    Nonempty (ScalarRounds.RowChecks contract row external) := by
  have sameAfter := row_after known row
  subst after
  rcases row with ⟨p, fx, stats, spec, pre, specRun, post, install⟩
  obtain ⟨rfl, rest⟩ := Prod.mk.inj (ok_injective (pre.symm.trans (actual_pre known)))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
  have specSame := ok_injective (specRun.symm.trans (actual_spec known))
  subst spec
  refine ⟨{
    preCode := target
    resultCode := target
    preLowered := resultCode
    resultLowered := resultCode
    pre := ?_
    speculate := ?_
    post := fun different => (different rfl).elim }⟩
  · intro changed phases
    rcases known with ⟨rfl, _⟩ | rfl
    · obtain ⟨checks⟩ := first_pre_checks beforeCode resultCode phases
      exact .full checks
    · exact (changed rfl).elim
  · intro active
    rcases known with ⟨rfl, rfl⟩ | rfl
    · exact ((show (0#u32 : U32) ≠ 1#u32 by scalar_tac) active).elim
    · exact ⟨stable.fx, specScanStable⟩

theorem round_checks {contract : ProgramPassContract} {source target : Program}
    (before : CoreToFullSsa.program (funIndex := none) prepared.p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) stable.p external = some target) :
    ScalarRounds.StaticInput contract prepared external := by
  intro round start current out fi history swept inside row
  have known := start_of_round history
  rcases cursor known swept with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact row_checks before after known row
  · change 1 < 1 at inside
    omega

/-- The real scalar rounds consume a reduction-checked loop that still passes
its unused parameter. They eliminate that parameter before entering finish. -/
theorem scalar_rounds_change_loop (contract : ProgramPassContract) :
    ∃ (execution : OptimizerPrefix.Execution tcoBeforeProg emptyProgramWitness
        tcoAfterProg tcoExpectedStats) (source target : Program),
      execution.prepared.p ≠ stable.p ∧
      ScalarRounds.ReachedFinish execution.prepared stable ∧
      opt.opt_finish stable tcoBeforeProg emptyProgramWitness = ok (tcoAfterProg, tcoExpectedStats) ∧
      ssa.verify.verify_code tcoBeforeFn = ok 0#u8 ∧ opt.verify_all stable.p = ok true ∧
      CoreToFullSsa.program (funIndex := none) tcoBeforeProg external = some source ∧
      CoreToFullSsa.program (funIndex := none) stable.p external = some target ∧
      ProductionOptStage contract source target := by
  obtain ⟨execution⟩ := OptimizerPrefix.execution_of_run withStats_eval
  obtain ⟨atBegin, atFold, atInline, atPrepare⟩ := OptimizerPrefixExample.fixture_states execution
  obtain ⟨source, sourceCode⟩ := InlineTcoExample.lower_before
  obtain ⟨mid, midCode⟩ := InlineTcoExample.lower_after
  obtain ⟨target, targetCode⟩ := InlineTcoExample.lower_stable
  have foldLow : CoreToFullSsa.program (funIndex := none) execution.foldChecked.p external = some source := atFold.symm ▸ sourceCode
  have inlineLow : CoreToFullSsa.program (funIndex := none) execution.inlineChecked.p external = some mid := atInline.symm ▸ midCode
  have prepareLow : CoreToFullSsa.program (funIndex := none) execution.prepared.p external = some mid := atPrepare.symm ▸ midCode
  have noKeys : execution.foldChecked.keys.val = [] := atFold.symm ▸ (show folded.keys.val = [] from rfl)
  have outside : ScalarPost.ExternalWithoutCode external := by
    intro _ _ _ _ impossible
    cases impossible
  have foldChecks : OptFold.StaticInput contract execution.begun external :=
    atBegin.symm ▸ OptimizerPrefixExample.fold_checks (contract := contract) sourceCode
  have inlineChecks : InlineTco.StaticInput execution.foldChecked external :=
    atFold.symm ▸ InlineTcoExample.checked_fixture midCode
  have sroaChecks : Sroa.DriverChecks execution.inlineChecked execution.specialized emptyProgramWitness external :=
    ⟨Sroa.no_specializations_of_empty_hints rfl
        (atInline.symm ▸ (show converted.specs.val = [] from rfl)) execution.specializeRun,
      fun different => (different rfl).elim⟩
  have checked : ScalarRounds.StaticInput contract execution.prepared external :=
    atPrepare.symm ▸ round_checks (contract := contract) midCode targetCode
  obtain ⟨last, code, reached, finished, lowered, stage⟩ :=
    ProductionOptStage.ofOptimizeProgramThroughRoundsStatic (contract := contract) execution
      sourceCode foldLow inlineLow prepareLow (InlineTco.CheckedKeys.of_empty noKeys) outside
      foldChecks inlineChecks sroaChecks checked (Fold.ExportsNotApplyUnder.of_arity (by decide))
  have active : opt.rounds_enabled prepared = ok true := by
    have skip : opt.skip prepared = ok false := rfl
    simp [opt.rounds_enabled, skip, bind_ok]
  have same : last = stable := by
    rcases reached with ⟨disabled, _⟩ | ⟨_, loopRun⟩
    · rw [atPrepare, active] at disabled
      cases ok_injective disabled
    · rw [atPrepare] at loopRun
      exact ok_injective (loopRun.symm.trans roundsEval)
  subst last
  have agrees := Option.some.inj (lowered.symm.trans targetCode)
  subst code
  refine ⟨execution, source, target, ?_, reached, finished, InlineTcoExample.before_verified,
    codeVerified, sourceCode, targetCode, stage⟩
  rw [atPrepare]
  intro equal
  have arity := congrArg (fun p : ssa.SsaProgram =>
    p.functions.val.head?.bind (fun f => f.blocks.val[1]?.map (fun b => b.params.val.length))) equal
  change some 1 = some 0 at arity
  cases arity

end BeamcProofs.Opt.FullPassSound.OptimizerMiddleExample
