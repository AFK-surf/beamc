import BeamcProofs.Top.LiftCalleeMatched

/-! **A loaded NIF's call on both sides** (NIFSTART-PLACED (c), G4 and G5 `call`). At a `-nifs` stub whose NIF is
loaded, the source's `nif_start` and the target's `nifStart` query row both run `FullMachine.nifCall` on the stub's
arguments (`FullBeam.exec .nifStart`, `FullSsa.execNifStart`). `nifCall` is the tail `apply` of `M:F` over the
all-builtin export table `nifExports` and the empty closure table `nifFuns`, so it is a case of the calls of
`LiftCalleeMatched`: it goes to a builtin or raises, never to code (`nif_outcomes`), and the two sides agree after it
whatever the callers' handlers are. A return to a protected caller lands where the target cleared the call's own
handler (`LiftSsaExt.nifReturns`). -/

namespace BeamcProofs.Top.LiftNifCall

open Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcCore.Opt

variable {World : Type} {runtime : Runtime World} {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program}
  {core : ssa.SsaProgram} [LiftMixed.ProgOf core]

/-- A loaded NIF's call enters no code, so its outcome is the same on both sides. -/
theorem nif_outcomes {m f : Nat} {values : List FullVal} {outcome : LiftIndirect.Outcome}
    (goes : Goes runtime nifExports nifFuns values (.apply (.atom m) (.atom f)) outcome) :
    CalleeOutcomes core program outcome outcome := by
  cases goes with
  | builtin _ _ _ => exact .builtin _ _ _
  | resolved resolves =>
    cases resolves with
    | applyEntry _ exported => simp [nifExports] at exported
    | undefinedApply _ _ => exact .fault _
    | badApply _ => exact .fault _
    | appliedUnwrap _ unwraps =>
      refine .unwrapped _ _ ?_
      cases unwraps with
      | function _ exported => simp [nifExports] at exported
      | builtin _ _ => exact .builtin _ _ _
      | localEntry _ _ entry _ => simp [nifFuns] at entry
      | undefined _ _ | localBadArity _ _ | raise _ | localUnresolved _ _ _ => exact .fault _

/-- The target's step at a loaded query, by the outcome of the call. -/
private theorem target_outcome {ready : State World} {m f : Nat} {values : List FullVal}
    {outcome : LiftIndirect.Outcome}
    (goes : Goes runtime nifExports nifFuns values (.apply (.atom m) (.atom f)) outcome)
    (targetRun : LiftSsaExt.step runtime program ready = program.finishTailCall ready
      (LiftSsaExt.builtinReturns runtime nifExports (ready.charge runtime 1).2 m f values)
      (nifCall runtime ready m f values)) :
    LiftSsaExt.step runtime program ready = afterMode program ready
      (outcomeReturns runtime (ready.charge runtime 1).2 outcome) .tail
      (((outcome.exec runtime (ready.charge runtime 1).2 .tail).prepend [.evApply m f values]).prepend
        (ready.charge runtime 1).1) := by
  have call : nifCall runtime ready m f values =
      ((outcome.exec runtime (ready.charge runtime 1).2 .tail).prepend [.evApply m f values]).prepend
        (ready.charge runtime 1).1 := goes.execute ready .tail
  rw [targetRun, builtinReturns_goes goes, call]
  rfl

/-- **The continuing half.** A loaded NIF that returns to a caller, or raises to a caller's handler, does the same on
both sides. -/
theorem nif_loaded_continue {s t ready s' : State World} {setup trace : Trace} {m f : Nat}
    {values : List FullVal}
    (beam : LiftGuard.sourceStep runtime source s = nifCall runtime s m f values)
    (prelude : LiftBranchTrace.Prefix runtime program t ready setup)
    (targetRun : LiftSsaExt.step runtime program ready = program.finishTailCall ready
      (LiftSsaExt.builtinReturns runtime nifExports (ready.charge runtime 1).2 m f values)
      (nifCall runtime ready m f values))
    (agreement : StatesAgree core program s t) (sameModule : s.currentModule = ready.currentModule)
    (clear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (step : LiftGuard.sourceStep runtime source s = .next trace s') :
    ∃ raw t', ObservedSteps core runtime source program s t trace raw s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime program) t raw t' ∧ StatesAgree core program s' t' := by
  obtain ⟨outcome, goes⟩ := apply_goes runtime nifExports nifFuns values (.atom m) (.atom f)
  exact plain_outcome_matched (nif_outcomes goes) (beam.trans (goes.execute s .tail)) (target_outcome goes targetRun)
    rfl prelude .tail clear targetClear sameModule agreement step

/-- **The stopping half.** A loaded NIF that returns to an empty stack, or raises where no caller has a handler, ends
both runs alike. -/
theorem nif_loaded_stop {s t ready : State World} {setup : Trace} {m f : Nat} {values : List FullVal}
    (beam : LiftGuard.sourceStep runtime source s = nifCall runtime s m f values)
    (prelude : LiftBranchTrace.Prefix runtime program t ready setup)
    (targetRun : LiftSsaExt.step runtime program ready = program.finishTailCall ready
      (LiftSsaExt.builtinReturns runtime nifExports (ready.charge runtime 1).2 m f values)
      (nifCall runtime ready m f values))
    (agreement : StatesAgree core program s t) (sameModule : s.currentModule = ready.currentModule)
    (clear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (noNext : ∀ events s', LiftGuard.sourceStep runtime source s ≠ .next events s')
    (notStuck : LiftGuard.sourceStep runtime source s ≠ .stuck) :
    LiftReverse.StopSite runtime program t (LiftGuard.sourceStep runtime source s) := by
  obtain ⟨outcome, goes⟩ := apply_goes runtime nifExports nifFuns values (.atom m) (.atom f)
  exact plain_outcome_stop (nif_outcomes goes) (beam.trans (goes.execute s .tail)) (target_outcome goes targetRun)
    rfl prelude .tail clear targetClear sameModule agreement noNext notStuck

end BeamcProofs.Top.LiftNifCall
