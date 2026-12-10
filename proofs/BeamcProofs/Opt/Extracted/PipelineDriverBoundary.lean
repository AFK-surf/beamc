import BeamcProofs.Opt.Extracted.PipelineLoops
import BeamcProofs.Opt.Extracted.PipelineFinish

namespace BeamcProofs.Opt.Extracted.Pipeline

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec FullMachine FullSsa

abbrev EscapeLink {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World) : Prop :=
  ∀ {p q facts hints noescape stats}, opt.escape.apply p facts hints noescape = ok (stats, q) →
    Between runtime program initial p q

private theorem begin_loop_preserves_program
    {plan : witness.ProgramWitness} {facts next : opt.facts.Facts} {stats nextStats : opt.OptStats}
    {p q : ssa.SsaProgram} {index : Usize} {sites hints noescape}
    (ran : opt.opt_begin_with_facts_loop plan facts stats p index =
      ok (sites, hints, noescape, next, nextStats, q)) : q = p := by
  unfold opt.opt_begin_with_facts_loop at ran
  refine loop_partial _ (fun _ => True) (fun (_, _, _, _, _, out) => out = p)
    ?_ _ trivial _ ran
  rintro ⟨current, st, i⟩ _
  constructor
  · intro out stop
    simp only [opt.opt_begin_with_facts_loop.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases ok_injective stop
      rfl
  · intro _ _
    trivial

/-- The planning sweep preserves code, and the nonempty arm writes back the
program returned by the extracted escape pass. -/
theorem begin_with_facts_result
    {p : ssa.SsaProgram} {plan : witness.ProgramWitness} {facts : opt.facts.Facts}
    {run : opt.OptRun} (ran : opt.opt_begin_with_facts p plan facts = ok run) :
    run.p = p ∨ ∃ fx hints noescape stats,
      opt.escape.apply p fx hints noescape = ok (stats, run.p) := by
  unfold opt.opt_begin_with_facts at ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  split at ran
  · simp only [clone_program, bind_ok] at ran
    obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, _, saved⟩ := (bind_eq_ok _ _ _).mp ran
    cases ok_injective saved
    exact .inl rfl
  · obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    simp only [clone_program, bind_ok] at ran
    obtain ⟨⟨_, _, _, _, _, fromLoop⟩, loopRun, ran⟩ := (bind_eq_ok _ _ _).mp ran
    have same := begin_loop_preserves_program loopRun
    subst fromLoop
    obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨⟨_, _⟩, rewritten, saved⟩ := (bind_eq_ok _ _ _).mp ran
    cases ok_injective saved
    exact .inr ⟨_, _, _, _, rewritten⟩

theorem begin_with_facts_refines {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (escape : EscapeLink runtime program initial)
    {p : ssa.SsaProgram} {plan : witness.ProgramWitness} {facts : opt.facts.Facts}
    {run : opt.OptRun} (ran : opt.opt_begin_with_facts p plan facts = ok run) :
    Between runtime program initial p run.p := by
  rcases begin_with_facts_result ran with same | ⟨_, _, _, _, applied⟩
  · rw [same]
    exact refines_refl runtime _ _
  · exact escape applied

private theorem begin_checked_refines {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (escape : EscapeLink runtime program initial)
    {p : ssa.SsaProgram} {plan : witness.ProgramWitness} {run : opt.OptRun}
    (ran : opt.opt_begin_checked p plan = ok run) :
    Between runtime program initial p run.p := by
  unfold opt.opt_begin_checked at ran
  obtain ⟨_, _, started⟩ := (bind_eq_ok _ _ _).mp ran
  exact begin_with_facts_refines runtime program initial escape started

theorem begin_refines {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (escape : EscapeLink runtime program initial)
    {p : ssa.SsaProgram} {plan : witness.ProgramWitness} {run : opt.OptRun}
    (ran : opt.opt_begin p plan = ok (core.result.Result.Ok run)) :
    Between runtime program initial p run.p := by
  unfold opt.opt_begin at ran
  obtain ⟨checked, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases checked with
  | Ok accepted =>
    cases accepted
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at ran
    obtain ⟨_, started, saved⟩ := (bind_eq_ok _ _ _).mp ran
    cases ok_injective saved
    exact begin_checked_refines runtime program initial escape started
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      bind_ok] at ran

theorem checkpoint_preserves_program {run out : opt.OptRun}
    (ran : opt.opt_checkpoint run = ok out) : out.p = run.p := by
  unfold opt.opt_checkpoint at ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  split at ran
  · cases ok_injective ran
    rfl
  · obtain ⟨checked, _, saved⟩ := (bind_eq_ok _ _ _).mp ran
    cases checked <;> cases ok_injective saved <;> rfl

/-- A skipped checkpoint preserves its run. A rejected active checkpoint sets the
fallback flag while preserving the program that the finishing stage may discard. -/
theorem checkpoint_rejects (run : opt.OptRun)
    {err : CompileError} (active : opt.skip run = ok false)
    (rejected : opt.wf.check_program run.p = ok (core.result.Result.Err err)) :
    opt.opt_checkpoint run = ok { run with fell_back := true } := by
  simp [opt.opt_checkpoint, active, rejected, bind_ok]

/-- The final validator accepts only when all three production gates accept in order. -/
theorem verify_final_iff (run : opt.OptRun) :
    opt.opt_verify_final run = ok true ↔
      opt.wf.check_program run.p = ok (core.result.Result.Ok ()) ∧
      opt.verify_all run.p = ok true ∧
      opt.soft_rt_preserved run.input_bad run.p (alloc.vec.Vec.deref run.origin) = ok true := by
  constructor
  · intro ran
    unfold opt.opt_verify_final at ran
    obtain ⟨checked, wf, ran⟩ := (bind_eq_ok _ _ _).mp ran
    cases checked with
    | Ok accepted =>
      cases accepted
      obtain ⟨valid, coreSSA, soft⟩ := (bind_eq_ok _ _ _).mp ran
      cases valid
      · cases ok_injective soft
      · exact ⟨wf, coreSSA, soft⟩
    | Err err => cases ok_injective ran
  · rintro ⟨wf, coreSSA, soft⟩
    simpa only [opt.opt_verify_final, wf, coreSSA, bind_ok, ite_true] using soft

/-- Semantic links for cleanup at the selected function and for the flag pass. -/
structure FinishStageRefinements {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World) : Prop where
  one : ∀ {p i f g}, p.functions.val[i.val]? = some f → (∃ st st', opt.finish_one f st = ok (g, st')) →
    Between runtime program initial p (replaceFunction p i g)
  flags : ∀ {before after plan}, opt.opt_finish_flags before plan = ok after →
    Between runtime program initial before.p after.p

/-- Repack the cleanup loop result in the format consumed by flag sanitization. -/
def finishLoopRun : RunResult → opt.OptRun
  | (atoms, functions, exports, literals, onLoad, records, facts, stats, origin, inputBad,
      keys, specs, noSpec, fellBack, empty) =>
    ⟨⟨atoms, functions, exports, literals, onLoad, records⟩, facts, stats, origin, inputBad,
      keys, specs, noSpec, fellBack, empty⟩

private theorem finish_loop_refines {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (finish : FinishStageRefinements runtime program initial)
    {run : opt.OptRun} {i : Usize} {rows : RunResult}
    (ran : opt.opt_finish_loop run i = ok rows) :
    Between runtime program initial run.p (resultProgram rows) := by
  unfold opt.opt_finish_loop at ran
  refine loop_partial _ (fun (current, _) => Between runtime program initial run.p current.p)
    (fun out => Between runtime program initial run.p (resultProgram out))
    ?_ _ (refines_refl runtime _ _) _ ran
  rintro ⟨current, index⟩ prior
  constructor
  · intro out stop
    simp only [opt.opt_finish_loop.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases ok_injective stop
      exact prior
  · rintro ⟨_, _⟩ advanced
    simp only [opt.opt_finish_loop.body] at advanced
    split at advanced
    · obtain ⟨⟨_, put⟩, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨_, _⟩, rewritten, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, saved⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨selected, rfl⟩ := function_writeback read
      cases ok_injective saved
      exact prior.trans (finish.one selected ⟨_, _, rewritten⟩)
    · cases ok_injective advanced

theorem finish_refines {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (finish : FinishStageRefinements runtime program initial)
    {run : opt.OptRun} {plan : witness.ProgramWitness} {original output : ssa.SsaProgram}
    {stats : opt.OptStats} (prior : Between runtime program initial original run.p)
    (ran : opt.opt_finish run original plan = ok (output, stats)) :
    Between runtime program initial original output := by
  unfold opt.opt_finish at ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  split at ran
  · exact result_refines runtime ran program initial (fun _ => prior)
  · obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, loopRun, ran⟩ :=
      (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, flags, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, _, selected⟩ := (bind_eq_ok _ _ _).mp ran
    exact result_refines runtime selected program initial (fun _ =>
      prior.trans ((finish_loop_refines runtime program initial finish loopRun).trans
        (finish.flags flags)))

theorem finish_fallback (run : opt.OptRun) (original : ssa.SsaProgram)
    (plan : witness.ProgramWitness) (nonempty : run.empty = false) (failed : run.fell_back = true) :
    opt.opt_finish run original plan = ok (original, { run.st with fell_back := true }) := by
  simpa [opt.opt_finish, opt.skip, failed, bind_ok] using
    result_fallback run original true nonempty (.inl failed)

/-- A final rejection discards the exact program returned by cleanup and flag
sanitization and returns the original, including all program metadata. -/
theorem finish_final_rejection
    {run prepared : opt.OptRun} {rows : RunResult} {original : ssa.SsaProgram}
    {plan : witness.ProgramWitness} (active : opt.skip run = ok false)
    (cleanup : opt.opt_finish_loop run 0#usize = ok rows)
    (flags : opt.opt_finish_flags (finishLoopRun rows) plan = ok prepared)
    (nonempty : prepared.empty = false)
    (rejected : opt.opt_verify_final prepared = ok false) :
    opt.opt_finish run original plan =
      ok (original, { prepared.st with fell_back := true }) := by
  rcases rows with ⟨atoms, functions, exports, literals, onLoad, records, facts, stats, origin,
    inputBad, keys, specs, noSpec, fellBack, empty⟩
  simp only [opt.opt_finish, active, cleanup, bind_ok, Bool.false_eq_true, ite_false]
  change Std.bind
    (opt.opt_finish_flags
      (finishLoopRun (atoms, functions, exports, literals, onLoad, records, facts, stats, origin,
        inputBad, keys, specs, noSpec, fellBack, empty)) plan)
    (fun finalRun => Std.bind (opt.opt_verify_final finalRun)
      (opt.opt_result finalRun original)) = _
  rw [flags, bind_ok, rejected, bind_ok]
  exact result_fallback prepared original false nonempty (.inr rfl)

end BeamcProofs.Opt.Extracted.Pipeline
