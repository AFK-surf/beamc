import BeamcProofs.Opt.Extracted.OptimizerPrefixExecution

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.ScalarRounds

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)

private def restoreRun : Pipeline.RunResult → opt.OptRun
  | (atoms, functions, exports, literals, onLoad, records, facts, stats, origin, bad,
      keys, specs, excluded, fallback, empty) =>
    ⟨⟨atoms, functions, exports, literals, onLoad, records⟩, facts, stats, origin,
      bad, keys, specs, excluded, fallback, empty⟩

/-- One visited function, with each subpass using the metadata returned by
the preceding subpass. The specialization condition is the real round test. -/
structure Row (round : U32) (before after : opt.OptRun) (fi : Usize) where
  preProgram : ssa.SsaProgram
  preFacts : opt.facts.Facts
  preStats : opt.OptStats
  specialized : opt.OptRun
  pre : opt.scalar_pre before.p before.fx fi before.st = ok (preProgram, preFacts, preStats)
  speculate :
    (let pre := { before with p := preProgram, fx := preFacts, st := preStats }
     if round = 1#u32 then opt.scalar_spec pre fi else ok pre) = ok specialized
  post : opt.scalar_post specialized.p specialized.fx fi specialized.st = ok (after.p, after.fx, after.st)
  install : after = { specialized with p := after.p, fx := after.fx, st := after.st }

inductive Sweep (initial : opt.OptRun) (round : U32) : opt.OptRun → Usize → Prop where
  | start : Sweep initial round initial 0#usize
  | step {before after fi next} : Sweep initial round before fi →
      fi.val < before.p.functions.val.length → Row round before after fi →
      fi + 1#usize = ok next → Sweep initial round after next

private theorem sweep_of_loop {initial : opt.OptRun} {round : U32} {rows : Pipeline.RunResult}
    (run : opt.scalar_round_loop initial round 0#usize = ok rows) :
    ∃ fi, Sweep initial round (restoreRun rows) fi := by
  unfold opt.scalar_round_loop at run
  refine loop_partial _ (fun (current, fi) => Sweep initial round current fi)
    (fun rows => ∃ fi, Sweep initial round (restoreRun rows) fi) ?_ _ .start _ run
  rintro ⟨current, fi⟩ prior
  constructor
  · intro out stop
    simp only [opt.scalar_round_loop.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases ok_injective stop
      exact ⟨fi, by cases current; exact prior⟩
  · rintro ⟨after, next⟩ step
    simp only [opt.scalar_round_loop.body] at step
    split at step
    · rename_i inside
      obtain ⟨⟨p, facts, stats⟩, pre, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨specialized, spec, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _, _⟩, post, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, advance, saved⟩ := (bind_eq_ok _ _ _).mp step
      cases ok_injective saved
      exact .step prior (by simpa using inside) ⟨p, facts, stats, specialized, pre, spec, post, rfl⟩ advance
    · cases ok_injective step

theorem round_execution {initial after : opt.OptRun} {round : U32}
    (run : opt.scalar_round initial round = ok after) :
    ∃ last fi, Sweep initial round last fi ∧ opt.opt_end_round last round = ok after := by
  unfold opt.scalar_round at run
  obtain ⟨rows, swept, finished⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨fi, history⟩ := sweep_of_loop swept
  exact ⟨restoreRun rows, fi, history, by
    rcases rows with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    exact finished⟩

inductive History (initial : opt.OptRun) : opt.OptRun → U32 → Prop where
  | start : History initial initial 0#u32
  | step {before after round next} : History initial before round →
      round < opt.SCALAR_ROUNDS → opt.scalar_round before round = ok after →
      round + 1#u32 = ok next → History initial after next

theorem history_of_run {initial final : opt.OptRun}
    (run : opt.optimize_program_with_verify_loop initial 0#u32 = ok final) :
    ∃ round, History initial final round := by
  unfold opt.optimize_program_with_verify_loop at run
  refine loop_partial _ (fun (current, round) => History initial current round)
    (fun result => ∃ round, History initial result round)
    ?_ _ .start _ run
  rintro ⟨current, round⟩ prior
  constructor
  · intro result stop
    simp only [opt.optimize_program_with_verify_loop.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases ok_injective stop
      exact ⟨round, prior⟩
  · rintro ⟨after, next⟩ step
    simp only [opt.optimize_program_with_verify_loop.body] at step
    split at step
    · rename_i inside
      obtain ⟨_, executed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, advanced, saved⟩ := (bind_eq_ok _ _ _).mp step
      cases ok_injective saved
      exact .step prior inside executed advanced
    · cases ok_injective step

def ReachedFinish (prepared final : opt.OptRun) : Prop :=
  (opt.rounds_enabled prepared = ok false ∧ final = prepared) ∨
    (opt.rounds_enabled prepared = ok true ∧
      opt.optimize_program_with_verify_loop prepared 0#u32 = ok final)

/-- Recover the exact input to finish from the remainder of this invocation.
The disabled branch uses the prepared state itself. -/
theorem finish_input {p output : ssa.SsaProgram} {plan : witness.ProgramWitness}
    {stats : opt.OptStats} (execution : OptimizerPrefix.Execution p plan output stats) :
    ∃ final, ReachedFinish execution.prepared final ∧
      opt.opt_finish final p plan = ok (output, stats) := by
  obtain ⟨enabled, tested, rest⟩ := (bind_eq_ok _ _ _).mp execution.remaining
  cases enabled
  · simp only [Bool.false_eq_true, ite_false] at rest
    obtain ⟨result, finished, saved⟩ := (bind_eq_ok _ _ _).mp rest
    cases core.result.Result.Ok.inj (ok_injective saved)
    exact ⟨_, .inl ⟨tested, rfl⟩, finished⟩
  · simp only [ite_true] at rest
    obtain ⟨final, loopRun, rest⟩ := (bind_eq_ok _ _ _).mp rest
    obtain ⟨result, finished, saved⟩ := (bind_eq_ok _ _ _).mp rest
    cases core.result.Result.Ok.inj (ok_injective saved)
    exact ⟨final, .inr ⟨tested, loopRun⟩, finished⟩

end BeamcProofs.Opt.Extracted.ScalarRounds
