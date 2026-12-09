import BeamcProofs.Opt.Extracted.ScalarRoundsExecution

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.OptimizerPrefix

open Aeneas Aeneas.Std Result BeamcCore.Opt

/-- The active finish branch accepts the nonempty program produced by
the actual cleanup and flag passes. -/
structure FinishAdoption (input : opt.OptRun) (plan : witness.ProgramWitness) where
  rows : Pipeline.RunResult
  candidate : opt.OptRun
  active : opt.skip input = ok false
  cleanup : opt.opt_finish_loop input 0#usize = ok rows
  flags : opt.opt_finish_flags (Pipeline.finishLoopRun rows) plan = ok candidate
  nonempty : candidate.empty = false
  ready : candidate.fell_back = false
  validated : opt.opt_verify_final candidate = ok true

theorem FinishAdoption.finish_eq {input : opt.OptRun} {plan : witness.ProgramWitness}
    (adoption : FinishAdoption input plan) (original : ssa.SsaProgram) :
    opt.opt_finish input original plan = ok (adoption.candidate.p, adoption.candidate.st) := by
  obtain ⟨rows, candidate, active, cleanup, flags, nonempty, ready, validated⟩ := adoption
  rcases rows with ⟨atoms, functions, exports, literals, onLoad, records, facts, stats, origin,
    inputBad, keys, specs, noSpec, fellBack, empty⟩
  simp only [opt.opt_finish, active, cleanup, bind_ok, Bool.false_eq_true, ite_false]
  change Std.bind
    (opt.opt_finish_flags
      (Pipeline.finishLoopRun (atoms, functions, exports, literals, onLoad, records,
        facts, stats, origin, inputBad, keys, specs, noSpec, fellBack, empty)) plan)
    (fun finalRun => Std.bind (opt.opt_verify_final finalRun)
      (opt.opt_result finalRun original)) = _
  rw [flags, bind_ok, validated, bind_ok]
  simp [opt.opt_result, nonempty, ready]

/-- Instantiate a property of the accepted candidate and transport it to
the output of the same top-level invocation. -/
theorem output_of_adoption {p q : ssa.SsaProgram} {plan : witness.ProgramWitness}
    {stats : opt.OptStats} {P : ssa.SsaProgram → Prop}
    (ran : opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)))
    (checked : ∀ execution : Execution p plan q stats, ∀ {input},
      ScalarRounds.ReachedFinish execution.prepared input →
      ∃ adoption : FinishAdoption input plan, P adoption.candidate.p) : P q := by
  obtain ⟨execution⟩ := execution_of_run ran
  obtain ⟨_, reached, finished⟩ := ScalarRounds.finish_input execution
  obtain ⟨adoption, property⟩ := checked execution reached
  have same : adoption.candidate.p = q :=
    congrArg Prod.fst (ok_injective ((adoption.finish_eq p).symm.trans finished))
  exact same ▸ property

end BeamcProofs.Opt.Extracted.OptimizerPrefix
