import BeamcProofs.Opt.Extracted.PipelineDriverBoundary

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.Finish

open Aeneas Aeneas.Std Result BeamcCore.Opt Pipeline
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec FullMachine

theorem sweep_program (rows : RunResult) : resultProgram rows = (finishLoopRun rows).p := by
  obtain ⟨a, f, e, l, o, r, fx, st, origin, bad, keys, specs, noSpec, fallback, empty⟩ := rows
  rfl

/-- The successful cleanup scan visits the actual program slots in order. -/
inductive Sweep (initial : ssa.SsaProgram) : ssa.SsaProgram → Usize → Prop where
  | start : Sweep initial initial 0#usize
  | step {p i j f g} : Sweep initial p i →
      p.functions.val[i.val]? = some f → (∃ st st', opt.finish_one f st = ok (g, st')) →
      i + 1#usize = ok j → Sweep initial (replaceFunction p i g) j

theorem sweep_of_run {run : opt.OptRun} {rows : RunResult}
    (ran : opt.opt_finish_loop run 0#usize = ok rows) :
    ∃ i, Sweep run.p (resultProgram rows) i := by
  unfold opt.opt_finish_loop at ran
  refine loop_partial _ (fun ((current : opt.OptRun), i) => Sweep run.p current.p i)
    (fun out => ∃ i, Sweep run.p (resultProgram out) i) ?_ _ .start _ ran
  rintro ⟨current, index⟩ prior
  constructor
  · intro out stop
    simp only [opt.opt_finish_loop.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases ok_injective stop
      exact ⟨index, prior⟩
  · rintro ⟨_, _⟩ advanced
    simp only [opt.opt_finish_loop.body] at advanced
    split at advanced
    · obtain ⟨⟨_, put⟩, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨_, _⟩, rewritten, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, indexStep, saved⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨selected, rfl⟩ := function_writeback read
      cases ok_injective saved
      exact .step prior selected ⟨_, _, rewritten⟩ indexStep
    · cases ok_injective advanced

theorem result_selected {run : opt.OptRun} {original output : ssa.SsaProgram}
    {valid : Bool} {stats : opt.OptStats}
    (result : opt.opt_result run original valid = ok (output, stats)) :
    output = original ∨
      output = run.p ∧ (run.empty = true ∨ (run.fell_back = false ∧ valid = true)) := by
  cases empty : run.empty
  · cases failed : run.fell_back
    · cases valid
      · rw [result_fallback run original false empty (.inr rfl)] at result
        exact .inl (congrArg Prod.fst (ok_injective result)).symm
      · rw [result_valid run original failed] at result
        exact .inr ⟨(congrArg Prod.fst (ok_injective result)).symm, .inr ⟨rfl, rfl⟩⟩
    · rw [result_fallback run original valid empty (.inl failed)] at result
      exact .inl (congrArg Prod.fst (ok_injective result)).symm
  · rw [result_empty run original valid empty] at result
    exact .inr ⟨(congrArg Prod.fst (ok_injective result)).symm, .inl rfl⟩

/-- The adopted program comes from the actual sweep, sanitizer and final
decision. A rejected candidate is discarded in favor of the original. -/
theorem selected_of_run {run : opt.OptRun} {plan : witness.ProgramWitness}
    {original output : ssa.SsaProgram} {stats : opt.OptStats}
    (ran : opt.opt_finish run original plan = ok (output, stats)) :
    output = original ∨ (opt.skip run = ok true ∧ output = run.p) ∨
    ∃ rows flagged valid,
      opt.opt_finish_loop run 0#usize = ok rows ∧
      opt.opt_finish_flags (finishLoopRun rows) plan = ok flagged ∧
      opt.opt_verify_final flagged = ok valid ∧
      (flagged.empty = true ∨ (flagged.fell_back = false ∧ valid = true)) ∧ output = flagged.p := by
  unfold opt.opt_finish at ran
  obtain ⟨flag, skipRun, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases flag
  · simp only [Bool.false_eq_true, ite_false] at ran
    obtain ⟨⟨a, f, e, l, o, r, fx, st, origin, bad, keys, specs, noSpec, fallback, empty⟩,
      swept, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨flagged, flags, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨valid, verified, result⟩ := (bind_eq_ok _ _ _).mp ran
    rcases result_selected result with same | ⟨adopted, approved⟩
    · exact .inl same
    · exact .inr (.inr ⟨_, flagged, valid, swept, flags, verified, approved, adopted⟩)
  · simp only [ite_true] at ran
    rcases result_selected ran with same | ⟨adopted, _⟩
    · exact .inl same
    · exact .inr (.inl ⟨skipRun, adopted⟩)

theorem flags_preserve_lowering {before after : opt.OptRun} {plan : witness.ProgramWitness}
    (ran : opt.opt_finish_flags before plan = ok after) (external : Exports) :
    CoreToFullSsa.program (funIndex := none) before.p external = CoreToFullSsa.program (funIndex := none) after.p external := by
  unfold opt.opt_finish_flags at ran
  obtain ⟨_, _, next⟩ := (bind_eq_ok _ _ _).mp ran
  split at next
  · cases ok_injective next
    rfl
  · obtain ⟨⟨_, _⟩, sanitized, saved⟩ := (bind_eq_ok _ _ _).mp next
    cases ok_injective saved
    exact EscapeFlags.program_projection
      ((EscapeFlags.sanitize_flags_rows sanitized).1.weaken (fun _ _ h => h.1)) external

end BeamcProofs.Opt.Extracted.Finish
