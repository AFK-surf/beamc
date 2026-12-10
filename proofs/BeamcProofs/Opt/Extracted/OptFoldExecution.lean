import BeamcProofs.Opt.Extracted.PipelineLoops
import BeamcProofs.Opt.Extracted.ValidatedSteps

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.OptFold

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Pipeline (RunResult replaceFunction function_writeback resultProgram)

/-- A pass through a slot runs Fold with the executable check enabled,
then cleans up the function read back from that exact slot. -/
structure Row (p q : ssa.SsaProgram) (fi : Usize) (facts next : opt.facts.Facts) where
  folded : ssa.SsaProgram
  beforeCleanup : ssa.SsaFunction
  cleaned : ssa.SsaFunction
  foldRun : opt.fold.fold_function p fi facts true = ok (folded, next)
  selected : folded.functions.val[fi.val]? = some beforeCleanup
  cleanup : BeamcProofs.Opt.Extracted.ValidatedSteps.CleansTo beforeCleanup cleaned
  output : q = replaceFunction folded fi cleaned

theorem row_of_run {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (run : ∃ st st', opt.fold_one p facts fi st = ok (q, next, st')) :
    Nonempty (Row p q fi facts next) := by
  obtain ⟨st, st', run⟩ := run
  unfold opt.fold_one at run
  obtain ⟨⟨folded, afterFacts⟩, fold, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨beforeCleanup, _⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨cleaned, _⟩, cleanup, saved⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨selected, rfl⟩ := function_writeback read
  cases ok_injective saved
  exact ⟨⟨folded, beforeCleanup, cleaned, fold, selected, ⟨_, _, cleanup⟩, rfl⟩⟩

/-- Each step holds the program and facts observed by the next iteration. -/
inductive History (initial : ssa.SsaProgram) (facts : opt.facts.Facts) :
    ssa.SsaProgram → opt.facts.Facts → Usize → Prop
  | start : History initial facts initial facts 0#usize
  | step {p q : ssa.SsaProgram} {before after : opt.facts.Facts} {fi nextIndex : Usize}
      (prior : History initial facts p before fi)
      (inBounds : fi.val < p.functions.val.length)
      (run : ∃ st st', opt.fold_one p before fi st = ok (q, after, st'))
      (advance : fi + 1#usize = ok nextIndex) :
      History initial facts q after nextIndex

private theorem loop_history {initial : opt.OptRun} {rows : RunResult}
    (run : opt.opt_fold_loop initial 0#usize = ok rows) :
    ∃ facts i, History initial.p initial.fx (resultProgram rows) facts i := by
  unfold opt.opt_fold_loop at run
  refine loop_partial _ (fun (current, i) => History initial.p initial.fx current.p current.fx i)
    (fun rows => ∃ facts i, History initial.p initial.fx (resultProgram rows) facts i)
    ?_ _ .start _ run
  rintro ⟨current, i⟩ prior
  constructor
  · intro rows stop
    simp only [opt.opt_fold_loop.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases ok_injective stop
      exact ⟨current.fx, i, by cases current; exact prior⟩
  · rintro ⟨updated, nextIndex⟩ advanced
    simp only [opt.opt_fold_loop.body] at advanced
    split at advanced
    · rename_i inBounds
      obtain ⟨⟨_, _, _⟩, folded, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, next, saved⟩ := (bind_eq_ok _ _ _).mp advanced
      cases ok_injective saved
      exact .step prior (by simpa using inBounds) ⟨_, _, folded⟩ next
    · cases ok_injective advanced

/-- The epilogue resets optimizer bookkeeping and leaves the swept program intact. -/
theorem history_of_run {initial out : opt.OptRun}
    (run : opt.opt_fold initial = ok out) :
    ∃ facts i, History initial.p initial.fx out.p facts i := by
  unfold opt.opt_fold at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · cases ok_injective run
    exact ⟨_, 0#usize, .start⟩
  · obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, sweep, done⟩ :=
      (bind_eq_ok _ _ _).mp run
    rw [Pipeline.fold_done_preserves_program done]
    exact loop_history sweep

end BeamcProofs.Opt.Extracted.OptFold
