import BeamcProofs.Opt.Extracted.PipelineLoops

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.InlineTco

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Pipeline (RunResult replaceFunction function_writeback)

structure Row (p q : ssa.SsaProgram) (fi : Usize) (facts next : opt.facts.Facts) where
  converted : ssa.SsaProgram
  tailFacts : opt.facts.Facts
  beforeHoist : ssa.SsaFunction
  hoisted : ssa.SsaFunction
  resultFunction : ssa.SsaFunction
  tails : U32
  starts : U32
  tco : opt.tco.tco p fi facts = ok (tails, converted, tailFacts)
  selected : converted.functions.val[fi.val]? = some beforeHoist
  hoist : opt.bsm.hoist_starts beforeHoist tailFacts fi = ok (starts, hoisted, next)
  cleanup : (0#u32 < starts ∧ opt.rewrite.cleanup hoisted = ok resultFunction) ∨
    (¬0#u32 < starts ∧ resultFunction = hoisted)
  output : q = replaceFunction converted fi resultFunction

theorem row_of_run {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    {stats finalStats : opt.OptStats}
    (run : opt.tco_one p facts fi stats = ok (q, next, finalStats)) :
    Nonempty (Row p q fi facts next) := by
  unfold opt.tco_one at run
  obtain ⟨⟨tails, converted, tailFacts⟩, tco, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨beforeHoist, _⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨starts, hoisted, afterHoistFacts⟩, hoist, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨selected, rfl⟩ := function_writeback read
  change (if 0#u32 < starts then _ else _) = ok (q, next, finalStats) at run
  split at run
  · rename_i changed
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨afterHoist, _⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨lookedUp, rfl⟩ := function_writeback (p := replaceFunction converted fi hoisted) read
    have stored : (replaceFunction converted fi hoisted).functions.val[fi.val]? = some hoisted := by
      simp only [replaceFunction, alloc.vec.Vec.set_val_eq,
        List.getElem?_set_self (List.getElem?_eq_some_iff.mp selected).1]
    have same := Option.some.inj (lookedUp.symm.trans stored)
    subst afterHoist
    obtain ⟨cleaned, cleanup, saved⟩ := (bind_eq_ok _ _ _).mp run
    cases ok_injective saved
    refine ⟨⟨converted, tailFacts, beforeHoist, hoisted, cleaned, tails, starts, tco, selected,
      hoist, .inl ⟨changed, cleanup⟩, ?_⟩⟩
    unfold replaceFunction
    congr 1
    apply alloc.vec.Vec.ext
    simp [alloc.vec.Vec.set_val_eq, List.set_set]
  · rename_i unchanged
    cases ok_injective run
    exact ⟨⟨converted, tailFacts, beforeHoist, hoisted, hoisted, tails, starts, tco, selected,
      hoist, .inr ⟨unchanged, rfl⟩, rfl⟩⟩

/-- The extracted driver has no inline actions when the prepared key list is empty. -/
theorem inline_unchanged {run out : opt.OptRun} (noKeys : run.keys.val = [])
    (executed : opt.opt_inline run = ok out) : out = run := by
  unfold opt.opt_inline at executed
  obtain ⟨_, _, executed⟩ := (bind_eq_ok _ _ _).mp executed
  split at executed
  · exact (ok_injective executed).symm
  · unfold opt.opt_inline_loop at executed
    have stop : ¬(0#usize < run.keys.len) := by
      change ¬ ((0#usize).val < run.keys.val.length)
      simp [noKeys]
    rw [loop.eq_1] at executed
    simp only [opt.opt_inline_loop.body, ite_eq_right stop, bind_ok] at executed
    cases ok_injective executed
    rfl

/-- The states and slot updates in the order returned by the production sweep. -/
inductive History (initial : opt.OptRun) : opt.OptRun → Usize → Prop
  | start : History initial initial 0#usize
  | step {before : opt.OptRun} {fi nextIndex : Usize} {p : ssa.SsaProgram}
      {facts : opt.facts.Facts} {stats : opt.OptStats}
      (prior : History initial before fi)
      (inBounds : fi.val < before.p.functions.val.length)
      (run : opt.tco_one before.p before.fx fi before.st = ok (p, facts, stats))
      (advance : fi + 1#usize = ok nextIndex) :
      History initial { before with p := p, fx := facts, st := stats } nextIndex

private def ofRows : RunResult → opt.OptRun
  | (atoms, functions, exports, literals, onLoad, records, facts, stats, origin, inputBad, keys,
      specs, excluded, fallback, empty) =>
    ⟨⟨atoms, functions, exports, literals, onLoad, records⟩,
      facts, stats, origin, inputBad, keys, specs, excluded, fallback, empty⟩

private theorem loop_history {initial : opt.OptRun} {rows : RunResult}
    (run : opt.opt_inline_tco_loop initial 0#usize = ok rows) :
    ∃ i, History initial (ofRows rows) i := by
  unfold opt.opt_inline_tco_loop at run
  refine loop_partial _ (fun (current, i) => History initial current i)
    (fun rows => ∃ i, History initial (ofRows rows) i) ?_ _ .start _ run
  rintro ⟨current, i⟩ prior
  constructor
  · intro result stop
    simp only [opt.opt_inline_tco_loop.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases ok_injective stop
      exact ⟨i, by cases current; exact prior⟩
  · rintro ⟨updated, nextIndex⟩ advance
    simp only [opt.opt_inline_tco_loop.body] at advance
    split at advance
    · rename_i inBounds
      obtain ⟨⟨_, _, _⟩, selected, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, next, saved⟩ := (bind_eq_ok _ _ _).mp advance
      cases ok_injective saved
      exact .step prior (by simpa using inBounds) selected next
    · cases ok_injective advance

/-- The real combined driver produces the loop history, then only refreshes
executable facts. A skipped run has an empty history. -/
theorem history_of_run {initial out : opt.OptRun} (noKeys : initial.keys.val = [])
    (run : opt.opt_inline_tco initial = ok out) :
    ∃ last i, History initial last i ∧ last.p = out.p := by
  unfold opt.opt_inline_tco at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · cases ok_injective run
    exact ⟨initial, 0#usize, .start, rfl⟩
  · obtain ⟨inlined, inlineRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have same := inline_unchanged noKeys inlineRun
    subst inlined
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, sweep, done⟩ :=
      (bind_eq_ok _ _ _).mp run
    obtain ⟨i, history⟩ := loop_history sweep
    exact ⟨_, i, history, (Pipeline.tco_done_preserves_program done).symm⟩

end BeamcProofs.Opt.Extracted.InlineTco
