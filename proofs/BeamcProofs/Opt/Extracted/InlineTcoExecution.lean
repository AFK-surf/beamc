import BeamcProofs.Opt.Extracted.PipelineLoops
import BeamcProofs.Opt.Extracted.ValidatedSteps

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.InlineTco

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open Pipeline (RunResult replaceFunction function_writeback)

structure Row (p q : ssa.SsaProgram) (fi : Usize) (facts next : opt.facts.Facts) where
  converted : ssa.SsaProgram
  tailFacts : opt.facts.Facts
  beforeHoist : ssa.SsaFunction
  hoisted : ssa.SsaFunction
  resultFunction : ssa.SsaFunction
  tails : U32
  starts : U32
  original : ssa.SsaFunction
  resumed : ssa.SsaFunction
  resumeCount : U32
  tco : opt.tco.tco (replaceFunction p fi resumed) fi facts = ok (tails, converted, tailFacts)
  selected : converted.functions.val[fi.val]? = some beforeHoist
  hoist : opt.bsm.hoist_starts beforeHoist tailFacts fi = ok (starts, hoisted, next)
  cleanup : (0#u32 < starts ∧ BeamcProofs.Opt.Extracted.ValidatedSteps.CleansTo hoisted resultFunction) ∨
    (¬0#u32 < starts ∧ resultFunction = hoisted)
  output : q = replaceFunction converted fi resultFunction
  /-- The slot before `bsm::resume_known_starts` (which runs first) and its result. -/
  read : p.functions.val[fi.val]? = some original
  resume : opt.bsm.resume_known_starts original = ok (resumeCount, resumed)

theorem row_of_run {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    {stats finalStats : opt.OptStats}
    (run : opt.tco_one p facts fi stats = ok (q, next, finalStats)) :
    Nonempty (Row p q fi facts next) := by
  unfold opt.tco_one at run
  obtain ⟨⟨original, _⟩, readResume, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨resumeCount, resumed⟩, resume, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨read, rfl⟩ := function_writeback readResume
  obtain ⟨⟨tails, converted, tailFacts⟩, tco, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨beforeHoist, _⟩, readHoist, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨starts, hoisted, afterHoistFacts⟩, hoist, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨selected, rfl⟩ := function_writeback readHoist
  change (if 0#u32 < starts then _ else _) = ok (q, next, finalStats) at run
  split at run
  · rename_i changed
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨afterHoist, _⟩, readAfter, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨lookedUp, rfl⟩ := function_writeback (p := replaceFunction converted fi hoisted) readAfter
    have stored : (replaceFunction converted fi hoisted).functions.val[fi.val]? = some hoisted := by
      simp only [replaceFunction, alloc.vec.Vec.set_val_eq,
        List.getElem?_set_self (List.getElem?_eq_some_iff.mp selected).1]
    have same := Option.some.inj (lookedUp.symm.trans stored)
    subst afterHoist
    obtain ⟨⟨cleaned, _⟩, cleanup, saved⟩ := (bind_eq_ok _ _ _).mp run
    cases ok_injective saved
    refine ⟨⟨converted, tailFacts, beforeHoist, hoisted, cleaned, tails, starts, original, resumed,
      resumeCount, tco, selected, hoist, .inl ⟨changed, _, _, cleanup⟩, ?_, read, resume⟩⟩
    unfold replaceFunction
    congr 1
    apply alloc.vec.Vec.ext
    simp [alloc.vec.Vec.set_val_eq, List.set_set]
  · rename_i unchanged
    cases ok_injective run
    exact ⟨⟨converted, tailFacts, beforeHoist, hoisted, hoisted, tails, starts, original, resumed,
      resumeCount, tco, selected, hoist, .inr ⟨unchanged, rfl⟩, rfl, read, resume⟩⟩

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

/-- The actual inline sweep succeeded without incrementing its acceptance
counter. The input key vector may contain any number of declined keys. -/
def CheckedKeys (run : opt.OptRun) : Prop :=
  ∀ {out}, opt.opt_inline run = ok out → out.st.inlined = run.st.inlined

theorem CheckedKeys.of_empty {run : opt.OptRun} (empty : run.keys.val = []) :
    CheckedKeys run :=
  fun ran => congrArg (fun out => out.st.inlined) (inline_unchanged empty ran)

/-- Check the counter directly when the successful driver result is available. -/
theorem CheckedKeys.of_count {run out : opt.OptRun} (executed : opt.opt_inline run = ok out)
    (count : out.st.inlined = run.st.inlined) : CheckedKeys run := by
  intro observed actual
  have same : observed = out := ok_injective (actual.symm.trans executed)
  exact same.symm ▸ count

private abbrev InlineRows :=
  ssa.SsaProgram × opt.facts.Facts × opt.OptStats × alloc.vec.Vec U32 ×
    opt.util.BitSet × alloc.vec.Vec opt.inline.InlineKey × alloc.vec.Vec opt.dualabi.Spec ×
    opt.util.BitSet × Bool × Bool

private def inlineRowsRun : InlineRows → opt.OptRun
  | (program, facts, stats, origin, bad, keys, specs, excluded, fallback, empty) =>
    ⟨program, facts, stats, origin, bad, keys, specs, excluded, fallback, empty⟩

private def InlineCount (start out : opt.OptRun) : Prop :=
  start.st.inlined.val ≤ out.st.inlined.val ∧
    (out.st.inlined.val = start.st.inlined.val → out = start)

private theorem inline_loop_count {start : opt.OptRun} {i : Usize} {rows : InlineRows}
    (executed : opt.opt_inline_loop start i = ok rows) :
    InlineCount start (inlineRowsRun rows) := by
  unfold opt.opt_inline_loop at executed
  refine loop_partial _ (fun (current, _) => InlineCount start current)
    (fun rows => InlineCount start (inlineRowsRun rows)) ?_ _ ⟨Nat.le_refl _, fun _ => rfl⟩ _ executed
  rintro ⟨current, index⟩ ⟨monotone, unchanged⟩
  constructor
  · intro result stop
    simp only [opt.opt_inline_loop.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases ok_injective stop
      cases current
      exact ⟨monotone, unchanged⟩
  · rintro ⟨updated, nextIndex⟩ advance
    simp only [opt.opt_inline_loop.body] at advance
    split at advance
    · obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨⟨accepted, program, facts⟩, edit, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases accepted
      · change Std.bind (ok current.st) _ = _ at advance
        rw [bind_ok] at advance
        obtain ⟨_, _, saved⟩ := (bind_eq_ok _ _ _).mp advance
        cases ok_injective saved
        obtain ⟨rfl, rfl⟩ := Pipeline.inline_declined edit
        cases current
        exact ⟨monotone, unchanged⟩
      · obtain ⟨_, counted, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨_, _, saved⟩ := (bind_eq_ok _ _ _).mp advance
        cases ok_injective saved
        obtain ⟨count, incremented, setCount⟩ := (bind_eq_ok _ _ _).mp counted
        cases ok_injective setCount
        have step := UScalar.add_equiv current.st.inlined 1#u32
        rw [incremented] at step
        have increased : count.val = current.st.inlined.val + 1 := step.2.1
        have strict : start.st.inlined.val < count.val := by omega
        exact ⟨Nat.le_of_lt strict, fun same => (Nat.ne_of_gt strict same).elim⟩
    · cases ok_injective advance

/-- On a successful run each accepted site strictly raises the counter.
If the final counter is unchanged, every step preserved the entire run. -/
theorem inline_unchanged_of_checked {run out : opt.OptRun} (checked : CheckedKeys run)
    (executed : opt.opt_inline run = ok out) : out = run := by
  have count := congrArg UScalar.val (checked executed)
  unfold opt.opt_inline at executed
  obtain ⟨_, _, executed⟩ := (bind_eq_ok _ _ _).mp executed
  split at executed
  · exact (ok_injective executed).symm
  · obtain ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, scan, saved⟩ := (bind_eq_ok _ _ _).mp executed
    cases ok_injective saved
    exact (inline_loop_count scan).2 count

/-- Each key can be checked on the initial state when the site pass declines it. -/
theorem CheckedKeys.of_declined {run : opt.OptRun}
    (declined : ∀ key ∈ run.keys.val, opt.inline.inline_site run.p run.fx key =
      ok (false, run.p, run.fx)) :
    CheckedKeys run := by
  intro out executed
  unfold opt.opt_inline at executed
  obtain ⟨_, _, executed⟩ := (bind_eq_ok _ _ _).mp executed
  split at executed
  · cases ok_injective executed
    rfl
  · obtain ⟨⟨program, facts, stats, origin, bad, keys, specs, excluded, fallback, empty⟩,
      scan, saved⟩ := (bind_eq_ok _ _ _).mp executed
    cases ok_injective saved
    unfold opt.opt_inline_loop at scan
    have same : inlineRowsRun (program, facts, stats, origin, bad, keys, specs, excluded, fallback, empty) =
        run := by
      refine loop_partial _ (fun (current, _) => current = run)
        (fun rows => inlineRowsRun rows = run) ?_ _ rfl _ scan
      rintro ⟨current, i⟩ rfl
      constructor
      · intro result stop
        simp only [opt.opt_inline_loop.body] at stop
        split at stop
        · simp [bind_eq_ok] at stop
        · cases ok_injective stop
          cases current
          rfl
      · rintro ⟨updated, nextIndex⟩ advance
        simp only [opt.opt_inline_loop.body] at advance
        split at advance
        · obtain ⟨key, read, advance⟩ := (bind_eq_ok _ _ _).mp advance
          obtain ⟨_, keyAt⟩ := vidx_ok _ _ _ read
          have decline := declined key (keyAt ▸ List.getElem_mem _)
          rw [decline, bind_ok] at advance
          change Std.bind (ok current.st) _ = _ at advance
          rw [bind_ok] at advance
          obtain ⟨_, _, next⟩ := (bind_eq_ok _ _ _).mp advance
          cases ok_injective next
          cases current
          rfl
        · cases ok_injective advance
    exact congrArg (fun out => out.st.inlined) same

/-- Missing calls are declined before either function is read for rewriting. -/
theorem CheckedKeys.of_missing_calls {run : opt.OptRun}
    (missing : ∀ key ∈ run.keys.val, opt.inline.find_call run.p key = ok none) :
    CheckedKeys run :=
  CheckedKeys.of_declined fun key member => by
    simp only [opt.inline.inline_site, lift, bind_ok, missing key member]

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

/-- The exact program that enters the TCO sweep, including a skipped invocation. -/
def ReachedTco (initial start : opt.OptRun) : Prop :=
  (opt.skip initial = ok true ∧ start = initial) ∨
    (opt.skip initial = ok false ∧ opt.opt_inline initial = ok start)

/-- The TCO sweep starts with the actual result of the inline driver.
The final driver epilogue only refreshes optimizer facts. -/
theorem recorded_history_of_run {initial out : opt.OptRun}
    (run : opt.opt_inline_tco initial = ok out) :
    ∃ start last i, ReachedTco initial start ∧ History start last i ∧ last.p = out.p := by
  unfold opt.opt_inline_tco at run
  obtain ⟨skipped, checked, run⟩ := (bind_eq_ok _ _ _).mp run
  cases skipped
  · simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨inlined, inlineRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, sweep, done⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨i, history⟩ := loop_history sweep
    exact ⟨inlined, _, i, .inr ⟨checked, inlineRun⟩, history, (Pipeline.tco_done_preserves_program done).symm⟩
  · simp only [ite_true] at run
    cases ok_injective run
    exact ⟨initial, initial, 0#usize, .inl ⟨checked, rfl⟩, .start, rfl⟩

/-- The legacy history starts at the pre-inline run when the recorded inline
phase accepts no edits. -/
theorem history_of_run {initial out : opt.OptRun} (keys : CheckedKeys initial)
    (run : opt.opt_inline_tco initial = ok out) :
    ∃ last i, History initial last i ∧ last.p = out.p := by
  obtain ⟨start, last, i, entered, history, same⟩ := recorded_history_of_run run
  have unchanged : start = initial := by
    rcases entered with ⟨_, same⟩ | ⟨_, finished⟩
    · exact same
    · exact inline_unchanged_of_checked keys finished
  exact ⟨last, i, unchanged ▸ history, same⟩

end BeamcProofs.Opt.Extracted.InlineTco
