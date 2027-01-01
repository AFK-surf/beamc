import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.BeamToSsa.LiftStopSites

/-! # The two machines at a `receive` that waits

`wait` (25) and `wait_timeout` (26) are one source step (`waitTimeout`). The target reads and checks the timeout
first, then runs `recvWait`, which takes the jump of the next row itself when a message arrives (`execWait`).

* `WaitPair`: the source stands on its `wait`, the target on its `recvWait`. A suspension leaves such a pair again,
  and no placement of the bytecode instruction is there.
* `Answer`: what one step of the target answers to one step of the source; `WaitPair.answer` for a pair that waits,
  `raise_answer` for a timeout that is none.
* `blocked_waits`: the source suspends at these two instructions only.
-/

namespace BeamcProofs.Top.LiftReceiveWait

open BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Opt.Extracted.ProgramSimulation (Steps)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)

open private advance_jump steps_of_segment from BeamcProofs.Sim.BeamToSsa.LiftMixed
open private RunsWithoutBlocking prepend_without_blocking raise_without_blocking return_without_blocking
  from BeamcProofs.Sim.BeamToSsa.LiftStopSites

set_option maxHeartbeats 1000000

variable {World : Type} {runtime : Runtime World} {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program}
  {core : ssa.SsaProgram} [ProgOf core] {s t r : State World}

/-! ## One wait -/

theorem wait_zero {value : FullVal} {resume : Nat} (valid : timeoutValue runtime value = some (some 0)) :
    waitTimeout runtime s resume value =
      .next [] { s.advance with process := { s.process with mailbox := s.process.mailbox.reset } } := by
  unfold waitTimeout
  rw [valid]
  rfl

theorem wait_arrived {value : FullVal} {resume : Nat} {duration : Option Nat} {p : Process World}
    (valid : timeoutValue runtime value = some duration) (nonzero : duration ≠ some 0)
    (waited : runtime.waitIn s.process duration = .arrived p) :
    waitTimeout runtime s resume value = (jump runtime { s with process := p } resume).prepend [.evYield] := by
  simp only [waitTimeout, valid, if_neg nonzero, waited]

theorem wait_expired {value : FullVal} {resume : Nat} {duration : Option Nat} {p : Process World}
    (valid : timeoutValue runtime value = some duration) (nonzero : duration ≠ some 0)
    (waited : runtime.waitIn s.process duration = .timedOut p) :
    waitTimeout runtime s resume value = .next [.evYield] { s.advance with process := p } := by
  simp only [waitTimeout, valid, if_neg nonzero, waited]

theorem wait_blocked {value : FullVal} {resume : Nat} {duration : Option Nat} {p : Process World}
    (valid : timeoutValue runtime value = some duration) (nonzero : duration ≠ some 0)
    (waited : runtime.waitIn s.process duration = .blocked p) :
    waitTimeout runtime s resume value = .blocked [.evYield] { s with process := p } := by
  simp only [waitTimeout, valid, if_neg nonzero, waited]

theorem jump_next (u : State World) (pc : Nat) (later : u.frame.point.pc < pc) :
    jump runtime u pc = .next [] (u.atPc pc) := by
  unfold jump
  rw [if_neg (by omega)]

/-! ## `recvWait` -/

theorem exec_zero {value : FullVal} {pc : Nat} (valid : timeoutValue runtime value = some (some 0)) :
    LiftSsaExt.execWait runtime program r value (some pc) = .next []
      (State.atPc { r.advance with process := { r.process with mailbox := r.process.mailbox.reset } } pc) := by
  unfold LiftSsaExt.execWait LiftSsaExt.waitExpires
  rw [wait_zero valid, valid]
  rfl

theorem exec_expired {value : FullVal} {pc ticks : Nat} {p : Process World}
    (valid : timeoutValue runtime value = some (some ticks)) (nonzero : some ticks ≠ some 0)
    (waited : runtime.waitIn r.process (some ticks) = .timedOut p) :
    LiftSsaExt.execWait runtime program r value (some pc) =
      .next [.evYield] (State.atPc { r.advance with process := p } pc) := by
  have positive : ticks ≠ 0 := fun h => nonzero (by rw [h])
  have expires : LiftSsaExt.waitExpires runtime r value = true := by
    unfold LiftSsaExt.waitExpires
    rw [valid]
    dsimp only
    rw [if_neg positive, waited]
  unfold LiftSsaExt.execWait
  rw [wait_expired valid nonzero waited]
  dsimp only
  rw [valid, expires]
  rfl

theorem exec_blocked {value : FullVal} {timedOut : Option Nat} {duration : Option Nat} {p : Process World}
    (valid : timeoutValue runtime value = some duration) (nonzero : duration ≠ some 0)
    (waited : runtime.waitIn r.process duration = .blocked p) :
    LiftSsaExt.execWait runtime program r value timedOut = .blocked [.evYield] { r with process := p } := by
  unfold LiftSsaExt.execWait
  rw [wait_blocked valid nonzero waited]

/-- When messages arrive, `recvWait` runs the jump of the next row too. -/
theorem exec_arrived {value : FullVal} {timedOut duration : Option Nat} {p : Process World}
    {edge : FullSsa.Edge} {writes : List (Nat × FullVal)}
    (valid : timeoutValue runtime value = some duration) (nonzero : duration ≠ some 0)
    (waited : runtime.waitIn r.process duration = .arrived p)
    (jumpAt : program.fetch r.advance.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) edge edge))))
    (arguments : edge.arguments.mapM (fun (slot, value) => (value.read r.frame.regs).map (slot, ·)) = some writes) :
    LiftSsaExt.execWait runtime program r value timedOut =
      (jump runtime (State.withRegs { r.advance with process := p }
        (writes.foldl (fun rs (slot, value) => rs.write slot value) r.frame.regs)) edge.target).prepend
        [.evYield] := by
  let next : State World := { r.advance with process := p }
  have waits : waitTimeout runtime r r.advance.frame.point.pc value = .next [.evYield] next := by
    rw [wait_arrived valid nonzero waited]
    exact congrArg (TracedStep.prepend [.evYield]) (jump_next (runtime := runtime)
      { r with process := p }
      (r.frame.point.pc + 1) (Nat.lt_succ_self r.frame.point.pc))
  have stays : LiftSsaExt.waitExpires runtime r value = false := by
    unfold LiftSsaExt.waitExpires
    rw [valid]
    cases duration with
    | none => rfl
    | some ticks =>
      dsimp only
      rw [if_neg (fun h => nonzero (by rw [h])), waited]
  have moved : FullSsa.execEdge runtime next edge = jump runtime
      (next.withRegs (writes.foldl (fun rs (slot, value) => rs.write slot value) r.frame.regs)) edge.target := by
    unfold FullSsa.execEdge
    rw [show next.frame.regs = r.frame.regs from rfl, arguments]
  unfold LiftSsaExt.execWait
  rw [waits]
  dsimp only
  rw [valid, stays, show next.frame.point = r.advance.frame.point from rfl, jumpAt]
  exact congrArg (TracedStep.prepend [.evYield]) moved

/-! ## The pair that waits -/

/-- **The source on its `wait`, the target on its `recvWait`.** Neither step depends on more of the process than it
reads, so the two instructions are given for every process; a suspension changes the process only. -/
inductive WaitPair (runtime : Runtime World) (source : LiftGuard.SourceProgram) (program : LiftSsaExt.Program)
    (core : ssa.SsaProgram) [ProgOf core] (s r : State World) : Prop
  | intro {value : FullVal} {duration timedOut : Option Nat} {resume count : Nat} {edge : FullSsa.Edge}
      {writes : List (Nat × FullVal)} {landing : Frame}
      (sourceRuns : ∀ p : Process World, LiftGuard.sourceStep runtime source { s with process := p } =
        waitTimeout runtime { s with process := p } resume value)
      (targetRuns : ∀ q : Process World, LiftSsaExt.step runtime program { r with process := q } =
        LiftSsaExt.execWait runtime program { r with process := q } value timedOut)
      (valid : timeoutValue runtime value = some duration)
      (jumpAt : program.fetch r.advance.frame.point =
        some (.reference (.control (.condBr (.constant (.bool true)) edge edge))))
      (arguments : edge.arguments.mapM (fun (slot, value) => (value.read r.frame.regs).map (slot, ·)) = some writes)
      (path : LandingPrefixAt program
        { r.frame with
          point := { r.frame.point with pc := edge.target }
          regs := writes.foldl (fun rs (slot, value) => rs.write slot value) r.frame.regs } landing count)
      (arrives : PendingBlockLabel core (s.atPc resume).frame landing)
      (expires : duration ≠ none → ∃ pc after n, timedOut = some pc ∧
        LandingPrefixAt program (r.atPc pc).frame after n ∧ FrameSite core s.advance.frame after)
      (saved : List.Forall₂ (SavedFramesAgree core program) s.stack r.stack)
      (process : { s.process with reds := 0 } = { r.process with reds := 0 })
      (atWait : program.fetch r.frame.point = some .recvWaitForever ∨
        ∃ v to_, program.fetch r.frame.point = some (.recvWait v to_)) :
      WaitPair runtime source program core s r

/-- **What the target's next step answers to the source's.** -/
structure Answer (runtime : Runtime World) (source : LiftGuard.SourceProgram) (program : LiftSsaExt.Program)
    (core : ssa.SsaProgram) [ProgOf core] (s r : State World) : Prop where
  /-- A step goes on to a pair that agrees. -/
  next : ∀ events s', LiftGuard.sourceStep runtime source s = .next events s' →
    ∃ raw t', Steps (LiftSsaExt.step runtime program) r raw t' ∧
      eraseInternalEvents events = eraseInternalEvents raw ∧
      EmissionSpan (LiftSsaExt.step runtime program) r raw t' ∧ StatesAgree core program s' t'
  /-- An end is the same end. -/
  done : ∀ events final, LiftGuard.sourceStep runtime source s = .done events final →
    LiftSsaExt.step runtime program r = .done events final
  /-- A suspension suspends both, and they wait. -/
  blocked : ∀ events w, LiftGuard.sourceStep runtime source s = .blocked events w →
    ∃ w', LiftSsaExt.step runtime program r = .blocked events w' ∧ WaitPair runtime source program core w w'
  unstuck : LiftGuard.sourceStep runtime source s ≠ .stuck

/-- One step of the target and the landing path after it. -/
theorem landed {u : State World} {raw : Trace} {landing : Frame} {count : Nat}
    (first : LiftSsaExt.step runtime program r = .next raw u)
    (path : LandingPrefixAt program u.frame landing count) :
    ∃ tail t', Steps (LiftSsaExt.step runtime program) r (raw ++ tail) t' ∧ eraseInternalEvents tail = [] ∧
      EmissionSpan (LiftSsaExt.step runtime program) r (raw ++ tail) t' ∧ t'.frame = landing ∧
      t'.stack = u.stack ∧ ({ t'.process with reds := 0 } : Process World) = { u.process with reds := 0 } := by
  obtain ⟨tail, t', ran, silent, frame, stack, process⟩ := path.run runtime u rfl
  have rest := steps_of_segment ran
  exact ⟨tail, t', .next first rest, silent, .emit first rest silent, frame, stack, by rw [process]⟩

/-- The answer of a pair whose source step goes on. -/
theorem answer_next {events : Trace} {s' : State World}
    (ran : LiftGuard.sourceStep runtime source s = .next events s')
    (found : ∃ raw t', Steps (LiftSsaExt.step runtime program) r raw t' ∧
      eraseInternalEvents events = eraseInternalEvents raw ∧
      EmissionSpan (LiftSsaExt.step runtime program) r raw t' ∧ StatesAgree core program s' t') :
    Answer runtime source program core s r where
  next := fun _ _ other => by
    obtain ⟨rfl, rfl⟩ := TracedStep.next.inj (ran.symm.trans other)
    exact found
  done := fun _ _ other => by rw [ran] at other; cases other
  blocked := fun _ _ other => by rw [ran] at other; cases other
  unstuck := by rw [ran]; intro other; cases other

/-- **A pair that waits answers alike**: it goes on to the label when messages arrive, past the instruction when the
time is up, and waits again otherwise. -/
theorem WaitPair.answer (pair : WaitPair runtime source program core s r) :
    Answer runtime source program core s r := by
  obtain @⟨value, duration, timedOut, resume, count, edge, writes, landing, sourceRuns, targetRuns, valid, jumpAt,
    arguments, path, arrives, expires, saved, process, atWait⟩ := pair
  have sourceStep : LiftGuard.sourceStep runtime source s = waitTimeout runtime s resume value :=
    sourceRuns s.process
  have targetStep : LiftSsaExt.step runtime program r = LiftSsaExt.execWait runtime program r value timedOut :=
    targetRuns r.process
  -- the two processes differ in the reductions left, which a poll does not read
  have boxes : r.process.mailbox = s.process.mailbox := (congrArg Process.mailbox process).symm
  have waitedR (result : WaitResult World) (waited : runtime.waitIn s.process duration = result) :
      runtime.waitIn r.process duration = result.map fun p => { p with reds := r.process.reds } :=
    (congrArg (fun p => runtime.waitIn p duration)
      (congrArg (fun p : Process World => { p with reds := r.process.reds }) process).symm).trans
      ((Runtime.waitIn_setReds runtime s.process r.process.reds duration).trans
        (congrArg (WaitResult.map fun p : Process World => { p with reds := r.process.reds }) waited))
  -- the step past the instruction
  have passes {events : Trace} {p q : Process World} {pc : Nat} {after : Frame} {n : Nat}
      (ran : LiftGuard.sourceStep runtime source s = .next events { s.advance with process := p })
      (runs : LiftSsaExt.step runtime program r = .next events (State.atPc { r.advance with process := q } pc))
      (landsAt : LandingPrefixAt program (r.atPc pc).frame after n) (placed : FrameSite core s.advance.frame after)
      (equal : ({ p with reds := 0 } : Process World) = { q with reds := 0 }) :
      Answer runtime source program core s r := by
    obtain ⟨tail, t', steps, silent, span, frame, stack, left⟩ := landed runs landsAt
    refine answer_next ran ⟨_, t', steps, ?_, span, ⟨.inl ?_, ?_, ?_⟩⟩
    · rw [eraseInternalEvents_append, silent, List.append_nil]
    · rw [frame]; exact placed
    · rw [stack]; exact saved
    · exact equal.trans left.symm
  by_cases zero : duration = some 0
  · subst zero
    obtain ⟨pc, after, n, rfl, landsAt, placed⟩ := expires (by simp)
    refine passes (sourceStep.trans (wait_zero valid)) (targetStep.trans (exec_zero valid)) landsAt placed ?_
    rw [boxes]
    exact congrArg (fun p : Process World => { p with mailbox := s.process.mailbox.reset }) process
  · cases waited : runtime.waitIn s.process duration with
    | blocked p =>
      have ran := sourceStep.trans (wait_blocked valid zero waited)
      refine ⟨fun _ _ other => ?_, fun _ _ other => ?_, fun events w other => ?_, ?_⟩
      · rw [ran] at other; cases other
      · rw [ran] at other; cases other
      · obtain ⟨rfl, rfl⟩ := TracedStep.blocked.inj (ran.symm.trans other)
        exact ⟨_, targetStep.trans (exec_blocked valid zero (waitedR _ waited)),
          .intro sourceRuns targetRuns valid jumpAt arguments path arrives expires saved rfl atWait⟩
      · rw [ran]; intro other; cases other
    | timedOut p =>
      cases duration with
      | none => exact absurd waited Runtime.waitIn_forever
      | some ticks =>
        obtain ⟨pc, after, n, rfl, landsAt, placed⟩ := expires (by simp)
        exact passes (sourceStep.trans (wait_expired valid zero waited))
          (targetStep.trans (exec_expired valid zero (waitedR _ waited))) landsAt placed rfl
    | arrived p =>
      let q : Process World := { p with reds := r.process.reds }
      obtain ⟨left, s', jumpedS, silentS, frameS, stackS, processS⟩ := advance_jump runtime
        { s with process := p } resume
      obtain ⟨right, u, jumpedT, silentT, frameT, stackT, processT⟩ := advance_jump runtime
        (State.withRegs { r.advance with process := q }
          (writes.foldl (fun rs (slot, value) => rs.write slot value) r.frame.regs)) edge.target
      have ran : LiftGuard.sourceStep runtime source s = .next ([.evYield] ++ left) s' := by
        rw [sourceStep, wait_arrived valid zero waited, jumpedS]
        rfl
      have runs : LiftSsaExt.step runtime program r = .next ([.evYield] ++ right) u := by
        rw [targetStep, exec_arrived (p := q) valid zero (waitedR _ waited) jumpAt arguments, jumpedT]
        rfl
      obtain ⟨tail, t', steps, silent, span, frame, stack, kept⟩ := landed runs (by rw [frameT]; exact path)
      refine answer_next ran ⟨_, t', steps, ?_, span, ⟨.inr (.inr (.inl ?_)), ?_, ?_⟩⟩
      · simp only [eraseInternalEvents_append, silentS, silentT, silent, List.append_nil]
      · rw [frameS, frame]; exact arrives
      · rw [stackS, stack, stackT]; exact saved
      · exact (congrArg (fun p : Process World => { p with reds := 0 }) processS).trans
          (kept.trans (congrArg (fun p : Process World => { p with reds := 0 }) processT)).symm

/-! ## A timeout that is none -/

/-- A raise goes on at a handler or ends the run. -/
def Raised : TracedStep (State World) → Prop
  | .next _ _ | .done _ _ => True
  | _ => False

theorem raise_raised (p : Process World) (e : Exception) (f : Frame) (stack : List Continuation) :
    Raised (unwind p e f stack) := by
  induction stack generalizing f with
  | nil =>
    rw [unwind.eq_def]
    cases empty : f.handlers <;> simp only [empty, Raised]
  | cons c rest ih =>
    rw [unwind.eq_def]
    cases empty : f.handlers with
    | nil =>
      simp only [empty]
      cases hc : c.callHandler with
      | none => simpa only [hc] using ih c.frame
      | some _ => simp only [Raised]
    | cons => simp only [empty, Raised]

/-- **Both sides raise the same exception**, each with its process already changed: out of the frame without a
handler, at the paired handler with one. -/
theorem raise_answer {p q : Process World} {exc : Exception}
    (raised : LiftGuard.sourceStep runtime source s = State.raise { s with process := p } exc)
    (target : (s.frame.handlers = [] ∧
        LiftSsaExt.step runtime program r = State.raise { r with process := q } exc) ∨
      ∃ (handler : Handler) (outer : List Handler) (edge : LiftSsaExt.ExceptionTarget),
        s.frame.handlers = handler :: outer ∧
        HandlersMeet core program handler outer edge.handler s.frame r.frame ∧
        LiftSsaExt.step runtime program r =
          LiftSsaExt.exceptionEdge runtime { r with process := q } edge.pc edge.handler exc)
    (clear : r.frame.handlers = []) (saved : List.Forall₂ (SavedFramesAgree core program) s.stack r.stack)
    (process : { p with reds := 0 } = { q with reds := 0 }) : Answer runtime source program core s r := by
  rcases target with ⟨sourceClear, runs⟩ | ⟨handler, outer, edge, active, meet, runs⟩
  · have ends := raise_raised p exc s.frame s.stack
    cases ran : unwind p exc s.frame s.stack with
    | next events s' =>
      obtain ⟨t', targetRan, landing, rest, left, right⟩ :=
        paired_saved_unwind saved p q exc s.frame r.frame sourceClear clear ran
      have fired : LiftSsaExt.step runtime program r = .next events t' := runs.trans targetRan
      refine answer_next (raised.trans ran) ⟨events, t', ?_, rfl, .single fired, ⟨.inr (.inl landing), rest, ?_⟩⟩
      · simpa only [List.append_nil] using Steps.next fired (.refl _)
      · rw [left, right]; exact process
    | done events final =>
      have finishes : LiftSsaExt.step runtime program r = .done events final :=
        runs.trans (paired_saved_exit saved p q exc s.frame r.frame sourceClear clear ran)
      have here : LiftGuard.sourceStep runtime source s = .done events final := raised.trans ran
      refine ⟨fun _ _ other => ?_, fun _ _ other => ?_, fun _ _ other => ?_, ?_⟩
      · rw [here] at other; cases other
      · obtain ⟨rfl, rfl⟩ := TracedStep.done.inj (here.symm.trans other)
        exact finishes
      · rw [here] at other; cases other
      · rw [here]; intro other; cases other
    | blocked => rw [ran] at ends; exact False.elim ends
    | stuck => rw [ran] at ends; exact False.elim ends
  · have here : LiftGuard.sourceStep runtime source s =
        .next [] ⟨LiftSsaExt.handlerLanding s.frame handler outer exc, s.stack, p⟩ := by
      rw [raised, State.raise, unwind.eq_def]
      simp only [active]
      rfl
    let u : State World := State.atPc { r with process := q } edge.pc
    let t' : State World := { u with frame := { u.frame with caught := some (edge.handler, exc) } }
    have fired : LiftSsaExt.step runtime program r = .next [] t' := runs
    have landing : CaughtLanding core program (LiftSsaExt.handlerLanding s.frame handler outer exc) t'.frame := by
      refine ⟨⟨handler, edge.handler, exc, rfl, rfl, meet.1, .inl rfl, rfl, clear⟩,
        fun beam ssa _ _ sourceCaught targetCaught => ?_⟩
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj sourceCaught)
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj targetCaught)
      exact meet.2.of_same rfl rfl rfl rfl
    refine answer_next here ⟨[], t', ?_, rfl, .single fired, ⟨.inr (.inl landing), saved, process⟩⟩
    simpa only [List.append_nil] using Steps.next fired (.refl _)

/-! ## Where the source suspends -/

private theorem runs_of_ne {run : TracedStep (State World)}
    (never : ∀ events next, run ≠ .blocked events next) : RunsWithoutBlocking run := by
  cases run <;> first | trivial | exact absurd rfl (never _ _)

private theorem jump_runs (u : State World) (pc : Nat) : RunsWithoutBlocking (jump runtime u pc) := by
  unfold jump
  split <;> trivial

/-- **The source suspends at a `wait` or a `wait_timeout` only.** -/
theorem blocked_waits {events : Trace} {w : State World}
    (suspends : LiftGuard.sourceStep runtime source s = .blocked events w) :
    ∃ i, source.fetch s.frame.point = some (.reference i) ∧
      ((∃ pc, i = .wait pc) ∨ ∃ pc arg, i = .waitTimeout pc arg) := by
  have never (runs : RunsWithoutBlocking (LiftGuard.sourceStep runtime source s)) : False := by
    rw [suspends] at runs
    exact runs
  have calls (exports : Exports) (funs : FunEntries) (m f : Nat) (modVal funVal callee : FullVal)
      (args : List FullVal) (mode : CallMode) (tr : Trace) (x : State World) :=
    LiftReverse.StopSite.calls_never_suspend runtime exports funs s m f modVal funVal callee args mode tr x
  have closure (fn : FullBeam.Src) (args : List FullBeam.Src) (mode : CallMode) :
      RunsWithoutBlocking (FullBeam.exec runtime source.tables s (.callFun fn args mode)) := by
    simp only [FullBeam.exec]
    split
    · exact runs_of_ne fun _ _ => (calls _ _ 0 0 .nil .nil _ _ _ _ _).2.2
    · trivial
  have popped (slot : Nat) (kind : HandlerKind) : RunsWithoutBlocking (popHandler s slot kind) := by
    unfold popHandler
    split
    · split <;> trivial
    · trivial
  cases fetched : source.fetch s.frame.point with
  | none => exact (never (by rw [LiftReverse.StopSite.InvalidSource.stuck (.missing fetched)]; trivial)).elim
  | some instruction =>
    cases instruction with
    | missingClosure =>
      exact (never (by rw [LiftGuard.source_fetch_missingClosure runtime source s fetched]; trivial)).elim
    | guard guard =>
      refine (never ?_).elim
      rw [LiftGuard.source_fetch_guard runtime source s fetched]
      unfold LiftGuard.SourceGuard.step
      split
      · trivial
      · split
        · split
          · trivial
          · exact jump_runs _ _
        · trivial
    | data data =>
      refine (never ?_).elim
      rw [LiftGuard.source_fetch_data runtime source s fetched]
      unfold LiftGuard.SourceData.step
      split <;> trivial
    | select select =>
      refine (never ?_).elim
      rw [LiftGuard.source_fetch_select runtime source s fetched]
      unfold LiftGuard.SourceSelect.step
      split
      · exact jump_runs _ _
      · trivial
    | raise op =>
      refine (never ?_).elim
      rw [LiftGuard.source_fetch_raise runtime source s fetched]
      unfold LiftGuard.SourceRaise.step
      split
      · exact raise_without_blocking _ _ _ _
      · trivial
    | trim op =>
      exact (never (by rw [LiftGuard.source_fetch_trim runtime source s fetched]; trivial)).elim
    | tailClosure fn args =>
      refine (never ?_).elim
      rw [LiftGuard.source_fetch_tailClosure runtime source s fetched]
      exact closure _ _ _
    | reference i =>
      rw [LiftGuard.source_fetch_reference runtime source s fetched] at never
      cases i with
      | wait pc => exact ⟨_, rfl, .inl ⟨pc, rfl⟩⟩
      | waitTimeout pc arg => exact ⟨_, rfl, .inr ⟨pc, arg, rfl⟩⟩
      | exec op args dsts fail =>
        refine (never ?_).elim
        simp only [FullBeam.exec]
        split
        · trivial
        · split
          · trivial
          · split <;> trivial
          · apply prepend_without_blocking
            split
            · exact jump_runs _ _
            · exact raise_without_blocking _ _ _ _
      | jump pc => exact (never (jump_runs _ _)).elim
      | tryEnter => exact (never trivial).elim
      | tryEnd slot => exact (never (popped slot _)).elim
      | tryCase slot =>
        refine (never ?_).elim
        simp only [FullBeam.exec]
        unfold tryCase
        split
        · split <;> trivial
        · trivial
      | tryCaseEnd arg =>
        refine (never ?_).elim
        simp only [FullBeam.exec]
        split
        · exact raise_without_blocking _ _ _ _
        · trivial
      | catchEnter => exact (never trivial).elim
      | catchEnd slot =>
        refine (never ?_).elim
        simp only [FullBeam.exec]
        unfold catchEnd
        split
        · split <;> trivial
        · exact popped _ _
      | raise cls reason stacktrace =>
        refine (never ?_).elim
        simp only [FullBeam.exec]
        split
        · exact raise_without_blocking _ _ _ _
        · trivial
      | callLocal target args mode =>
        refine (never ?_).elim
        simp only [FullBeam.exec]
        split
        · unfold FullMachine.callLocal
          split
          apply prepend_without_blocking
          cases mode <;> trivial
        · trivial
      | callExt m f args mode =>
        refine (never ?_).elim
        simp only [FullBeam.exec]
        split
        · exact runs_of_ne fun _ _ => (calls _ _ _ _ .nil .nil .nil _ _ _ _).1
        · trivial
      | callFun fn args mode => exact (never (closure fn args mode)).elim
      | apply modArg funArg args mode =>
        refine (never ?_).elim
        simp only [FullBeam.exec]
        split
        · exact runs_of_ne fun _ _ => (calls _ _ 0 0 _ _ .nil _ _ _ _).2.1
        · trivial
      | redsCheck cost =>
        refine (never ?_).elim
        simp only [FullBeam.exec]
        trivial
      | ret arg =>
        refine (never ?_).elim
        simp only [FullBeam.exec]
        split
        · exact return_without_blocking _ _
        · trivial
      | nifStart m f args =>
        refine (never ?_).elim
        simp only [FullBeam.exec]
        split
        · split
          · split
            · exact runs_of_ne fun _ _ => (calls _ _ 0 0 _ _ .nil _ _ _ _).2.1
            · trivial
          · trivial
        · trivial

end BeamcProofs.Top.LiftReceiveWait
