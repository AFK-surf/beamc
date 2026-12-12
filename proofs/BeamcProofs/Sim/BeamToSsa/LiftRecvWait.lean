import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.BeamToSsa.LiftMixed

/-! G4 `receive`: `wait` (25) / `wait_timeout` (26) against the fused target wait.

`LiftSsaExt.execWait` runs the wait row and, on a message, the `goto` linked at the next PC in one
target step. `wait_pair` relates it to the source `waitTimeout`: both sides consult the same
deterministic `runtime.wait` on the same world, pid and mailbox (the processes agree up to `reds`). -/

set_option maxHeartbeats 1000000

namespace BeamcProofs.Sim.BeamToSsa.LiftRecv

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.FullPassSound (Segment eraseRuntimeEvents eraseRuntimeEvents_append)
open ProgramSimulation (Steps)
open LiftMixed

variable {World : Type}

open private advance_jump from BeamcProofs.Sim.BeamToSsa.LiftMixed
open private evalIndependent from BeamcProofs.Spec.FullPrim

/-- The resume edge of the `goto` after the wait row, from any state at the next PC whose frame
is the ready frame advanced. -/
theorem resume_edge {runtime : Runtime World} {r q : State World}
    {resumeEdge : FullSsa.Edge} {writes : List (Nat × FullVal)}
    (arguments : resumeEdge.arguments.mapM (fun (slot, v) => (v.read r.frame.regs).map (slot, ·)) = some writes)
    (frame : q.frame = r.advance.frame) :
    ∃ tr q', FullSsa.execEdge runtime q resumeEdge = .next tr q' ∧
      eraseRuntimeEvents tr = [] ∧
      q'.frame = ((r.withRegs (writes.foldl (fun rs (slot, v) => rs.write slot v) r.frame.regs)).atPc
        resumeEdge.target).frame ∧
      q'.stack = q.stack ∧ q'.process = { q.process with reds := q'.process.reds } := by
  have regs : q.frame.regs = r.frame.regs := by rw [frame]; rfl
  unfold FullSsa.execEdge
  rw [regs, arguments]
  simp only
  obtain ⟨tr, q', ran, silent, frameAt, stack, process⟩ :=
    advance_jump runtime (q.withRegs (writes.foldl (fun rs (slot, v) => rs.write slot v) r.frame.regs))
      resumeEdge.target
  refine ⟨tr, q', ran, silent, ?_, stack, process⟩
  rw [frameAt]
  simp only [State.atPc, State.withRegs, frame, State.advance]

/-- A jump to the next PC charges nothing. -/
theorem jump_next (runtime : Runtime World) (q : State World) (pc : Nat) (next : pc = q.frame.point.pc + 1) :
    jump runtime q pc = .next [] (q.atPc pc) := by
  unfold jump
  rw [if_neg (by omega)]

/-- The fused wait resumes through the linked `goto` when the wait row resumes and does not expire. -/
theorem target_resume {runtime : Runtime World} {program : LiftSsaExt.Program} {r next : State World}
    {value : FullVal} {timedOut : Option Nat} {trace : Trace} {resumeEdge : FullSsa.Edge}
    (valid : (timeoutValue runtime value).isSome)
    (ran : waitTimeout runtime r r.advance.frame.point.pc value = .next trace next)
    (frame : next.frame = r.advance.frame)
    (expires : LiftSsaExt.waitExpires runtime r value = false)
    (goto : program.fetch r.advance.frame.point =
        some (.reference (.control (.condBr (.constant (.bool true)) resumeEdge resumeEdge)))) :
    LiftSsaExt.execWait runtime program r value timedOut =
      (FullSsa.execEdge runtime next resumeEdge).prepend trace := by
  have none : (timeoutValue runtime value).isNone = false := by
    cases h : timeoutValue runtime value <;> simp_all
  unfold LiftSsaExt.execWait
  rw [ran]
  simp only [none, expires, Bool.false_eq_true, ite_false]
  rw [show next.frame.point = r.advance.frame.point by rw [frame], goto]

/-- The fused wait moves to the timeout block when the wait expires. -/
theorem target_expire {runtime : Runtime World} {program : LiftSsaExt.Program} {r next : State World}
    {value : FullVal} {timedOut : Option Nat} {trace : Trace}
    (valid : (timeoutValue runtime value).isSome)
    (ran : waitTimeout runtime r r.advance.frame.point.pc value = .next trace next)
    (expires : LiftSsaExt.waitExpires runtime r value = true) :
    LiftSsaExt.execWait runtime program r value timedOut =
      .next trace (next.atPc (timedOut.getD next.frame.point.pc)) := by
  have none : (timeoutValue runtime value).isNone = false := by
    cases h : timeoutValue runtime value <;> simp_all
  unfold LiftSsaExt.execWait
  rw [ran]
  simp only [none, expires, Bool.false_eq_true, ite_false, ite_true]

/-- A (prefixed) jump that continues. -/
theorem jump_inv {runtime : Runtime World} {q s' : State World} {pc : Nat} {t tr : Trace}
    (h : (jump runtime q pc).prepend t = .next tr s') :
    ∃ tr1, tr = t ++ tr1 ∧ eraseRuntimeEvents tr1 = [] ∧ s'.frame = (q.atPc pc).frame ∧
      s'.stack = q.stack ∧ s'.process = { q.process with reds := s'.process.reds } := by
  obtain ⟨tr1, q', ran, silent, frame, stack, process⟩ := advance_jump runtime q pc
  rw [ran] at h
  simp only [TracedStep.prepend, TracedStep.next.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨tr1, rfl, silent, frame, stack, process⟩

/-- **The fused wait against the source `waitTimeout`.** -/
theorem wait_pair {runtime : Runtime World} {program : LiftSsaExt.Program}
    {s r s' : State World} {resume : Nat} {value : FullVal} {timedOut : Option Nat}
    {resumeEdge : FullSsa.Edge} {writes : List (Nat × FullVal)} {tr : Trace}
    (valid : (timeoutValue runtime value).isSome)
    (forever : timedOut = none → timeoutValue runtime value = some none)
    (processes : { s.process with reds := 0 } = { r.process with reds := 0 })
    (goto : program.fetch r.advance.frame.point =
        some (.reference (.control (.condBr (.constant (.bool true)) resumeEdge resumeEdge))))
    (arguments : resumeEdge.arguments.mapM (fun (slot, v) => (v.read r.frame.regs).map (slot, ·)) = some writes)
    (source : waitTimeout runtime s resume value = .next tr s') :
    ∃ tr' r', LiftSsaExt.execWait runtime program r value timedOut = .next tr' r' ∧
      eraseRuntimeEvents tr = eraseRuntimeEvents tr' ∧ s'.stack = s.stack ∧ r'.stack = r.stack ∧
      { s'.process with reds := 0 } = { r'.process with reds := 0 } ∧
      ((s'.frame = (s.atPc resume).frame ∧
          r'.frame = ((r.withRegs (writes.foldl (fun rs (slot, v) => rs.write slot v) r.frame.regs)).atPc
            resumeEdge.target).frame) ∨
        ∃ target, timedOut = some target ∧ s'.frame = s.advance.frame ∧
          r'.frame = (r.advance.atPc target).frame) := by
  obtain ⟨duration, timing⟩ := Option.isSome_iff_exists.mp valid
  obtain ⟨n, rProcess⟩ : ∃ n, r.process = { s.process with reds := n } := ⟨r.process.reds, by
    have h := processes
    generalize s.process = p at h ⊢
    generalize r.process = q at h ⊢
    cases p; cases q
    simp only [Process.mk.injEq] at h
    obtain ⟨rfl, -, rfl, rfl, rfl⟩ := h
    rfl⟩
  unfold waitTimeout at source
  rw [timing] at source
  simp only at source
  by_cases peeked : s.process.mailbox.peek.isSome
  · -- a message is already there: both sides resume
    unfold LiftSsaExt.execWait waitTimeout LiftSsaExt.waitExpires
    rw [timing, rProcess]
    simp only [Option.isNone_some, Bool.false_eq_true, ite_false]
    simp only [peeked, ite_true] at source ⊢
    obtain ⟨tr1, s1, ran1, silent1, frame1, stack1, process1⟩ := advance_jump runtime s resume
    rw [ran1] at source
    cases source
    rw [jump_next runtime r r.advance.frame.point.pc rfl]
    simp only
    rw [if_neg (by split <;> simp)]
    rw [show (r.atPc r.advance.frame.point.pc).frame.point = r.advance.frame.point from rfl, goto]
    simp only
    obtain ⟨tr2, q, ran2, silent2, frame2, stack2, process2⟩ :=
      resume_edge (runtime := runtime) (q := r.atPc r.advance.frame.point.pc) arguments rfl
    rw [ran2]
    refine ⟨[] ++ tr2, q, rfl, by simp [silent1, silent2], stack1, stack2, ?_, .inl ⟨frame1, frame2⟩⟩
    rw [process1, process2]
    simp only [State.atPc, rProcess]
  · simp only [peeked, ite_false, Bool.false_eq_true] at source
    -- the source resumed after messages arrived: the target resumes through the linked `goto`
    have resumed : ∀ {trace : Trace} {next : State World},
        waitTimeout runtime r r.advance.frame.point.pc value = .next trace next →
        next.frame = r.advance.frame → next.stack = r.stack →
        (∃ m, next.process = { s'.process with reds := m }) →
        LiftSsaExt.waitExpires runtime r value = false →
        (∃ tr1, tr = trace ++ tr1 ∧ eraseRuntimeEvents tr1 = []) →
        s'.frame = (s.atPc resume).frame → s'.stack = s.stack →
        ∃ tr' r', LiftSsaExt.execWait runtime program r value timedOut = .next tr' r' ∧
          eraseRuntimeEvents tr = eraseRuntimeEvents tr' ∧ s'.stack = s.stack ∧ r'.stack = r.stack ∧
          { s'.process with reds := 0 } = { r'.process with reds := 0 } ∧
          ((s'.frame = (s.atPc resume).frame ∧
              r'.frame = ((r.withRegs (writes.foldl (fun rs (slot, v) => rs.write slot v) r.frame.regs)).atPc
                resumeEdge.target).frame) ∨
            ∃ target, timedOut = some target ∧ s'.frame = s.advance.frame ∧
              r'.frame = (r.advance.atPc target).frame) := by
      intro trace next ran frame stack ⟨m, process⟩ expires ⟨tr1, traceEq, silent1⟩ sourceFrame sourceStack
      rw [target_resume valid ran frame expires goto]
      obtain ⟨tr2, q, ran2, silent2, frame2, stack2, process2⟩ :=
        resume_edge (runtime := runtime) arguments frame
      rw [ran2]
      refine ⟨trace ++ tr2, q, rfl, by simp [traceEq, eraseRuntimeEvents_append, silent1, silent2],
        sourceStack, by rw [stack2, stack], ?_, .inl ⟨sourceFrame, frame2⟩⟩
      rw [process2, process]
    have expired : ∀ {trace : Trace} {next : State World} {target : Nat},
        timedOut = some target →
        waitTimeout runtime r r.advance.frame.point.pc value = .next trace next →
        next.frame = r.advance.frame → next.stack = r.stack →
        (∃ m, next.process = { s'.process with reds := m }) →
        LiftSsaExt.waitExpires runtime r value = true →
        tr = trace → s'.frame = s.advance.frame → s'.stack = s.stack →
        ∃ tr' r', LiftSsaExt.execWait runtime program r value timedOut = .next tr' r' ∧
          eraseRuntimeEvents tr = eraseRuntimeEvents tr' ∧ s'.stack = s.stack ∧ r'.stack = r.stack ∧
          { s'.process with reds := 0 } = { r'.process with reds := 0 } ∧
          ((s'.frame = (s.atPc resume).frame ∧
              r'.frame = ((r.withRegs (writes.foldl (fun rs (slot, v) => rs.write slot v) r.frame.regs)).atPc
                resumeEdge.target).frame) ∨
            ∃ target, timedOut = some target ∧ s'.frame = s.advance.frame ∧
              r'.frame = (r.advance.atPc target).frame) := by
      intro trace next target linked ran frame stack ⟨m, process⟩ expires traceEq sourceFrame sourceStack
      rw [target_expire valid ran expires, linked]
      refine ⟨trace, _, rfl, by rw [traceEq], sourceStack, stack, ?_,
        .inr ⟨target, rfl, sourceFrame, ?_⟩⟩
      · show { s'.process with reds := 0 } = { next.process with reds := 0 }
        rw [process]
      · simp only [Option.getD_some, State.atPc, frame]
    cases duration with
    | none =>
      -- an infinite wait: no expiry
      simp only [reduceCtorEq, ite_false, Option.isSome_none, Bool.false_eq_true] at source
      split at source
      next messages heq =>
        obtain ⟨tr1, traceEq, silent1, frame1, stack1, process1⟩ := jump_inv source
        refine resumed (next := ?nx1) ?_ ?_ ?_ ⟨n, ?_⟩ ?_ ⟨tr1, traceEq, silent1⟩ frame1 stack1
        swap
        · unfold waitTimeout
          rw [timing, rProcess]
          simp only [peeked, ite_false, Bool.false_eq_true, reduceCtorEq]
          rw [heq]
          simp only
          unfold jump
          rw [if_neg (by simp [State.advance, State.atPc])]
          rfl
        · rfl
        · rfl
        · rw [process1]; rfl
        · unfold LiftSsaExt.waitExpires
          rw [timing]
      next heq => simp at source
      next heq => simp at source
    | some ticks =>
      by_cases zero : ticks = 0
      · subst zero
        simp only [ite_true] at source
        injection source with traceEq stateEq
        cases timedOut with
        | none => have := forever rfl; simp [timing] at this
        | some target =>
          refine expired (next := ?nx2) rfl ?_ ?_ ?_ ⟨n, ?_⟩ ?_ traceEq.symm (by rw [← stateEq]; try rfl) (by rw [← stateEq]; try rfl)
          swap
          · unfold waitTimeout
            rw [timing, rProcess]
            simp only [peeked, ite_false, ite_true, Bool.false_eq_true]
            rfl
          · rfl
          · rfl
          · rw [← stateEq]
            try rfl
          · unfold LiftSsaExt.waitExpires
            rw [timing, rProcess]
            simp [peeked]
      · have notZero : (some ticks = some 0) = False := by simp [zero]
        simp only [notZero, ite_false] at source
        split at source
        next messages heq =>
          obtain ⟨tr1, traceEq, silent1, frame1, stack1, process1⟩ := jump_inv source
          refine resumed (next := ?nx3) ?_ ?_ ?_ ⟨n, ?_⟩ ?_ ⟨tr1, traceEq, silent1⟩ frame1 stack1
          swap
          · unfold waitTimeout
            rw [timing, rProcess]
            simp only [peeked, notZero, ite_false, Bool.false_eq_true]
            rw [heq]
            simp only
            unfold jump
            rw [if_neg (by simp [State.advance, State.atPc])]
            rfl
          · rfl
          · rfl
          · rw [process1]; rfl
          · unfold LiftSsaExt.waitExpires
            rw [timing, rProcess]
            simp only [peeked, zero, ite_false, Bool.false_eq_true]
            rw [heq]
        next heq =>
          simp only [Option.isSome_some, ite_true] at source
          injection source with traceEq stateEq
          cases timedOut with
          | none => have := forever rfl; simp [timing] at this
          | some target =>
            refine expired (next := ?nx4) rfl ?_ ?_ ?_ ⟨n, ?_⟩ ?_ traceEq.symm (by rw [← stateEq]; try rfl)
              (by rw [← stateEq]; try rfl)
            swap
            · unfold waitTimeout
              rw [timing, rProcess]
              simp only [peeked, notZero, ite_false, Bool.false_eq_true]
              rw [heq]
              simp only [Option.isSome_some, ite_true]
              rfl
            · rfl
            · rfl
            · rw [← stateEq]
              try rfl
            · unfold LiftSsaExt.waitExpires
              rw [timing, rProcess]
              simp only [peeked, zero, ite_false, Bool.false_eq_true]
              rw [heq]
        next heq => simp at source

open private steps_of_segment from BeamcProofs.Sim.BeamToSsa.LiftMixed

/-- **The `simulate` arm of `waitStep`** (`wait` 25 / `wait_timeout` 26), stated on its own until
`LiftMixed` unfreezes. The source runs `waitTimeout`; the target runs a silent prefix (the
`CheckTimeout` row of `wait_timeout`), then the fused wait row. On a message the target follows the
linked `goto` and a landing path to the resume label; on expiry it is at the timeout block. -/
theorem wait_step_simulate {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} {program : LiftSsaExt.Program} {s t s' : State World} {tr : Trace}
    {resume : Nat} {value : FullVal} {timedOut : Option Nat} {ready : State World} {events : Trace}
    {waitRow : LiftSsaExt.Block} {resumeEdge : FullSsa.Edge} {writes : List (Nat × FullVal)}
    {landing : Frame} {count : Nat}
    (atSource : (source.fetch s.frame.point = some (.reference (.wait resume)) ∧
        value = .atom runtime.infinityAtom) ∨
      ∃ arg, source.fetch s.frame.point = some (.reference (.waitTimeout resume arg)) ∧
        arg.read s.frame.regs = some value)
    (valid : (timeoutValue runtime value).isSome)
    (setup : LiftBranchTrace.Prefix runtime program t ready events)
    (fetched : program.fetch ready.frame.point = some waitRow)
    (shape : (∃ duration target, waitRow = .recvWait duration target ∧
        duration.read ready.frame.regs = some value ∧ timedOut = some target) ∨
      (waitRow = .recvWaitForever ∧ value = .atom runtime.infinityAtom ∧ timedOut = none))
    (goto : program.fetch ready.advance.frame.point =
        some (.reference (.control (.condBr (.constant (.bool true)) resumeEdge resumeEdge))))
    (arguments : resumeEdge.arguments.mapM (fun (slot, v) => (v.read ready.frame.regs).map (slot, ·)) = some writes)
    (path : LandingPrefixAt program ((ready.withRegs (writes.foldl (fun rs (slot, v) => rs.write slot v)
        ready.frame.regs)).atPc resumeEdge.target).frame landing count)
    (destination : FrameSite core (s.atPc resume).frame landing ∨ PendingBlockLabel core (s.atPc resume).frame landing)
    (expiry : ∀ target, timedOut = some target → FrameSite core s.advance.frame (ready.advance.atPc target).frame)
    (agreement : StatesAgree core program s t)
    (step : LiftGuard.sourceStep runtime source s = .next tr s') :
    ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
      LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' := by
  have sourceRun : LiftGuard.sourceStep runtime source s = waitTimeout runtime s resume value := by
    rcases atSource with ⟨at0, rfl⟩ | ⟨arg, at0, read⟩
    · rw [LiftGuard.source_fetch_reference runtime source s at0]
      rfl
    · rw [LiftGuard.source_fetch_reference runtime source s at0]
      simp only [FullBeam.exec, read]
  have forever : timedOut = none → timeoutValue runtime value = some none := by
    intro none
    rcases shape with ⟨_, _, _, _, rfl⟩ | ⟨_, rfl, _⟩
    · cases none
    · simp [timeoutValue]
  have targetRun : LiftSsaExt.step runtime program ready = LiftSsaExt.execWait runtime program ready value timedOut := by
    rw [LiftSsaExt.step_of_fetch runtime program ready fetched]
    rcases shape with ⟨duration, target, rfl, read, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [LiftSsaExt.exec, read]
    · rfl
  have processes : { s.process with reds := 0 } = { ready.process with reds := 0 } := by
    rw [setup.process]
    exact agreement.process
  rw [sourceRun] at step
  obtain ⟨tr', r', ssaRun, observe, sourceStack, targetStack, pairProcess, landed⟩ :=
    wait_pair valid forever processes goto arguments step
  rw [← targetRun] at ssaRun
  have sourceSteps : Steps (LiftGuard.sourceStep runtime source) s tr s' := by
    simpa only [List.append_nil] using Steps.next (sourceRun.trans step) (.refl _)
  rcases landed with ⟨sourceFrame, targetFrame⟩ | ⟨target, linked, sourceFrame, targetFrame⟩
  · obtain ⟨tail, finish, ran, silent, frameAt, stack, process⟩ := path.run runtime r' targetFrame
    refine ⟨events ++ (tr' ++ tail), finish, .ordinary sourceSteps
      (setup.steps.append (.next ssaRun (steps_of_segment ran))) ?_,
      .emitted (.before setup.steps setup.silent (.emit ssaRun (steps_of_segment ran) silent)), ⟨?_, ?_, ?_⟩⟩
    · rw [eraseRuntimeEvents_append, eraseRuntimeEvents_append, setup.silent, silent, observe]
      simp
    · rw [sourceFrame, frameAt]
      exact destination.elim .inl (fun label => .inr (.inr (.inl label)))
    · rw [sourceStack, stack, targetStack, setup.stack]
      exact agreement.saved
    · rw [process]
      exact pairProcess
  · refine ⟨events ++ tr', r', .ordinary sourceSteps
      (by simpa only [List.append_nil] using setup.steps.append (.next ssaRun (.refl _))) ?_,
      .emitted (.before setup.steps setup.silent (.single ssaRun)), ⟨?_, ?_, pairProcess⟩⟩
    · rw [eraseRuntimeEvents_append, setup.silent, observe]
      rfl
    · rw [sourceFrame, targetFrame]
      exact .inl (expiry target linked)
    · rw [sourceStack, targetStack, setup.stack]
      exact agreement.saved

/-- The register file after the target `recvPeek message flag` row. -/
def peekRegs (regs : RegFile) (message flag : Nat) (peeked : Option Message) : RegFile :=
  RegFile.write (fun slot => if message = slot then peeked.map (·.value) else regs slot) flag
    (.bool peeked.isSome)

/-- **The `simulate` arm of `peekBranch`** (`loop_rec` 23), stated on its own until `LiftMixed`
unfreezes. The source runs `loopRec`: with a message it writes `dst` and advances, with an empty
mailbox it jumps to `fail`. The target runs a silent prefix, the `recvPeek` row, then the `condBr`
on the flag; the taken edge follows a landing path. Both sides record the same peek. -/
theorem peek_step_simulate {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} {program : LiftSsaExt.Program} {s t s' : State World} {tr : Trace}
    {dst fail : Nat} {ready : State World} {events : Trace} {message flag : Nat}
    {yes no : FullSsa.Edge} {values : List (Nat × FullVal)} {landing : Frame} {count : Nat}
    (atSource : source.fetch s.frame.point = some (.reference (.exec .loopRec [] [dst] (some fail))))
    (setup : LiftBranchTrace.Prefix runtime program t ready events)
    (peekAt : program.fetch ready.frame.point = some (.recvPeek message flag))
    (branchAt : program.fetch ready.advance.frame.point =
      some (.reference (.control (.condBr (.param (flag + 1)) yes no))))
    (arguments : (if s.process.mailbox.peek.isSome then yes else no).arguments.mapM (fun (slot, v) =>
      (v.read (peekRegs ready.frame.regs message flag s.process.mailbox.peek)).map (slot, ·)) = some values)
    (path : LandingPrefixAt program ((ready.withRegs (values.foldl (fun rs (slot, v) => rs.write slot v)
        (peekRegs ready.frame.regs message flag s.process.mailbox.peek))).atPc
        (if s.process.mailbox.peek.isSome then yes else no).target).frame landing count)
    (destination : match s.process.mailbox.peek with
      | some msg => FrameSite core (s.advance.withRegs (s.frame.regs.write dst msg.value)).frame landing
      | none => FrameSite core (s.atPc fail).frame landing ∨ PendingBlockLabel core (s.atPc fail).frame landing)
    (agreement : StatesAgree core program s t)
    (step : LiftGuard.sourceStep runtime source s = .next tr s') :
    ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
      LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' := by
  obtain ⟨n, rProcess⟩ : ∃ n, ready.process = { s.process with reds := n } := ⟨ready.process.reds, by
    have h : { s.process with reds := 0 } = { ready.process with reds := 0 } := by
      rw [setup.process]
      exact agreement.process
    generalize s.process = p at h ⊢
    generalize ready.process = q at h ⊢
    cases p; cases q
    simp only [Process.mk.injEq] at h
    obtain ⟨rfl, -, rfl, rfl, rfl⟩ := h
    rfl⟩
  -- the target: peek, then the branch on the flag
  let peeked := s.process.mailbox.peek
  let afterPeek : State World := { ready.advance.withRegs (peekRegs ready.frame.regs message flag peeked) with
    process := { ready.process with mailbox := { ready.process.mailbox with peeked } } }
  have peekRun : LiftSsaExt.step runtime program ready = .next [] afterPeek := by
    rw [LiftSsaExt.step_of_fetch runtime program ready peekAt]
    simp only [LiftSsaExt.exec, afterPeek, peeked, peekRegs, rProcess]
    try rfl
  let edge := if peeked.isSome then yes else no
  let written := afterPeek.withRegs (values.foldl (fun rs (slot, v) => rs.write slot v) afterPeek.frame.regs)
  obtain ⟨jumpTrace, jumped, jumpRun, jumpSilent, jumpFrame, jumpStack, jumpProcess⟩ :=
    advance_jump runtime written edge.target
  have branchRun : LiftSsaExt.step runtime program afterPeek = .next jumpTrace jumped := by
    rw [LiftSsaExt.step_of_fetch runtime program afterPeek branchAt]
    simp only [LiftSsaExt.exec, FullSsa.exec, FullSsa.execTerm]
    have flagRead : (FullSsa.Operand.param (flag + 1)).read afterPeek.frame.regs = some (.bool peeked.isSome) := by
      simp [FullSsa.Operand.read, afterPeek, peekRegs, RegFile.write, State.withRegs, State.advance, State.atPc]
    rw [flagRead]
    simp only
    unfold FullSsa.execEdge
    rw [show afterPeek.frame.regs = peekRegs ready.frame.regs message flag peeked from rfl, arguments]
    exact jumpRun
  obtain ⟨tail, finish, ran, silent, frameAt, stack, process⟩ :=
    path.run runtime jumped (by rw [jumpFrame]; rfl)
  have targetSteps : Steps (LiftSsaExt.step runtime program) t (events ++ ([] ++ (jumpTrace ++ tail))) finish :=
    setup.steps.append (.next peekRun (.next branchRun (steps_of_segment ran)))
  have targetSpan : EmissionSpan (LiftSsaExt.step runtime program) t (events ++ ([] ++ (jumpTrace ++ tail))) finish :=
    .before setup.steps setup.silent (.emit peekRun (.next branchRun (steps_of_segment ran))
      (by rw [eraseRuntimeEvents_append, jumpSilent, silent]; rfl))
  have targetQuiet : eraseRuntimeEvents (events ++ ([] ++ (jumpTrace ++ tail))) = [] := by
    simp only [eraseRuntimeEvents_append, setup.silent, jumpSilent, silent, List.nil_append]
    try rfl
  have finishStack : finish.stack = t.stack := by
    rw [stack, jumpStack]
    exact setup.stack
  have finishProcess : { finish.process with reds := 0 } =
      { s.process with reds := 0, mailbox := { s.process.mailbox with peeked } } := by
    rw [process, jumpProcess]
    simp only [written, afterPeek, State.withRegs, State.advance, State.atPc, rProcess]
  -- the source
  have sourceSteps : Steps (LiftGuard.sourceStep runtime source) s tr s' := by
    simpa only [List.append_nil] using Steps.next step (.refl _)
  rw [LiftGuard.source_fetch_reference runtime source s atSource] at step
  cases hp : s.process.mailbox.peek with
  | some msg =>
    simp only [FullBeam.exec, List.mapM_nil, Option.pure_def, Prim.eval, evalIndependent, hp,
      RegFile.writeMany] at step
    injection step with traceEq stateEq
    subst traceEq stateEq
    rw [hp] at destination
    refine ⟨_, finish, .ordinary sourceSteps targetSteps
      (by rw [targetQuiet]; rfl), .emitted targetSpan, ⟨?_, ?_, ?_⟩⟩
    · rw [frameAt]
      exact .inl destination
    · rw [finishStack]
      exact agreement.saved
    · rw [finishProcess]
      simp [peeked, hp]
  | none =>
    simp only [FullBeam.exec, List.mapM_nil, Option.pure_def, Prim.eval, evalIndependent, hp] at step
    obtain ⟨sourceTrace, traceEq, sourceSilent, sourceFrame, sourceStack, sourceProcess⟩ := jump_inv step
    rw [hp] at destination
    refine ⟨_, finish, .ordinary sourceSteps targetSteps
      (by rw [targetQuiet, traceEq, List.nil_append, sourceSilent]), .emitted targetSpan, ⟨?_, ?_, ?_⟩⟩
    · rw [sourceFrame, frameAt]
      exact destination.elim .inl (fun label => .inr (.inr (.inl label)))
    · rw [sourceStack, finishStack]
      exact agreement.saved
    · rw [sourceProcess, finishProcess]
      simp [peeked, hp]

end BeamcProofs.Sim.BeamToSsa.LiftRecv
