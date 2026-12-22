import BeamcProofs.Top.LiftB0Tuple

/-! # The outcome of a primitive at a placed site: it continues or it raises

`LiftReverse.Coverage` asks two things of every agreeing pair: a continuing step has a `ContinuingSite`,
and a step that ends the run has a `StopSite`. A source primitive that does not get stuck either takes a
continuing step (it returns, or fails to its label) or raises; a raise that nothing catches ends the run.
`ExecOutcome` is that alternative at one pair, so one site theorem gives both (`continuing`, `stop`).
-/

namespace BeamcProofs.Top.LiftExecOutcome

open Aeneas Aeneas.Std BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed

variable {World : Type}

/-- What a source primitive does at an agreeing pair, when it does not get stuck. -/
inductive ExecOutcome (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (program : LiftSsaExt.Program) (core : ssa.SsaProgram) [ProgOf core] (s t : State World) : Prop
  /-- It takes a continuing step, simulated by a continuing site. -/
  | steps : (∃ width, ContinuingSite runtime source program core s t width) →
      (∃ events s', LiftGuard.sourceStep runtime source s = .next events s') →
      ExecOutcome runtime source program core s t
  /-- It raises, and so does the target. -/
  | raises {exception : Exception} : LiftBranchTrace.RaiseSource runtime source s exception →
      LiftBranchTrace.RaiseTarget runtime program s t exception → ExecOutcome runtime source program core s t

/-- Either way the pair is a continuing site: a caught raise lands in its handler. -/
theorem ExecOutcome.continuing {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (outcome : ExecOutcome runtime source program core s t) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  cases outcome with
  | steps site _ => exact site
  | raises beam ssa => exact ⟨none, .raiseSite beam ssa⟩

/-- An unwinding exception lands in a handler or ends the run. -/
theorem unwind_cases (process : Process World) (exc : Exception) :
    ∀ (stack : List Continuation) (frame : Frame),
      (∃ events s', unwind process exc frame stack = .next events s') ∨
        ∃ events final, unwind process exc frame stack = .done events final := by
  intro stack
  induction stack with
  | nil =>
    intro frame
    unfold unwind
    cases frame.handlers with
    | nil => exact .inr ⟨_, _, rfl⟩
    | cons handler rest => exact .inl ⟨_, _, rfl⟩
  | cons caller rest ih =>
    intro frame
    unfold unwind
    cases frame.handlers with
    | nil =>
      dsimp only
      cases caller.callHandler with
      | none => exact ih caller.frame
      | some handler => exact .inl ⟨_, _, rfl⟩
    | cons handler rest => exact .inl ⟨_, _, rfl⟩

/-- **A primitive that ends the run is a stop site**: only a raise nothing catches does, and the target's
raise ends it with the same exit. -/
theorem ExecOutcome.stop {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (outcome : ExecOutcome runtime source program core s t) (agree : StatesAgree core program s t)
    (noNext : ∀ events s', LiftGuard.sourceStep runtime source s ≠ .next events s') :
    LiftReverse.StopSite runtime program t (LiftGuard.sourceStep runtime source s) := by
  cases outcome with
  | steps _ next =>
    obtain ⟨events, s', step⟩ := next
    exact absurd step (noNext events s')
  | @raises exception beam ssa =>
    have raised := beam.run
    rcases unwind_cases s.process exception s.stack s.frame with ⟨events, s', step⟩ | ⟨events, final, step⟩
    · exact absurd (raised.trans step) (noNext events s')
    · have exits : LiftGuard.sourceStep runtime source s = .done events final := raised.trans step
      rw [exits]
      exact LiftReverse.StopSite.raise_exit beam ssa agree exits

/-! ## The steps of a primitive -/

theorem ne_stuck_of_next {runtime : Runtime World} {source : LiftGuard.SourceProgram} {s s' : State World}
    {events : Trace} (step : LiftGuard.sourceStep runtime source s = .next events s') :
    LiftGuard.sourceStep runtime source s ≠ .stuck := by
  rw [step]
  exact fun h => by cases h

/-- A primitive that returns values its destinations take continues. -/
theorem ExecOutcome.ofValues {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    {op : Prim} {srcs : List FullBeam.Src} {dsts : List Nat} {fail : Option Nat} {args results : List FullVal}
    {process : Process World} {trace : Trace} {regs : RegFile}
    (fetched : source.fetch s.frame.point = some (.reference (.exec op srcs dsts fail)))
    (read : srcs.mapM (FullBeam.Src.read s.frame.regs) = some args)
    (eval : op.eval runtime s.currentModule s.process args = .values results process trace)
    (written : s.frame.regs.writeMany dsts results = some regs)
    (site : ∃ width, ContinuingSite runtime source program core s t width) :
    ExecOutcome runtime source program core s t := by
  refine .steps site ?_
  rw [LiftGuard.source_fetch_reference runtime source s fetched]
  simp [FullBeam.exec, read, eval, written]

/-- A primitive with a failure label continues whenever it is not stuck. -/
theorem ExecOutcome.ofLabel {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    {op : Prim} {srcs : List FullBeam.Src} {dsts : List Nat} {pc : Nat}
    (fetched : source.fetch s.frame.point = some (.reference (.exec op srcs dsts (some pc))))
    (runs : LiftGuard.sourceStep runtime source s ≠ .stuck)
    (site : ∃ width, ContinuingSite runtime source program core s t width) :
    ExecOutcome runtime source program core s t := by
  refine .steps site ?_
  rw [LiftGuard.source_fetch_reference runtime source s fetched] at runs ⊢
  simp only [FullBeam.exec] at runs ⊢
  cases read : srcs.mapM (FullBeam.Src.read s.frame.regs) with
  | none => simp [read] at runs
  | some args =>
    simp only [read] at runs ⊢
    cases eval : op.eval runtime s.currentModule s.process args with
    | malformed => simp [eval] at runs
    | failed exc process trace =>
      simp only [eval] at runs ⊢
      unfold jump
      split <;> exact ⟨_, _, rfl⟩
    | values results process trace =>
      simp only [eval] at runs ⊢
      cases written : s.frame.regs.writeMany dsts results with
      | none => simp [written] at runs
      | some regs => simp

/-- A primitive that fails to its label continues. -/
theorem ExecOutcome.ofJump {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    {op : Prim} {srcs : List FullBeam.Src} {dsts : List Nat} {pc : Nat} {args : List FullVal}
    {exc : Exception} {process : Process World} {trace : Trace}
    (fetched : source.fetch s.frame.point = some (.reference (.exec op srcs dsts (some pc))))
    (read : srcs.mapM (FullBeam.Src.read s.frame.regs) = some args)
    (eval : op.eval runtime s.currentModule s.process args = .failed exc process trace)
    (site : ∃ width, ContinuingSite runtime source program core s t width) :
    ExecOutcome runtime source program core s t := by
  refine .ofLabel fetched ?_ site
  rw [LiftGuard.source_fetch_reference runtime source s fetched]
  simp only [FullBeam.exec, read, eval]
  unfold jump
  split <;> simp [TracedStep.prepend]

/-- A primitive that is not stuck reads its operands. -/
theorem exec_reads_run {runtime : Runtime World} {source : LiftGuard.SourceProgram} {s : State World}
    {op : Prim} {srcs : List FullBeam.Src} {dsts : List Nat} {fail : Option Nat}
    (fetched : source.fetch s.frame.point = some (.reference (.exec op srcs dsts fail)))
    (runs : LiftGuard.sourceStep runtime source s ≠ .stuck) :
    ∃ values, srcs.mapM (FullBeam.Src.read s.frame.regs) = some values := by
  rw [LiftGuard.source_fetch_reference runtime source s fetched] at runs
  cases read : srcs.mapM (FullBeam.Src.read s.frame.regs) with
  | none => simp [FullBeam.exec, read] at runs
  | some values => exact ⟨values, rfl⟩

end BeamcProofs.Top.LiftExecOutcome
