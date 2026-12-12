import BeamcProofs.Sim.BeamToSsa.LiftGuard
import BeamcProofs.Sim.BeamToSsa.LiftSegment

namespace BeamcProofs.Sim.BeamToSsa.LiftBranchTrace

open Aeneas.Std BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.FullPassSound (eraseRuntimeEvents eraseRuntimeEvents_append)
open ProgramSimulation (Steps)

variable {World : Type}

/-- Actual linked instructions can set up a comparison or a raise without
changing the stack, handlers, pending exception, or user-visible process. -/
structure Prefix (runtime : Runtime World) (program : LiftSsaExt.Program)
    (start finish : State World) (events : Trace) : Prop where
  steps : Steps (LiftSsaExt.step runtime program) start events finish
  silent : eraseRuntimeEvents events = []
  stack : finish.stack = start.stack
  process : finish.process = { start.process with reds := finish.process.reds }
  handlers : finish.frame.handlers = start.frame.handlers
  caught : finish.frame.caught = start.frame.caught

namespace Prefix

theorem refl (runtime : Runtime World) (program : LiftSsaExt.Program) (s : State World) :
    Prefix runtime program s s [] := ⟨.refl _, rfl, rfl, by cases s.process; rfl, rfl, rfl⟩

theorem append {runtime : Runtime World} {program : LiftSsaExt.Program}
    {s t u : State World} {left right : Trace}
    (first : Prefix runtime program s t left) (rest : Prefix runtime program t u right) :
    Prefix runtime program s u (left ++ right) := by
  refine ⟨first.steps.append rest.steps, ?_, rest.stack.trans first.stack, ?_,
    rest.handlers.trans first.handlers, rest.caught.trans first.caught⟩
  · simp only [eraseRuntimeEvents_append, first.silent, rest.silent, List.nil_append]
  · rw [rest.process, first.process]

theorem primitive {runtime : Runtime World} {program : LiftSsaExt.Program} {s : State World}
    {args : List FullSsa.Operand} {values results : List FullVal} {op : LiftSsaExt.Primitive}
    {writes : List Nat} {regs : RegFile} {body : LiftSsaExt.Block}
    (atCode : program.fetch s.frame.point = some body)
    (shape : LiftSsaExt.PrimitiveBlock op args writes none body)
    (read : args.mapM (FullSsa.Operand.read s.frame.regs) = some values)
    (evaluated : op.eval runtime s.currentModule s.process values = .values results s.process [])
    (bound : FullSsa.bindResults s.frame.regs writes results = some regs) :
    Prefix runtime program s (s.advance.withRegs regs) [] := by
  exact ⟨.next (LiftSsaExt.primitive_success_step atCode shape read evaluated bound) (.refl _),
    rfl, rfl, by change s.process = { s.process with reds := s.process.reds }; cases s.process; rfl, rfl, rfl⟩

theorem jump {runtime : Runtime World} {program : LiftSsaExt.Program}
    {s written : State World} {pc : Nat}
    (same : ∃ regs, written = s.withRegs regs)
    (transfer : LiftSsaExt.step runtime program s = FullMachine.jump runtime written pc) :
    ∃ tr after, Prefix runtime program s after tr ∧ after.frame = (written.atPc pc).frame ∧
      LiftSsaExt.step runtime program s = .next tr after := by
  obtain ⟨regs, rfl⟩ := same
  rw [FullMachine.jump] at transfer
  split at transfer
  · let cost := (s.withRegs regs).charge runtime 1
    have ran : LiftSsaExt.step runtime program s = .next cost.1 (cost.2.atPc pc) := transfer
    refine ⟨cost.1, cost.2.atPc pc, ⟨?_, ?_, rfl, rfl, rfl, rfl⟩, rfl, ran⟩
    · exact List.append_nil cost.1 ▸ Steps.next ran (.refl _)
    · simp only [cost, State.charge, Spec.charge]
      split <;> rfl
  · refine ⟨[], (s.withRegs regs).atPc pc, ⟨.next transfer (.refl _), rfl, rfl, ?_, rfl, rfl⟩, rfl, transfer⟩
    change s.process = { s.process with reds := s.process.reds }
    cases s.process
    rfl

theorem reduction {runtime : Runtime World} {program : LiftSsaExt.Program}
    {s : State World} {cost : Nat}
    (atCode : program.fetch s.frame.point = some (.reference (.control (.checkReductions cost)))) :
    Prefix runtime program s (s.charge runtime cost).2.advance (s.charge runtime cost).1 := by
  have step : LiftSsaExt.step runtime program s = .next (s.charge runtime cost).1 (s.charge runtime cost).2.advance := by
    rw [LiftSsaExt.step_of_fetch runtime program s atCode]
    rfl
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩
  · simpa only [List.append_nil] using Steps.next step (.refl _)
  · simp only [State.charge, Spec.charge]
    split <;> rfl

end Prefix

/-- Parameter operands are read in parallel, before any destination slot is
written. This is the same binding used by ordinary linked edges. -/
def EdgeWrites (s : State World) (edge : FullSsa.Edge) (writes : List (Nat × FullVal)) : Prop :=
  edge.arguments.mapM (fun (dst, operand) => (operand.read s.frame.regs).map (dst, ·)) = some writes

def writeEdge (s : State World) (writes : List (Nat × FullVal)) : State World :=
  s.withRegs (writes.foldl (fun regs (dst, value) => regs.write dst value) s.frame.regs)

theorem edge_execution {runtime : Runtime World} {program : LiftSsaExt.Program}
    {s : State World} {edge : FullSsa.Edge} {writes : List (Nat × FullVal)}
    (ready : EdgeWrites s edge writes)
    (stepping : LiftSsaExt.step runtime program s = FullSsa.execEdge runtime s edge) :
    ∃ trace next, Prefix runtime program s next trace ∧
      next.frame = ((writeEdge s writes).atPc edge.target).frame ∧
      LiftSsaExt.step runtime program s = .next trace next := by
  apply Prefix.jump ⟨_, rfl⟩
  rw [stepping, FullSsa.execEdge, ready]

/-- The linked table and source pair list select corresponding destinations.
Case keys agree in order. Destination PCs belong to their respective machines. -/
theorem select_paired {kind : ssa.SwitchKind} {value : FullVal}
    {src : List (FullVal × Nat)} {dst : List (FullVal × FullSsa.Edge)}
    {fallback : Nat} {fallbackEdge : FullSsa.Edge} {aligned : Nat → FullSsa.Edge → Prop}
    (same : List.Forall₂ (fun a b => a.1 = b.1 ∧ aligned a.2 b.2) src dst)
    (default : aligned fallback fallbackEdge) :
    aligned (LiftSsaExt.selectDestination kind value src fallback)
      (LiftSsaExt.selectDestination kind value dst fallbackEdge) := by
  induction same with
  | nil => exact default
  | @cons a b sourceRest targetRest head _ ih =>
    obtain ⟨key, paired⟩ := head
    unfold LiftSsaExt.selectDestination at *
    simp only [List.find?_cons, key]
    split <;> first | exact paired | exact ih

/-- Each comparison in a production fallback chain fetches EQ_EXACT and a
branch. Operand materialization and optional reduction checks are explicit. -/
structure Comparison (runtime : Runtime World) (program : LiftSsaExt.Program)
    (start ready : State World) (subject key : FullVal) (test : FullSsa.Operand)
    (yes no : FullSsa.Edge) (events : Trace) : Prop where
  setup : Prefix runtime program start ready events
  branch : program.fetch ready.frame.point = some (.reference (.control (.condBr test yes no)))
  tested : test.read ready.frame.regs = some (.bool (subject.exactEq key))

theorem Comparison.of_test {runtime : Runtime World} {program : LiftSsaExt.Program}
    {start compared : State World} {subject key : FullVal} {left right : FullSsa.Operand}
    {yes no : FullSsa.Edge} {slot : Nat} {names : List String} {events : Trace}
    (setup : Prefix runtime program start compared events)
    (atTest : program.fetch compared.frame.point =
      some (.primitive (.comparison names .EqExact) [left, right] [slot] none))
    (atBranch : program.fetch compared.advance.frame.point =
      some (.reference (.control (.condBr (.param (slot + 1)) yes no))))
    (readLeft : left.read compared.frame.regs = some subject)
    (readRight : right.read compared.frame.regs = some key) :
    Comparison runtime program start
      (compared.advance.withRegs (compared.frame.regs.write slot (.bool (subject.exactEq key))))
      subject key (.param (slot + 1)) yes no events := by
  have evaluated : (LiftSsaExt.Primitive.comparison names .EqExact).eval runtime compared.currentModule
      compared.process [subject, key] = .values [.bool (subject.exactEq key)] compared.process [] := rfl
  have check := Prefix.primitive (runtime := runtime) atTest (.extended ..)
    (by simp [readLeft, readRight]) evaluated (by rfl)
  have path := setup.append check
  exact ⟨List.append_nil events ▸ path, atBranch, by simp [FullSsa.Operand.read, State.withRegs, RegFile.write]⟩

theorem branch_execution {runtime : Runtime World} {program : LiftSsaExt.Program}
    {s : State World} {test : FullSsa.Operand} {yes no : FullSsa.Edge} {passes : Bool}
    (fetched : program.fetch s.frame.point = some (.reference (.control (.condBr test yes no))))
    (tested : test.read s.frame.regs = some (.bool passes)) :
    LiftSsaExt.step runtime program s = FullSsa.execEdge runtime s (if passes then yes else no) := by
  rw [LiftSsaExt.step_of_fetch runtime program s fetched]
  simp [LiftSsaExt.exec, FullSsa.exec, FullSsa.execTerm, tested]

/-- Only the executed setup of a fallback chain is needed. The failed
comparisons are silent, and the last jump uses the actual default edge. -/
inductive ComparisonChain (runtime : Runtime World) (program : LiftSsaExt.Program)
    (kind : ssa.SwitchKind) (value : FullVal) (fallback : Nat) :
    State World → List (FullVal × Nat) → Nat → Frame → Prop
  | default {s ready : State World} {events : Trace} {edge : FullSsa.Edge} {writes : List (Nat × FullVal)} :
      Prefix runtime program s ready events →
      program.fetch ready.frame.point =
        some (.reference (.control (.condBr (.constant (.bool true)) edge edge))) →
      EdgeWrites ready edge writes →
      ComparisonChain runtime program kind value fallback s [] fallback ((writeEdge ready writes).atPc edge.target).frame
  | hit {s ready : State World} {key : FullVal} {pc : Nat} {rest : List (FullVal × Nat)}
      {test : FullSsa.Operand} {yes no : FullSsa.Edge} {events : Trace} {writes : List (Nat × FullVal)} :
      Comparison runtime program s ready value key test yes no events →
      LiftSsaExt.selectMatches kind value key = true → value.exactEq key = true →
      EdgeWrites ready yes writes →
      ComparisonChain runtime program kind value fallback s ((key, pc) :: rest) pc
        ((writeEdge ready writes).atPc yes.target).frame
  | miss {s ready next : State World} {key : FullVal} {pc chosen : Nat} {rest : List (FullVal × Nat)}
      {test : FullSsa.Operand} {yes no : FullSsa.Edge} {events : Trace} {writes : List (Nat × FullVal)}
      {finish : Frame} {jumpEvents : Trace} :
      Comparison runtime program s ready value key test yes no events →
      LiftSsaExt.selectMatches kind value key = false → value.exactEq key = false →
      EdgeWrites ready no writes →
      jump runtime (writeEdge ready writes) no.target = .next jumpEvents next →
      ComparisonChain runtime program kind value fallback next rest chosen finish →
      ComparisonChain runtime program kind value fallback s ((key, pc) :: rest) chosen finish

theorem ComparisonChain.run {runtime : Runtime World} {program : LiftSsaExt.Program}
    {kind : ssa.SwitchKind} {value : FullVal} {fallback chosen : Nat}
    {s : State World} {cases : List (FullVal × Nat)} {finish : Frame}
    (chain : ComparisonChain runtime program kind value fallback s cases chosen finish) :
    LiftSsaExt.selectDestination kind value cases fallback = chosen ∧
    ∃ trace after, Prefix runtime program s after trace ∧ after.frame = finish ∧
      EmissionSpan (LiftSsaExt.step runtime program) s trace after := by
  induction chain with
  | default setup fetched writes =>
    have transfer := branch_execution (runtime := runtime) fetched (passes := true) rfl
    obtain ⟨tr, after, edge, frame, ran⟩ := edge_execution writes (by simpa using transfer)
    exact ⟨rfl, _, after, setup.append edge, frame,
      .before setup.steps setup.silent (.single ran)⟩
  | hit comparison chosen eq writes =>
    have transfer := branch_execution (runtime := runtime) comparison.branch (by simpa only [eq] using comparison.tested)
    obtain ⟨tr, after, step, frame, ran⟩ := edge_execution writes (by simpa using transfer)
    exact ⟨by simp [LiftSsaExt.selectDestination, chosen], _, after, comparison.setup.append step, frame,
      .before comparison.setup.steps comparison.setup.silent (.single ran)⟩
  | miss comparison skipped neq writes jumped _ ih =>
    have transfer := branch_execution (runtime := runtime) comparison.branch (by simpa only [neq] using comparison.tested)
    obtain ⟨_, actual, step, _, ran⟩ := edge_execution writes (by simpa using transfer)
    have direct := transfer
    simp only [Bool.false_eq_true, ite_false, FullSsa.execEdge] at direct
    rw [show _ = _ from writes] at direct
    change LiftSsaExt.step runtime program _ = jump runtime (writeEdge _ _) _ at direct
    rw [jumped] at direct
    obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic ran direct
    obtain ⟨selected, _, after, suffix, frame, span⟩ := ih
    have prelude := comparison.setup.append step
    exact ⟨by simpa [LiftSsaExt.selectDestination, skipped] using selected,
      _, after, prelude.append suffix, frame, .before prelude.steps prelude.silent span⟩

/-- Linked target variants of SELECT. The table keeps case order and the
comparison path follows only branches reached by this operand. -/
inductive SelectTarget (runtime : Runtime World) (program : LiftSsaExt.Program)
    (kind : ssa.SwitchKind) (value : FullVal) (sourceCases : List (FullVal × Nat))
    (fallback : Nat) (start : State World) : Frame → Prop
  | table {ready : State World} {events : Trace} {operand : FullSsa.Operand}
      {cases : List (FullVal × FullSsa.Edge)} {defaultEdge : FullSsa.Edge}
      {writes : List (Nat × FullVal)} {finish : Frame} :
      Prefix runtime program start ready events →
      program.fetch ready.frame.point = some (.select kind operand cases defaultEdge) →
      operand.read ready.frame.regs = some value →
      List.Forall₂ (fun (source : FullVal × Nat) (target : FullVal × FullSsa.Edge) =>
        source.1 = target.1) sourceCases cases →
      EdgeWrites ready (LiftSsaExt.selectDestination kind value cases defaultEdge) writes →
      finish = ((writeEdge ready writes).atPc (LiftSsaExt.selectDestination kind value cases defaultEdge).target).frame →
      SelectTarget runtime program kind value sourceCases fallback start finish
  | fallback {finish : Frame} :
      ComparisonChain runtime program kind value fallback start sourceCases
        (LiftSsaExt.selectDestination kind value sourceCases fallback) finish →
      SelectTarget runtime program kind value sourceCases fallback start finish

theorem SelectTarget.run {runtime : Runtime World} {program : LiftSsaExt.Program}
    {kind : ssa.SwitchKind} {value : FullVal} {cases : List (FullVal × Nat)}
    {fallback : Nat} {start : State World} {finish : Frame}
    (site : SelectTarget runtime program kind value cases fallback start finish) :
    ∃ events after, Prefix runtime program start after events ∧ after.frame = finish ∧
      EmissionSpan (LiftSsaExt.step runtime program) start events after := by
  cases site with
  | @table ready setupEvents subject entries defaultEdge writes finish setup fetched operand _ bound frame =>
    have branchRun : LiftSsaExt.step runtime program ready =
        FullSsa.execEdge runtime ready (LiftSsaExt.selectDestination kind value entries defaultEdge) := by
      rw [LiftSsaExt.step_of_fetch runtime program _ fetched]
      simp only [LiftSsaExt.exec, operand]
    obtain ⟨_, after, steps, final, ran⟩ := edge_execution bound branchRun
    exact ⟨_, after, setup.append steps, final.trans frame.symm,
      .before setup.steps setup.silent (.single ran)⟩
  | fallback chain => exact chain.run.2

inductive RuntimeRaise where
  | raise | rawRaise

def RuntimeRaise.primitive : RuntimeRaise → Spec.Prim
  | .raise => .reRaise
  | .rawRaise => .rawRaise

def RuntimeRaise.writes : RuntimeRaise → List Nat
  | .raise => []
  | .rawRaise => [0]

/-- Fixed and runtime exceptions share the same source unwind. -/
inductive RaiseSource (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (s : State World) : Exception → Prop
  | fixed {op : LiftGuard.SourceRaise} {reason : FullVal} :
      source.fetch s.frame.point = some (.raise op) →
      op.reason s.frame.regs = some reason →
      RaiseSource runtime source s ⟨.error, reason, .nil⟩
  | tryClause {op : FullBeam.Src} {value : FullVal} :
      source.fetch s.frame.point = some (.reference (.tryCaseEnd op)) →
      op.read s.frame.regs = some value →
      RaiseSource runtime source s ⟨.error, .tuple [.atom runtime.tryClauseAtom, value], .nil⟩

  | runtimeRaise {kind : RuntimeRaise} {args : List FullBeam.Src} {values : List FullVal}
      {exc : Exception} :
      source.fetch s.frame.point = some (.reference (.exec kind.primitive args kind.writes none)) →
      args.mapM (FullBeam.Src.read s.frame.regs) = some values →
      kind.primitive.eval runtime s.currentModule s.process values = .failed exc s.process [] →
      RaiseSource runtime source s exc
  /-- `wait_timeout` (26) with an invalid timeout raises `{timeout_value, Value}` without charging
  (`FullMachine.waitTimeout`); the target's `CheckTimeout` row raises it (G4 receive). -/
  | waitTimeout {resume : Nat} {arg : FullBeam.Src} {value : FullVal} :
      source.fetch s.frame.point = some (.reference (.waitTimeout resume arg)) →
      arg.read s.frame.regs = some value →
      FullMachine.timeoutValue runtime value = none →
      RaiseSource runtime source s ⟨.error, .tuple [.atom runtime.timeoutValueAtom, value], .nil⟩

theorem RaiseSource.run {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {s : State World} {exception : Exception} (site : RaiseSource runtime source s exception) :
    LiftGuard.sourceStep runtime source s = s.raise exception := by
  cases site with
  | fixed fetched read =>
    rw [LiftGuard.source_fetch_raise runtime source s fetched]
    simp only [LiftGuard.SourceRaise.step, read]
  | tryClause fetched read =>
    rw [LiftGuard.source_fetch_reference runtime source s fetched]
    simp only [FullBeam.exec, read, tryCaseEnd]

  | runtimeRaise fetched read failed =>
    rw [LiftGuard.source_fetch_reference runtime source s fetched]
    simp only [FullBeam.exec, read, failed]
    cases s.raise exception <;> rfl
  | waitTimeout fetched read invalid =>
    rw [LiftGuard.source_fetch_reference runtime source s fetched]
    simp only [FullBeam.exec, read, FullMachine.waitTimeout, invalid]

/-- A linked raise instruction faults with its real operands. An exception
edge is present precisely on the protected forms supported here. -/
inductive RaiseInstruction (runtime : Runtime World) (program : LiftSsaExt.Program)
    (s : State World) (exception : Exception) : Option LiftSsaExt.ExceptionTarget → Prop
  | terminal {reason stacktrace : FullSsa.Operand} :
      program.fetch s.frame.point =
        some (.reference (.control (.throwException exception.cls reason stacktrace))) →
      reason.read s.frame.regs = some exception.reason →
      stacktrace.read s.frame.regs = some exception.stacktrace →
      RaiseInstruction runtime program s exception none
  | primitive {op : LiftSsaExt.Primitive} {args : List FullSsa.Operand} {values : List FullVal}
      {writes : List Nat} {block : LiftSsaExt.Block} :
      program.fetch s.frame.point = some block →
      LiftSsaExt.PrimitiveBlock op args writes none block →
      args.mapM (FullSsa.Operand.read s.frame.regs) = some values →
      op.eval runtime s.currentModule s.process values = .failed exception s.process [] →
      RaiseInstruction runtime program s exception none
  | caught {op : LiftSsaExt.Primitive} {args : List FullSsa.Operand} {values : List FullVal}
      {writes : List Nat} {edge : LiftSsaExt.ExceptionTarget} :
      program.fetch s.frame.point = some (.caughtPrimitive op args writes edge) →
      args.mapM (FullSsa.Operand.read s.frame.regs) = some values →
      op.eval runtime s.currentModule s.process values = .failed exception s.process [] →
      RaiseInstruction runtime program s exception (some edge)

theorem RaiseInstruction.run {runtime : Runtime World} {program : LiftSsaExt.Program}
    {s : State World} {exception : Exception} {target : Option LiftSsaExt.ExceptionTarget}
    (instruction : RaiseInstruction runtime program s exception target) :
    LiftSsaExt.step runtime program s =
      match target with
      | none => s.raise exception
      | some edge => LiftSsaExt.exceptionEdge runtime s edge.pc edge.handler exception := by
  cases instruction with
  | terminal fetched reason trace =>
    cases exception
    exact LiftSsaExt.throw_exception_step runtime program s fetched reason trace
  | primitive fetched ordinary read failed =>
    rw [LiftSsaExt.unhandled_primitive_step runtime program s fetched ordinary read failed]
    cases s
    cases State.raise _ exception <;> rfl
  | caught fetched read failed =>
    rw [LiftSsaExt.caught_primitive_step runtime program s fetched read failed]
    rfl

/-- A raise may first materialize its arguments. The resulting exception
either enters a linked local handler or uses the shared saved-frame unwind. -/
inductive RaiseTarget (runtime : Runtime World) (program : LiftSsaExt.Program)
    (s t : State World) (exception : Exception) : Prop
  | saved {ready : State World} {setupEvents : Trace} :
      Prefix runtime program t ready setupEvents →
      s.frame.handlers = [] → t.frame.handlers = [] →
      RaiseInstruction runtime program ready exception none →
      RaiseTarget runtime program s t exception
  | current {ready : State World} {setupEvents : Trace}
      {handler : Handler} {outer : List Handler} {edge : LiftSsaExt.ExceptionTarget} :
      Prefix runtime program t ready setupEvents →
      s.frame.handlers = handler :: outer → t.frame.handlers = [] →
      RaiseInstruction runtime program ready exception (some edge) →
      handler.kind = edge.kind →
      RaiseTarget runtime program s t exception

end BeamcProofs.Sim.BeamToSsa.LiftBranchTrace
