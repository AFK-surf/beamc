import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.EndToEnd.CompilerSource

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.BeamToSsa.LiftSsaExt

open Aeneas.Std BeamcCore.Opt
open Spec FullMachine
open BeamcProofs.Opt.Extracted

open private evalIndependent from BeamcProofs.Spec.FullPrim
open BeamcProofs.Opt.Extracted.CoreToFullSsa (callEdge)

private theorem linked_receive_pair {core : ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {rows : Nat → Array Block} {f : ssa.SsaFunction}
    {base row index : Nat} {entry source : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {body tail : Block}
    (linked : program core external = some (.extended tables rows))
    (member : f ∈ core.functions.val) (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    (entryAt : f.blocks.val.head? = some entry) (sourceAt : f.blocks.val[row]? = some source)
    (present : source.instrs.val[index]? = some instruction) (last : source.instrs.val.length = index + 1)
    (lowered : instr core.atom_table.val f base entry.params.val instruction (CoreToFullSsa.programLink core) =
      some body)
    (loweredTail : termBlock f base entry.params.val source.term (CoreToFullSsa.programLink core) = some tail) :
    let p := Program.extended tables rows
    let pc := CoreToFullSsa.blockPc f base row + index
    p.fetch ⟨f.mod_atom.val, pc⟩ = some body ∧ p.fetch ⟨f.mod_atom.val, pc + 1⟩ = some tail := by
  obtain ⟨actualEntry, actualTail, head, translatedTail, atTail, atBody⟩ :=
    linked_rows_at linked member placed _ _ sourceAt
  obtain rfl := Option.some.inj (entryAt.symm.trans head)
  obtain ⟨actualBody, translated, fetched⟩ := atBody _ _ present
  change instr _ _ _ _ _ _ = _ at translated
  rw [lowered] at translated
  rw [loweredTail] at translatedTail
  cases translated
  cases translatedTail
  exact ⟨fetched, by simpa only [last, Nat.add_assoc] using atTail⟩

/-- Production LOOP_REC links the peek and its typed presence branch
at successive PCs, preserving the success and empty-mailbox edges. -/
theorem linked_recv_peek {core : ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {rows : Nat → Array Block} {f : ssa.SsaFunction}
    {base row index : Nat} {entry source : ssa.SsaBlock}
    {message flag : ssa.ValId} {available absent : ssa.BlockId}
    {availableArgs absentArgs : alloc.vec.Vec ssa.ValId} {onMessage onEmpty : FullSsa.Edge}
    (linked : program core external = some (.extended tables rows))
    (member : f ∈ core.functions.val) (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    (entryAt : f.blocks.val.head? = some entry) (sourceAt : f.blocks.val[row]? = some source)
    (present : source.instrs.val[index]? = some (.RecvPeek message flag))
    (last : source.instrs.val.length = index + 1)
    (messageType : f.val_types.val[message.val]? = some .Term)
    (flagType : f.val_types.val[flag.val]? = some .Bool)
    (branch : source.term = .Branch flag available availableArgs absent absentArgs)
    (yes : CoreToFullSsa.edge f base entry.params.val available availableArgs.val = some onMessage)
    (no : CoreToFullSsa.edge f base entry.params.val absent absentArgs.val = some onEmpty) :
    let p := Program.extended tables rows
    let pc := CoreToFullSsa.blockPc f base row + index
    let slot := CoreToFullSsa.slot entry.params.val
    p.fetch ⟨f.mod_atom.val, pc⟩ = some (.recvPeek (slot message) (slot flag)) ∧
    p.fetch ⟨f.mod_atom.val, pc + 1⟩ =
      some (.reference (.control (.condBr (CoreToFullSsa.operand entry.params.val flag) onMessage onEmpty))) :=
  linked_receive_pair linked member placed entryAt sourceAt present last
    (by simp [instr, callEdge, CoreToFullSsa.instr, messageType, flagType])
    (by simp [branch, termBlock, term, CoreToFullSsa.term, yes, no])

/-- Timed WAIT_TIMEOUT and unbounded WAIT retain the ordinary resume
jump. Only the timed form has a projected timeout destination. -/
theorem linked_recv_wait {core : ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {rows : Nat → Array Block} {f : ssa.SsaFunction}
    {base row index : Nat} {entry source : ssa.SsaBlock} {resume : ssa.BlockId}
    {resumeArgs : alloc.vec.Vec ssa.ValId} {resumeEdge : FullSsa.Edge}
    {instruction : ssa.SsaInstr} {body : Block}
    (linked : program core external = some (.extended tables rows))
    (member : f ∈ core.functions.val) (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    (entryAt : f.blocks.val.head? = some entry) (sourceAt : f.blocks.val[row]? = some source)
    (present : source.instrs.val[index]? = some instruction) (last : source.instrs.val.length = index + 1)
    (jump : source.term = .Jump resume resumeArgs)
    (resumeAt : CoreToFullSsa.edge f base entry.params.val resume resumeArgs.val = some resumeEdge)
    (form : (instruction = .RecvWait none none ∧ body = .recvWaitForever) ∨
      ∃ duration timeout target,
        instruction = .RecvWait (some duration) (some timeout) ∧
        CoreToFullSsa.edge f base entry.params.val timeout [] = some target ∧
        body = .recvWait (CoreToFullSsa.operand entry.params.val duration) target.target) :
    let p := Program.extended tables rows
    let pc := CoreToFullSsa.blockPc f base row + index
    p.fetch ⟨f.mod_atom.val, pc⟩ = some body ∧
    p.fetch ⟨f.mod_atom.val, pc + 1⟩ =
      some (.reference (.control (.condBr (.constant (.bool true)) resumeEdge resumeEdge))) := by
  apply linked_receive_pair linked member placed entryAt sourceAt present last
  · rcases form with ⟨rfl, rfl⟩ | ⟨duration, timeout, target, rfl, lowered, rfl⟩
    · rfl
    · simp [instr, callEdge, CoreToFullSsa.instr, lowered]
  · simp [jump, termBlock, term, CoreToFullSsa.term, resumeAt]

/-- The two receive scan updates are reference instructions in the
extended link. The skip keeps the scan, while removal delivers a message. -/
theorem linked_recv_update {core : ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {rows : Nat → Array Block} {f : ssa.SsaFunction}
    {base row index : Nat} {source : ssa.SsaBlock} {instruction : ssa.SsaInstr} {op : Prim}
    (linked : program core external = some (.extended tables rows))
    (member : f ∈ core.functions.val) (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    (sourceAt : f.blocks.val[row]? = some source)
    (present : source.instrs.val[index]? = some instruction)
    (form : (instruction = .RecvRemove ∧ op = .removeMessage) ∨
      (instruction = .Prim (alloc.vec.Vec.new _) .RecvNext (alloc.vec.Vec.new _) none ∧ op = .recvNext)) :
    (Program.extended tables rows).fetch ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base row + index⟩ =
      some (.reference (.prim ⟨op, [], [], none⟩)) := by
  obtain ⟨_, _, _, _, _, bodyAt⟩ := linked_rows_at linked member placed _ _ sourceAt
  obtain ⟨_, lowered, fetched⟩ := bodyAt _ _ present
  rcases form with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (cases lowered; exact fetched)

/-- The receive peek records the selected mailbox entry, writes the
presence flag, and leaves the queue and both scan cursors in place. -/
def recvPeekState (state : State World) (message flag : Nat) : State World :=
  let peeked := state.process.mailbox.peek
  let regs : RegFile := fun slot =>
    if message = slot then peeked.map (·.value) else state.frame.regs slot
  { state.advance.withRegs (regs.write flag (.bool peeked.isSome)) with
    process := { state.process with mailbox := { state.process.mailbox with peeked } } }

theorem recv_peek_step (runtime : Runtime World) (p : Program) (state : State World)
    {message flag : Nat}
    (fetched : p.fetch state.frame.point = some (.recvPeek message flag)) :
    step runtime p state = .next [] (recvPeekState (state.fetchSignals runtime) message flag) := by
  rw [step_of_fetch runtime p state fetched]
  rfl

theorem recv_peek_slots (state : State World) {message flag : Nat} (distinct : message ≠ flag) :
    (recvPeekState state message flag).frame.regs flag = some (.bool state.process.mailbox.peek.isSome) ∧
    (recvPeekState state message flag).frame.regs message = state.process.mailbox.peek.map (·.value) := by
  simp [recvPeekState, State.withRegs, RegFile.write, Ne.symm distinct]

theorem recv_peek_branch (runtime : Runtime World) (p : Program) (state : State World)
    {message flag : Nat} {yes no : FullSsa.Edge} (distinct : message ≠ flag)
    (branch : p.fetch state.advance.frame.point =
      some (.reference (.control (.condBr (.param (flag + 1)) yes no)))) :
    step runtime p (recvPeekState state message flag) =
      FullSsa.execEdge runtime (recvPeekState state message flag)
        (if state.process.mailbox.peek.isSome then yes else no) := by
  rw [step_of_fetch runtime p (recvPeekState state message flag) branch]
  simp only [exec, FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, (recv_peek_slots state distinct).1]

theorem recv_skip_step (runtime : Runtime World) (p : Program) (state : State World)
    (fetched : p.fetch state.frame.point = some (.reference (.prim ⟨.recvNext, [], [], none⟩))) :
    step runtime p state = .next [] { state.advance with
      process := { state.process with mailbox := state.process.mailbox.advance } } := by
  rw [step_of_fetch runtime p state fetched]
  rfl

theorem recv_remove_step (runtime : Runtime World) (p : Program) (state : State World)
    {value : FullVal} {remaining : Mailbox}
    (fetched : p.fetch state.frame.point = some (.reference (.prim ⟨.removeMessage, [], [], none⟩)))
    (removes : state.process.mailbox.remove = some (value, remaining)) :
    step runtime p state = .next [.evRecv state.process.pid value]
      { state.advance with process := { state.process with mailbox := remaining } } := by
  rw [step_of_fetch runtime p state fetched]
  simp only [exec, FullSsa.exec, FullSsa.execPrim, List.mapM_nil, Prim.eval, evalIndependent, removes]
  rfl

theorem recv_wait_zero (runtime : Runtime World) (p : Program) (state : State World)
    {duration : FullSsa.Operand} {timeout : Nat}
    (fetched : p.fetch state.frame.point = some (.recvWait duration timeout))
    (read : duration.read state.frame.regs = some (.int 0))
    (empty : (state.process.fetchSignals runtime).mailbox.peek = none) :
    step runtime p state = .next [] { state.atPc timeout with
      process := { (state.process.fetchSignals runtime) with mailbox := (state.process.fetchSignals runtime).mailbox.reset } } := by
  rw [step_of_fetch runtime p state fetched]
  simp [exec, execWait, read, waitExpires, FullSsa.waitExpires, FullSsa.waitExpiresFetched, waitTimeout, waitTimeoutFetched, timeoutValue, empty, State.atPc, State.advance]

/-- A positive timed wait either stays suspended at its wait row or
redirects to the linked timeout row and resets the mailbox scan. -/
theorem recv_wait_idle (runtime : Runtime World) (p : Program) (state : State World)
    {duration : FullSsa.Operand} {value : FullVal} {ticks timeout : Nat}
    {world : World} {outcome : WaitOutcome}
    (fetched : p.fetch state.frame.point = some (.recvWait duration timeout))
    (read : duration.read state.frame.regs = some value)
    (valid : timeoutValue runtime value = some (some ticks)) (positive : ticks ≠ 0)
    (empty : (state.process.fetchSignals runtime).mailbox.peek = none)
    (waiting : runtime.wait (state.process.fetchSignals runtime).world state.process.pid (some ticks) = (outcome, world)) :
    (outcome = .blocked → step runtime p state =
      .blocked [.evYield] { state with process := { (state.process.fetchSignals runtime) with world } }) ∧
    (outcome = .timedOut → step runtime p state =
      .next [.evYield] { state.atPc timeout with
        process := { (state.process.fetchSignals runtime) with world, mailbox := (state.process.fetchSignals runtime).mailbox.reset } }) := by
  constructor <;> intro idle <;> subst outcome
  all_goals
    rw [step_of_fetch runtime p state fetched]
    simp [exec, execWait, read, waitExpires, FullSsa.waitExpires, FullSsa.waitExpiresFetched, waitTimeout, waitTimeoutFetched, valid, empty, positive, waiting,
      State.atPc, State.advance]

private theorem exec_wait_ready (runtime : Runtime World) (p : Program) (state : State World)
    {value : FullVal} {ticks timeout : Option Nat} {resumeEdge : FullSsa.Edge}
    (valid : timeoutValue runtime value = some ticks)
    (ready : (state.process.fetchSignals runtime).mailbox.peek.isSome = true)
    (resume : p.fetch state.advance.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) resumeEdge resumeEdge)))) :
    execWait runtime p state value timeout = FullSsa.execEdge runtime (state.fetchSignals runtime).advance resumeEdge := by
  have waited : waitTimeout runtime state state.advance.frame.point.pc value = .next [] (state.fetchSignals runtime).advance := by
    simp [waitTimeout, waitTimeoutFetched, valid, ready, jump, State.advance, State.atPc]
  change p.fetch (state.fetchSignals runtime).advance.frame.point = _ at resume
  cases ticks <;> simp [execWait, waited, valid, waitExpires, FullSsa.waitExpires, FullSsa.waitExpiresFetched, ready, resume] <;>
    cases FullSsa.execEdge runtime (state.fetchSignals runtime).advance resumeEdge <;> rfl

theorem recv_wait_ready (runtime : Runtime World) (p : Program) (state : State World)
    {duration : FullSsa.Operand} {timeout : Nat} {value : FullVal} {ticks : Option Nat}
    {resumeEdge : FullSsa.Edge}
    (fetched : p.fetch state.frame.point = some (.recvWait duration timeout))
    (read : duration.read state.frame.regs = some value)
    (valid : timeoutValue runtime value = some ticks)
    (ready : (state.process.fetchSignals runtime).mailbox.peek.isSome = true)
    (resume : p.fetch state.advance.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) resumeEdge resumeEdge)))) :
    step runtime p state = FullSsa.execEdge runtime (state.fetchSignals runtime).advance resumeEdge := by
  rw [step_of_fetch runtime p state fetched]
  simpa only [exec, read] using exec_wait_ready runtime p state (timeout := some timeout) valid ready resume

def recvArrivedState (state : State World) (messages : List (Bool × FullVal))
    (world : World) : State World :=
  let mailbox := messages.foldl (fun mb (priority, msg) => mb.enqueue priority msg)
    state.process.mailbox
  { state.advance with process := { state.process with world := world, mailbox := mailbox } }

private theorem exec_wait_arrived (runtime : Runtime World) (p : Program) (state : State World)
    {value : FullVal} {ticks timeout : Option Nat}
    {messages : List (Bool × FullVal)} {world : World} {resumeEdge : FullSsa.Edge}
    (valid : timeoutValue runtime value = some ticks) (positive : ticks ≠ some 0)
    (empty : (state.process.fetchSignals runtime).mailbox.peek = none)
    (arrival : runtime.wait (state.process.fetchSignals runtime).world state.process.pid ticks = (.arrived messages, world))
    (resume : p.fetch state.advance.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) resumeEdge resumeEdge)))) :
    execWait runtime p state value timeout =
      (FullSsa.execEdge runtime (recvArrivedState (state.fetchSignals runtime) messages world) resumeEdge).prepend [.evYield] := by
  have waited : waitTimeout runtime state state.advance.frame.point.pc value =
      .next [.evYield] (recvArrivedState (state.fetchSignals runtime) messages world) := by
    simp [waitTimeout, waitTimeoutFetched, valid, empty, positive, arrival, jump, State.advance, State.atPc,
      recvArrivedState, TracedStep.prepend]
  have unexpired : waitExpires runtime state value = false := by
    cases ticks with
    | none => simp [waitExpires, FullSsa.waitExpires, FullSsa.waitExpiresFetched, valid]
    | some ticks =>
      have nonzero : ticks ≠ 0 := fun h => positive (congrArg some h)
      simp [waitExpires, FullSsa.waitExpires, FullSsa.waitExpiresFetched, valid, empty, nonzero, arrival]
  change p.fetch (recvArrivedState (state.fetchSignals runtime) messages world).frame.point = _ at resume
  simp [execWait, waited, valid, unexpired, resume]

theorem recv_wait_arrived (runtime : Runtime World) (p : Program) (state : State World)
    {duration : FullSsa.Operand} {value : FullVal} {ticks : Option Nat} {timeout : Nat}
    {messages : List (Bool × FullVal)} {world : World} {resumeEdge : FullSsa.Edge}
    (fetched : p.fetch state.frame.point = some (.recvWait duration timeout))
    (read : duration.read state.frame.regs = some value)
    (valid : timeoutValue runtime value = some ticks) (positive : ticks ≠ some 0)
    (empty : (state.process.fetchSignals runtime).mailbox.peek = none)
    (arrival : runtime.wait (state.process.fetchSignals runtime).world state.process.pid ticks = (.arrived messages, world))
    (resume : p.fetch state.advance.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) resumeEdge resumeEdge)))) :
    step runtime p state =
      (FullSsa.execEdge runtime (recvArrivedState (state.fetchSignals runtime) messages world) resumeEdge).prepend [.evYield] := by
  rw [step_of_fetch runtime p state fetched]
  simpa only [exec, read] using exec_wait_arrived runtime p state
    (timeout := some timeout) valid positive empty arrival resume

/-- An unbounded wait enqueues arrivals and executes the ordinary linked
resume edge with its full argument list. -/
theorem recv_wait_forever_arrived (runtime : Runtime World) (p : Program) (state : State World)
    {messages : List (Bool × FullVal)} {world : World} {resumeEdge : FullSsa.Edge}
    (fetched : p.fetch state.frame.point = some .recvWaitForever)
    (empty : (state.process.fetchSignals runtime).mailbox.peek = none)
    (arrival : runtime.wait (state.process.fetchSignals runtime).world state.process.pid none = (.arrived messages, world))
    (resume : p.fetch state.advance.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) resumeEdge resumeEdge)))) :
    step runtime p state =
      (FullSsa.execEdge runtime (recvArrivedState (state.fetchSignals runtime) messages world) resumeEdge).prepend [.evYield] := by
  rw [step_of_fetch runtime p state fetched]
  simpa only [exec] using exec_wait_arrived runtime p state
    (value := .atom runtime.infinityAtom) (ticks := none) (timeout := none)
    (by simp [timeoutValue]) (by decide) empty arrival resume

theorem recv_wait_forever_ready (runtime : Runtime World) (p : Program) (state : State World)
    {resumeEdge : FullSsa.Edge}
    (fetched : p.fetch state.frame.point = some .recvWaitForever)
    (ready : (state.process.fetchSignals runtime).mailbox.peek.isSome = true)
    (resume : p.fetch state.advance.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) resumeEdge resumeEdge)))) :
    step runtime p state = FullSsa.execEdge runtime (state.fetchSignals runtime).advance resumeEdge := by
  rw [step_of_fetch runtime p state fetched]
  simpa only [exec] using exec_wait_ready runtime p state
    (value := .atom runtime.infinityAtom) (ticks := none) (timeout := none)
    (by simp [timeoutValue]) ready resume

theorem recv_wait_forever_blocked (runtime : Runtime World) (p : Program) (state : State World)
    {world : World} (fetched : p.fetch state.frame.point = some .recvWaitForever)
    (empty : (state.process.fetchSignals runtime).mailbox.peek = none)
    (waiting : runtime.wait (state.process.fetchSignals runtime).world state.process.pid none = (.blocked, world)) :
    step runtime p state = .blocked [.evYield] { state with process := { (state.process.fetchSignals runtime) with world } } := by
  rw [step_of_fetch runtime p state fetched]
  simp [exec, execWait, waitTimeout, waitTimeoutFetched, timeoutValue, empty, waiting]

/-- Continue from the state written by LOOP_REC to the exact result of the
chosen scan path. A blocked wait never supplies a terminal run. -/
theorem recv_peek_terminal_run (runtime : Runtime World) (p : Program) (state : State World)
    {message flag fuel : Nat} {events : Trace} {final : Final}
    (fetched : p.fetch state.frame.point = some (.recvPeek message flag))
    (ran : TracedStep.run (step runtime p) fuel (recvPeekState (state.fetchSignals runtime) message flag) =
      (events, some (.inl final))) :
    TracedStep.run (step runtime p) (fuel + 1) state = (events, some (.inl final)) := by
  simp only [TracedStep.run, recv_peek_step runtime p state fetched, ran, List.nil_append]

theorem recv_wait_arrived_terminal_run (runtime : Runtime World) (p : Program) (state : State World)
    {duration : FullSsa.Operand} {value : FullVal} {ticks : Option Nat} {timeout fuel : Nat}
    {messages : List (Bool × FullVal)} {world : World} {resumeEdge : FullSsa.Edge}
    {next : State World} {resumeEvents events : Trace} {final : Final}
    (fetched : p.fetch state.frame.point = some (.recvWait duration timeout))
    (read : duration.read state.frame.regs = some value)
    (valid : timeoutValue runtime value = some ticks) (positive : ticks ≠ some 0)
    (empty : (state.process.fetchSignals runtime).mailbox.peek = none)
    (arrival : runtime.wait (state.process.fetchSignals runtime).world state.process.pid ticks = (.arrived messages, world))
    (resume : p.fetch state.advance.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) resumeEdge resumeEdge))))
    (resumed : FullSsa.execEdge runtime (recvArrivedState (state.fetchSignals runtime) messages world) resumeEdge =
      .next resumeEvents next)
    (ran : TracedStep.run (step runtime p) fuel next = (events, some (.inl final))) :
    TracedStep.run (step runtime p) (fuel + 1) state =
      (.evYield :: (resumeEvents ++ events), some (.inl final)) := by
  simp only [TracedStep.run, recv_wait_arrived runtime p state fetched read valid positive empty
    arrival resume, resumed, TracedStep.prepend, ran, List.nil_append, List.cons_append]

theorem recv_wait_forever_arrived_terminal_run (runtime : Runtime World) (p : Program) (state : State World)
    {fuel : Nat} {messages : List (Bool × FullVal)} {world : World} {resumeEdge : FullSsa.Edge}
    {next : State World} {resumeEvents events : Trace} {final : Final}
    (fetched : p.fetch state.frame.point = some .recvWaitForever)
    (empty : (state.process.fetchSignals runtime).mailbox.peek = none)
    (arrival : runtime.wait (state.process.fetchSignals runtime).world state.process.pid none = (.arrived messages, world))
    (resume : p.fetch state.advance.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) resumeEdge resumeEdge))))
    (resumed : FullSsa.execEdge runtime (recvArrivedState (state.fetchSignals runtime) messages world) resumeEdge =
      .next resumeEvents next)
    (ran : TracedStep.run (step runtime p) fuel next = (events, some (.inl final))) :
    TracedStep.run (step runtime p) (fuel + 1) state =
      (.evYield :: (resumeEvents ++ events), some (.inl final)) := by
  simp only [TracedStep.run, recv_wait_forever_arrived runtime p state fetched empty arrival resume,
    resumed, TracedStep.prepend, ran, List.nil_append, List.cons_append]

end BeamcProofs.Sim.BeamToSsa.LiftSsaExt

namespace BeamcProofs.Sim.EndToEnd

open Spec FullMachine
open Spec.Mach (LTS)
open BeamToSsa
open BeamcProofs.Opt.FullPassSound (eraseRuntimeEvents)

/-- A terminating receive path from a linked LOOP_REC supplies the exact
result for the canonical source and selected native run. -/
theorem SelectedLiftRefinement.canonicalExtended_receive {World : Type} {isa : LTS}
    {abi : EventABI isa.St World} {runtime : Runtime World} {reds : RedsBackend isa.St}
    {costs machStep} {selected : TraceSelection isa abi runtime reds costs machStep}
    {native : EventState isa.St World} {p : BeamcCore.Opt.ssa.SsaProgram} {external : Exports}
    {lifted : LiftSsaExt.Program} {start sourceStart : State World}
    (verified : SelectedLiftRefinement selected native p external lifted start)
    {plan : BeamcCore.Lift.ssa.program.LiftPlan} {link : Frontend.Linkage}
    {literals : Nat → List (Option FullVal)} {raw : LiftGuard.SourceProgram}
    {names : LiftSourceNames.ModuleNames} {foldSites : Point → Bool}
    (projected : LiftSourceNames.projectModules link plan literals = some (raw, names))
    (agreement : LiftMixed.StatesAgree p lifted sourceStart start)
    (coverage : LiftReverse.Coverage p runtime
      (LiftIndirect.foldClosureTails foldSites (LiftSourceNames.canonicalModules names raw))
      lifted sourceStart (some start))
    {message flag liftFuel : Nat} {liftEvents nativeEvents : Trace} {expected actual : Final}
    (fetched : lifted.fetch start.frame.point = some (.recvPeek message flag))
    (ran : TracedStep.run (LiftSsaExt.step runtime lifted) liftFuel
      (LiftSsaExt.recvPeekState (start.fetchSignals runtime) message flag) = (liftEvents, some (.inl expected)))
    (completed : SelectedTermination selected.group selected.stops native nativeEvents actual) :
    actual = expected ∧
      ∃ fuel events, TracedStep.run (LiftGuard.sourceStep runtime (LiftSourceNames.canonicalModules names raw))
        fuel sourceStart = (events, some (.inl expected)) ∧
        eraseRuntimeEvents events = eraseRuntimeEvents liftEvents :=
  verified.canonicalExtended_terminal projected agreement coverage
    (LiftSsaExt.recv_peek_terminal_run runtime lifted start fetched ran) completed

/-- A linked timed wait that wakes on message arrival preserves the exact
terminal result, including the resumed edge's argument writes and trace. -/
theorem SelectedLiftRefinement.canonicalExtended_receive_arrived {World : Type} {isa : LTS}
    {abi : EventABI isa.St World} {runtime : Runtime World} {reds : RedsBackend isa.St}
    {costs machStep} {selected : TraceSelection isa abi runtime reds costs machStep}
    {native : EventState isa.St World} {p : BeamcCore.Opt.ssa.SsaProgram} {external : Exports}
    {lifted : LiftSsaExt.Program} {start sourceStart : State World}
    (verified : SelectedLiftRefinement selected native p external lifted start)
    {plan : BeamcCore.Lift.ssa.program.LiftPlan} {link : Frontend.Linkage}
    {literals : Nat → List (Option FullVal)} {raw : LiftGuard.SourceProgram}
    {names : LiftSourceNames.ModuleNames} {foldSites : Point → Bool}
    (projected : LiftSourceNames.projectModules link plan literals = some (raw, names))
    (agreement : LiftMixed.StatesAgree p lifted sourceStart start)
    (coverage : LiftReverse.Coverage p runtime
      (LiftIndirect.foldClosureTails foldSites (LiftSourceNames.canonicalModules names raw))
      lifted sourceStart (some start))
    {duration : Spec.FullSsa.Operand} {value : FullVal} {ticks : Option Nat} {timeout liftFuel : Nat}
    {messages : List (Bool × FullVal)} {world : World} {resumeEdge : Spec.FullSsa.Edge}
    {next : State World} {resumeEvents liftEvents nativeEvents : Trace} {expected actual : Final}
    (fetched : lifted.fetch start.frame.point = some (.recvWait duration timeout))
    (read : duration.read start.frame.regs = some value)
    (valid : timeoutValue runtime value = some ticks) (positive : ticks ≠ some 0)
    (empty : (start.process.fetchSignals runtime).mailbox.peek = none)
    (arrival : runtime.wait (start.process.fetchSignals runtime).world start.process.pid ticks = (.arrived messages, world))
    (resume : lifted.fetch start.advance.frame.point = some
      (.reference (.control (.condBr (.constant (.bool true)) resumeEdge resumeEdge))))
    (resumed : Spec.FullSsa.execEdge runtime (LiftSsaExt.recvArrivedState (start.fetchSignals runtime) messages world) resumeEdge =
      .next resumeEvents next)
    (ran : TracedStep.run (LiftSsaExt.step runtime lifted) liftFuel next =
      (liftEvents, some (.inl expected)))
    (completed : SelectedTermination selected.group selected.stops native nativeEvents actual) :
    actual = expected ∧
      ∃ fuel events, TracedStep.run (LiftGuard.sourceStep runtime (LiftSourceNames.canonicalModules names raw))
        fuel sourceStart = (events, some (.inl expected)) ∧
        eraseRuntimeEvents events = eraseRuntimeEvents (.evYield :: (resumeEvents ++ liftEvents)) :=
  verified.canonicalExtended_terminal projected agreement coverage
    (LiftSsaExt.recv_wait_arrived_terminal_run runtime lifted start fetched read valid positive empty
      arrival resume resumed ran) completed

/-- The resumed unbounded wait determines the exact canonical result. -/
theorem SelectedLiftRefinement.canonicalExtended_receive_forever_arrived {World : Type} {isa : LTS}
    {abi : EventABI isa.St World} {runtime : Runtime World} {reds : RedsBackend isa.St}
    {costs machStep} {selected : TraceSelection isa abi runtime reds costs machStep}
    {native : EventState isa.St World} {p : BeamcCore.Opt.ssa.SsaProgram} {external : Exports}
    {lifted : LiftSsaExt.Program} {start sourceStart next : State World}
    (verified : SelectedLiftRefinement selected native p external lifted start)
    {plan : BeamcCore.Lift.ssa.program.LiftPlan} {link : Frontend.Linkage}
    {literals : Nat → List (Option FullVal)} {raw : LiftGuard.SourceProgram}
    {names : LiftSourceNames.ModuleNames} {foldSites : Point → Bool}
    (projected : LiftSourceNames.projectModules link plan literals = some (raw, names))
    (agreement : LiftMixed.StatesAgree p lifted sourceStart start)
    (coverage : LiftReverse.Coverage p runtime
      (LiftIndirect.foldClosureTails foldSites (LiftSourceNames.canonicalModules names raw))
      lifted sourceStart (some start))
    {liftFuel : Nat} {messages : List (Bool × FullVal)} {world : World} {resumeEdge : FullSsa.Edge}
    {resumeEvents liftEvents nativeEvents : Trace} {expected actual : Final}
    (fetched : lifted.fetch start.frame.point = some .recvWaitForever)
    (empty : (start.process.fetchSignals runtime).mailbox.peek = none)
    (arrival : runtime.wait (start.process.fetchSignals runtime).world start.process.pid none = (.arrived messages, world))
    (resume : lifted.fetch start.advance.frame.point = some
      (.reference (.control (.condBr (.constant (.bool true)) resumeEdge resumeEdge))))
    (resumed : FullSsa.execEdge runtime (LiftSsaExt.recvArrivedState (start.fetchSignals runtime) messages world) resumeEdge =
      .next resumeEvents next)
    (ran : TracedStep.run (LiftSsaExt.step runtime lifted) liftFuel next = (liftEvents, some (.inl expected)))
    (completed : SelectedTermination selected.group selected.stops native nativeEvents actual) :
    actual = expected ∧
      ∃ fuel events, TracedStep.run (LiftGuard.sourceStep runtime (LiftSourceNames.canonicalModules names raw))
        fuel sourceStart = (events, some (.inl expected)) ∧
        eraseRuntimeEvents events = eraseRuntimeEvents (.evYield :: (resumeEvents ++ liftEvents)) :=
  verified.canonicalExtended_terminal projected agreement coverage
    (LiftSsaExt.recv_wait_forever_arrived_terminal_run runtime lifted start fetched empty arrival
      resume resumed ran) completed

end BeamcProofs.Sim.EndToEnd
