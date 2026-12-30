import BeamcProofs.Sim.EndToEnd.LiftOptimizerCompactionTrace
import BeamcProofs.Sim.EndToEnd.LiftOptimizerHandlerCompaction
import BeamcProofs.Sim.EndToEnd.LiftOptimizerReceiveCompaction
import BeamcProofs.Sim.EndToEnd.LiftOptimizerSelectCompaction

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.EndToEnd

open Aeneas Aeneas.Std BeamcCore.Opt Result
open Spec FullMachine
open BeamToSsa.LiftSsaExt
open BeamcProofs.Opt.Extracted
open ProgramSimulation (Steps)

variable {World : Type}

/-- Bind the step of a retained SELECT row to the relocated target
reported by `remove_unreachable_linked_switch`. -/
theorem CompactionSegment.select {runtime : Runtime World} {before after : Program}
    {state next : State World} {pc dest : Nat} {events : Trace}
    (source : step runtime before state = .next events next)
    (dispatch : step runtime after (state.atPc pc) =
      match step runtime before state with
      | .next trace target => .next trace (target.atPc dest)
      | other => other) :
    CompactionSegment runtime before after events state (state.atPc pc) next (next.atPc dest) :=
  .single source (by rwa [source] at dispatch)

private theorem steps_of_receive_pair {runtime : Runtime World} {p : Program}
    {state next : State World} {events : Trace}
    (pair : execReceivePair runtime p state = .next events next) :
    Steps (step runtime p) state events next := by
  unfold execReceivePair at pair
  cases peek : step runtime p state with
  | done | blocked | stuck => simp [peek] at pair
  | next first go =>
    cases branch : step runtime p go with
    | done | blocked | stuck => simp [peek, branch, TracedStep.prepend] at pair
    | next last finish =>
      simp only [peek, branch, TracedStep.prepend, TracedStep.next.injEq] at pair
      obtain ⟨rfl, rfl⟩ := pair
      exact Steps.next peek (by simpa only [List.append_nil] using Steps.next branch (.refl finish))

/-- The two-row LOOP_REC transfer is one segment of the replay. -/
theorem CompactionSegment.peek {runtime : Runtime World} {before after : Program}
    {state next : State World} {pc dest : Nat} {events : Trace}
    (source : execReceivePair runtime before state = .next events next)
    (dispatch : execReceivePair runtime after (state.atPc pc) =
      relocateReceiveStep dest pc (execReceivePair runtime before state)) :
    CompactionSegment runtime before after events state (state.atPc pc) next (next.atPc dest) :=
  ⟨steps_of_receive_pair source, steps_of_receive_pair (by rwa [source] at dispatch)⟩

/-- A continuing WAIT transfer can be a wake-up or a timed-out branch. -/
theorem CompactionSegment.wait {runtime : Runtime World} {before after : Program}
    {state next : State World} {pc dest : Nat} {events : Trace}
    (source : step runtime before state = .next events next)
    (resumed : step runtime after (state.atPc pc) =
      relocateReceiveStep dest pc (step runtime before state)) :
    CompactionSegment runtime before after events state (state.atPc pc) next (next.atPc dest) :=
  .single source (by rwa [source] at resumed)

/-- Relocate an active instruction and install the corresponding pending
exception from the relocated handler entry. -/
def atPcWithCaught (state : State World) (pc : Nat) (caught : Option (Handler × Exception)) :
    State World :=
  let next := state.atPc pc
  { next with frame := { next.frame with caught } }

/-- A shared reduction check consumes the same budget and preserves any
pending exception while execution advances to the next retained row. -/
theorem CompactionSegment.reductions (runtime : Runtime World) {before after : Program}
    (state : State World) (pc cost : Nat) (caught : Option (Handler × Exception))
    (left : before.fetch state.frame.point = some (.reference (.control (.checkReductions cost))))
    (right : after.fetch (atPcWithCaught state pc caught).frame.point =
      some (.reference (.control (.checkReductions cost)))) :
    let charged := state.charge runtime cost
    CompactionSegment runtime before after charged.1 state (atPcWithCaught state pc caught)
      charged.2.advance (atPcWithCaught charged.2.advance (pc + 1) caught) := by
  apply CompactionSegment.single
  · rw [step_of_fetch runtime before state left]
    rfl
  · rw [step_of_fetch runtime after (atPcWithCaught state pc caught) right]
    rfl

/-- A successful ordinary primitive writes the same parallel results and
applies the same process effects at either retained instruction site. -/
theorem CompactionSegment.primitive (runtime : Runtime World) {before after : Program}
    (state : State World) (pc : Nat) {body : FullSsa.PrimBlock}
    {values definitions : List FullVal} {process : Process World} {events : Trace}
    {regs : RegFile}
    (left : before.fetch state.frame.point = some (.reference (.prim body)))
    (right : after.fetch (state.atPc pc).frame.point = some (.reference (.prim body)))
    (read : body.args.mapM (FullSsa.Operand.read state.frame.regs) = some values)
    (evaluated : body.op.eval runtime state.currentModule state.process values = .values definitions process events)
    (writes : FullSsa.bindResults state.frame.regs body.replacements definitions = some regs) :
    let next := { state.advance.withRegs regs with process }
    CompactionSegment runtime before after events state (state.atPc pc) next (next.atPc (pc + 1)) := by
  apply CompactionSegment.single
  · rw [step_of_fetch runtime before state left]
    simp [exec, FullSsa.exec, FullSsa.execPrim, read, evaluated, writes]
    rfl
  · rw [step_of_fetch runtime after (state.atPc pc) right]
    have sameRead : body.args.mapM (FullSsa.Operand.read (state.atPc pc).frame.regs) = some values := read
    have sameEval : body.op.eval runtime (state.atPc pc).currentModule (state.atPc pc).process values =
        .values definitions process events := evaluated
    have sameWrites : FullSsa.bindResults (state.atPc pc).frame.regs body.replacements definitions = some regs :=
      writes
    simp [exec, FullSsa.exec, FullSsa.execPrim, sameRead, sameEval, sameWrites]
    rfl

/-- Execute a linked immediate protected call fault, keeping the exact
payload and events while installing the relocated handler. -/
theorem CompactionSegment.caught_fault (runtime : Runtime World) {before after : Program}
    (state : State World) (pc : Nat) {oldCall newCall : FullSsa.Term}
    {oldEdge newEdge : ExceptionTarget} {exc : Exception} {events : Trace}
    (left : before.fetch state.frame.point = some (.caughtCall oldCall oldEdge))
    (right : after.fetch (state.atPc pc).frame.point = some (.caughtCall newCall newEdge))
    (clear : state.frame.handlers = [])
    (oldFault : ∀ u : State World, u.frame.regs = state.frame.regs →
      FullSsa.execTerm runtime before.tables u oldCall =
        ((u.charge runtime 1).2.raise exc).prepend ((u.charge runtime 1).1 ++ events))
    (newFault : ∀ u : State World, u.frame.regs = state.frame.regs →
      FullSsa.execTerm runtime after.tables u newCall =
        ((u.charge runtime 1).2.raise exc).prepend ((u.charge runtime 1).1 ++ events)) :
    let charged := state.charge runtime 1
    let land (edge : ExceptionTarget) :=
      { charged.2.atPc edge.pc with
        frame := { (charged.2.atPc edge.pc).frame with caught := some (edge.handler, exc) } }
    CompactionSegment runtime before after (charged.1 ++ events) state (state.atPc pc)
      (land oldEdge) (land newEdge) := by
  apply CompactionSegment.single
  · simpa only [exceptionEdge, TracedStep.prepend, List.append_nil] using
      caught_call_fault left clear oldFault
  · simpa only [exceptionEdge, TracedStep.prepend, List.append_nil, State.atPc, State.charge] using
      caught_call_fault right clear newFault

/-- The ordinary single-return row and the production singleton return vector. -/
inductive CompactionReturn : FullSsa.Term → FullSsa.Operand → Prop where
  | single (operand) : CompactionReturn (.ret operand) operand
  | singleton (operand) : CompactionReturn (.retMany [operand]) operand

private theorem linked_return_value (runtime : Runtime World) {p : Program}
    {state : State World} {operation : FullSsa.Term} {operand : FullSsa.Operand} {value : FullVal}
    (form : CompactionReturn operation operand)
    (fetched : p.fetch state.frame.point = some (.reference (.control operation)))
    (read : operand.read state.frame.regs = some value) (top : state.stack = []) :
    step runtime p state = .done [.evReturn value] (.returned value) := by
  rw [step_of_fetch runtime p state fetched]
  cases form <;> simp [exec, Program.returnInput, FullSsa.execTerm, read, returnValue, returnValues, top]

/-- A related, linked top-level return supplies the common final result
without requiring a separate target execution proof. -/
theorem compacted_return_term (runtime : Runtime World) {before after : Program}
    {source target : ssa.SsaFunction} {layout : RemoveUnreachable.Layout source target} {base : Nat}
    {s t : State World} {operation : FullSsa.Term} {operand : FullSsa.Operand} {value : FullVal}
    (form : CompactionReturn operation operand)
    (related : CompactionState layout base s t)
    (left : before.fetch s.frame.point = some (.reference (.control operation)))
    (right : after.fetch t.frame.point = some (.reference (.control operation)))
    (read : operand.read s.frame.regs = some value)
    (top : s.stack = []) :
    step runtime before s = .done [.evReturn value] (.returned value) ∧
      step runtime after t = .done [.evReturn value] (.returned value) := by
  have top' : t.stack = [] := related.stack.trans top
  have read' : operand.read t.frame.regs = some value := by rwa [related.regs]
  exact ⟨linked_return_value runtime form left read top, linked_return_value runtime form right read' top'⟩

theorem compacted_return (runtime : Runtime World) {before after : Program}
    {source target : ssa.SsaFunction} {layout : RemoveUnreachable.Layout source target} {base : Nat}
    {s t : State World} {operand : FullSsa.Operand} {value : FullVal}
    (related : CompactionState layout base s t)
    (left : before.fetch s.frame.point = some (.reference (.control (.ret operand))))
    (right : after.fetch t.frame.point = some (.reference (.control (.ret operand))))
    (read : operand.read s.frame.regs = some value) (top : s.stack = []) :
    step runtime before s = .done [.evReturn value] (.returned value) ∧
      step runtime after t = .done [.evReturn value] (.returned value) :=
  compacted_return_term runtime (.single operand) related left right read top

/-- Read the common reduction prefix from the actual extended link. -/
theorem linked_reduction_fetch {core : ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {rows : Nat → Array Block} {f : ssa.SsaFunction}
    {base row column : Nat} {block : ssa.SsaBlock} {cost : U32}
    (linked : program (funIndex := none) core external = some (.extended tables rows))
    (member : f ∈ core.functions.val) (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    (blockAt : f.blocks.val[row]? = some block)
    (present : block.instrs.val[column]? = some (.RedsCheck cost)) :
    (Program.extended tables rows).fetch
      ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base row + column⟩ =
        some (.reference (.control (.checkReductions cost.val))) := by
  obtain ⟨_, _, _, _, _, sites⟩ := linked_rows_at linked member placed _ _ blockAt
  obtain ⟨_, lower, fetch⟩ := sites column _ present
  cases lower
  exact fetch

/-- The unchanged prefix of a compacted handler executes the reduction
check on the relocated state, retaining its pending exception. -/
theorem retained_reduction_segment {World : Type} (runtime : Runtime World)
    {source target : ssa.SsaFunction} {layout : RemoveUnreachable.Layout source target}
    {beforeCore afterCore : ssa.SsaProgram} {external : Exports}
    {beforeTables afterTables : FullSsa.Program} {beforeRows afterRows : Nat → Array Block}
    {base row column : Nat} {body : ssa.SsaBlock} {cost : U32}
    (state : State World) (caught : Option (Handler × Exception))
    (beforeLinked : program (funIndex := none) beforeCore external = some (.extended beforeTables beforeRows))
    (afterLinked : program (funIndex := none) afterCore external = some (.extended afterTables afterRows))
    (beforeMember : source ∈ beforeCore.functions.val) (afterMember : target ∈ afterCore.functions.val)
    (beforePlaced : CoreToFullSsa.ModuleFunctionAt beforeCore source base)
    (afterPlaced : CoreToFullSsa.ModuleFunctionAt afterCore target base)
    (atBody : source.blocks.val[row]? = some body)
    (live : Reaches layout.graph row)
    (present : body.instrs.val[column]? = some (.RedsCheck cost))
    (point : state.frame.point = ⟨source.mod_atom.val, CoreToFullSsa.blockPc source base row + column⟩) :
    ∃ dense, layout.ids.val[row]? = some dense ∧
      let pc := CoreToFullSsa.blockPc target base dense.val + column
      let charged := state.charge runtime cost.val
      CompactionSegment runtime (.extended beforeTables beforeRows) (.extended afterTables afterRows)
        charged.1 state (atPcWithCaught state pc caught) charged.2.advance
        (atPcWithCaught charged.2.advance (pc + 1) caught) := by
  obtain ⟨dense, output, _, mapped, outAt, _, _, remap, _⟩ := layout.retained atBody live
  obtain ⟨_, sites⟩ := RemoveUnreachable.remapped_instruction_rows remap
  obtain ⟨updated, updatedAt, renamed⟩ := sites column _ present
  rw [RemoveUnreachable.optimizer_remap_instruction] at renamed
  have same : .RedsCheck cost = updated := Result.ok_injective renamed
  subst updated
  have sameModule := congrArg ssa.SsaFunction.mod_atom layout.shape
  let pc := CoreToFullSsa.blockPc target base dense.val + column
  have left := linked_reduction_fetch beforeLinked beforeMember beforePlaced atBody present
  have right := linked_reduction_fetch afterLinked afterMember afterPlaced outAt updatedAt
  rw [sameModule] at right
  refine ⟨dense, mapped, CompactionSegment.reductions runtime state pc cost.val caught ?_ ?_⟩
  · rwa [point]
  · simpa only [atPcWithCaught, State.atPc, point, pc] using right

/-- Follow the linked ordinary jump in a compacted TRY or CATCH trampoline. -/
theorem CompactionSegment.handler_jump (runtime : Runtime World)
    {before after : Program} {moduleAtom oldJump newJump oldReader newReader : Nat}
    {left right : FullSsa.Edge} {kind : HandlerKind} {writes : List Nat}
    {state next : State World} {events : Trace} (caught : Option (Handler × Exception))
    (oldCode : LinkedProtectedHandler before moduleAtom oldJump oldReader left kind writes)
    (newCode : LinkedProtectedHandler after moduleAtom newJump newReader right kind writes)
    (point : state.frame.point = ⟨moduleAtom, oldJump⟩)
    (bindings : right.arguments = left.arguments)
    (direction : right.target ≤ newJump ↔ left.target ≤ oldJump)
    (ran : step runtime before state = .next events next) :
    CompactionSegment runtime before after events state (atPcWithCaught state newJump caught)
      next (atPcWithCaught next right.target caught) := by
  have leftAt : before.fetch state.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) left left))) := by
    rw [point]
    exact oldCode.leap
  have rightAt : after.fetch (atPcWithCaught state newJump caught).frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) right right))) := by
    simp only [atPcWithCaught, State.atPc, point]
    exact newCode.leap
  have first : FullSsa.execEdge runtime state left = .next events next := by
    rw [step_of_fetch runtime before state leftAt] at ran
    exact ran
  have compare : FullSsa.execEdge runtime (atPcWithCaught state newJump caught) right =
      match FullSsa.execEdge runtime state left with
      | .next events finish => .next events (atPcWithCaught finish right.target caught)
      | other => other := by
    unfold FullSsa.execEdge
    simp only [bindings, atPcWithCaught, State.atPc]
    split
    · rfl
    · by_cases backward : left.target ≤ oldJump
      · have same := direction.mpr backward
        simp [jump, same, backward, State.withRegs, State.atPc, State.charge, point]
      · have same : ¬ right.target ≤ newJump := mt direction.mp backward
        simp [jump, same, backward, State.withRegs, State.atPc, point]
  apply CompactionSegment.single ran
  rw [step_of_fetch runtime after (atPcWithCaught state newJump caught) rightAt]
  change FullSsa.execEdge runtime (atPcWithCaught state newJump caught) right = _
  rw [compare, first]

/-- Read and clear a pending exception after either handler layout. -/
theorem CompactionSegment.handler_landing (runtime : Runtime World)
    {before after : Program} {moduleAtom oldJump newJump oldReader newReader : Nat}
    {left right : FullSsa.Edge} {kind : HandlerKind} {writes : List Nat}
    {state : State World} {oldHandler newHandler : Handler} {exc : Exception} {regs : RegFile}
    (oldCode : LinkedProtectedHandler before moduleAtom oldJump oldReader left kind writes)
    (newCode : LinkedProtectedHandler after moduleAtom newJump newReader right kind writes)
    (point : state.frame.point = ⟨moduleAtom, oldReader⟩)
    (pending : state.frame.caught = some (oldHandler, exc))
    (oldKind : oldHandler.kind = kind) (newKind : newHandler.kind = kind)
    (writesAt : FullSsa.bindResults state.frame.regs writes (landingValues runtime kind exc) = some regs) :
    let ready := atPcWithCaught state newReader (some (newHandler, exc))
    let next := { state.advance with frame := { state.advance.frame with regs, caught := none } }
    CompactionSegment runtime before after [] state ready next (next.atPc (newReader + 1)) := by
  have readOld : before.fetch state.frame.point = some (.landing kind writes) := by rw [point]; exact oldCode.reader
  have ran := landing_step runtime before state readOld pending oldKind writesAt
  have replay := oldCode.compacted_landing runtime state newCode point pending oldKind newKind writesAt
  exact .single ran (by rwa [ran] at replay)

/-- Replay an exact finite trace and return the same top-level value
through both production layouts. The no-op branch uses the original run.
The changed branch uses segment certificates for the linked sites visited. -/
theorem remove_unreachable_linked_return_term {source target : ssa.SsaFunction}
    {beforeCore afterCore : ssa.SsaProgram} {external : Exports} {before after : Program}
    {base : Nat} {index : Usize} (runtime : Runtime World) {s t endS endT : State World} {events : Trace}
    {operation : FullSsa.Term} {operand : FullSsa.Operand} {value : FullVal}
    (form : CompactionReturn operation operand)
    (compacted : opt.rewrite.remove_unreachable source = ok target)
    (left : program (funIndex := none) beforeCore external = some before) (right : program (funIndex := none) afterCore external = some after)
    (selected : beforeCore.functions.val[index.val]? = some source)
    (writeback : afterCore = { beforeCore with functions := beforeCore.functions.set index target })
    (identity : target = source → s = t ∧ endS = endT)
    (original : Steps (step runtime before) s events endS)
    (covered : ∀ layout : RemoveUnreachable.Layout source target,
      CompactionTrace layout base runtime before after s t events endS endT)
    (leftReturn : before.fetch endS.frame.point = some (.reference (.control operation)))
    (rightReturn : target ≠ source → after.fetch endT.frame.point = some (.reference (.control operation)))
    (reads : operand.read endS.frame.regs = some value) (top : endS.stack = []) :
    ∃ fuelBefore fuelAfter,
      TracedStep.run (step runtime before) fuelBefore s =
        (events ++ [.evReturn value], some (.inl (.returned value))) ∧
      TracedStep.run (step runtime after) fuelAfter t =
        (events ++ [.evReturn value], some (.inl (.returned value))) := by
  have prefixRun := remove_unreachable_linked_trace runtime compacted left right selected writeback
    identity original covered
  by_cases unchanged : target = source
  · obtain ⟨rfl, rfl⟩ := identity unchanged
    have coreEq := compaction_identity_writeback selected writeback unchanged
    rw [coreEq] at right
    cases Option.some.inj (left.symm.trans right)
    have finished := linked_return_value runtime form leftReturn reads top
    exact prefixRun.terminal finished finished
  · obtain ⟨layout⟩ := (RemoveUnreachable.production_layout compacted).resolve_left unchanged
    obtain ⟨sourceDone, targetDone⟩ := compacted_return_term runtime form (covered layout).steps.2
      leftReturn (rightReturn unchanged) reads top
    exact prefixRun.terminal sourceDone targetDone

/-- Replay an exact finite trace and return the same top-level value
through both production layouts. The no-op branch uses the original run.
The changed branch uses segment certificates for the linked sites visited. -/
theorem remove_unreachable_linked_return {source target : ssa.SsaFunction}
    {beforeCore afterCore : ssa.SsaProgram} {external : Exports} {before after : Program}
    {base : Nat} {index : Usize} (runtime : Runtime World) {s t endS endT : State World} {events : Trace}
    {operand : FullSsa.Operand} {value : FullVal}
    (compacted : opt.rewrite.remove_unreachable source = ok target)
    (left : program (funIndex := none) beforeCore external = some before) (right : program (funIndex := none) afterCore external = some after)
    (selected : beforeCore.functions.val[index.val]? = some source)
    (writeback : afterCore = { beforeCore with functions := beforeCore.functions.set index target })
    (identity : target = source → s = t ∧ endS = endT)
    (original : Steps (step runtime before) s events endS)
    (covered : ∀ layout : RemoveUnreachable.Layout source target,
      CompactionTrace layout base runtime before after s t events endS endT)
    (leftReturn : before.fetch endS.frame.point = some (.reference (.control (.ret operand))))
    (rightReturn : target ≠ source → after.fetch endT.frame.point = some (.reference (.control (.ret operand))))
    (reads : operand.read endS.frame.regs = some value) (top : endS.stack = []) :
    ∃ fuelBefore fuelAfter,
      TracedStep.run (step runtime before) fuelBefore s =
        (events ++ [.evReturn value], some (.inl (.returned value))) ∧
      TracedStep.run (step runtime after) fuelAfter t =
        (events ++ [.evReturn value], some (.inl (.returned value))) :=
  remove_unreachable_linked_return_term runtime (.single operand) compacted left right selected
    writeback identity original covered leftReturn rightReturn reads top

/-- A protected direct entry followed by an explicit callee raise restores
the caller's stack and forwards the same exception to the relocated entry.
The saved continuations may have different PCs inside the segment. -/
theorem CompactionSegment.direct_raise (runtime : Runtime World) {before after : Program}
    (caller : State World) (site : Nat)
    {oldCallee newCallee : Nat} {args : List FullSsa.Operand} {destinations : List Nat}
    {oldEdge newEdge : ExceptionTarget} {values : List FullVal} {cls : ExcClass}
    {reason trace : FullSsa.Operand} {value traceback : FullVal}
    (left : before.fetch caller.frame.point =
      some (.caughtCall (.callDirect oldCallee args (.keepMany destinations)) oldEdge))
    (right : after.fetch (caller.atPc site).frame.point =
      some (.caughtCall (.callDirect newCallee args (.keepMany destinations)) newEdge))
    (clear : caller.frame.handlers = [])
    (reads : args.mapM (FullSsa.Operand.read caller.frame.regs) = some values)
    (raisesBefore : before.fetch ⟨caller.currentModule, oldCallee⟩ =
      some (.reference (.control (.throwException cls reason trace))))
    (raisesAfter : after.fetch ⟨caller.currentModule, newCallee⟩ =
      some (.reference (.control (.throwException cls reason trace))))
    (reasonRead : reason.read (fun slot => values[slot]?) = some value)
    (traceRead : trace.read (fun slot => values[slot]?) = some traceback) :
    let charged := caller.charge runtime 1
    let land (edge : ExceptionTarget) : State World :=
      ⟨handlerLanding caller.frame edge.handler [] ⟨cls, value, traceback⟩, caller.stack, charged.2.process⟩
    CompactionSegment runtime before after charged.1 caller (caller.atPc site) (land oldEdge) (land newEdge) := by
  constructor
  · exact caught_direct_raise_steps runtime before caller left clear reads raisesBefore reasonRead traceRead
  · simpa only [State.atPc, State.charge, handlerLanding] using
      caught_direct_raise_steps runtime after (caller.atPc site) right clear reads raisesAfter reasonRead traceRead

/-- Insert a selected switch edge into a replay directly from the
production compaction and the two links. -/
theorem remove_unreachable_select_segment
    {beforeCore afterCore : ssa.SsaProgram} {externalBefore externalAfter : Exports}
    {beforeTables afterTables : FullSsa.Program} {beforeRows afterRows : Nat → Array Block}
    {source target : ssa.SsaFunction} {base row : Nat} {entry old destination : ssa.SsaBlock}
    {selector : ssa.ValId} {kind : ssa.SwitchKind} {cases : alloc.vec.Vec ssa.SwitchCase}
    {fallback dest : U32} {args : alloc.vec.Vec ssa.ValId} {values : List ssa.ValId}
    {value : FullVal} {events : Trace} {state next : State World} (runtime : Runtime World)
    (rewritten : opt.rewrite.remove_unreachable source = ok target) (changed : target ≠ source)
    (beforeLinked : program (funIndex := none) beforeCore externalBefore = some (.extended beforeTables beforeRows))
    (afterLinked : program (funIndex := none) afterCore externalAfter = some (.extended afterTables afterRows))
    (beforeMember : source ∈ beforeCore.functions.val) (afterMember : target ∈ afterCore.functions.val)
    (beforePlaced : CoreToFullSsa.ModuleFunctionAt beforeCore source base)
    (afterPlaced : CoreToFullSsa.ModuleFunctionAt afterCore target base)
    (entryAt : source.blocks.val[0]? = some entry) (oldAt : source.blocks.val[row]? = some old)
    (reachable : ∀ graph, opt.cfg.all_succs source = ok graph → Reaches graph row)
    (control : old.term = .Switch selector kind cases fallback args)
    (selected : LiftCfgSimulation.switchChoice kind value cases fallback args = some (dest, values))
    (destAt : source.blocks.val[dest.val]? = some destination)
    (destInRange : dest < UScalar.cast .U32 source.blocks.len)
    (arity : destination.params.val.length = values.length)
    (point : state.frame.point = ⟨source.mod_atom.val, CoreToFullSsa.blockPc source base row + old.instrs.val.length⟩)
    (read : (CoreToFullSsa.operand entry.params.val selector).read state.frame.regs = some value)
    (ran : step runtime (.extended beforeTables beforeRows) state = .next events next) :
    ∃ (dense relocated : U32) (out : ssa.SsaBlock), target.blocks.val[dense.val]? = some out ∧
      CompactionSegment runtime (.extended beforeTables beforeRows) (.extended afterTables afterRows)
        events state (state.atPc (CoreToFullSsa.blockPc target base dense.val + out.instrs.val.length))
        next (next.atPc (CoreToFullSsa.blockPc target base relocated.val)) := by
  obtain ⟨dense, relocated, _, out, _, placed, _, _, dispatch⟩ := remove_unreachable_linked_switch runtime
    rewritten changed beforeLinked afterLinked beforeMember afterMember beforePlaced afterPlaced entryAt
    oldAt reachable control selected destAt destInRange arity state point read
  exact ⟨dense, relocated, out, placed, .select ran dispatch⟩

/-- A finite prefix ending in an unchanged blocking wait has the same
trace on both sides and suspends at the relocated wait row. -/
theorem CompactionSegment.blocked_wait {runtime : Runtime World} {before after : Program}
    {s t atWait suspended : State World} {pc dest : Nat} {events last : Trace}
    (prefixRun : CompactionSegment runtime before after events s t atWait (atWait.atPc pc))
    (blocked : step runtime before atWait = .blocked last suspended)
    (waited : step runtime after (atWait.atPc pc) =
      relocateReceiveStep dest pc (step runtime before atWait)) :
    ∃ fuelBefore fuelAfter,
      TracedStep.run (step runtime before) fuelBefore s = (events ++ last, some (.inr suspended)) ∧
      TracedStep.run (step runtime after) fuelAfter t =
        (events ++ last, some (.inr (suspended.atPc pc))) := by
  obtain ⟨n, hn⟩ := run_after_compaction_prefix prefixRun.source 1
  obtain ⟨m, hm⟩ := run_after_compaction_prefix prefixRun.target 1
  rw [blocked] at waited
  exact ⟨n, m, by simpa [TracedStep.run, blocked] using hn,
    by simpa [TracedStep.run, waited, relocateReceiveStep] using hm⟩

end BeamcProofs.Sim.EndToEnd
