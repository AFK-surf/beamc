import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.BeamToSsa.LiftCaughtTermination

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.BeamToSsa.LiftSsaExt

open Aeneas.Std BeamcCore.Opt
open Spec FullMachine
open BeamcProofs.Opt.Extracted
open ProgramSimulation (Steps)

open BeamcProofs.Opt.Extracted.CoreToFullSsa (callEdge)

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- A boxed direct call installed by the extended linker uses the resolved
callee PC and slots. Its independent exception edge can be a direct
landing or a production try trampoline. -/
theorem linked_caught_direct_call {core : ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {rows : Nat → Array Block} {f callee : ssa.SsaFunction}
    {base row index pc : Nat} {source : ssa.SsaBlock} {calleeId : ssa.FuncId}
    {args writes : alloc.vec.Vec ssa.ValId} {failure : ssa.BlockId} {edge : ExceptionTarget}
    (linked : program (funIndex := none) core external = some (.extended tables rows))
    (member : f ∈ core.functions.val) (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    (atSource : f.blocks.val[row]? = some source)
    (atCall : source.instrs.val[index]? = some (.CallDirect writes calleeId args (some failure)))
    (resolved : (CoreToFullSsa.programLink (funIndex := none) core).callee calleeId = some (callee, pc))
    (sameModule : callee.mod_atom.val = f.mod_atom.val) (boxed : callee.conv = .Boxed)
    (arity : callee.param_types.val.length = args.val.length)
    (results : callee.ret_types.val.length = writes.val.length)
    (handlerEdge : exceptionTarget f base failure = some edge) :
    ∃ entry : ssa.SsaBlock, f.blocks.val.head? = some entry ∧
      (Program.extended tables rows).fetch ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base row + index⟩ =
        some (.caughtCall (.callDirect pc (args.val.map (CoreToFullSsa.operand entry.params.val))
          (.keepMany (writes.val.map (CoreToFullSsa.slot entry.params.val)))) edge) := by
  obtain ⟨entry, _, head, _, _, atInstruction⟩ := linked_rows_at linked member placed _ _ atSource
  obtain ⟨body, translated, fetched⟩ := atInstruction _ _ atCall
  have lowered := CoreToFullSsa.instr_boxed_local_call (base := base) (entry := entry.params.val)
    resolved sameModule boxed arity results
  simp only [Program.lowerInstr, instr, callEdge, lowered, handlerEdge] at translated
  cases translated
  exact ⟨entry, head, fetched⟩

private def enteredDirect (runtime : Runtime World) (caller : State World)
    (pc : Nat) (values : List FullVal) (destinations : List Nat) (edge : ExceptionTarget) : State World :=
  ⟨⟨⟨caller.currentModule, pc⟩, fun slot => values[slot]?, [], none⟩,
    protectedContinuation caller edge 0 (some destinations) :: caller.stack,
    (caller.charge runtime 1).2.process⟩

/-- A returning callee delivers its values to the original caller and
removes the handler installed at the protected call site. -/
theorem caught_direct_normal_run (runtime : Runtime World) (p : Program) (caller : State World)
    {pc : Nat} {args operands : List FullSsa.Operand} {destinations : List Nat}
    {edge : ExceptionTarget} {values outputs : List FullVal} {regs : RegFile}
    (atCall : p.fetch caller.frame.point = some (.caughtCall (.callDirect pc args (.keepMany destinations)) edge))
    (plain : caller.frame.handlers = [])
    (readArgs : args.mapM (FullSsa.Operand.read caller.frame.regs) = some values)
    (atReturn : p.fetch ⟨caller.currentModule, pc⟩ = some (.reference (.control (.retMany operands))))
    (readResults : operands.mapM (FullSsa.Operand.read (fun slot => values[slot]?)) = some outputs)
    (written : caller.frame.regs.writeMany destinations outputs = some regs) :
    TracedStep.run (step runtime p) 2 caller =
      ((caller.charge runtime 1).1, some (.inr
        ⟨{ caller.advance.frame with regs }, caller.stack, (caller.charge runtime 1).2.process⟩)) := by
  let entered := enteredDirect runtime caller pc values destinations edge
  have enter : step runtime p caller = .next (caller.charge runtime 1).1 entered :=
    caught_direct_entry runtime p caller atCall plain readArgs
  have ret := caught_call_normal_return runtime p caller entered
    (workerDsts := some destinations) atCall atReturn (Or.inl rfl)
    plain rfl readResults written
  simp only [TracedStep.run, enter, ret, List.append_nil]
  rfl

/-- A fault from the entered callee consumes the saved call-site handler
and restores the caller registers along with the exact exception payload. -/
theorem caught_direct_fault_steps (runtime : Runtime World) (p : Program) (caller : State World)
    {pc : Nat} {args operands : List FullSsa.Operand} {destinations writes : List Nat}
    {edge : ExceptionTarget} {values inputs : List FullVal} {body : Block} {op : Primitive}
    {exc : Exception} {process : Process World} {events : Trace}
    (atCall : p.fetch caller.frame.point = some (.caughtCall (.callDirect pc args (.keepMany destinations)) edge))
    (plain : caller.frame.handlers = [])
    (readArgs : args.mapM (FullSsa.Operand.read caller.frame.regs) = some values)
    (atFault : p.fetch ⟨caller.currentModule, pc⟩ = some body)
    (unhandled : PrimitiveBlock op operands writes none body)
    (readFault : operands.mapM (FullSsa.Operand.read (fun slot => values[slot]?)) = some inputs)
    (raised : op.eval runtime caller.currentModule (caller.charge runtime 1).2.process inputs =
      .failed exc process events) :
    Steps (step runtime p) caller ((caller.charge runtime 1).1 ++ events)
      ⟨handlerLanding caller.frame edge.handler [] exc, caller.stack, process⟩ := by
  let entered := enteredDirect runtime caller pc values destinations edge
  have enter : step runtime p caller = .next (caller.charge runtime 1).1 entered :=
    caught_direct_entry runtime p caller atCall plain readArgs
  have fault := compiled_failure_unwinds_to_saved_call runtime p caller entered
    (edge := edge) (dst := 0) (workerDsts := some destinations) (skipped := [])
    atFault unhandled readFault raised rfl (by simp) (by simp) rfl
  simpa only [List.append_nil, handlerLanding, ExceptionTarget.handler, State.currentModule] using
    Steps.next enter (Steps.next fault (.refl _))

/-- The fixed-class raise terminator uses the same saved continuation
as a failed primitive, with the thrown class, reason and traceback intact. -/
theorem caught_direct_raise_steps (runtime : Runtime World) (p : Program) (caller : State World)
    {pc : Nat} {args : List FullSsa.Operand} {destinations : List Nat} {edge : ExceptionTarget}
    {values : List FullVal} {cls : ExcClass} {reason trace : FullSsa.Operand}
    {value traceback : FullVal}
    (atCall : p.fetch caller.frame.point =
      some (.caughtCall (.callDirect pc args (.keepMany destinations)) edge))
    (plain : caller.frame.handlers = [])
    (readArgs : args.mapM (FullSsa.Operand.read caller.frame.regs) = some values)
    (atRaise : p.fetch ⟨caller.currentModule, pc⟩ =
      some (.reference (.control (.throwException cls reason trace))))
    (readReason : reason.read (fun slot => values[slot]?) = some value)
    (readTrace : trace.read (fun slot => values[slot]?) = some traceback) :
    Steps (step runtime p) caller (caller.charge runtime 1).1
      ⟨handlerLanding caller.frame edge.handler [] ⟨cls, value, traceback⟩,
        caller.stack, (caller.charge runtime 1).2.process⟩ := by
  let entered := enteredDirect runtime caller pc values destinations edge
  have enter : step runtime p caller = .next (caller.charge runtime 1).1 entered :=
    caught_direct_entry runtime p caller atCall plain readArgs
  have fault := (throw_exception_step runtime p entered atRaise readReason readTrace).trans
    (raise_to_protected caller entered ⟨cls, value, traceback⟩ edge 0 (some destinations) []
      rfl (by simp) (by simp) rfl)
  have processEq : entered.process = (caller.charge runtime 1).2.process := rfl
  simpa only [List.append_nil, handlerLanding, ExceptionTarget.handler, State.currentModule, processEq] using
    Steps.next enter (Steps.next fault (.refl _))

/-- A production jump-only try trampoline forwards its edge arguments
without consuming the pending exception. The jump keeps its scheduler trace. -/
theorem caught_trampoline_step (runtime : Runtime World) (p : Program) (pending : State World)
    {handler : Handler} {exc : Exception} {edge : FullSsa.Edge} {bindings : List (Nat × FullVal)}
    (atJump : p.fetch pending.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) edge edge))))
    (read : edge.arguments.mapM (fun (slot, operand) =>
      (operand.read pending.frame.regs).map (slot, ·)) = some bindings)
    (saved : pending.frame.caught = some (handler, exc)) :
    ∃ trace landed, step runtime p pending = .next trace landed ∧
      landed.frame.point = ⟨pending.currentModule, edge.target⟩ ∧
      landed.frame.regs = bindings.foldl (fun regs (slot, value) => regs.write slot value) pending.frame.regs ∧
      landed.frame.caught = some (handler, exc) ∧ landed.stack = pending.stack := by
  rw [step_of_fetch runtime p pending atJump]
  change ∃ trace landed, FullSsa.execEdge runtime pending edge = .next trace landed ∧ _
  unfold FullSsa.execEdge
  simp only [read]
  unfold jump
  split <;> exact ⟨_, _, rfl, rfl, rfl, saved, rfl⟩

/-- A direct or trampolined exception path culminates in precisely one
return. The prefix may include the charged call and any trampoline events. -/
theorem caught_call_landing_terminal (runtime : Runtime World) (p : Program)
    {caller landed : State World} {trace : Trace} {handler : Handler} {exc : Exception}
    {destinations : List Nat} {regs : RegFile} {result : FullSsa.Operand} {value : FullVal}
    (reached : Steps (step runtime p) caller trace landed)
    (atLanding : p.fetch landed.frame.point = some (.landing handler.kind destinations))
    (saved : landed.frame.caught = some (handler, exc))
    (written : FullSsa.bindResults landed.frame.regs destinations (landingValues runtime handler.kind exc) =
      some regs)
    (atReturn : p.fetch landed.advance.frame.point = some (.reference (.control (.retMany [result]))))
    (read : result.read regs = some value) (top : landed.stack = []) :
    ∃ fuel, TracedStep.run (step runtime p) fuel caller =
      (trace ++ [.evReturn value], some (.inl (.returned value))) := by
  let resumed : State World :=
    { landed.advance with frame := { landed.advance.frame with regs, caught := none } }
  have landing : step runtime p landed = .next [] resumed :=
    landing_step runtime p landed atLanding saved rfl written
  have returned : step runtime p resumed = .done [.evReturn value] (.returned value) := by
    rw [step_of_fetch runtime p resumed atReturn]
    simp [exec, FullSsa.execTerm, Program.returnInput, returnValues, resumed, State.advance, State.atPc, read, top]
  induction reached with
  | refl => exact ⟨2, by simp only [TracedStep.run, landing, returned, List.nil_append]⟩
  | next first rest ih =>
    obtain ⟨fuel, run⟩ := ih atLanding saved written atReturn top landing returned
    exact ⟨fuel + 1, by simp only [TracedStep.run, first, run, List.append_assoc]⟩

end BeamcProofs.Sim.BeamToSsa.LiftSsaExt
