import BeamcProofs.Sim.BeamToSsa.LiftCaughtCall

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.BeamToSsa.LiftSsaExt

open Aeneas.Std BeamcCore.Opt
open Spec FullMachine
open BeamcProofs.Opt.Extracted
open ProgramSimulation (Steps)

open BeamcProofs.Opt.Extracted.CoreToFullSsa (callEdge)

/-- The three single-result call instructions retain their operands and
result slot when the linked exception edge installs a handler. -/
theorem linked_caught_indirect_call {core : ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {rows : Nat → Array Block} {f : ssa.SsaFunction}
    {base row index : Nat} {entry source : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {dst : ssa.ValId} {args : alloc.vec.Vec ssa.ValId} {failure : ssa.BlockId}
    {call : FullSsa.Term} {edge : ExceptionTarget}
    (linked : program (funIndex := none) core external = some (.extended tables rows))
    (member : f ∈ core.functions.val) (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    (entryAt : f.blocks.val.head? = some entry) (sourceAt : f.blocks.val[row]? = some source)
    (callAt : source.instrs.val[index]? = some instruction)
    (handlerEdge : exceptionTarget f base failure = some edge)
    (form : let operand := CoreToFullSsa.operand entry.params.val
      let operands := args.val.map operand
      let mode := CallMode.keep (CoreToFullSsa.slot entry.params.val dst)
      (∃ m n, instruction = .CallBif dst m n args (some failure) ∧
        call = .callImport m.val n.val operands mode) ∨
      (∃ fn, instruction = .CallFun dst fn args (some failure) ∧
        call = .callClosure (operand fn) operands mode) ∨
      (∃ m n, instruction = .CallApply dst m n args (some failure) ∧
        call = .callApply (operand m) (operand n) operands mode)) :
    (Program.extended tables rows).fetch ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base row + index⟩ =
      some (.caughtCall call edge) := by
  obtain ⟨actualEntry, _, head, _, _, atInstruction⟩ := linked_rows_at linked member placed _ _ sourceAt
  obtain rfl := Option.some.inj (entryAt.symm.trans head)
  obtain ⟨body, translated, fetched⟩ := atInstruction _ _ callAt
  rcases form with ⟨m, n, rfl, rfl⟩ | ⟨fn, rfl, rfl⟩ | ⟨m, n, rfl, rfl⟩ <;>
    (simp only [Program.lowerInstr, instr, callEdge, CoreToFullSsa.instr, handlerEdge] at translated;
     cases translated; exact fetched)

/-- The synthetic CATCH trampoline evaluates `CatchValue` in its landing
row before following the ordinary jump with the linked arguments. -/
theorem linked_catch_value_jump {core : ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {rows : Nat → Array Block} {f : ssa.SsaFunction}
    {base : Nat} {failure target : ssa.BlockId} {entry source : ssa.SsaBlock}
    {writes args : alloc.vec.Vec ssa.ValId} {edge : FullSsa.Edge}
    (linked : program (funIndex := none) core external = some (.extended tables rows))
    (member : f ∈ core.functions.val) (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    (entryAt : f.blocks.val.head? = some entry) (sourceAt : f.blocks.val[failure.val]? = some source)
    (body : source.instrs.val = [.Prim writes .CatchValue (alloc.vec.Vec.new ssa.ValId) none])
    (jump : source.term = .Jump target args)
    (projected : CoreToFullSsa.edge f base entry.params.val target args.val = some edge) :
    let p := Program.extended tables rows
    let pc := CoreToFullSsa.blockPc f base failure.val
    exceptionTarget f base failure = some ⟨pc, .catchHandler⟩ ∧
    p.fetch ⟨f.mod_atom.val, pc⟩ =
      some (.landing .catchHandler (writes.val.map (CoreToFullSsa.slot entry.params.val))) ∧
    p.fetch ⟨f.mod_atom.val, pc + 1⟩ =
      some (.reference (.control (.condBr (.constant (.bool true)) edge edge))) := by
  obtain ⟨actualEntry, _, head, loweredTail, fetchedTail, atInstruction⟩ :=
    linked_rows_at linked member placed _ _ sourceAt
  obtain rfl := Option.some.inj (entryAt.symm.trans head)
  have beginPad : source.instrs.val[0]? = some (.Prim writes .CatchValue (alloc.vec.Vec.new _) none) := by
    simp [body]
  obtain ⟨reader, loweredBody, fetchedBody⟩ := atInstruction _ _ beginPad
  refine ⟨catch_trampoline_target (dsts := writes) (rest := []) sourceAt
    (by simp [body, afterReductionHeader]), ?_, ?_⟩
  · rw [Program.lower_landing (kind := .catchHandler) loweredBody] at fetchedBody
    simpa only [Nat.add_zero] using fetchedBody
  · simp only [jump, termBlock, term, CoreToFullSsa.term, projected] at loweredTail
    cases loweredTail
    simpa only [body, List.length_singleton] using fetchedTail

/-- A protected indirect call resolves either an export or a local closure
with a captured environment. The entered frame stores the original call site. -/
inductive ProtectedIndirectEntry {World : Type} (runtime : Runtime World) (p : Program) (regs : RegFile) (dst : Nat) :
    FullSsa.Term → Point → List FullVal → Trace → Prop where
  | exported {m f pc : Nat} {values : List FullVal} {call : FullSsa.Term} {events : Trace}
      (site : ExportCallSite regs m f values (.keep dst) call events)
      (resolved : p.tables.exports m f values.length = .function pc)
      (notApply : runtime.isApply m f values.length = false) :
      ProtectedIndirectEntry runtime p regs dst call ⟨m, pc⟩ values events
  | localClosure {m index pc : Nat} {fn : FullSsa.Operand} {args : List FullSsa.Operand}
      {values captures : List FullVal}
      (readFn : fn.read regs = some (.fn (.local m index values.length) captures))
      (read : args.mapM (FullSsa.Operand.read regs) = some values)
      (resolved : p.tables.funs m index = some ⟨pc, ⟨values.length, captures.length⟩⟩) :
      ProtectedIndirectEntry runtime p regs dst (.callClosure fn args (.keep dst)) ⟨m, pc⟩ (values ++ captures)
        [.evFunCall (.local m index values.length) values]

def enteredIndirect (runtime : Runtime World) (caller : State World) (target : Point)
    (values : List FullVal) (edge : ExceptionTarget) (dst : Nat) : State World :=
  ⟨⟨target, fun slot => values[slot]?, [], none⟩, protectedContinuation caller edge dst none :: caller.stack,
    (caller.charge runtime 1).2.process⟩

theorem ProtectedIndirectEntry.step (runtime : Runtime World) (p : Program) (caller : State World)
    {dst : Nat} {call : FullSsa.Term} {target : Point} {values : List FullVal} {events : Trace}
    {edge : ExceptionTarget} (site : ProtectedIndirectEntry runtime p caller.frame.regs dst call target values events)
    (fetched : p.fetch caller.frame.point = some (.caughtCall call edge)) (clear : caller.frame.handlers = []) :
    LiftSsaExt.step runtime p caller = .next ((caller.charge runtime 1).1 ++ events)
      (enteredIndirect runtime caller target values edge dst) := by
  cases site with
  | exported site resolved notApply => exact caught_export_entry runtime p caller site fetched clear notApply resolved
  | localClosure readFn read resolved =>
    exact caught_local_closure_entry runtime p caller fetched clear readFn read resolved

theorem caught_indirect_normal_run (runtime : Runtime World) (p : Program) (caller : State World)
    {dst : Nat} {call : FullSsa.Term} {target : Point} {values : List FullVal} {events : Trace}
    {edge : ExceptionTarget} {result : FullSsa.Operand} {value : FullVal}
    (site : ProtectedIndirectEntry runtime p caller.frame.regs dst call target values events)
    (fetched : p.fetch caller.frame.point = some (.caughtCall call edge)) (clear : caller.frame.handlers = [])
    (atReturn : p.fetch target = some (.reference (.control (.retMany [result]))))
    (read : result.read (fun slot => values[slot]?) = some value) :
    TracedStep.run (step runtime p) 2 caller = ((caller.charge runtime 1).1 ++ events,
      some (.inr ⟨{ caller.advance.frame with regs := caller.frame.regs.write dst value },
        caller.stack, (caller.charge runtime 1).2.process⟩)) := by
  let callee := enteredIndirect runtime caller target values edge dst
  have ret := caught_call_normal_return runtime p caller callee (dst := dst) (workerDsts := none)
    (values := [value]) (regs := caller.frame.regs.write dst value)
    fetched atReturn (Or.inl rfl) clear rfl (by simp [callee, enteredIndirect, read]) (by rfl)
  have entered : step runtime p caller = .next ((caller.charge runtime 1).1 ++ events) callee :=
    site.step runtime p caller fetched clear
  simp only [TracedStep.run, entered, ret, List.append_nil]
  rfl

/-- An explicit throw in the resolved function unwinds through the
saved continuation, restoring the caller's registers and handler target. -/
theorem caught_indirect_raise_steps (runtime : Runtime World) (p : Program) (caller : State World)
    {dst : Nat} {call : FullSsa.Term} {target : Point} {values : List FullVal} {events : Trace}
    {edge : ExceptionTarget} {cls : ExcClass} {reason trace : FullSsa.Operand} {value traceback : FullVal}
    (site : ProtectedIndirectEntry runtime p caller.frame.regs dst call target values events)
    (fetched : p.fetch caller.frame.point = some (.caughtCall call edge)) (clear : caller.frame.handlers = [])
    (atRaise : p.fetch target = some (.reference (.control (.throwException cls reason trace))))
    (readReason : reason.read (fun slot => values[slot]?) = some value)
    (readTrace : trace.read (fun slot => values[slot]?) = some traceback) :
    Steps (step runtime p) caller ((caller.charge runtime 1).1 ++ events)
      ⟨handlerLanding caller.frame edge.handler [] ⟨cls, value, traceback⟩,
        caller.stack, (caller.charge runtime 1).2.process⟩ := by
  let callee := enteredIndirect runtime caller target values edge dst
  let exc : Exception := ⟨cls, value, traceback⟩
  have fault := (throw_exception_step runtime p callee atRaise readReason readTrace).trans
    (raise_to_protected caller callee exc edge dst none [] rfl (by simp) (by simp) rfl)
  simpa only [List.append_nil, callee, enteredIndirect, handlerLanding, ExceptionTarget.handler,
    State.currentModule, exc] using
    Steps.next (site.step runtime p caller fetched clear) (Steps.next fault (.refl _))

/-- Synchronous imports and other exports resolved to a BIF enter the
same protected landing after the call events. -/
theorem caught_indirect_builtin_raise_steps (runtime : Runtime World) (p : Program) (caller : State World)
    {dst m n : Nat} {call : FullSsa.Term} {values : List FullVal} {events : Trace}
    {edge : ExceptionTarget} {exc : Exception} {process : Process World} {bifTrace : Trace}
    (site : ExportCallSite caller.frame.regs m n values (.keep dst) call events)
    (fetched : p.fetch caller.frame.point = some (.caughtCall call edge)) (clear : caller.frame.handlers = [])
    (builtin : p.tables.exports m n values.length = .builtin)
    (notApply : runtime.isApply m n values.length = false)
    (called : runtime.callBif (caller.charge runtime 1).2.process caller.currentModule m n values =
      (.raised exc, process, bifTrace)) :
    Steps (step runtime p) caller ((caller.charge runtime 1).1 ++ events ++ bifTrace)
      ⟨handlerLanding caller.frame edge.handler [] exc, caller.stack, process⟩ := by
  have run := caught_export_builtin runtime p caller site fetched clear notApply builtin called
  have landing : step runtime p caller = .next ((caller.charge runtime 1).1 ++ events ++ bifTrace)
      ⟨handlerLanding caller.frame edge.handler [] exc, caller.stack, process⟩ := by
    simpa [exceptionEdge, handlerLanding, ExceptionTarget.handler, State.atPc, TracedStep.prepend, clear] using run
  simpa only [List.append_nil] using Steps.next landing (.refl _)

/-- Running CATCH binds the exception value, clears the pending exception,
and passes the new register values through the linked trampoline jump. -/
theorem caught_catch_jump_terminal (runtime : Runtime World) (p : Program)
    {caller pending next : State World} {prefixTrace jumpTrace events : Trace} {handler : Handler}
    {exc : Exception} {writes : List Nat} {regs : RegFile} {edge : FullSsa.Edge} {fuel : Nat} {final : Final}
    (reached : Steps (step runtime p) caller prefixTrace pending)
    (atLanding : p.fetch pending.frame.point = some (.landing .catchHandler writes))
    (saved : pending.frame.caught = some (handler, exc)) (kind : handler.kind = .catchHandler)
    (written : FullSsa.bindResults pending.frame.regs writes (landingValues runtime .catchHandler exc) = some regs)
    (atJump : p.fetch pending.advance.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) edge edge))))
    (jumped : FullSsa.execEdge runtime
      { pending.advance with frame := { pending.advance.frame with regs, caught := none } } edge =
      .next jumpTrace next)
    (ran : TracedStep.run (step runtime p) fuel next = (events, some (.inl final))) :
    ∃ total, TracedStep.run (step runtime p) total caller =
      (prefixTrace ++ jumpTrace ++ events, some (.inl final)) := by
  let resumed := { pending.advance with frame := { pending.advance.frame with regs, caught := none } }
  have landing : step runtime p pending = .next [] resumed :=
    landing_step runtime p pending atLanding saved kind written
  have jumpStep : step runtime p resumed = .next jumpTrace next := by
    rw [step_of_fetch runtime p resumed atJump]
    exact jumped
  induction reached with
  | refl =>
    exact ⟨fuel + 2, by simp only [TracedStep.run, landing, jumpStep, ran, List.nil_append]⟩
  | next first _ ih =>
    obtain ⟨total, run⟩ := ih atLanding saved written atJump jumped landing jumpStep
    exact ⟨total + 1, by simp only [TracedStep.run, first, run, List.append_assoc]⟩

end BeamcProofs.Sim.BeamToSsa.LiftSsaExt
