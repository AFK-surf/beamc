import BeamcProofs.Sim.BeamToSsa.LiftCaughtIndirect

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.BeamToSsa.LiftSsaExt

open Aeneas.Std BeamcCore.Opt
open Spec FullMachine
open BeamcProofs.Opt.Extracted
open ProgramSimulation (Steps)

open BeamcProofs.Opt.Extracted.CoreToFullSsa (callEdge)

/-- The optimizer's single-result BIF row retains the exception edge of
the call that it replaced. -/
theorem linked_caught_bif_prim {core : ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {rows : Nat → Array Block} {f : ssa.SsaFunction}
    {base row index : Nat} {entry source : ssa.SsaBlock} {dst : ssa.ValId}
    {dsts args : alloc.vec.Vec ssa.ValId} {kind : ssa.InlineBif} {m n : U32}
    {failure : ssa.BlockId} {edge : ExceptionTarget}
    (linked : program (funIndex := none) core external = some (.extended tables rows))
    (member : f ∈ core.functions.val) (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    (entryAt : f.blocks.val.head? = some entry) (sourceAt : f.blocks.val[row]? = some source)
    (atBif : source.instrs.val[index]? = some (.Prim dsts (.Bif kind m n) args (some failure)))
    (result : dsts.val = [dst]) (handlerEdge : exceptionTarget f base failure = some edge) :
    (Program.extended tables rows).fetch ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base row + index⟩ =
      some (.caughtCall (.callImport m.val n.val (args.val.map (CoreToFullSsa.operand entry.params.val))
        (.keep (CoreToFullSsa.slot entry.params.val dst))) edge) := by
  obtain ⟨_, _, head, _, _, atInstruction⟩ := linked_rows_at linked member placed _ _ sourceAt
  obtain rfl := Option.some.inj (entryAt.symm.trans head)
  obtain ⟨_, lowered, fetched⟩ := atInstruction _ _ atBif
  simp only [Program.lowerInstr, instr, callEdge, CoreToFullSsa.instr, result, handlerEdge] at lowered
  cases lowered
  exact fetched

/-- Use the same fault classification as tail calls at a call site that
would keep a successful result. -/
def callKeepingResult (dst : Nat) : FullSsa.Term → FullSsa.Term
  | .callImport m f args _ => .callImport m f args (.keep dst)
  | .callClosure fn args _ => .callClosure fn args (.keep dst)
  | .callApply m f args _ => .callApply m f args (.keep dst)
  | term => term

private theorem prepend_traces {S : Type} (result : TracedStep S) (first rest : Trace) :
    (result.prepend rest).prepend first = result.prepend (first ++ rest) := by
  cases result <;> simp [TracedStep.prepend, List.append_assoc]

private theorem TailCallFault.exec_keep {runtime : Runtime World} {p : Program} {s : State World}
    {term : FullSsa.Term} {exc : Exception} {events : Trace}
    (fault : TailCallFault runtime p s term exc events) (dst : Nat)
    (u : State World) (same : u.frame.regs = s.frame.regs) :
    FullSsa.execTerm runtime p.tables u (callKeepingResult dst term) =
      ((u.charge runtime 1).2.raise exc).prepend ((u.charge runtime 1).1 ++ events) := by
  cases fault with
  | missing site notApply missing =>
    rename_i m f values
    have kept : ExportCallSite u.frame.regs m f values (.keep dst) (callKeepingResult dst term) events := by
      rw [same]
      cases site with
      | imported args read => exact .imported args read
      | applied modOp funOp args readMod readFun read => exact .applied modOp funOp args readMod readFun read
      | closure fn args captures readFn read => exact .closure fn args captures readFn read
    rw [kept.execute runtime p.tables, invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, missing,
      prepend_traces]
  | badApply modOp funOp args m f values readMod readFun read invalid =>
    simp only [callKeepingResult, FullSsa.execTerm, same, readMod, readFun, read, apply, List.append_nil]
    split
    · exact (invalid _ _ rfl).elim
    · rfl
  | badClosure fn args value values readFn read invalid =>
    simp only [callKeepingResult, FullSsa.execTerm, same, readFn, read, callFun, List.append_nil]
  | badArity fn args target captures values readFn read mismatch =>
    cases target with
    | «local» m i arity =>
      change values.length ≠ arity at mismatch
      simp [callKeepingResult, FullSsa.execTerm, same, readFn, read, callFun, mismatch, prepend_traces]
    | exported m f arity =>
      change values.length ≠ arity at mismatch
      simp [callKeepingResult, FullSsa.execTerm, same, readFn, read, callFun, mismatch, prepend_traces]
    | legacy => exact False.elim mismatch

/-- `undef`, non-atom APPLY, `badfun` and `badarity` are raised at the
protected call site with its original saved stack and exact events. -/
theorem caught_indirect_fault_steps (runtime : Runtime World) (p : Program) (caller : State World)
    {dst : Nat} {term : FullSsa.Term} {exc : Exception} {events : Trace} {edge : ExceptionTarget}
    (fault : TailCallFault runtime p caller term exc events)
    (fetched : p.fetch caller.frame.point = some (.caughtCall (callKeepingResult dst term) edge))
    (clear : caller.frame.handlers = []) :
    Steps (step runtime p) caller ((caller.charge runtime 1).1 ++ events)
      ⟨handlerLanding caller.frame edge.handler [] exc, caller.stack, (caller.charge runtime 1).2.process⟩ := by
  have raw := caught_call_fault fetched clear (fault.exec_keep dst)
  have landed : step runtime p caller = .next ((caller.charge runtime 1).1 ++ events)
      ⟨handlerLanding caller.frame edge.handler [] exc, caller.stack, (caller.charge runtime 1).2.process⟩ := by
    simpa [exceptionEdge, handlerLanding, ExceptionTarget.handler, State.atPc, State.charge,
      TracedStep.prepend, clear] using raw
  simpa only [List.append_nil] using Steps.next landed (.refl _)

/-- A chain of ordinary calls records each dynamically pushed frame in
stack order. All newly saved frames are handler-free. -/
inductive HandlerFreeCallChain (runtime : Runtime World) (p : Program) :
    State World → Trace → State World → List Continuation → Prop where
  | refl (s : State World) : HandlerFreeCallChain runtime p s [] s []
  | push {s entered finish : State World} {first rest : Trace} {saved : Continuation}
      {skipped : List Continuation}
      (enteredAt : step runtime p s = .next first entered)
      (pushed : entered.stack = saved :: s.stack) (unprotected : saved.frame.handlers = [])
      (plain : saved.callHandler = none)
      (clear : entered.frame.handlers = [])
      (tail : HandlerFreeCallChain runtime p entered rest finish skipped) :
      HandlerFreeCallChain runtime p s (first ++ rest) finish (skipped ++ [saved])

theorem HandlerFreeCallChain.sound {runtime : Runtime World} {p : Program}
    {start finish : State World} {events : Trace} {skipped : List Continuation}
    (chain : HandlerFreeCallChain runtime p start events finish skipped) (startClear : start.frame.handlers = []) :
    Steps (step runtime p) start events finish ∧ finish.frame.handlers = [] ∧
      finish.stack = skipped ++ start.stack ∧ (∀ frame ∈ skipped, frame.frame.handlers = []) ∧
      ∀ frame ∈ skipped, frame.callHandler = none := by
  induction chain with
  | refl => exact ⟨.refl _, startClear, rfl, by simp, by simp⟩
  | push enteredAt pushed unprotected plain clear _ ih =>
    obtain ⟨reached, finishClear, stack, frames, plains⟩ := ih clear
    refine ⟨.next enteredAt reached, finishClear, by simp [stack, pushed, List.append_assoc], ?_, ?_⟩
    · intro frame member
      rcases List.mem_append.mp member with earlier | last
      · exact frames frame earlier
      · simpa using (List.mem_singleton.mp last) ▸ unprotected
    · intro frame member
      rcases List.mem_append.mp member with earlier | last
      · exact plains frame earlier
      · simpa using (List.mem_singleton.mp last) ▸ plain

/-- Ordinary boxed direct calls contribute one frame to the chain before
running the rest of the linked calls. -/
theorem HandlerFreeCallChain.direct (runtime : Runtime World) (p : Program) (caller : State World)
    {target : Nat} {args : List FullSsa.Operand} {values : List FullVal} {writes : List Nat}
    {finish : State World} {events : Trace} {skipped : List Continuation}
    (atCall : p.fetch caller.frame.point = some (.reference (.control (.callDirect target args (.keepMany writes)))))
    (read : args.mapM (FullSsa.Operand.read caller.frame.regs) = some values)
    (clear : caller.frame.handlers = [])
    (tail : HandlerFreeCallChain runtime p
      ⟨⟨⟨caller.currentModule, target⟩, fun slot => values[slot]?, [], none⟩,
        ⟨caller.advance.frame, 0, some writes, none⟩ :: caller.stack, (caller.charge runtime 1).2.process⟩
      events finish skipped) :
    HandlerFreeCallChain runtime p caller ((caller.charge runtime 1).1 ++ events) finish
      (skipped ++ [⟨caller.advance.frame, 0, some writes, none⟩]) := by
  refine .push ?_ rfl clear rfl rfl tail
  rw [step_of_fetch runtime p caller atCall]
  simp [exec, FullSsa.exec, FullSsa.execTerm, read, callLocal, enterCall, State.currentModule,
    State.charge, State.advance, State.atPc, TracedStep.prepend]

/-- A fault after at least one ordinary call crosses the whole handler-free
chain and recovers the original protected caller's registers and suffix. -/
theorem caught_indirect_deep_fault_steps (runtime : Runtime World) (p : Program) (caller : State World)
    {dst : Nat} {call term : FullSsa.Term} {target : Point} {values : List FullVal}
    {entryEvents chainEvents faultEvents : Trace} {edge : ExceptionTarget} {exc : Exception}
    {callee : State World} {mostRecent : Continuation} {older : List Continuation}
    (site : ProtectedIndirectEntry runtime p caller.frame.regs dst call target values entryEvents)
    (atCall : p.fetch caller.frame.point = some (.caughtCall call edge))
    (clear : caller.frame.handlers = [])
    (chain : HandlerFreeCallChain runtime p (enteredIndirect runtime caller target values edge dst)
      chainEvents callee (mostRecent :: older))
    (fault : TailCallFault runtime p callee term exc faultEvents)
    (atFault : p.fetch callee.frame.point = some (.reference (.control term))) :
    Steps (step runtime p) caller
      ((caller.charge runtime 1).1 ++ entryEvents ++ chainEvents ++ (callee.charge runtime 1).1 ++ faultEvents)
      ⟨handlerLanding caller.frame edge.handler [] exc, caller.stack, (callee.charge runtime 1).2.process⟩ := by
  obtain ⟨prefixSteps, calleeClear, stack, frames, plains⟩ := chain.sound rfl
  have landed := tail_fault_to_protected runtime p caller callee edge dst none fault atFault calleeClear frames plains stack
  have suffix := prefixSteps.append (Steps.next landed (.refl _))
  simpa only [List.append_nil, List.append_assoc] using
    Steps.next (site.step runtime p caller atCall clear) suffix

/-- An explicit raise in the deepest linked callee also skips the entire
ordinary call chain and preserves the exception value and traceback. -/
theorem caught_indirect_deep_raise_steps (runtime : Runtime World) (p : Program) (caller : State World)
    {dst : Nat} {call : FullSsa.Term} {target : Point} {values : List FullVal}
    {entryEvents chainEvents : Trace} {edge : ExceptionTarget} {exc : Exception}
    {callee : State World} {mostRecent : Continuation} {older : List Continuation}
    {reason trace : FullSsa.Operand}
    (site : ProtectedIndirectEntry runtime p caller.frame.regs dst call target values entryEvents)
    (atCall : p.fetch caller.frame.point = some (.caughtCall call edge))
    (clear : caller.frame.handlers = [])
    (chain : HandlerFreeCallChain runtime p (enteredIndirect runtime caller target values edge dst)
      chainEvents callee (mostRecent :: older))
    (atRaise : p.fetch callee.frame.point = some (.reference (.control (.throwException exc.cls reason trace))))
    (readReason : reason.read callee.frame.regs = some exc.reason)
    (readTrace : trace.read callee.frame.regs = some exc.stacktrace) :
    Steps (step runtime p) caller ((caller.charge runtime 1).1 ++ entryEvents ++ chainEvents)
      ⟨handlerLanding caller.frame edge.handler [] exc, caller.stack, callee.process⟩ := by
  obtain ⟨prefixSteps, calleeClear, stack, frames, plains⟩ := chain.sound rfl
  have landed := (throw_exception_step runtime p callee atRaise readReason readTrace).trans
    (raise_to_protected caller callee exc edge dst none (mostRecent :: older) calleeClear frames plains stack)
  have suffix := prefixSteps.append (Steps.next landed (.refl _))
  simpa only [List.append_nil, List.append_assoc, handlerLanding, State.currentModule,
    ExceptionTarget.handler] using Steps.next (site.step runtime p caller atCall clear) suffix

end BeamcProofs.Sim.BeamToSsa.LiftSsaExt
