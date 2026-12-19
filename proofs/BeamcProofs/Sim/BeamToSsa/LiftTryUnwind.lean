import BeamcProofs.Sim.BeamToSsa.LiftProtectedCallFaults

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.BeamToSsa.LiftSsaExt

open Aeneas.Std BeamcCore.Opt
open Spec FullMachine
open BeamcProofs.Opt.Extracted
open ProgramSimulation (Steps)

open private TailCallFault.exec_keep from BeamcProofs.Sim.BeamToSsa.LiftProtectedCallFaults

/-- A jump-only TRY trampoline links to the real GetException landing,
including any arguments the trampoline passes on the ordinary edge. -/
theorem linked_try_jump_landing {core : ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {rows : Nat → Array Block} {f : ssa.SsaFunction}
    {base : Nat} {failure landing : ssa.BlockId} {entry trampoline pad : ssa.SsaBlock}
    {writes args : alloc.vec.Vec ssa.ValId} {rest : List ssa.SsaInstr} {edge : FullSsa.Edge}
    (linked : program (funIndex := none) core external = some (.extended tables rows))
    (member : f ∈ core.functions.val) (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    (entryAt : f.blocks.val.head? = some entry) (trampolineAt : f.blocks.val[failure.val]? = some trampoline)
    (empty : trampoline.instrs.val = []) (jump : trampoline.term = .Jump landing args)
    (padAt : f.blocks.val[landing.val]? = some pad)
    (body : pad.instrs.val = .Prim writes .GetException (alloc.vec.Vec.new ssa.ValId) none :: rest)
    (projected : CoreToFullSsa.edge f base entry.params.val landing args.val = some edge) :
    let p := Program.extended tables rows
    let pc := CoreToFullSsa.blockPc f base failure.val
    exceptionTarget f base failure = some ⟨pc, .tryHandler⟩ ∧
    p.fetch ⟨f.mod_atom.val, pc⟩ = some (.reference (.control (.condBr (.constant (.bool true)) edge edge))) ∧
    p.fetch ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base landing.val⟩ =
      some (.landing .tryHandler (writes.val.map (CoreToFullSsa.slot entry.params.val))) := by
  obtain ⟨_, _, head, loweredTail, fetchedTail, _⟩ := linked_rows_at linked member placed _ _ trampolineAt
  obtain rfl := Option.some.inj (entryAt.symm.trans head)
  obtain ⟨_, _, padHead, _, _, atInstruction⟩ := linked_rows_at linked member placed _ _ padAt
  obtain rfl := Option.some.inj (head.symm.trans padHead)
  have first : pad.instrs.val[0]? = some (.Prim writes .GetException (alloc.vec.Vec.new _) none) := by
    simp [body]
  obtain ⟨_, lowered, fetched⟩ := atInstruction _ _ first
  refine ⟨try_trampoline_target (dsts := writes) (rest := rest) trampolineAt
    (by simp [empty, afterReductionHeader]) jump padAt (by simp [body, afterReductionHeader]), ?_, ?_⟩
  · simp only [jump, termBlock, term, CoreToFullSsa.term, projected] at loweredTail
    cases loweredTail
    simpa only [empty, List.length_nil, Nat.add_zero] using fetchedTail
  · rw [Program.lower_landing (kind := .tryHandler) lowered] at fetched
    simpa only [Nat.add_zero] using fetched

/-- A deepest ordinary call in result-keeping mode cannot create its
return continuation when resolution fails. The saved protection is unchanged. -/
theorem keep_fault_to_protected (runtime : Runtime World) (p : Program)
    (caller callee : State World) (edge : ExceptionTarget) (dst : Nat)
    {term : FullSsa.Term} {exc : Exception} {events : Trace} {skipped : List Continuation}
    {innerDst : Nat} (fault : TailCallFault runtime p callee term exc events)
    (fetched : p.fetch callee.frame.point = some (.reference (.control (callKeepingResult innerDst term))))
    (clear : callee.frame.handlers = []) (skippedClear : ∀ prior ∈ skipped, prior.frame.handlers = [])
    (skippedPlain : ∀ prior ∈ skipped, prior.callHandler = none)
    (saved : callee.stack = skipped ++ protectedContinuation caller edge dst none :: caller.stack) :
    step runtime p callee = .next ((callee.charge runtime 1).1 ++ events)
      ⟨handlerLanding caller.frame edge.handler [] exc, caller.stack, (callee.charge runtime 1).2.process⟩ := by
  have kept : exec runtime p callee (.reference (.control (callKeepingResult innerDst term))) =
      FullSsa.execTerm runtime p.tables callee (callKeepingResult innerDst term) := by
    cases fault with
    | missing site _ _ => cases site <;> rfl
    | badApply | badClosure | badArity => rfl
  rw [step_of_fetch runtime p callee fetched, kept, TailCallFault.exec_keep fault innerDst callee rfl,
    raise_to_protected caller (callee.charge runtime 1).2 exc edge dst none skipped clear skippedClear skippedPlain saved]
  simp [handlerLanding, State.currentModule, ExceptionTarget.handler, TracedStep.prepend]

/-- Both call modes can raise at the deepest frame of a nonempty chain
and unwind to the original protected caller. -/
theorem caught_indirect_deep_fault_modes (runtime : Runtime World) (p : Program) (caller : State World)
    {dst : Nat} {call term : FullSsa.Term} {target : Point} {values : List FullVal}
    {entryEvents chainEvents faultEvents : Trace} {edge : ExceptionTarget} {exc : Exception}
    {callee : State World} {mostRecent : Continuation} {older : List Continuation}
    (site : ProtectedIndirectEntry runtime p caller.frame.regs dst call target values entryEvents)
    (atCall : p.fetch caller.frame.point = some (.caughtCall call edge)) (clear : caller.frame.handlers = [])
    (chain : HandlerFreeCallChain runtime p (enteredIndirect runtime caller target values edge dst)
      chainEvents callee (mostRecent :: older))
    (fault : TailCallFault runtime p callee term exc faultEvents)
    (atFault : p.fetch callee.frame.point = some (.reference (.control term)) ∨
      ∃ slot, p.fetch callee.frame.point = some (.reference (.control (callKeepingResult slot term)))) :
    Steps (step runtime p) caller
      ((caller.charge runtime 1).1 ++ entryEvents ++ chainEvents ++ (callee.charge runtime 1).1 ++ faultEvents)
      ⟨handlerLanding caller.frame edge.handler [] exc, caller.stack, (callee.charge runtime 1).2.process⟩ := by
  rcases atFault with tail | ⟨_, keep⟩
  · exact caught_indirect_deep_fault_steps runtime p caller site atCall clear chain fault tail
  · obtain ⟨prefixSteps, calleeClear, stack, frames, plains⟩ := chain.sound rfl
    have landed := keep_fault_to_protected runtime p caller callee edge dst fault keep calleeClear frames plains stack
    have suffix := prefixSteps.append (Steps.next landed (.refl _))
    simpa only [List.append_nil, List.append_assoc] using
      Steps.next (site.step runtime p caller atCall clear) suffix

/-- TRY forwards the intact exception through the trampoline, then
GetException binds its class, reason and traceback before the return. -/
theorem caught_try_jump_terminal (runtime : Runtime World) (p : Program)
    {caller pending landed : State World} {prefixTrace jumpTrace : Trace} {handler : Handler}
    {exc : Exception} {edge : FullSsa.Edge} {bindings : List (Nat × FullVal)}
    {writes : List Nat} {regs : RegFile} {result : FullSsa.Operand} {value : FullVal}
    (reached : Steps (step runtime p) caller prefixTrace pending)
    (saved : pending.frame.caught = some (handler, exc)) (kind : handler.kind = .tryHandler)
    (atJump : p.fetch pending.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) edge edge))))
    (readEdge : edge.arguments.mapM (fun (slot, operand) =>
      (operand.read pending.frame.regs).map (slot, ·)) = some bindings)
    (jumped : FullSsa.execEdge runtime pending edge = .next jumpTrace landed)
    (atLanding : p.fetch landed.frame.point = some (.landing .tryHandler writes))
    (written : FullSsa.bindResults landed.frame.regs writes (landingValues runtime .tryHandler exc) = some regs)
    (atReturn : p.fetch landed.advance.frame.point = some (.reference (.control (.retMany [result]))))
    (read : result.read regs = some value) (top : pending.stack = []) :
    ∃ fuel, TracedStep.run (step runtime p) fuel caller =
      (prefixTrace ++ jumpTrace ++ [.evReturn value], some (.inl (.returned value))) := by
  obtain ⟨actualTrace, actualState, advanced, _, _, retained, stack⟩ :=
    caught_trampoline_step runtime p pending atJump readEdge saved
  have jumpStep : step runtime p pending = .next jumpTrace landed := by
    rw [step_of_fetch runtime p pending atJump]
    exact jumped
  obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic advanced jumpStep
  have prefixRun := reached.append (Steps.next jumpStep (.refl _))
  rw [List.append_nil] at prefixRun
  exact caught_call_landing_terminal runtime p prefixRun (by simpa [kind] using atLanding)
    retained (by simpa [kind] using written) atReturn read (stack.trans top)

end BeamcProofs.Sim.BeamToSsa.LiftSsaExt
