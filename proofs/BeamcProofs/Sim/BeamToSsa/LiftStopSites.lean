import BeamcProofs.Sim.BeamToSsa.LiftReverse

namespace BeamcProofs.Sim.BeamToSsa.LiftReverse.StopSite

open Spec FullMachine LiftMixed LiftGuard
open BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)

variable {World : Type}

private theorem stack_empty {core : BeamcCore.Opt.ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {target : LiftSsaExt.Program}
    {s t : State World} (related : StatesAgree core target s t) (empty : s.stack = []) :
    t.stack = [] := by
  have length := List.Forall₂.length_eq related.saved
  rw [empty] at length
  exact List.length_eq_zero_iff.mp length.symm

private theorem charge_silent (runtime : Runtime World) (s : State World) :
    eraseInternalEvents (s.charge runtime 1).1 = [] := by
  simp only [State.charge, Spec.charge]
  split <;> rfl

/-- A main-frame return fetches the actual linked return and its bound
operand after any silent preparation. -/
theorem return_exit {runtime : Runtime World} {source : SourceProgram}
    {target : LiftSsaExt.Program} {core : BeamcCore.Opt.ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {s t ready : State World} {setup : Trace} {arg : FullBeam.Src}
    {operand : FullSsa.Operand} {v : FullVal}
    (related : StatesAgree core target s t)
    (prelude : LiftBranchTrace.Prefix runtime target t ready setup)
    (sourceAt : source.fetch s.frame.point = some (.reference (.ret arg)))
    (readSource : arg.read s.frame.regs = some v)
    (targetAt : target.fetch ready.frame.point = some (.reference (.control (.retMany [operand]))))
    (readTarget : operand.read ready.frame.regs = some v)
    (empty : s.stack = []) :
    LiftGuard.sourceStep runtime source s = .done [.evReturn v] (.returned v) ∧
      StopSite runtime target t (.done [.evReturn v] (.returned v)) := by
  have readyEmpty := prelude.stack.trans (stack_empty related empty)
  refine ⟨?_, .done prelude.steps prelude.silent ?_ rfl⟩
  · rw [source_fetch_reference runtime source s sourceAt]
    simp [FullBeam.exec, readSource, returnValue, returnValues, empty]
  · rw [LiftSsaExt.step_of_fetch runtime target ready targetAt]
    simp [LiftSsaExt.exec, LiftSsaExt.Program.returnInput, FullSsa.execTerm, readTarget, returnValues, readyEmpty]

/-- A linked reference block can carry a single return operand directly. -/
theorem return_single_exit {runtime : Runtime World} {source : SourceProgram}
    {target : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {s t ready : State World} {setup : Trace} {arg : FullBeam.Src}
    {operand : FullSsa.Operand} {v : FullVal}
    (related : StatesAgree core target s t)
    (prelude : LiftBranchTrace.Prefix runtime target t ready setup)
    (sourceAt : source.fetch s.frame.point = some (.reference (.ret arg)))
    (readSource : arg.read s.frame.regs = some v)
    (targetAt : target.fetch ready.frame.point = some (.reference (.control (.ret operand))))
    (readTarget : operand.read ready.frame.regs = some v)
    (empty : s.stack = []) :
    LiftGuard.sourceStep runtime source s = .done [.evReturn v] (.returned v) ∧
      StopSite runtime target t (.done [.evReturn v] (.returned v)) := by
  have readyEmpty := prelude.stack.trans (stack_empty related empty)
  refine ⟨?_, .done prelude.steps prelude.silent ?_ rfl⟩
  · rw [source_fetch_reference runtime source s sourceAt]
    simp [FullBeam.exec, readSource, returnValue, returnValues, empty]
  · rw [LiftSsaExt.step_of_fetch runtime target ready targetAt]
    simp [LiftSsaExt.exec, LiftSsaExt.Program.returnInput, FullSsa.execTerm, readTarget,
      returnValue, returnValues, readyEmpty]

private theorem wait_blocked {runtime : Runtime World} {s : State World} {resume : Nat}
    {timeout : FullVal} {duration : Option Nat} {world : World}
    (parsed : timeoutValue runtime timeout = some duration)
    (empty : s.process.mailbox.peek = none) (nonzero : duration ≠ some 0)
    (waited : runtime.wait s.process.world s.process.pid duration = (.blocked, world)) :
    waitTimeout runtime s resume timeout =
      .blocked [.evYield] { s with process := { s.process with world } } := by
  simp [waitTimeout, parsed, empty, nonzero, waited]

/-- WAIT and WAIT_TIMEOUT suspend on the runtime's actual blocked reply.
The linked receive-control PC may differ from the source resume PC. -/
theorem wait_suspended {runtime : Runtime World} {source : SourceProgram} {target : LiftSsaExt.Program}
    {core : BeamcCore.Opt.ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t ready : State World} {setup : Trace}
    {arg : FullBeam.Src} {operand : FullSsa.Operand} {sourceResume targetResume : Nat}
    {timeout : FullVal} {duration : Option Nat} {world : World}
    (related : StatesAgree core target s t)
    (prelude : LiftBranchTrace.Prefix runtime target t ready setup)
    (sourceAt : source.fetch s.frame.point = some (.reference (.waitTimeout sourceResume arg)))
    (targetAt : target.fetch ready.frame.point = some (.reference (.control (.recvWait targetResume operand))))
    (readSource : arg.read s.frame.regs = some timeout)
    (readTarget : operand.read ready.frame.regs = some timeout)
    (parsed : timeoutValue runtime timeout = some duration)
    (empty : s.process.mailbox.peek = none) (nonzero : duration ≠ some 0)
    (waited : runtime.wait s.process.world s.process.pid duration = (.blocked, world)) :
    StopSite runtime target t (LiftGuard.sourceStep runtime source s) := by
  have mailboxEq : ready.process.mailbox = s.process.mailbox := by
    rw [prelude.process]
    exact (congrArg Process.mailbox related.process).symm
  have worldEq : ready.process.world = s.process.world := by
    rw [prelude.process]
    exact (congrArg Process.world related.process).symm
  have pidEq : ready.process.pid = s.process.pid := by
    rw [prelude.process]
    exact (congrArg Process.pid related.process).symm
  rw [source_fetch_reference runtime source s sourceAt]
  simp only [FullBeam.exec, readSource, wait_blocked parsed empty nonzero waited]
  refine .blocked (resumed := { ready with process := { ready.process with world } })
    prelude.steps prelude.silent ?_ rfl
  rw [LiftSsaExt.step_of_fetch runtime target ready targetAt]
  simp only [LiftSsaExt.exec, FullSsa.exec, FullSsa.execTerm, readTarget]
  exact wait_blocked parsed (by rwa [mailboxEq]) nonzero (by rwa [worldEq, pidEq])

/-- The episode ends at the same uncaught exception after traversing
the actual saved continuations and comparing the call or primitive events. -/
theorem saved_exception {runtime : Runtime World} {source : SourceProgram}
    {target : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {s t ready : State World} {setup left right events : Trace} {final : Final}
    {sourceProcess targetProcess : Process World} {exc : Exception}
    (related : StatesAgree core target s t)
    (prelude : LiftBranchTrace.Prefix runtime target t ready setup)
    (sourceClear : s.frame.handlers = []) (targetClear : ready.frame.handlers = [])
    (sourceStep : LiftGuard.sourceStep runtime source s =
      (unwind sourceProcess exc s.frame s.stack).prepend left)
    (targetStep : LiftSsaExt.step runtime target ready =
      (unwind targetProcess exc ready.frame ready.stack).prepend right)
    (same : eraseInternalEvents left = eraseInternalEvents right)
    (exits : unwind sourceProcess exc s.frame s.stack = .done events final) :
    StopSite runtime target t (LiftGuard.sourceStep runtime source s) := by
  have saves : List.Forall₂ (SavedFramesAgree core target) s.stack ready.stack := by
    rw [prelude.stack]
    exact related.saved
  have exitTarget := paired_saved_exit saves sourceProcess targetProcess exc s.frame ready.frame
    sourceClear targetClear exits
  rw [sourceStep, exits, TracedStep.prepend]
  refine .done (raw := right ++ events) prelude.steps prelude.silent ?_ ?_
  · rw [targetStep, exitTarget, TracedStep.prepend]
  · simp only [eraseInternalEvents_append, same]

theorem primitive_exit {runtime : Runtime World} {source : SourceProgram}
    {target : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {s t ready : State World} {setup left right events : Trace} {final : Final}
    {sourceProcess targetProcess : Process World} {exc : Exception}
    {op targetOp : Prim} {args : List FullBeam.Src} {writes targetWrites : List Nat}
    {operands : List FullSsa.Operand} {values : List FullVal} {block : LiftSsaExt.Block}
    (related : StatesAgree core target s t)
    (prelude : LiftBranchTrace.Prefix runtime target t ready setup)
    (sourceClear : s.frame.handlers = []) (targetClear : ready.frame.handlers = [])
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec op args writes none)))
    (targetAt : target.fetch ready.frame.point = some block)
    (shape : LiftSsaExt.PrimitiveBlock (.reference targetOp) operands targetWrites none block)
    (sourceRead : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (targetRead : operands.mapM (FullSsa.Operand.read ready.frame.regs) = some values)
    (sourceEval : op.eval runtime s.currentModule s.process values = .failed exc sourceProcess left)
    (targetEval : targetOp.eval runtime ready.currentModule ready.process values = .failed exc targetProcess right)
    (same : eraseInternalEvents left = eraseInternalEvents right)
    (exits : unwind sourceProcess exc s.frame s.stack = .done events final) :
    StopSite runtime target t (LiftGuard.sourceStep runtime source s) := by
  refine saved_exception (targetProcess := targetProcess) related prelude sourceClear targetClear ?_ ?_ same exits
  · rw [source_fetch_reference runtime source s sourceAt]
    simp only [FullBeam.exec, sourceRead, sourceEval, State.raise]
  · rw [LiftSsaExt.step_of_fetch runtime target ready targetAt]
    cases shape
    · simp only [LiftSsaExt.exec, FullSsa.exec, FullSsa.execPrim, targetRead, targetEval, State.raise]
    · rw [LiftSsaExt.exec_reference_primitive runtime target target.tables]
      simp only [FullSsa.exec, FullSsa.execPrim, targetRead, targetEval, State.raise]

theorem indirect_fault_exit {runtime : Runtime World} {source : SourceProgram}
    {target : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    {values : List FullVal} {callee : LiftIndirect.Callee} {call : FullSsa.Term}
    {sourceMode targetMode : CallMode} {exc : Exception} {events : Trace} {final : Final}
    (pair : LiftIndirect.CallPair source s t values sourceMode targetMode callee call)
    (fetched : target.fetch t.frame.point = some (.reference (.control call)))
    (beamFault : LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values callee (.fault exc))
    (ssaFault : LiftIndirect.Resolution runtime target.tables.exports target.tables.funs values callee (.fault exc))
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (related : StatesAgree core target s t)
    (exits : LiftGuard.sourceStep runtime source s = .done events final) :
    StopSite runtime target t (LiftGuard.sourceStep runtime source s) := by
  obtain ⟨_, ran, same⟩ :=
    matched_indirect_fault_exit pair fetched beamFault ssaFault sourceClear targetClear related exits
  rw [exits]
  exact .done (.refl _) rfl ran same

/-- `indirect_fault_exit` for a call both sides unwrap as `erlang:apply/2,3` into a raise
(`APPLY-VIA-CALLFUN`). -/
theorem indirect_unwrapped_fault_exit {runtime : Runtime World} {source : SourceProgram}
    {target : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    {values : List FullVal} {callee : LiftIndirect.Callee} {call : FullSsa.Term}
    {sourceMode targetMode : CallMode} {exc : Exception} {events : Trace} {final : Final}
    {cost : Nat} {evs : Trace}
    (pair : LiftIndirect.CallPair source s t values sourceMode targetMode callee call)
    (fetched : target.fetch t.frame.point = some (.reference (.control call)))
    (beamFault : LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values callee
      (.unwrapped cost evs (.fault exc)))
    (ssaFault : LiftIndirect.Resolution runtime target.tables.exports target.tables.funs values callee
      (.unwrapped cost evs (.fault exc)))
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (related : StatesAgree core target s t)
    (exits : LiftGuard.sourceStep runtime source s = .done events final) :
    StopSite runtime target t (LiftGuard.sourceStep runtime source s) := by
  obtain ⟨_, ran, same⟩ :=
    matched_unwrapped_fault_exit pair fetched beamFault ssaFault sourceClear targetClear related exits
  rw [exits]
  exact .done (.refl _) rfl ran same

/-- A call both sides unwrap as `erlang:apply/2,3` into a builtin that raises and exits through
the unwinder (`APPLY-VIA-CALLFUN`), in either call mode. -/
theorem indirect_unwrapped_builtin_raise {runtime : Runtime World} {source : SourceProgram}
    {target : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    {values xs : List FullVal} {m f cost : Nat} {callee : LiftIndirect.Callee} {call : FullSsa.Term}
    {sourceMode targetMode : CallMode} {evs : Trace} {exc : Exception} {world : World} {bifTrace : Trace}
    {events : Trace} {final : Final}
    (pair : LiftIndirect.CallPair source s t values sourceMode targetMode callee call)
    (fetched : target.fetch t.frame.point = some (.reference (.control call)))
    (beamLookup : LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values callee
      (.unwrapped cost evs (.builtin m f xs)))
    (ssaLookup : LiftIndirect.Resolution runtime target.tables.exports target.tables.funs values callee
      (.unwrapped cost evs (.builtin m f xs)))
    (related : StatesAgree core target s t) (sameModule : s.currentModule = t.currentModule)
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (invoked : runtime.bifStep s.process.world s.currentModule m f xs = (.raised exc, world, bifTrace))
    (exits : unwind { ((s.charge runtime 1).2.charge runtime cost).2.process with world } exc s.frame s.stack =
      .done events final) :
    StopSite runtime target t (LiftGuard.sourceStep runtime source s) := by
  obtain ⟨beam, ssa, same, _⟩ :=
    unwrapped_builtin_raise_steps pair fetched beamLookup ssaLookup sameModule invoked related
  exact saved_exception related (LiftBranchTrace.Prefix.refl runtime target t) sourceClear targetClear
    beam ssa same exits

private theorem charge_silent_cost (runtime : Runtime World) (s : State World) (cost : Nat) :
    eraseInternalEvents (s.charge runtime cost).1 = [] := by
  simp only [State.charge, Spec.charge]
  split <;> rfl

/-- A tail call both sides unwrap as `erlang:apply/2,3` into a builtin that returns, with no caller
left: the process ends with the value (`APPLY-VIA-CALLFUN`). -/
theorem indirect_unwrapped_tail_return {runtime : Runtime World} {source : SourceProgram}
    {target : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    {values xs : List FullVal} {m f cost : Nat} {callee : LiftIndirect.Callee} {call : FullSsa.Term}
    {evs : Trace} {v : FullVal} {world : World} {bifTrace : Trace}
    (pair : LiftIndirect.CallPair source s t values .tail .tail callee call)
    (fetched : target.fetch t.frame.point = some (.reference (.control call)))
    (beamLookup : LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values callee
      (.unwrapped cost evs (.builtin m f xs)))
    (ssaLookup : LiftIndirect.Resolution runtime target.tables.exports target.tables.funs values callee
      (.unwrapped cost evs (.builtin m f xs)))
    (related : StatesAgree core target s t) (sameModule : s.currentModule = t.currentModule)
    (invoked : runtime.bifStep s.process.world s.currentModule m f xs = (.returned v, world, bifTrace))
    (empty : s.stack = []) :
    StopSite runtime target t (LiftGuard.sourceStep runtime source s) := by
  have worldEq : t.process.world = s.process.world := (congrArg Process.world related.process).symm
  have emptyTarget := stack_empty related empty
  let sc := (s.charge runtime 1).2.charge runtime cost
  let tc := (t.charge runtime 1).2.charge runtime cost
  have sourceCall : runtime.callBif sc.2.process sc.2.currentModule m f xs =
      (.returned v, { sc.2.process with world }, bifTrace) := Runtime.callBif_of_bifStep invoked
  have targetCall : runtime.callBif tc.2.process tc.2.currentModule m f xs =
      (.returned v, { tc.2.process with world }, bifTrace) :=
    Runtime.callBif_of_bifStep (by
      change runtime.bifStep t.process.world t.currentModule m f xs = _
      rw [worldEq, ← sameModule]; exact invoked)
  have scStack : sc.2.stack = [] := empty
  have tcStack : tc.2.stack = [] := emptyTarget
  have beam : LiftGuard.sourceStep runtime source s =
      .done ((s.charge runtime 1).1 ++ (callee.events values ++ (sc.1 ++ (evs ++ (bifTrace ++
        [.evReturn v]))))) (.returned v) := by
    rw [pair.source_step, beamLookup.execute]
    simp only [LiftIndirect.Outcome.exec]
    rw [sourceCall]
    simp [TracedStep.prepend, returnCall, returnValue, returnValues, scStack, sc]
  have raw : callee.call runtime target.tables.exports target.tables.funs t values .tail =
      .done ((t.charge runtime 1).1 ++ (callee.events values ++ (tc.1 ++ (evs ++ (bifTrace ++
        [.evReturn v]))))) (.returned v) := by
    rw [ssaLookup.execute]
    simp only [LiftIndirect.Outcome.exec]
    rw [targetCall]
    simp [TracedStep.prepend, returnCall, returnValue, returnValues, tcStack, tc]
  have ssa : LiftSsaExt.step runtime target t =
      .done ((t.charge runtime 1).1 ++ (callee.events values ++ (tc.1 ++ (evs ++ (bifTrace ++
        [.evReturn v]))))) (.returned v) := by
    rw [pair.target_step fetched]
    change target.finishTailCall t (target.tailBuiltinReturns runtime t call) _ = _
    rw [raw]
    rfl
  rw [beam]
  refine .done (.refl _) rfl ssa ?_
  simp only [eraseInternalEvents_append, charge_silent, charge_silent_cost, sc, tc]

/-- An ordinary export site exits through the unwinder when its synchronous
BIF raises. The same witness handles imported, applied and exported closures. -/
theorem export_builtin_raise {runtime : Runtime World} {source : SourceProgram}
    {target : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    {m f dst : Nat} {values : List FullVal} {term : FullSsa.Term}
    {left right events : Trace} {final : Final} {exc : Exception} {world : World} {bifTrace : Trace}
    (pair : ExportCallPair runtime source s t m f values dst term left right)
    (fetched : target.fetch t.frame.point = some (.reference (.control term)))
    (related : StatesAgree core target s t) (sameModule : s.currentModule = t.currentModule)
    (beamBuiltin : source.tables.exports m f values.length = .builtin)
    (ssaBuiltin : target.tables.exports m f values.length = .builtin)
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (invoked : runtime.bifStep s.process.world s.currentModule m f values =
      (.raised exc, world, bifTrace))
    (same : eraseInternalEvents left = eraseInternalEvents right)
    (exits : unwind { (s.charge runtime 1).2.process with world } exc s.frame s.stack = .done events final) :
    StopSite runtime target t (LiftGuard.sourceStep runtime source s) := by
  have notApply := pair.notApply
  obtain ⟨beam, ssa, _⟩ := paired_sync_bif related sameModule invoked
  have sourceCall := pair.source_step (runtime := runtime)
  have targetCall := pair.target_site.step_keep runtime target fetched
  rw [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, beamBuiltin, show (s.charge runtime 1).2.currentModule = s.currentModule from rfl,
    beam] at sourceCall
  rw [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, ssaBuiltin, show (t.charge runtime 1).2.currentModule = t.currentModule from rfl,
    ssa] at targetCall
  simp only [LiftIndirect.prepend_twice] at sourceCall targetCall
  refine saved_exception (targetProcess := { (t.charge runtime 1).2.process with world })
    (left := (s.charge runtime 1).1 ++ (left ++ bifTrace))
    (right := (t.charge runtime 1).1 ++ (right ++ bifTrace))
    related (LiftBranchTrace.Prefix.refl runtime target t) sourceClear targetClear sourceCall targetCall ?_ exits
  simp only [eraseInternalEvents_append, charge_silent, List.nil_append, same]

theorem export_undefined {runtime : Runtime World} {source : SourceProgram}
    {target : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    {m f dst : Nat} {values : List FullVal} {term : FullSsa.Term}
    {left right events : Trace} {final : Final}
    (pair : ExportCallPair runtime source s t m f values dst term left right)
    (fetched : target.fetch t.frame.point = some (.reference (.control term)))
    (related : StatesAgree core target s t)
    (missingSource : source.tables.exports m f values.length = .undefined)
    (missingTarget : target.tables.exports m f values.length = .undefined)
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (same : eraseInternalEvents left = eraseInternalEvents right)
    (exits : unwind (s.charge runtime 1).2.process ⟨.error, .atom atomUndef, .nil⟩ s.frame s.stack =
      .done events final) :
    StopSite runtime target t (LiftGuard.sourceStep runtime source s) := by
  have notApply := pair.notApply
  have sourceCall := pair.source_step (runtime := runtime)
  have targetCall := pair.target_site.step_keep runtime target fetched
  rw [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, missingSource] at sourceCall
  rw [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, missingTarget] at targetCall
  simp only [LiftIndirect.prepend_twice] at sourceCall targetCall
  refine saved_exception (targetProcess := (t.charge runtime 1).2.process)
    (left := (s.charge runtime 1).1 ++ left) (right := (t.charge runtime 1).1 ++ right)
    related (LiftBranchTrace.Prefix.refl runtime target t) sourceClear targetClear sourceCall targetCall ?_ exits
  simp only [eraseInternalEvents_append, charge_silent, List.nil_append, same]

/-- A synchronous tail BIF can return directly from an empty call stack.
The source and target dispatch witnesses allow call events before the return. -/
theorem tail_export_return {runtime : Runtime World} {source : SourceProgram}
    {target : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    {m f : Nat} {args : List FullVal} {call : FullSsa.Term} {left right : Trace}
    {v : FullVal} {world : World} {bifTrace : Trace}
    (related : StatesAgree core target s t) (sameModule : s.currentModule = t.currentModule)
    (sourceCall : LiftGuard.sourceStep runtime source s =
      (((invokeExport runtime source.tables.exports source.tables.funs (s.charge runtime 1).2 m f args .tail).prepend left).prepend
        (s.charge runtime 1).1))
    (site : LiftSsaExt.TailExportSite t m f args call right)
    (fetched : target.fetch t.frame.point = some (.reference (.control call)))
    (beamBuiltin : source.tables.exports m f args.length = .builtin)
    (ssaBuiltin : target.tables.exports m f args.length = .builtin)
    (notApply : runtime.isApply m f args.length = false)
    (invoked : runtime.bifStep s.process.world s.currentModule m f args =
      (.returned v, world, bifTrace))
    (same : eraseInternalEvents left = eraseInternalEvents right)
    (empty : s.stack = []) :
    StopSite runtime target t (LiftGuard.sourceStep runtime source s) := by
  obtain ⟨beam, ssa, _⟩ := paired_sync_bif related sameModule invoked
  have beamModule : (s.charge runtime 1).2.currentModule = s.currentModule := rfl
  have ssaModule : (t.charge runtime 1).2.currentModule = t.currentModule := rfl
  have targetCall := LiftSsaExt.TailExportSite.step runtime target site fetched
  rw [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, ssaBuiltin, ssaModule, ssa] at targetCall
  rw [sourceCall, invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, beamBuiltin, beamModule, beam]
  have emptyTarget := stack_empty related empty
  change StopSite runtime target t
    ((((returnValue ({ s with process := { (s.charge runtime 1).2.process with world } }) v).prepend
      bifTrace).prepend left).prepend (s.charge runtime 1).1)
  change _ = target.finishTailCall t _
    ((((returnValue ({ t with process := { (t.charge runtime 1).2.process with world } }) v).prepend
      bifTrace).prepend right).prepend (t.charge runtime 1).1) at targetCall
  simp only [returnValue, returnValues, empty, TracedStep.prepend]
  simp only [returnValue, returnValues, emptyTarget, TracedStep.prepend] at targetCall
  refine .done (.refl _) rfl targetCall ?_
  simp only [eraseInternalEvents_append, charge_silent, List.nil_append, same]

/-- A terminating tail-call fault leaves the selected final outcome
untouched by the ordinary tail return cleanup. -/
theorem tail_export_raise {runtime : Runtime World} {source : SourceProgram}
    {target : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    {m f : Nat} {args : List FullVal} {call : FullSsa.Term} {left right events : Trace}
    {exc : Exception} {world : World} {bifTrace : Trace} {final : Final}
    (related : StatesAgree core target s t) (sameModule : s.currentModule = t.currentModule)
    (sourceCall : LiftGuard.sourceStep runtime source s =
      (((invokeExport runtime source.tables.exports source.tables.funs (s.charge runtime 1).2 m f args .tail).prepend left).prepend
        (s.charge runtime 1).1))
    (site : LiftSsaExt.TailExportSite t m f args call right)
    (fetched : target.fetch t.frame.point = some (.reference (.control call)))
    (beamBuiltin : source.tables.exports m f args.length = .builtin)
    (ssaBuiltin : target.tables.exports m f args.length = .builtin)
    (notApply : runtime.isApply m f args.length = false)
    (invoked : runtime.bifStep s.process.world s.currentModule m f args =
      (.raised exc, world, bifTrace))
    (same : eraseInternalEvents left = eraseInternalEvents right)
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (exits : unwind { (s.charge runtime 1).2.process with world } exc s.frame s.stack = .done events final) :
    StopSite runtime target t (LiftGuard.sourceStep runtime source s) := by
  obtain ⟨beam, ssa, _⟩ := paired_sync_bif related sameModule invoked
  have targetCall := LiftSsaExt.TailExportSite.step runtime target site fetched
  rw [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, ssaBuiltin, show (t.charge runtime 1).2.currentModule = t.currentModule from rfl,
    ssa] at targetCall
  rw [sourceCall, invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, beamBuiltin, show (s.charge runtime 1).2.currentModule = s.currentModule from rfl,
    beam]
  change StopSite runtime target t
    ((((unwind { (s.charge runtime 1).2.process with world } exc s.frame s.stack).prepend bifTrace).prepend
      left).prepend (s.charge runtime 1).1)
  change _ = target.finishTailCall t _
    ((((unwind { (t.charge runtime 1).2.process with world } exc t.frame t.stack).prepend bifTrace).prepend
      right).prepend (t.charge runtime 1).1) at targetCall
  have exitsTarget := paired_saved_exit related.saved { (s.charge runtime 1).2.process with world }
    { (t.charge runtime 1).2.process with world } exc s.frame t.frame sourceClear targetClear exits
  rw [exits]
  simp only [TracedStep.prepend]
  simp only [exitsTarget, TracedStep.prepend] at targetCall
  refine .done (.refl _) rfl targetCall ?_
  simp only [eraseInternalEvents_append, charge_silent, List.nil_append, same]

theorem tail_export_undefined {runtime : Runtime World} {source : SourceProgram}
    {target : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    {m f : Nat} {args : List FullVal} {call : FullSsa.Term} {left right events : Trace} {final : Final}
    (related : StatesAgree core target s t)
    (sourceCall : LiftGuard.sourceStep runtime source s =
      (((invokeExport runtime source.tables.exports source.tables.funs (s.charge runtime 1).2 m f args .tail).prepend left).prepend
        (s.charge runtime 1).1))
    (site : LiftSsaExt.TailExportSite t m f args call right)
    (fetched : target.fetch t.frame.point = some (.reference (.control call)))
    (missingSource : source.tables.exports m f args.length = .undefined)
    (missingTarget : target.tables.exports m f args.length = .undefined)
    (notApply : runtime.isApply m f args.length = false)
    (same : eraseInternalEvents left = eraseInternalEvents right)
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (exits : unwind (s.charge runtime 1).2.process ⟨.error, .atom atomUndef, .nil⟩ s.frame s.stack =
      .done events final) :
    StopSite runtime target t (LiftGuard.sourceStep runtime source s) := by
  have targetCall := LiftSsaExt.TailExportSite.step runtime target site fetched
  rw [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, missingTarget] at targetCall
  rw [sourceCall, invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, missingSource]
  let exc : Exception := ⟨.error, .atom atomUndef, .nil⟩
  change StopSite runtime target t
    (((unwind (s.charge runtime 1).2.process exc s.frame s.stack).prepend left).prepend (s.charge runtime 1).1)
  change _ = target.finishTailCall t _
    (((unwind (t.charge runtime 1).2.process exc t.frame t.stack).prepend right).prepend (t.charge runtime 1).1)
      at targetCall
  have exitsTarget := paired_saved_exit related.saved (s.charge runtime 1).2.process
    (t.charge runtime 1).2.process exc s.frame t.frame sourceClear targetClear exits
  rw [exits]
  simp only [TracedStep.prepend]
  simp only [exitsTarget, TracedStep.prepend] at targetCall
  refine .done (.refl _) rfl targetCall ?_
  simp only [eraseInternalEvents_append, charge_silent, List.nil_append, same]

theorem indirect_tail_return {runtime : Runtime World} {source : SourceProgram}
    {target : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    {values : List FullVal} {callee : LiftIndirect.Callee} {call : FullSsa.Term}
    {m f : Nat} {v : FullVal} {world : World} {bifTrace : Trace}
    (pair : LiftIndirect.CallPair source s t values .tail .tail callee call)
    (exported : LiftIndirect.ExportTarget values callee m f)
    (fetched : target.fetch t.frame.point = some (.reference (.control call)))
    (beamBuiltin : source.tables.exports m f values.length = .builtin)
    (ssaBuiltin : target.tables.exports m f values.length = .builtin)
    (notApply : runtime.isApply m f values.length = false)
    (invoked : runtime.bifStep s.process.world s.currentModule m f values =
      (.returned v, world, bifTrace))
    (related : StatesAgree core target s t) (sameModule : s.currentModule = t.currentModule)
    (empty : s.stack = []) :
    StopSite runtime target t (LiftGuard.sourceStep runtime source s) :=
  tail_export_return related sameModule
    (pair.source_step.trans (exported.execute runtime source.tables.exports source.tables.funs s .tail))
    (pair.export_site exported) fetched beamBuiltin ssaBuiltin notApply invoked rfl empty

theorem indirect_tail_raise {runtime : Runtime World} {source : SourceProgram}
    {target : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    {values : List FullVal} {callee : LiftIndirect.Callee} {call : FullSsa.Term}
    {m f : Nat} {exc : Exception} {world : World} {bifTrace : Trace} {events : Trace} {final : Final}
    (pair : LiftIndirect.CallPair source s t values .tail .tail callee call)
    (exported : LiftIndirect.ExportTarget values callee m f)
    (fetched : target.fetch t.frame.point = some (.reference (.control call)))
    (beamBuiltin : source.tables.exports m f values.length = .builtin)
    (ssaBuiltin : target.tables.exports m f values.length = .builtin)
    (notApply : runtime.isApply m f values.length = false)
    (invoked : runtime.bifStep s.process.world s.currentModule m f values =
      (.raised exc, world, bifTrace))
    (related : StatesAgree core target s t) (sameModule : s.currentModule = t.currentModule)
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (exits : unwind { (s.charge runtime 1).2.process with world } exc s.frame s.stack = .done events final) :
    StopSite runtime target t (LiftGuard.sourceStep runtime source s) :=
  tail_export_raise related sameModule
    (pair.source_step.trans (exported.execute runtime source.tables.exports source.tables.funs s .tail))
    (pair.export_site exported) fetched beamBuiltin ssaBuiltin notApply invoked rfl sourceClear targetClear exits

theorem indirect_tail_undefined {runtime : Runtime World} {source : SourceProgram}
    {target : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    {values : List FullVal} {callee : LiftIndirect.Callee} {call : FullSsa.Term}
    {m f : Nat} {events : Trace} {final : Final}
    (pair : LiftIndirect.CallPair source s t values .tail .tail callee call)
    (exported : LiftIndirect.ExportTarget values callee m f)
    (fetched : target.fetch t.frame.point = some (.reference (.control call)))
    (missingSource : source.tables.exports m f values.length = .undefined)
    (missingTarget : target.tables.exports m f values.length = .undefined)
    (notApply : runtime.isApply m f values.length = false)
    (related : StatesAgree core target s t)
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (exits : unwind (s.charge runtime 1).2.process ⟨.error, .atom atomUndef, .nil⟩ s.frame s.stack =
      .done events final) :
    StopSite runtime target t (LiftGuard.sourceStep runtime source s) :=
  tail_export_undefined related
    (pair.source_step.trans (exported.execute runtime source.tables.exports source.tables.funs s .tail))
    (pair.export_site exported) fetched missingSource missingTarget notApply rfl sourceClear targetClear exits

private theorem tail_import_source_step {runtime : Runtime World} {source : SourceProgram}
    {s : State World} {m f : Nat} {args : List FullBeam.Src} {values : List FullVal}
    (sourceAt : source.fetch s.frame.point = some (.reference (.callExt m f args .tail)))
    (sourceRead : args.mapM (FullBeam.Src.read s.frame.regs) = some values) :
    LiftGuard.sourceStep runtime source s =
      (((invokeExport runtime source.tables.exports source.tables.funs (s.charge runtime 1).2 m f values .tail).prepend []).prepend
        (s.charge runtime 1).1) := by
  rw [source_fetch_reference runtime source s sourceAt]
  simp only [FullBeam.exec, sourceRead, callExt]
  cases invokeExport runtime source.tables.exports source.tables.funs (s.charge runtime 1).2 m f values .tail <;> rfl

theorem import_tail_return {runtime : Runtime World} {source : SourceProgram}
    {target : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    {m f : Nat} {args : List FullBeam.Src} {operands : List FullSsa.Operand}
    {values : List FullVal} {v : FullVal} {world : World} {bifTrace : Trace}
    (sourceAt : source.fetch s.frame.point = some (.reference (.callExt m f args .tail)))
    (sourceRead : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (targetAt : target.fetch t.frame.point = some (.reference (.control (.callImport m f operands .tail))))
    (targetRead : operands.mapM (FullSsa.Operand.read t.frame.regs) = some values)
    (beamBuiltin : source.tables.exports m f values.length = .builtin)
    (ssaBuiltin : target.tables.exports m f values.length = .builtin)
    (notApply : runtime.isApply m f values.length = false)
    (invoked : runtime.bifStep s.process.world s.currentModule m f values =
      (.returned v, world, bifTrace))
    (related : StatesAgree core target s t) (sameModule : s.currentModule = t.currentModule)
    (empty : s.stack = []) :
    StopSite runtime target t (LiftGuard.sourceStep runtime source s) :=
  tail_export_return related sameModule (tail_import_source_step sourceAt sourceRead)
    (.imported operands targetRead) targetAt beamBuiltin ssaBuiltin notApply invoked rfl empty

theorem import_tail_raise {runtime : Runtime World} {source : SourceProgram}
    {target : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    {m f : Nat} {args : List FullBeam.Src} {operands : List FullSsa.Operand}
    {values : List FullVal} {exc : Exception} {world : World} {bifTrace : Trace} {events : Trace} {final : Final}
    (sourceAt : source.fetch s.frame.point = some (.reference (.callExt m f args .tail)))
    (sourceRead : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (targetAt : target.fetch t.frame.point = some (.reference (.control (.callImport m f operands .tail))))
    (targetRead : operands.mapM (FullSsa.Operand.read t.frame.regs) = some values)
    (beamBuiltin : source.tables.exports m f values.length = .builtin)
    (ssaBuiltin : target.tables.exports m f values.length = .builtin)
    (notApply : runtime.isApply m f values.length = false)
    (invoked : runtime.bifStep s.process.world s.currentModule m f values =
      (.raised exc, world, bifTrace))
    (related : StatesAgree core target s t) (sameModule : s.currentModule = t.currentModule)
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (exits : unwind { (s.charge runtime 1).2.process with world } exc s.frame s.stack = .done events final) :
    StopSite runtime target t (LiftGuard.sourceStep runtime source s) :=
  tail_export_raise related sameModule (tail_import_source_step sourceAt sourceRead)
    (.imported operands targetRead) targetAt beamBuiltin ssaBuiltin notApply invoked rfl sourceClear targetClear exits

theorem import_tail_undefined {runtime : Runtime World} {source : SourceProgram}
    {target : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    {m f : Nat} {args : List FullBeam.Src} {operands : List FullSsa.Operand}
    {values : List FullVal} {events : Trace} {final : Final}
    (sourceAt : source.fetch s.frame.point = some (.reference (.callExt m f args .tail)))
    (sourceRead : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (targetAt : target.fetch t.frame.point = some (.reference (.control (.callImport m f operands .tail))))
    (targetRead : operands.mapM (FullSsa.Operand.read t.frame.regs) = some values)
    (missingSource : source.tables.exports m f values.length = .undefined)
    (missingTarget : target.tables.exports m f values.length = .undefined)
    (notApply : runtime.isApply m f values.length = false)
    (related : StatesAgree core target s t)
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (exits : unwind (s.charge runtime 1).2.process ⟨.error, .atom atomUndef, .nil⟩ s.frame s.stack =
      .done events final) :
    StopSite runtime target t (LiftGuard.sourceStep runtime source s) :=
  tail_export_undefined related (tail_import_source_step sourceAt sourceRead)
    (.imported operands targetRead) targetAt missingSource missingTarget notApply rfl sourceClear targetClear exits

private def RunsWithoutBlocking : TracedStep (State World) → Prop
  | .blocked _ _ => False
  | _ => True

private theorem prepend_without_blocking {run : TracedStep (State World)} (events : Trace)
    (runs : RunsWithoutBlocking run) : RunsWithoutBlocking (run.prepend events) := by
  cases run <;> exact runs

private theorem raise_without_blocking (p : Process World) (e : Exception)
    (f : Frame) (stack : List Continuation) : RunsWithoutBlocking (unwind p e f stack) := by
  induction stack generalizing f with
  | nil =>
    rw [unwind.eq_def]
    cases empty : f.handlers <;> simp only [empty, RunsWithoutBlocking]
  | cons c rest ih =>
    rw [unwind.eq_def]
    cases empty : f.handlers with
    | nil =>
      simp only [empty]
      cases hc : c.callHandler with
      | none => simpa only [hc] using ih c.frame
      | some _ => simp only [hc, RunsWithoutBlocking]
    | cons => simp only [empty, RunsWithoutBlocking]

private theorem return_without_blocking (s : State World) (args : List FullVal) :
    RunsWithoutBlocking (returnValues s args) := by
  unfold returnValues
  split <;> split <;> trivial

private theorem resolved_without_blocking (runtime : Runtime World) (exports : Exports)
    (s : State World) (m f : Nat) (args : List FullVal) (mode : CallMode) :
    RunsWithoutBlocking (invokeResolved runtime exports s m f args mode) := by
  unfold invokeResolved
  split
  · trivial
  · apply prepend_without_blocking
    split
    · rename_i v _
      cases mode with
      | tail => exact return_without_blocking _ [v]
      | keep dst => trivial
      | keepMany dst =>
        cases dst with
        | nil => trivial
        | cons first rest => cases rest <;> trivial
    · exact raise_without_blocking _ _ _ _
  · exact raise_without_blocking _ _ _ _

private theorem localFun_without_blocking {runtime : Runtime World} (funs : FunEntries) (s : State World) (funVal : FullVal)
    (m index arity : Nat) (captures args : List FullVal) (mode : CallMode) :
    RunsWithoutBlocking (enterLocalFun runtime funs s funVal m index arity captures args mode) := by
  unfold enterLocalFun
  split
  · exact raise_without_blocking _ _ _ _
  · split
    · split
      · trivial
      · exact raise_without_blocking _ _ _ _
    · exact raise_without_blocking _ _ _ _

private theorem export_without_blocking (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) (m f : Nat) (args : List FullVal) (mode : CallMode) :
    RunsWithoutBlocking (invokeExport runtime exports funs s m f args mode) := by
  unfold invokeExport
  split
  · cases unwrapApply runtime m f args with
    | call m' f' xs evs cost =>
      exact prepend_without_blocking _ (prepend_without_blocking _ (resolved_without_blocking _ _ _ _ _ _ _))
    | localFun funVal m' i a captures xs evs cost =>
      exact prepend_without_blocking _ (prepend_without_blocking _ (localFun_without_blocking _ _ _ _ _ _ _ _ _))
    | raise exc evs cost =>
      exact prepend_without_blocking _ (prepend_without_blocking _ (raise_without_blocking _ _ _ _))
  · exact resolved_without_blocking _ _ _ _ _ _ _

/-- These three call families use synchronous export/BIF dispatch.
Mailbox suspension belongs to the receive control path. -/
theorem calls_never_suspend (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) (m f : Nat) (modVal funVal callee : FullVal) (args : List FullVal) (mode : CallMode)
    (events : Trace) (resumed : State World) :
    callExt runtime exports funs s m f args mode ≠ .blocked events resumed ∧
    apply runtime exports funs s modVal funVal args mode ≠ .blocked events resumed ∧
    callFun runtime exports funs s callee args mode ≠ .blocked events resumed := by
  have unblocked (run : TracedStep (State World)) (proof : RunsWithoutBlocking run) :
      run ≠ .blocked events resumed := by
    intro same
    rw [same] at proof
    exact proof
  refine ⟨unblocked _ (prepend_without_blocking _ (export_without_blocking _ _ _ _ _ _ _ _)),
    unblocked _ ?_, unblocked _ ?_⟩
  · unfold apply
    apply prepend_without_blocking
    split
    · exact prepend_without_blocking _ (export_without_blocking _ _ _ _ _ _ _ _)
    · exact raise_without_blocking _ _ _ _
  · unfold callFun
    apply prepend_without_blocking
    split
    · apply prepend_without_blocking
      split
      · split
        · exact raise_without_blocking _ _ _ _
        · split
          · split
            · trivial
            · exact raise_without_blocking _ _ _ _
          · exact raise_without_blocking _ _ _ _
      · split
        · exact export_without_blocking _ _ _ _ _ _ _ _
        · exact raise_without_blocking _ _ _ _
      · exact raise_without_blocking _ _ _ _
    · exact raise_without_blocking _ _ _ _

/-- Type tests and multiway selection take a jump, while data instructions
either write registers or get stuck. They have no direct exceptional exit. -/
theorem control_and_data_never_exit (runtime : Runtime World) (s : State World)
    (guard : SourceGuard) (data : SourceData) (select : SourceSelect) (events : Trace) (final : Final) :
    guard.step runtime s ≠ .done events final ∧ data.step s ≠ .done events final ∧
    select.step runtime s ≠ .done events final := by
  have jumpContinues (pc : Nat) : jump runtime s pc ≠ .done events final := by
    unfold jump
    split <;> intro impossible <;> cases impossible
  refine ⟨?_, ?_, ?_⟩
  · unfold SourceGuard.step
    cases read : guard.subject.read s.frame.regs with
    | none => intro impossible; cases impossible
    | some v =>
      dsimp only
      by_cases defined : guard.guard.defined v = true
      swap
      · rw [if_neg defined]
        intro impossible
        cases impossible
      rw [if_pos defined]
      change (if guard.guard.test v then TracedStep.next [] s.advance else jump runtime s guard.failure) ≠ _
      by_cases passed : guard.guard.test v = true
      · rw [ite_eq_left passed]
        intro impossible
        cases impossible
      · rw [ite_eq_right passed]
        exact jumpContinues _
  · unfold SourceData.step
    split <;> intro impossible <;> cases impossible
  · unfold SourceSelect.step
    split
    · exact jumpContinues _
    · intro impossible
      cases impossible

/-- Source instructions that fail before performing any runtime operation. -/
inductive InvalidSource (runtime : Runtime World) (source : SourceProgram) (s : State World) : Prop
  | missing (read : source.fetch s.frame.point = none)
  | unresolvedClosure (read : source.fetch s.frame.point = some .missingClosure)
  | unboundReturn {arg : FullBeam.Src}
      (read : source.fetch s.frame.point = some (.reference (.ret arg)))
      (unbound : arg.read s.frame.regs = none)
  | unboundWait {arg : FullBeam.Src} {resume : Nat}
      (read : source.fetch s.frame.point = some (.reference (.waitTimeout resume arg)))
      (unbound : arg.read s.frame.regs = none)
  | unboundGuard {guard : SourceGuard} (read : source.fetch s.frame.point = some (.guard guard))
      (unbound : guard.subject.read s.frame.regs = none)
  | unboundSelect {select : SourceSelect} (read : source.fetch s.frame.point = some (.select select))
      (unbound : select.operand.read s.frame.regs = none ∨ select.readCases s.frame.regs = none)
  | unboundRaise {op : SourceRaise} (read : source.fetch s.frame.point = some (.raise op))
      (unbound : op.reason s.frame.regs = none)
  | invalidData {op : SourceData} (read : source.fetch s.frame.point = some (.data op))
      (bad : (do
        let values ← op.args.mapM (FullBeam.Src.read s.frame.regs)
        let results ← op.op.eval values
        s.frame.regs.writeMany op.writes results) = none)
  | unboundImport {m f : Nat} {args : List FullBeam.Src} {mode : CallMode}
      (read : source.fetch s.frame.point = some (.reference (.callExt m f args mode)))
      (unbound : args.mapM (FullBeam.Src.read s.frame.regs) = none)
  | unboundApply {modArg funArg : FullBeam.Src} {args : List FullBeam.Src} {mode : CallMode}
      (read : source.fetch s.frame.point = some (.reference (.apply modArg funArg args mode)))
      (unbound : (do
        let m ← modArg.read s.frame.regs
        let f ← funArg.read s.frame.regs
        let args ← args.mapM (FullBeam.Src.read s.frame.regs)
        some (m, f, args)) = none)
  | unboundClosure {fn : FullBeam.Src} {args : List FullBeam.Src} {mode : CallMode}
      (read : source.fetch s.frame.point = some (.reference (.callFun fn args mode)))
      (unbound : (do
        let callee ← fn.read s.frame.regs
        let args ← args.mapM (FullBeam.Src.read s.frame.regs)
        some (callee, args)) = none)
  | missingPrimitiveOperand {op : Prim} {args : List FullBeam.Src} {writes : List Nat} {fail : Option Nat}
      (read : source.fetch s.frame.point = some (.reference (.exec op args writes fail)))
      (unbound : args.mapM (FullBeam.Src.read s.frame.regs) = none)
  | malformedPrimitive {op : Prim} {args : List FullBeam.Src}
      {writes : List Nat} {fail : Option Nat} {values : List FullVal}
      (read : source.fetch s.frame.point = some (.reference (.exec op args writes fail)))
      (bound : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
      (malformed : op.eval runtime s.currentModule s.process values = .malformed)

theorem InvalidSource.stuck {runtime : Runtime World} {source : SourceProgram} {s : State World}
    (fault : InvalidSource runtime source s) :
    LiftGuard.sourceStep runtime source s = .stuck := by
  cases fault with
  | missing read =>
    cases source with
    | reference p =>
      have absent : (p.code s.currentModule)[s.frame.point.pc]? = none := by
        simpa [SourceProgram.fetch, State.currentModule] using read
      simp [LiftGuard.sourceStep, FullBeam.step, absent]
    | extended tables code => exact (by simp only [LiftGuard.sourceStep, show (code s.currentModule)[s.frame.point.pc]? = none from read])
  | unresolvedClosure read =>
    cases source with
    | reference => simp [SourceProgram.fetch, Option.map_eq_some_iff] at read
    | extended tables code =>
      simp only [LiftGuard.sourceStep, show (code s.currentModule)[s.frame.point.pc]? = some .missingClosure from read]
  | unboundReturn read absent =>
    rw [source_fetch_reference runtime source s read]
    simp [FullBeam.exec, absent]
  | unboundWait read absent =>
    rw [source_fetch_reference runtime source s read]
    simp [FullBeam.exec, absent]
  | unboundGuard read absent =>
    rw [source_fetch_guard runtime source s read]
    simp [SourceGuard.step, absent]
  | @unboundSelect select read absent =>
    rw [source_fetch_select runtime source s read]
    rcases absent with subject | key
    · simp [SourceSelect.step, subject]
    · simp only [SourceSelect.step, key]
      cases select.operand.read s.frame.regs <;> rfl
  | unboundRaise read absent =>
    rw [source_fetch_raise runtime source s read]
    simp [SourceRaise.step, absent]
  | invalidData read bad =>
    rw [source_fetch_data runtime source s read]
    simp only [SourceData.step, bad]
  | unboundImport read absent =>
    rw [source_fetch_reference runtime source s read]
    simp [FullBeam.exec, absent]
  | @unboundApply modArg funArg args mode read absent =>
    rw [source_fetch_reference runtime source s read]
    cases modArg.read s.frame.regs <;> cases funArg.read s.frame.regs <;>
      cases args.mapM (FullBeam.Src.read s.frame.regs) <;> simp_all [FullBeam.exec]
  | @unboundClosure fn args mode read absent =>
    rw [source_fetch_reference runtime source s read]
    cases fn.read s.frame.regs <;> cases args.mapM (FullBeam.Src.read s.frame.regs) <;>
      simp_all [FullBeam.exec]
  | missingPrimitiveOperand read absent =>
    rw [source_fetch_reference runtime source s read]
    simp [FullBeam.exec, absent]
  | malformedPrimitive read bound malformed =>
    rw [source_fetch_reference _ source s read]
    simp [FullBeam.exec, bound, malformed]

/-- Target fetch and operand failures use the actual linked decoder and
the failed operand read. The reference primitive case also covers the
same instruction stored as an extended primitive. -/
inductive InvalidTarget (runtime : Runtime World) (target : LiftSsaExt.Program) (s : State World) : Prop
  | missing (read : target.fetch s.frame.point = none)
  | unboundReturn {operand : FullSsa.Operand}
      (read : target.fetch s.frame.point = some (.reference (.control (.ret operand))))
      (unbound : operand.read s.frame.regs = none)
  | unboundReturns {operands : List FullSsa.Operand}
      (read : target.fetch s.frame.point = some (.reference (.control (.retMany operands))))
      (unbound : operands.mapM (FullSsa.Operand.read s.frame.regs) = none)
  | unboundWait {operand : FullSsa.Operand} {resume : Nat}
      (read : target.fetch s.frame.point = some (.reference (.control (.recvWait resume operand))))
      (unbound : operand.read s.frame.regs = none)
  | unboundSelect {kind : BeamcCore.Opt.ssa.SwitchKind} {operand : FullSsa.Operand}
      {cases : List (FullVal × FullSsa.Edge)} {fallback : FullSsa.Edge}
      (read : target.fetch s.frame.point = some (.select kind operand cases fallback))
      (unbound : operand.read s.frame.regs = none)
  | unboundImport {m f : Nat} {operands : List FullSsa.Operand} {mode : CallMode}
      (read : target.fetch s.frame.point = some (.reference (.control (.callImport m f operands mode))))
      (unbound : operands.mapM (FullSsa.Operand.read s.frame.regs) = none)
  | unboundApply {modOp funOp : FullSsa.Operand} {operands : List FullSsa.Operand} {mode : CallMode}
      (read : target.fetch s.frame.point = some (.reference (.control (.callApply modOp funOp operands mode))))
      (unbound : (do
        let m ← modOp.read s.frame.regs
        let f ← funOp.read s.frame.regs
        let args ← operands.mapM (FullSsa.Operand.read s.frame.regs)
        some (m, f, args)) = none)
  | unboundClosure {fn : FullSsa.Operand} {operands : List FullSsa.Operand} {mode : CallMode}
      (read : target.fetch s.frame.point = some (.reference (.control (.callClosure fn operands mode))))
      (unbound : (do
        let callee ← fn.read s.frame.regs
        let args ← operands.mapM (FullSsa.Operand.read s.frame.regs)
        some (callee, args)) = none)
  | unboundPrimitive {op : LiftSsaExt.Primitive} {operands : List FullSsa.Operand}
      {writes : List Nat} {block : LiftSsaExt.Block}
      (read : target.fetch s.frame.point = some block)
      (shape : (∃ failure, LiftSsaExt.PrimitiveBlock op operands writes failure block) ∨
        ∃ handler, block = .caughtPrimitive op operands writes handler)
      (unbound : operands.mapM (FullSsa.Operand.read s.frame.regs) = none)
  | invalidPrimitive {op : LiftSsaExt.Primitive} {operands : List FullSsa.Operand} {writes : List Nat}
      {fail : Option Nat} {values : List FullVal} {block : LiftSsaExt.Block}
      (read : target.fetch s.frame.point = some block)
      (shape : LiftSsaExt.PrimitiveBlock op operands writes fail block)
      (bound : operands.mapM (FullSsa.Operand.read s.frame.regs) = some values)
      (bad : op.eval runtime s.currentModule s.process values = .malformed)

  | invalidCaughtPrimitive {op : LiftSsaExt.Primitive} {operands : List FullSsa.Operand}
      {writes : List Nat} {handler : LiftSsaExt.ExceptionTarget} {values : List FullVal}
      (read : target.fetch s.frame.point = some (.caughtPrimitive op operands writes handler))
      (bound : operands.mapM (FullSsa.Operand.read s.frame.regs) = some values)
      (bad : op.eval runtime s.currentModule s.process values = .malformed)

theorem InvalidTarget.stuck {runtime : Runtime World} {target : LiftSsaExt.Program} {s : State World}
    (fault : InvalidTarget runtime target s) : LiftSsaExt.step runtime target s = .stuck := by
  cases fault with
  | missing read =>
    cases target <;>
      simp only [LiftSsaExt.Program.fetch, Option.map_eq_none_iff] at read <;>
      simp only [LiftSsaExt.step, FullSsa.step, State.currentModule, read]
  | unboundReturn read absent =>
    rw [LiftSsaExt.step_of_fetch runtime target s read]
    have regs : (target.returnInput s).frame.regs = s.frame.regs := by
      unfold LiftSsaExt.Program.returnInput
      split <;> rfl
    simp [LiftSsaExt.exec, FullSsa.execTerm, regs, absent]
  | unboundReturns read absent =>
    rw [LiftSsaExt.step_of_fetch runtime target s read]
    have regs : (target.returnInput s).frame.regs = s.frame.regs := by
      unfold LiftSsaExt.Program.returnInput
      split <;> rfl
    simp [LiftSsaExt.exec, FullSsa.execTerm, regs, absent]
  | unboundWait read absent =>
    rw [LiftSsaExt.step_of_fetch runtime target s read]
    simp [LiftSsaExt.exec, FullSsa.exec, FullSsa.execTerm, absent]
  | unboundSelect read absent =>
    rw [LiftSsaExt.step_of_fetch runtime target s read]
    simp [LiftSsaExt.exec, absent]
  | @unboundImport m f operands mode read absent =>
    rw [LiftSsaExt.step_of_fetch runtime target s read]
    cases mode <;> simp [LiftSsaExt.exec, FullSsa.exec, FullSsa.execTerm, absent,
      LiftSsaExt.Program.finishTailCall]
  | @unboundApply modOp funOp operands mode read absent =>
    rw [LiftSsaExt.step_of_fetch runtime target s read]
    cases modOp.read s.frame.regs <;> cases funOp.read s.frame.regs <;>
      cases operands.mapM (FullSsa.Operand.read s.frame.regs) <;> cases mode <;>
      simp_all [LiftSsaExt.exec, FullSsa.exec, FullSsa.execTerm, LiftSsaExt.Program.finishTailCall]
  | @unboundClosure fn operands mode read absent =>
    rw [LiftSsaExt.step_of_fetch runtime target s read]
    cases fn.read s.frame.regs <;> cases operands.mapM (FullSsa.Operand.read s.frame.regs) <;>
      cases mode <;> simp_all [LiftSsaExt.exec, FullSsa.exec, FullSsa.execTerm,
        LiftSsaExt.Program.finishTailCall]
  | unboundPrimitive read shape absent =>
    exact LiftSsaExt.primitive_unbound_step read shape absent
  | invalidPrimitive read shape bound bad =>
    exact LiftSsaExt.primitive_malformed_step read shape bound bad
  | invalidCaughtPrimitive read bound bad => exact LiftSsaExt.caught_primitive_malformed read bound bad

theorem invalid_site {runtime : Runtime World} {source : SourceProgram} {target : LiftSsaExt.Program}
    {s t ready : State World} {setup : Trace}
    (prelude : LiftBranchTrace.Prefix runtime target t ready setup)
    (invalidSource : InvalidSource runtime source s)
    (invalidTarget : InvalidTarget runtime target ready) :
    StopSite runtime target t (LiftGuard.sourceStep runtime source s) := by
  rw [invalidSource.stuck]
  exact .stuck prelude.steps prelude.silent invalidTarget.stuck

end BeamcProofs.Sim.BeamToSsa.LiftReverse.StopSite
