import BeamcProofs.Top.LiftB0FunCalls
import BeamcProofs.Top.LiftB0Resolve
import BeamcProofs.Top.LiftExecOutcome
import BeamcProofs.Top.LiftF0Sites
import BeamcProofs.Sim.BeamToSsa.LiftStopSites
import BeamcProofs.Top.LiftHopF0Layout

/-! # funs/apply: the fault end of a closure call is a stop site (`call_fun` 75, `call_fun2` 178)

A closure call whose dispatch fails (`badfun`, `badarity`, an undefined exported closure:
`LiftIndirect.Resolution … (.fault exc)`) raises at the call. When the step does not continue, no handler
catches the raise, in the frame or on the stack, and it unwinds to a process exit. The target faults alike
(`LiftB0Resolve.resolution_transfer_fault`: the faults depend only on the callee's shape, the arity
and the export table's classification) and exits with the same exception
(`LiftReverse.StopSite.indirect_fault_exit`). This gives `PlacedOk`'s stop half for the closure
calls. -/

namespace BeamcProofs.Top.LiftClosureFaultStop

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftReachableFrames
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

variable {World : Type}

theorem next_prepend {step : TracedStep (State World)} {events : Trace} {s' : State World}
    (next : step = .next events s') (pre : Trace) : step.prepend pre = .next (pre ++ events) s' := by
  rw [next]
  rfl

/-- A faulting dispatch that does not continue ends the run: its raise found no handler. -/
theorem fault_exits {runtime : Runtime World} {source : LiftGuard.SourceProgram} {s t : State World}
    {values : List FullVal} {sourceMode targetMode : CallMode} {callee : LiftIndirect.Callee}
    {call : FullSsa.Term} {exc : Exception}
    (pair : LiftIndirect.CallPair source s t values sourceMode targetMode callee call)
    (beamFault : LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values callee (.fault exc))
    (noNext : ∀ events s', LiftGuard.sourceStep runtime source s ≠ .next events s') :
    ∃ tr final, unwind (s.charge runtime 1).2.process exc s.frame s.stack = .done tr final := by
  rcases LiftExecOutcome.unwind_cases (s.charge runtime 1).2.process exc s.stack s.frame with
    ⟨events, s', next⟩ | done
  · exact (noNext _ s' ((pair.source_fault beamFault).trans (next_prepend next _))).elim
  · exact done

/-- A builtin that raises at a call that does not continue ends the run. -/
theorem builtin_raise_exits {runtime : Runtime World} {source : LiftGuard.SourceProgram} {s : State World}
    {exc : Exception} {world : World} {bifTrace events : Trace}
    (src : LiftGuard.sourceStep runtime source s = (((State.raise ({ (s.charge runtime 1).2 with
      process := { (s.charge runtime 1).2.process with world } }) exc).prepend bifTrace).prepend events).prepend
        (s.charge runtime 1).1)
    (noNext : ∀ events s', LiftGuard.sourceStep runtime source s ≠ .next events s') :
    ∃ tr final, unwind { (s.charge runtime 1).2.process with world } exc s.frame s.stack = .done tr final := by
  rcases LiftExecOutcome.unwind_cases { (s.charge runtime 1).2.process with world } exc s.stack s.frame with
    ⟨tr, s', next⟩ | done
  · exact (noNext _ s' (src.trans (next_prepend (next_prepend (next_prepend next _) _) _))).elim
  · exact done

/-- **A faulting closure dispatch is a stop site.** The call pair and the target's call row at
`t`, the source's fault, the export tables classifying alike, and no handler on either side. -/
theorem fault_stop {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    {values : List FullVal} {sourceMode targetMode : CallMode} {callee : LiftIndirect.Callee}
    {call : FullSsa.Term} {exc : Exception}
    (pair : LiftIndirect.CallPair source s t values sourceMode targetMode callee call)
    (fetched : program.fetch t.frame.point = some (.reference (.control call)))
    (beamFault : LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values callee (.fault exc))
    (classes : ∀ m f a, LiftB0Resolve.classify program.tables.exports m f a =
      LiftB0Resolve.classify source.tables.exports m f a)
    (reverse : ∀ m index e', program.tables.funs m index = some e' →
      ∃ e, source.tables.funs m index = some e ∧ e.signature = e'.signature)
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (noNext : ∀ events s', LiftGuard.sourceStep runtime source s ≠ .next events s')
    (agree : StatesAgree core program s t) :
    LiftReverse.StopSite runtime program t (LiftGuard.sourceStep runtime source s) := by
  have ssaFault := LiftB0Resolve.resolution_transfer_fault (tgtFuns := program.tables.funs) beamFault classes reverse
  obtain ⟨tr, final, beam⟩ := fault_exits pair beamFault noNext
  have done : (s.charge runtime 1).2.raise exc = .done tr final := by
    simpa [State.raise, State.charge] using beam
  have exits : LiftGuard.sourceStep runtime source s =
      .done (callee.faultTrace runtime s values ++ tr) final := by
    rw [pair.source_fault beamFault, done]
    rfl
  exact LiftReverse.StopSite.indirect_fault_exit pair fetched beamFault ssaFault sourceClear targetClear
    agree exits


/-- **Where a closure call goes**: it enters code, faults, calls a BIF through an exported closure,
or is unwrapped as `erlang:apply/2,3` (an unresolved local fun and a legacy fun fault). -/
theorem closure_call_cases (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) (values : List FullVal) (fn : FullVal) (mode : CallMode) :
    (∃ entry passed, LiftIndirect.Resolution runtime exports funs values (.closure fn) (.enter entry passed)) ∨
    (∃ exc, LiftIndirect.Resolution runtime exports funs values (.closure fn) (.fault exc)) ∨
    (∃ m f, LiftIndirect.ExportTarget values (.closure fn) m f ∧ exports m f values.length = .builtin ∧
      runtime.isApply m f values.length = false) ∨
    (∃ cost evs inner, LiftIndirect.Resolution runtime exports funs values (.closure fn)
      (.unwrapped cost evs inner)) := by
  by_cases isFn : ∃ target captures, fn = .fn target captures
  swap
  · exact .inr (.inl ⟨_, .badFun (fun target env same => isFn ⟨target, env, same⟩)⟩)
  obtain ⟨target, captures, rfl⟩ := isFn
  cases target with
  | «local» m index arity =>
    by_cases len : values.length = arity
    swap
    · exact .inr (.inl ⟨_, .badArity (by simpa using len)⟩)
    subst arity
    by_cases resolved : ∃ pc, funs m index = some ⟨pc, ⟨values.length, captures.length⟩⟩
    · obtain ⟨pc, entryAt⟩ := resolved
      exact .inl ⟨⟨m, pc⟩, values ++ captures, .localEntry entryAt⟩
    · exact .inr (.inl ⟨_, .unresolvedLocal fun pc found => resolved ⟨pc, found⟩⟩)
  | exported m f arity =>
    by_cases len : values.length = arity
    swap
    · exact .inr (.inl ⟨_, .badArity (by simpa using len)⟩)
    subst arity
    cases isApply : runtime.isApply m f values.length
    · cases exported : exports m f values.length with
      | function pc => exact .inl ⟨_, _, .exportEntry isApply exported⟩
      | undefined => exact .inr (.inl ⟨_, .undefinedClosure isApply exported⟩)
      | builtin => exact .inr (.inr (.inl ⟨m, f, .closure m f captures, exported, isApply⟩))
    · obtain ⟨cost, evs, inner, unwraps⟩ := LiftIndirect.Unwraps.cases runtime exports funs m f values
      exact .inr (.inr (.inr ⟨cost, evs, inner, .closureUnwrap isApply unwraps⟩))
  | legacy x => exact .inr (.inl ⟨_, .legacyFun⟩)

private theorem not_next_of {runtime : Runtime World} {source : LiftGuard.SourceProgram} {s : State World}
    (noNext : ∀ events s', LiftGuard.sourceStep runtime source s ≠ .next events s')
    {events : Trace} {s' : State World} (h : LiftGuard.sourceStep runtime source s = .next events s') : False :=
  noNext events s' h

/-- **A call unwrapped as `erlang:apply/2,3` that does not continue is a stop site**
(`APPLY-VIA-CALLFUN`): the unwrapped call faults, calls a builtin that raises, or (a tail call with
no caller left) calls a builtin that returns. Entering code, a kept builtin returning and the stuck
returns continue or are excluded. -/
theorem unwrapped_stop {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    {values : List FullVal} {sourceMode targetMode : CallMode} {callee : LiftIndirect.Callee}
    {call : FullSsa.Term} {cost : Nat} {evs : Trace} {inner : LiftIndirect.Outcome}
    (pair : LiftIndirect.CallPair source s t values sourceMode targetMode callee call)
    (fetched : program.fetch t.frame.point = some (.reference (.control call)))
    (unwrapped : LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values callee
      (.unwrapped cost evs inner))
    (classes : ∀ m f a, LiftB0Resolve.classify program.tables.exports m f a =
      LiftB0Resolve.classify source.tables.exports m f a)
    (reverse : ∀ m index e', program.tables.funs m index = some e' →
      ∃ e, source.tables.funs m index = some e ∧ e.signature = e'.signature)
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (agree : StatesAgree core program s t) (sameModule : s.currentModule = t.currentModule)
    (noNext : ∀ events s', LiftGuard.sourceStep runtime source s ≠ .next events s')
    (notStuck : LiftGuard.sourceStep runtime source s ≠ .stuck)
    (tailBoth : sourceMode = .tail → targetMode = .tail) :
    LiftReverse.StopSite runtime program t (LiftGuard.sourceStep runtime source s) := by
  have step := pair.source_step (runtime := runtime)
  rw [unwrapped.execute] at step
  -- The unwrapped levels' charge keeps the frame and the stack.
  have scFrame : ((s.charge runtime 1).2.charge runtime cost).2.frame = s.frame := rfl
  have scStack : ((s.charge runtime 1).2.charge runtime cost).2.stack = s.stack := rfl
  cases inner with
  | enter entry passed =>
    exfalso
    obtain ⟨e, s', h⟩ : ∃ e s', LiftGuard.sourceStep runtime source s = .next e s' := by
      rw [step]; cases sourceMode <;> simp [LiftIndirect.Outcome.exec, enterCall, TracedStep.prepend]
    exact noNext e s' h
  | fault exc =>
    have ssaFault := LiftB0Resolve.resolution_transfer_unwrapped_other (tgtFuns := program.tables.funs)
      (by intro _ _ h; cases h) unwrapped classes reverse
    obtain ⟨tr, final, done⟩ : ∃ tr final,
        unwind ((s.charge runtime 1).2.charge runtime cost).2.process exc s.frame s.stack = .done tr final := by
      rcases LiftExecOutcome.unwind_cases ((s.charge runtime 1).2.charge runtime cost).2.process exc s.stack
        s.frame with ⟨tr, s', next⟩ | done
      · exact (noNext _ s' (step.trans
          (next_prepend (next_prepend (next_prepend (next_prepend next _) _) _) _))).elim
      · exact done
    have exits : LiftGuard.sourceStep runtime source s =
        .done ((s.charge runtime 1).1 ++ (callee.events values ++ (((s.charge runtime 1).2.charge runtime cost).1 ++ (evs ++ tr)))) final := by
      rw [step]
      simp only [LiftIndirect.Outcome.exec, State.raise, scFrame, scStack]
      change TracedStep.prepend _ (TracedStep.prepend _ (TracedStep.prepend _ (TracedStep.prepend _
        (unwind ((s.charge runtime 1).2.charge runtime cost).2.process exc s.frame s.stack)))) = _
      rw [done]
      simp [TracedStep.prepend]
    exact LiftReverse.StopSite.indirect_unwrapped_fault_exit pair fetched unwrapped ssaFault sourceClear
      targetClear agree exits
  | builtin m f xs =>
    have ssaBuiltin := LiftB0Resolve.resolution_transfer_unwrapped_other (tgtFuns := program.tables.funs)
      (by intro _ _ h; cases h) unwrapped classes reverse
    cases invoked : runtime.bifCall s.process s.currentModule m f xs with
    | mk outcome rest =>
      obtain ⟨world, bifTrace⟩ := rest
      have sourceCall : runtime.callBif ((s.charge runtime 1).2.charge runtime cost).2.process ((s.charge runtime 1).2.charge runtime cost).2.currentModule m f xs =
          (outcome, { ((s.charge runtime 1).2.charge runtime cost).2.process with world }, bifTrace) := Runtime.callBif_of_bifStep invoked
      cases outcome with
      | raised exc =>
        simp only [LiftIndirect.Outcome.exec] at step
        rw [sourceCall] at step
        obtain ⟨events, final, exits⟩ : ∃ events final, unwind
            { ((s.charge runtime 1).2.charge runtime cost).2.process with world } exc s.frame s.stack =
              .done events final := by
          rcases LiftExecOutcome.unwind_cases { ((s.charge runtime 1).2.charge runtime cost).2.process with world }
            exc s.stack s.frame with ⟨tr, s', next⟩ | done
          · exact (noNext _ s' (step.trans (next_prepend (next_prepend (next_prepend (next_prepend
              (next_prepend next _) _) _) _) _))).elim
          · exact done
        exact LiftReverse.StopSite.indirect_unwrapped_builtin_raise pair fetched unwrapped ssaBuiltin agree
          sameModule sourceClear targetClear invoked exits
      | returned value =>
        cases sourceMode with
        | tail =>
          have targetTail := tailBoth rfl
          subst targetTail
          cases stack : s.stack with
          | nil =>
            exact LiftReverse.StopSite.indirect_unwrapped_tail_return pair fetched unwrapped ssaBuiltin agree
              sameModule invoked stack
          | cons caller callers =>
            exfalso
            simp only [LiftIndirect.Outcome.exec] at step
            rw [sourceCall] at step
            cases writes : caller.frame.regs.writeMany (caller.workerDsts.getD [caller.dst]) [value] with
            | none =>
              apply notStuck
              rw [step]
              simp [returnCall, returnValue, returnValues, scStack, stack, writes, TracedStep.prepend]
            | some regs =>
              obtain ⟨e, s', h⟩ : ∃ e s', LiftGuard.sourceStep runtime source s = .next e s' := by
                rw [step]
                simp [returnCall, returnValue, returnValues, scStack, stack, writes, TracedStep.prepend]
              exact noNext e s' h
        | keep dst =>
          exfalso
          simp only [LiftIndirect.Outcome.exec] at step
          rw [sourceCall] at step
          obtain ⟨e, s', h⟩ : ∃ e s', LiftGuard.sourceStep runtime source s = .next e s' := by
            rw [step]; simp [returnCall, TracedStep.prepend]
          exact noNext e s' h
        | keepMany dsts =>
          exfalso
          simp only [LiftIndirect.Outcome.exec] at step
          rw [sourceCall] at step
          cases dsts with
          | nil => exact notStuck (by rw [step]; simp [returnCall, TracedStep.prepend])
          | cons d ds =>
            cases ds with
            | nil =>
              obtain ⟨e, s', h⟩ : ∃ e s', LiftGuard.sourceStep runtime source s = .next e s' := by
                rw [step]; simp [returnCall, TracedStep.prepend]
              exact noNext e s' h
            | cons _ _ => exact notStuck (by rw [step]; simp [returnCall, TracedStep.prepend])
  | unwrapped _ _ _ => cases unwrapped with
    | appliedUnwrap _ u | closureUnwrap _ u => cases u

/-- **A non-tail closure call (`callFun … (.keep 0)`) that does not continue is a stop site.** The
callee faults (`fault_stop`) or is an exported closure of a BIF that raises
(`StopSite.export_builtin_raise`); entering code, a BIF returning and the stuck dispatches continue
or are excluded. -/
theorem keep_closure_stop {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    {funArg : FullBeam.Src} {args : List FullBeam.Src} {funOp : FullSsa.Operand}
    {operands : List FullSsa.Operand} {fn : FullVal} {values : List FullVal} {dst : Nat}
    (sourceAt : source.fetch s.frame.point = some (.reference (.callFun funArg args (.keep 0))))
    (fnRead : funArg.read s.frame.regs = some fn) (funRead : funOp.read t.frame.regs = some fn)
    (valuesRead : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (targetRead : operands.mapM (FullSsa.Operand.read t.frame.regs) = some values)
    (fetched : program.fetch t.frame.point =
      some (.reference (.control (.callClosure funOp operands (.keep dst)))))
    (classes : ∀ m f a, LiftB0Resolve.classify program.tables.exports m f a =
      LiftB0Resolve.classify source.tables.exports m f a)
    (reverse : ∀ m index e', program.tables.funs m index = some e' →
      ∃ e, source.tables.funs m index = some e ∧ e.signature = e'.signature)
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (agree : StatesAgree core program s t) (sameModule : s.currentModule = t.currentModule)
    (noNext : ∀ events s', LiftGuard.sourceStep runtime source s ≠ .next events s')
    (notStuck : LiftGuard.sourceStep runtime source s ≠ .stuck) :
    LiftReverse.StopSite runtime program t (LiftGuard.sourceStep runtime source s) := by
  have pair : LiftIndirect.CallPair source s t values (.keep 0) (.keep dst) (.closure fn)
      (.callClosure funOp operands (.keep dst)) := .closure sourceAt fnRead funRead valuesRead targetRead
  have step := pair.source_step (runtime := runtime)
  rcases closure_call_cases runtime source.tables.exports source.tables.funs s values fn (.keep 0) with
    ⟨entry, passed, enters⟩ | ⟨exc, fault⟩ | ⟨m, f, target, exported, notApply⟩ |
      ⟨cost, evs, inner, unwrapped⟩
  · exfalso
    obtain ⟨e, s', h⟩ : ∃ e s', LiftGuard.sourceStep runtime source s = .next e s' := by
      rw [step, enters.execute]
      simp [enterCall, TracedStep.prepend]
    exact noNext e s' h
  · exact fault_stop pair fetched fault classes reverse sourceClear targetClear noNext agree
  · cases target with
    | closure m f captures =>
      have targetBuiltin : program.tables.exports m f values.length = .builtin := by
        have same := classes m f values.length
        simp only [LiftB0Resolve.classify, exported] at same
        cases e : program.tables.exports m f values.length <;> rw [e] at same <;> first | rfl | cases same
      cases invoked : runtime.bifCall s.process s.currentModule m f values with
      | mk outcome rest =>
        obtain ⟨world, bifTrace⟩ := rest
        have called := (LiftMixed.paired_sync_bif agree sameModule invoked).1
        cases outcome with
        | returned value =>
          exfalso
          have src := step.trans ((LiftIndirect.ExportTarget.closure (values := values) m f captures).execute
            runtime source.tables.exports source.tables.funs s (.keep 0))
          rw [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, exported,
            show (s.charge runtime 1).2.currentModule = s.currentModule from rfl, called] at src
          obtain ⟨e, s', h⟩ : ∃ e s', LiftGuard.sourceStep runtime source s = .next e s' := by
            rw [src]; simp [returnCall, TracedStep.prepend]
          exact noNext e s' h
        | raised exc =>
          have src := step.trans ((LiftIndirect.ExportTarget.closure (values := values) m f captures).execute
            runtime source.tables.exports source.tables.funs s (.keep 0))
          rw [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, exported,
            show (s.charge runtime 1).2.currentModule = s.currentModule from rfl, called] at src
          obtain ⟨events, final, exits⟩ := builtin_raise_exits src noNext
          exact LiftReverse.StopSite.export_builtin_raise
            (.closure funArg funOp args operands captures sourceAt valuesRead targetRead fnRead funRead notApply)
            fetched agree sameModule exported targetBuiltin sourceClear targetClear invoked rfl exits
  · exact unwrapped_stop pair fetched unwrapped classes reverse sourceClear targetClear agree sameModule
      noNext notStuck (fun h => nomatch h)

/-- **A closure tail call (the folded `tailClosure`) that does not continue is a stop site.** The
callee faults (`fault_stop`) or is an exported closure of a BIF that raises
(`StopSite.indirect_tail_raise`) or returns to an empty stack (`StopSite.indirect_tail_return`). -/
theorem tail_closure_stop {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    {funArg : FullBeam.Src} {args : List FullBeam.Src} {funOp : FullSsa.Operand}
    {operands : List FullSsa.Operand} {fn : FullVal} {values : List FullVal}
    (sourceAt : source.fetch s.frame.point = some (.tailClosure funArg args))
    (fnRead : funArg.read s.frame.regs = some fn) (funRead : funOp.read t.frame.regs = some fn)
    (valuesRead : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (targetRead : operands.mapM (FullSsa.Operand.read t.frame.regs) = some values)
    (fetched : program.fetch t.frame.point =
      some (.reference (.control (.callClosure funOp operands .tail))))
    (classes : ∀ m f a, LiftB0Resolve.classify program.tables.exports m f a =
      LiftB0Resolve.classify source.tables.exports m f a)
    (reverse : ∀ m index e', program.tables.funs m index = some e' →
      ∃ e, source.tables.funs m index = some e ∧ e.signature = e'.signature)
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (agree : StatesAgree core program s t) (sameModule : s.currentModule = t.currentModule)
    (noNext : ∀ events s', LiftGuard.sourceStep runtime source s ≠ .next events s')
    (notStuck : LiftGuard.sourceStep runtime source s ≠ .stuck) :
    LiftReverse.StopSite runtime program t (LiftGuard.sourceStep runtime source s) := by
  have pair : LiftIndirect.CallPair source s t values .tail .tail (.closure fn)
      (.callClosure funOp operands .tail) :=
    .foldedClosure sourceAt sourceClear rfl fnRead funRead valuesRead targetRead
  have step := pair.source_step (runtime := runtime)
  rcases closure_call_cases runtime source.tables.exports source.tables.funs s values fn .tail with
    ⟨entry, passed, enters⟩ | ⟨exc, fault⟩ | ⟨m, f, target, exported, notApply⟩ |
      ⟨cost, evs, inner, unwrapped⟩
  · exfalso
    obtain ⟨e, s', h⟩ : ∃ e s', LiftGuard.sourceStep runtime source s = .next e s' := by
      rw [step, enters.execute]
      simp [enterCall, TracedStep.prepend]
    exact noNext e s' h
  · exact fault_stop pair fetched fault classes reverse sourceClear targetClear noNext agree
  · cases target with
    | closure m f captures =>
      have exportTarget : LiftIndirect.ExportTarget values
          (.closure (.fn (.exported m f values.length) captures)) m f := .closure m f captures
      have targetBuiltin : program.tables.exports m f values.length = .builtin := by
        have same := classes m f values.length
        simp only [LiftB0Resolve.classify, exported] at same
        cases e : program.tables.exports m f values.length <;> rw [e] at same <;> first | rfl | cases same
      cases invoked : runtime.bifCall s.process s.currentModule m f values with
      | mk outcome rest =>
        obtain ⟨world, bifTrace⟩ := rest
        have called := (LiftMixed.paired_sync_bif agree sameModule invoked).1
        cases outcome with
        | returned value =>
          cases stack : s.stack with
          | nil =>
            exact LiftReverse.StopSite.indirect_tail_return pair exportTarget fetched exported targetBuiltin
              notApply invoked agree sameModule stack
          | cons caller callers =>
            exfalso
            have src := step.trans (exportTarget.execute runtime source.tables.exports source.tables.funs s .tail)
            rw [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, exported,
              show (s.charge runtime 1).2.currentModule = s.currentModule from rfl, called] at src
            have chargedStack : (s.charge runtime 1).2.stack = s.stack := rfl
            cases writes : caller.frame.regs.writeMany (caller.workerDsts.getD [caller.dst]) [value] with
            | none =>
              apply notStuck
              rw [src]
              simp [returnCall, returnValue, returnValues, chargedStack, stack, writes, TracedStep.prepend]
            | some regs =>
              obtain ⟨e, s', h⟩ : ∃ e s', LiftGuard.sourceStep runtime source s = .next e s' := by
                rw [src]
                simp [returnCall, returnValue, returnValues, chargedStack, stack, writes, TracedStep.prepend]
              exact noNext e s' h
        | raised exc =>
          have src := step.trans (exportTarget.execute
            runtime source.tables.exports source.tables.funs s .tail)
          rw [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, exported,
            show (s.charge runtime 1).2.currentModule = s.currentModule from rfl, called] at src
          obtain ⟨events, final, exits⟩ := builtin_raise_exits src noNext
          exact LiftReverse.StopSite.indirect_tail_raise pair exportTarget fetched exported targetBuiltin
            notApply invoked agree sameModule sourceClear targetClear exits
  · exact unwrapped_stop pair fetched unwrapped classes reverse sourceClear targetClear agree sameModule
      noNext notStuck (fun _ => rfl)

/-! ## Shared facts at a placed closure call (also used by the continuing half) -/

/-- A non-tail closure dispatch whose read left the state as it was allocates its result, so one
more value fits (`CallRowEmission.values_grow` against `LiftB0Test.dispatch_bounds`). -/
theorem closure_values_fit {core : ssa.SsaProgram} [ProgOf core] {s t : Frame} (site : FramePlacement core s t)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {closure : ssa.ValId} {vals : alloc.vec.Vec ssa.ValId}
    (tailCase : LiftB0Funs.ClosureCallTail site.state after site.lifted.input site.bytecode site.block skip
      closure vals)
    (nonTail : ∀ tail, FnLift.tail_after site.state site.lifted.input site.bytecode site.block = ok tail →
      ¬ 0#usize < tail) :
    site.state.val_types.val.length + 1 < 2 ^ 32 := by
  obtain ⟨tail, tailRun, tailCase⟩ := tailCase
  rcases tailCase with ⟨pos, _⟩ | ⟨_, _, handler, exceptional, allocated, emitted, clobbered, d, row,
    edge, fresh, _, emit, clobber, width, finish⟩
  · exact absurd pos (nonTail tail tailRun)
  let run : CallRowEmission site.state after site.lifted.input row :=
    ⟨handler, d, exceptional, allocated, emitted, clobbered, ⟨_, edge⟩, fresh, emit, clobber, width, finish⟩
  have retained := site.lifted.emitsIn_retained site.emission
  have rowsFit : site.state.blocks.val.length < 2 ^ 32 := by
    have bound : ssa.verify.NONE.val < 2 ^ 32 := by scalar_tac
    by_contra large
    have last : site.lifted.emitted.blocks.val.length < site.state.blocks.val.length := by omega
    obtain ⟨_, beyond, _⟩ := retained.1 _ _ (List.getElem?_eq_getElem last)
    exact Nat.lt_irrefl _ (List.getElem?_eq_some_iff.mp beyond).1
  have grow := run.values_grow rowsFit
  obtain ⟨-, -, -, afterFit⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
  omega

/-- **`call_fun` (75) at a placement**: the closure register `x[n]` is inside the X bank, and a
non-tail call leaves room for its result value. -/
theorem call_fun_facts {core : ssa.SsaProgram} [ProgOf core] {s t : Frame} (site : FramePlacement core s t)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {n : U64}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 75#u16)
    (args : ins.args.val = [.Unsigned n]) (byte : n.val ≤ 255)
    (xBank : n.val < site.state.lay.nx.val) :
    n.val < site.state.lay.nx.val ∧
      ((∀ tail, FnLift.tail_after site.state site.lifted.input site.bytecode site.block = ok tail →
        ¬ 0#usize < tail) → site.state.val_types.val.length + 1 < 2 ^ 32) := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  have call := LiftB0FunCalls.fun_call_dispatch found (.inl opcode) dispatch
  rw [opcode] at call
  obtain ⟨arityArg, i, n32, closure, ready, vals, which, uvalRun, castEq, -, tailCase⟩ :=
    LiftB0Funs.fun_call_parts call
  rcases which with ⟨_, argAt, regRead, rfl⟩ | ⟨bad, _⟩
  swap
  · exact absurd bad (by decide)
  have argIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok (.Unsigned n) := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (argAt.symm.trans argIs)
  have iEq : i = n := by
    simp [BeamcCore.Lift.ssa.lift.uval] at uvalRun
    exact uvalRun.symm
  subst i
  have bound := LiftReadPrefix.reg_val_binding regRead
  have nVal : n32.val = n.val := by rw [← castEq]; exact arity_cast byte
  rw [nVal] at bound
  exact ⟨xBank, closure_values_fit site fits stopAt within dispatch tailCase⟩

/-- **`call_fun2` (178) of an X register at a placement**: the closure register is inside the X
bank, and a non-tail call leaves room for its result value. -/
theorem call_fun2_facts {core : ssa.SsaProgram} [ProgOf core] {s t : Frame} (site : FramePlacement core s t)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {tag fnArg : beam.BeamArg} {n : U64} {r : U32}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 178#u16)
    (args : ins.args.val = [tag, .Unsigned n, fnArg])
    (fnX : fnArg = .XReg r ∨ ∃ ty, fnArg = .TypedReg r false ty)
    (xBank : r.val < site.state.lay.nx.val)
    (xArgsBelow : ∀ ids, FnLift.x_args site.state site.lifted.input (UScalar.cast .U32 n) site.bytecode =
      ok (.Ok ids) → n.val ≤ site.state.lay.nx.val) :
    n.val ≤ site.state.lay.nx.val ∧ r.val < site.state.lay.nx.val ∧
      ((∀ tail, FnLift.tail_after site.state site.lifted.input site.bytecode site.block = ok tail →
        ¬ 0#usize < tail) → site.state.val_types.val.length + 1 < 2 ^ 32) := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  have call := LiftB0FunCalls.fun_call_dispatch found (.inr opcode) dispatch
  rw [opcode] at call
  obtain ⟨arityArg, i, n32, closure, ready, vals, which, uvalRun, castEq, xArgs, tailCase⟩ :=
    LiftB0Funs.fun_call_parts call
  rcases which with ⟨bad, _⟩ | ⟨_, argAt, closureArg, closureAt, readRun⟩
  · exact absurd bad (by decide)
  have argIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize = ok (.Unsigned n) := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (argAt.symm.trans argIs)
  have iEq : i = n := by
    simp [BeamcCore.Lift.ssa.lift.uval] at uvalRun
    exact uvalRun.symm
  subst i
  have closureIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 2#usize = ok fnArg := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (closureAt.symm.trans closureIs)
  obtain ⟨rfl, bound⟩ := LiftB0Test.read_x_or_typed fnX readRun
  rw [← castEq] at xArgs
  exact ⟨xArgsBelow _ xArgs, xBank,
    closure_values_fit site fits stopAt within dispatch tailCase⟩

/-! ## The target's call row at a placed closure call -/


section Targets

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- What a placed closure call links to: the target's call row reads the source's closure and
arguments, and is a tail `callClosure` exactly when the lifter took the call as a tail call
(`tail_after > 0`), else a kept `callClosure`. -/
def ClosureTarget (core : ssa.SsaProgram) [ProgOf core] {s t : State World} (site : FramePlacement core s.frame t.frame)
    (program : LiftSsaExt.Program) (fn : FullVal) (values : List FullVal) : Prop :=
  ∃ (funOp : FullSsa.Operand) (operands : List FullSsa.Operand),
    funOp.read t.frame.regs = some fn ∧ operands.mapM (FullSsa.Operand.read t.frame.regs) = some values ∧
    ((∃ tail, FnLift.tail_after site.state site.lifted.input site.bytecode site.block = ok tail ∧
        0#usize < tail ∧
        program.fetch t.frame.point = some (.reference (.control (.callClosure funOp operands .tail)))) ∨
     ((∃ tail, FnLift.tail_after site.state site.lifted.input site.bytecode site.block = ok tail ∧
        ¬ 0#usize < tail) ∧
      ∃ dst, program.fetch t.frame.point =
        some (.reference (.control (.callClosure funOp operands (.keep dst))))))

set_option maxHeartbeats 1600000 in
/-- **The call row a closure dispatch leaves**, once the closure `closure` and the arguments `vals`
are read (`LiftB0Funs.fun_call_parts`, with the read leaving the state as it was): a tail
`callClosure` when the lifter tail-calls, else a kept `callClosure` (outside a `try`). -/
theorem closure_row_target {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    {program : LiftSsaExt.Program}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {closure : ssa.ValId} {vals : alloc.vec.Vec ssa.ValId}
    (tailCase : LiftB0Funs.ClosureCallTail site.state after site.lifted.input site.bytecode site.block skip
      closure vals)
    (plain : s.frame.handlers = []) (uncaught : s.frame.caught = none)
    {fn : FullVal} {values : List FullVal}
    (funRead : (CoreToFullSsa.operand site.entry.params.val closure).read t.frame.regs = some fn)
    (reads : (vals.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM
      (FullSsa.Operand.read t.frame.regs) = some values) :
    ClosureTarget core site program fn values := by
  refine ⟨_, _, funRead, reads, ?_⟩
  obtain ⟨tail, tailRun, tailCase⟩ := tailCase
  rcases tailCase with ⟨pos, _, blocks, cur, finished, afterEq⟩ | ⟨notPos, skipZero, handler, exceptional,
    allocated, emitted, clobbered, d, row, edge, fresh, rowRun, emit, clobber, width, finish⟩
  · -- the lifter closed the row with `TailCallFun`
    have terminated : FnLift.terminate site.state (.TailCallFun closure vals) = ok after := by
      unfold ssa.lift.finish_tail_call at finished
      simp only [bind_ok] at finished
      unfold FnLift.terminate
      simp [lift, alloc.vec.Vec.deref_mut, finished, afterEq]
    have fetched := LiftB0FunCalls.tail_term_fetch site projected unique fits stopAt within dispatch terminated
      (fun ids out run => by simp [ssa.verify.remap_term] at run; exact run.symm)
      (tail := .reference (.control (.callClosure (CoreToFullSsa.operand site.entry.params.val closure)
        (vals.val.map (CoreToFullSsa.operand site.entry.params.val)) .tail)))
      (by simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term])
    exact .inl ⟨tail, tailRun, pos, fetched⟩
  · -- a non-tail call row
    refine .inr ⟨⟨tail, tailRun, notPos⟩, ?_⟩
    subst skipZero
    have rowEq : row = .CallFun d closure vals handler := by
      unfold ssa.lift.call_instr at rowRun
      exact (Result.ok_injective rowRun).symm
    subst rowEq
    let run : CallRowEmission site.state after site.lifted.input (.CallFun d closure vals handler) :=
      ⟨handler, d, exceptional, allocated, emitted, clobbered, ⟨_, edge⟩, fresh, emit, clobber, width, finish⟩
    have retained := site.lifted.emitsIn_retained site.emission
    have rowsFit : site.state.blocks.val.length < 2 ^ 32 := by
      have bound : ssa.verify.NONE.val < 2 ^ 32 := by scalar_tac
      by_contra large
      have last : site.lifted.emitted.blocks.val.length < site.state.blocks.val.length := by omega
      obtain ⟨_, beyond, _⟩ := retained.1 _ _ (List.getElem?_eq_getElem last)
      exact Nat.lt_irrefl _ (List.getElem?_eq_some_iff.mp beyond).1
    have valuesFit : site.state.val_types.val.length + 1 < 2 ^ 32 := by
      have grow := run.values_grow rowsFit
      obtain ⟨-, -, -, afterFit⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
      omega
    obtain ⟨active, hstack, layout, widthR, ⟨nextRow, nextAt, nextBody⟩, xRegs, yRegs, newer, protection⟩ :=
      run.effects rowsFit valuesFit site.active site.prefixAt
    have handlerNone : handler = none := by
      have act := site.handlers.1
      rw [uncaught, plain] at act
      exact protection.mpr (List.reverse_eq_nil_iff.mp (List.forall₂_nil_left_iff.mp act))
    subst handlerNone
    obtain ⟨next, step, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
    have kept : nextRow.instrs.val <+: site.original.instrs.val := by
      obtain ⟨final, atFinal, _, body⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
      obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
      exact body
    have emittedAt : site.original.instrs.val[site.prefixRow.instrs.val.length]? =
        some (.CallFun d closure vals none) := by
      obtain ⟨rest, complete⟩ := kept
      rw [← complete, nextBody]
      simp
    obtain ⟨body, lowered, fetched⟩ := LiftB0FunCalls.installed_closure_call site projected
      (LiftSsaExt.module_function_at_of_callee unique site.linked) fits emittedAt
    rw [LiftB0FunCalls.lowered_closure_call lowered] at fetched
    exact ⟨_, fetched⟩


set_option maxHeartbeats 1600000 in
/-- **`call_fun` (75) at a frame placement outside a `try`: the target's call row.** -/
theorem closure_target {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    {program : LiftSsaExt.Program}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {n : U64}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 75#u16)
    (args : ins.args.val = [.Unsigned n]) (byte : n.val ≤ 255)
    (xBank : n.val < site.state.lay.nx.val)
    (plain : s.frame.handlers = []) (uncaught : s.frame.caught = none)
    {fn : FullVal} (fnRead : s.frame.regs n.val = some fn)
    {values : List FullVal}
    (valuesRead : ((List.range n.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) = some values) :
    ClosureTarget core site program fn values := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  have call := LiftB0FunCalls.fun_call_dispatch found (.inl opcode) dispatch
  rw [opcode] at call
  obtain ⟨arityArg, i, n32, closure, ready, vals, which, uvalRun, castEq, xArgs, tailCase⟩ :=
    LiftB0Funs.fun_call_parts call
  rcases which with ⟨_, argAt, regRead, rfl⟩ | ⟨bad, _⟩
  swap
  · exact absurd bad (by decide)
  have argIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok (.Unsigned n) := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (argAt.symm.trans argIs)
  have iEq : i = n := by
    simp [BeamcCore.Lift.ssa.lift.uval] at uvalRun
    exact uvalRun.symm
  subst i
  have bound := LiftReadPrefix.reg_val_binding regRead
  have nVal : n32.val = n.val := by rw [← castEq]; exact arity_cast byte
  rw [nVal] at bound
  have collected := collected_args xArgs
  rw [← castEq] at collected
  have reads := collected_reads collected site.registers byte (by omega)
  have funRead : (CoreToFullSsa.operand site.entry.params.val closure).read t.frame.regs = some fn := by
    show t.frame.regs (CoreToFullSsa.slot site.entry.params.val closure) = some fn
    rw [← site.registers.1 n.val xBank closure bound]
    exact fnRead
  exact closure_row_target site projected unique fits stopAt within dispatch tailCase plain uncaught funRead
    (reads.trans valuesRead)

/-- **`call_fun2` (178) of an X register at a frame placement outside a `try`: the target's call
row.** -/
theorem closure2_target {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    {program : LiftSsaExt.Program}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {tag fnArg : beam.BeamArg} {n : U64} {r : U32}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 178#u16)
    (args : ins.args.val = [tag, .Unsigned n, fnArg])
    (fnX : fnArg = .XReg r ∨ ∃ ty, fnArg = .TypedReg r false ty) (byte : n.val ≤ 255)
    (xBank : r.val < site.state.lay.nx.val)
    (xArgsBelow : ∀ ids, FnLift.x_args site.state site.lifted.input (UScalar.cast .U32 n) site.bytecode =
      ok (.Ok ids) → n.val ≤ site.state.lay.nx.val)
    (plain : s.frame.handlers = []) (uncaught : s.frame.caught = none)
    {fn : FullVal} (fnRead : s.frame.regs r.val = some fn)
    {values : List FullVal}
    (valuesRead : ((List.range n.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) = some values) :
    ClosureTarget core site program fn values := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  have call := LiftB0FunCalls.fun_call_dispatch found (.inr opcode) dispatch
  rw [opcode] at call
  obtain ⟨arityArg, i, n32, closure, ready, vals, which, uvalRun, castEq, xArgs, tailCase⟩ :=
    LiftB0Funs.fun_call_parts call
  rcases which with ⟨bad, _⟩ | ⟨_, argAt, closureArg, closureAt, readRun⟩
  · exact absurd bad (by decide)
  have argIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize = ok (.Unsigned n) := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  have closureIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 2#usize = ok fnArg := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (closureAt.symm.trans closureIs)
  obtain ⟨rfl, bound⟩ := LiftB0Test.read_x_or_typed fnX readRun
  obtain rfl := Result.ok_injective (argAt.symm.trans argIs)
  have iEq : i = n := by
    simp [BeamcCore.Lift.ssa.lift.uval] at uvalRun
    exact uvalRun.symm
  subst i
  have rBank : r.val < site.state.lay.nx.val := xBank
  rw [← castEq] at xArgs
  have collected := collected_args xArgs
  have reads := collected_reads collected site.registers byte (xArgsBelow _ xArgs)
  have funRead : (CoreToFullSsa.operand site.entry.params.val closure).read t.frame.regs = some fn := by
    show t.frame.regs (CoreToFullSsa.slot site.entry.params.val closure) = some fn
    rw [← site.registers.1 r.val rBank closure bound]
    exact fnRead
  exact closure_row_target site projected unique fits stopAt within dispatch tailCase plain uncaught funRead
    (reads.trans valuesRead)

/-! ## `call_fun2` of a constant: the target reads the constant first -/

theorem emit_constant_blocks {pre after : FnLift} {constant : ssa.lift.TermConstant} {id : ssa.ValId}
    (run : FnLift.emit_constant pre constant = ok (id, after)) :
    after.blocks.val.length = pre.blocks.val.length := by
  unfold FnLift.emit_constant at run
  obtain ⟨⟨dst, allocated⟩, fresh, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨instruction, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨emitted, emitRun, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have allocatedEq := LiftRegisters.value_allocation_shape fresh
  have sameBlocks : allocated.blocks = pre.blocks := by rw [allocatedEq]
  obtain ⟨_, blocks⟩ := LiftLiteral.emit_fields emitRun
  rw [← sameBlocks]
  split at blocks
  · rw [blocks]
  · obtain ⟨_, _, _, updated, _⟩ := blocks
    rw [updated, List.length_set]

theorem const_small_blocks {state after : FnLift} {n : I64} {id : ssa.ValId}
    (run : FnLift.const_small state n = ok (id, after)) :
    after.blocks.val.length = state.blocks.val.length := by
  unfold FnLift.const_small at run
  obtain ⟨small, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  split at run
  · exact emit_constant_blocks run
  · obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨⟨lit, pre⟩, pushRun, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨fields, _, _⟩ := LiftLiteral.push_literal_shape pushRun
    rw [emit_constant_blocks run, fields]

/-- A read of an atom, `[]` or a small integer keeps the row count. -/
theorem read_constant_blocks {st st' : FnLift} {input : LiftInput} {arg : beam.BeamArg} {index : Usize}
    {result : Aeneas.Std.core.result.Result ssa.ValId _}
    (constant : (∃ a, arg = .Atom a) ∨ arg = .Nil ∨ ∃ v, arg = .LiteralInt v)
    (run : FnLift.read st input arg index = ok (result, st')) :
    st'.blocks.val.length = st.blocks.val.length := by
  simp only [FnLift.read] at run
  obtain ⟨o, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  cases o with
  | some r =>
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    rfl
  | none =>
    rcases constant with ⟨a, rfl⟩ | rfl | ⟨v, rfl⟩
    · simp only [lift, bind_ok] at run
      obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, after⟩, emitted, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact emit_constant_blocks emitted
    · obtain ⟨⟨_, after⟩, emitted, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact emit_constant_blocks emitted
    · obtain ⟨⟨_, after⟩, small, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact const_small_blocks small

/-- **The tail call a dispatch closes its row with, after a read.** As
`LiftB0FunCalls.tail_term_fetch`, when the dispatch first read into the row (`readRow`, extending
the placement's prefix) and then terminated it: the linked terminator sits past the read's rows. -/
theorem tail_term_fetch_read {core : ssa.SsaProgram} [ProgOf core] {s t : Frame} (site : FramePlacement core s t)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {skip stop : Usize} {after readState : FnLift} {term : ssa.SsaTerm} {readRow : ssa.SsaBlock}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (active : readState.cur = some site.current)
    (rowAt : readState.blocks.val[site.current.val]? = some readRow)
    (grows : site.prefixRow.instrs.val <+: readRow.instrs.val)
    (terminated : FnLift.terminate readState term = ok after)
    (kept : ∀ ids out, ssa.verify.remap_term term ids = ok out → out = term)
    {tail : LiftSsaExt.Block}
    (lowered : LiftSsaExt.termBlock site.fn site.base site.entry.params.val term
      (CoreToFullSsa.programLink core funIndex) = some tail) :
    site.original.instrs = readRow.instrs ∧
      program.fetch { t.point with pc := t.point.pc + (readRow.instrs.val.length - site.prefixRow.instrs.val.length) } =
        some tail := by
  obtain ⟨rowOut, closedOut, _, _⟩ := terminate_row terminated active rowAt
  have bounded : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.numBits] at this
    omega
  have final := LiftClosedRows.closed_row_final site.lifted site.emission site.active stopAt within dispatch
    (by rw [closedOut]; exact nofun) (List.getElem?_eq_some_iff.mp rowOut).1 bounded
  have closedAt := rowOut
  rw [← final, site.originalAt] at closedAt
  have shape := Option.some.inj closedAt
  obtain ⟨visited, ids, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, moved, final', header, _, rank, remapped, row, _, _, finalTerm, instructions⟩ :=
    retained _ _ site.originalAt site.reachable
  have inside := (List.getElem?_eq_some_iff.mp site.originalAt).1
  have denseEq : dense.val = site.dense.val := by
    rw [rank, site.rank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  have finalEq : final' = site.row := by
    rw [denseEq, site.rowAt] at row
    exact (Option.some.inj row).symm
  subst finalEq
  have termEq : site.original.term = term := by rw [shape]
  have remappedTerm := remapped.2.2.2
  rw [termEq] at remappedTerm
  have sameTerm := kept _ _ remappedTerm
  obtain ⟨entry, tail', entryAt, translated, fetched, _⟩ :=
    LiftSsaExt.linked_rows_at projected site.lifted.installed
      (LiftSsaExt.module_function_at_of_callee unique site.linked) site.dense.val site.row site.rowAt
  rw [site.entryAt] at entryAt
  obtain rfl := Option.some.inj entryAt
  rw [finalTerm, sameTerm, lowered] at translated
  obtain rfl := Option.some.inj translated
  have instrsEq : site.original.instrs = readRow.instrs := by rw [shape]
  refine ⟨instrsEq, ?_⟩
  have lower := site.widthLower
  have offset := site.offsetEq
  rw [instrsEq] at lower offset
  have longer := grows.length_le
  rw [site.targetPc]
  have pcEq : CoreToFullSsa.blockPc site.fn site.base site.dense.val + site.offset +
      (readRow.instrs.val.length - site.prefixRow.instrs.val.length) =
      CoreToFullSsa.blockPc site.fn site.base site.dense.val + site.row.instrs.val.length := by
    omega
  simp only [pcEq]
  exact fetched

/-- What a placed `call_fun2` of a constant links to: a silent prefix reads the constant, then the
call row reads its value and the arguments: a tail `callClosure` when the lifter tail-calls, else a
kept one. -/
def ClosureTargetBehind (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) (program : LiftSsaExt.Program) (fn : FullVal)
    (values : List FullVal) : Prop :=
  ∃ (u : State World) (setup : Trace) (funOp : FullSsa.Operand) (operands : List FullSsa.Operand),
    LiftBranchTrace.Prefix runtime program t u setup ∧
    funOp.read u.frame.regs = some fn ∧ operands.mapM (FullSsa.Operand.read u.frame.regs) = some values ∧
    ((∃ tail, FnLift.tail_after site.state site.lifted.input site.bytecode site.block = ok tail ∧
        0#usize < tail ∧
        program.fetch u.frame.point = some (.reference (.control (.callClosure funOp operands .tail)))) ∨
     ((∃ tail, FnLift.tail_after site.state site.lifted.input site.bytecode site.block = ok tail ∧
        ¬ 0#usize < tail) ∧
      ∃ dst, program.fetch u.frame.point =
        some (.reference (.control (.callClosure funOp operands (.keep dst))))))

set_option maxHeartbeats 1600000 in
/-- **`call_fun2` (178) of a constant at a frame placement outside a `try`: the target's call row
behind the constant's read.** -/
theorem closure2_const_target {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    {program : LiftSsaExt.Program}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {tag c : beam.BeamArg} {n : U64}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 178#u16)
    (args : ins.args.val = [tag, .Unsigned n, c]) (byte : n.val ≤ 255)
    (constant : (∃ a, c = .Atom a) ∨ c = .Nil ∨ ∃ v, c = .LiteralInt v)
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (xArgsBelow : ∀ ids, FnLift.x_args site.state site.lifted.input (UScalar.cast .U32 n) site.bytecode =
      ok (.Ok ids) → n.val ≤ site.state.lay.nx.val)
    (plain : s.frame.handlers = []) (uncaught : s.frame.caught = none)
    {src : FullBeam.Src} (decoded : site.context.src c = some src)
    {fn : FullVal} (fnRead : src.read s.frame.regs = some fn)
    {values : List FullVal}
    (valuesRead : ((List.range n.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) = some values) :
    ClosureTargetBehind runtime core site program fn values := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  have call := LiftB0FunCalls.fun_call_dispatch found (.inr opcode) dispatch
  rw [opcode] at call
  obtain ⟨arityArg, i, n32, closure, ready, vals, which, uvalRun, castEq, xArgs, tailCase⟩ :=
    LiftB0Funs.fun_call_parts call
  rcases which with ⟨bad, _⟩ | ⟨_, argAt, closureArg, closureAt, readRun⟩
  · exact absurd bad (by decide)
  have argIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize = ok (.Unsigned n) := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  have closureIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 2#usize = ok c := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (closureAt.symm.trans closureIs)
  obtain rfl := Result.ok_injective (argAt.symm.trans argIs)
  have iEq : i = n := by
    simp [BeamcCore.Lift.ssa.lift.uval] at uvalRun
    exact uvalRun.symm
  subst i
  have inRange : LiftReadPrefix.ArgInRange site.state closureArg := by
    rcases constant with ⟨a, rfl⟩ | rfl | ⟨v, rfl⟩ <;> trivial
  -- the read keeps the frame fields and grows the active row
  have mono := LiftReadPrefix.read_mono readRun site.active
  obtain ⟨sameRegs, sameLay, sameCur, sameBend, sameStack, _⟩ := mono.fields
  obtain ⟨readRow, rowAt, grows⟩ := mono.row _ site.prefixAt
  have readActive : ready.cur = some site.current := sameCur.trans site.active
  have emptyStack : site.state.hstack.val = [] := by
    have act := site.handlers.1
    rw [uncaught, plain] at act
    simpa using (List.forall₂_nil_left_iff.mp act)
  have readEmpty : ready.hstack.val = [] := by rw [sameStack]; exact emptyStack
  have tailEq : FnLift.tail_after ready site.lifted.input site.bytecode site.block =
      FnLift.tail_after site.state site.lifted.input site.bytecode site.block := by
    unfold FnLift.tail_after
    rw [sameBend, sameStack]
  -- the arguments
  rw [← castEq] at xArgs
  have collectedReady := collected_args xArgs
  have collected := collectedReady
  rw [sameRegs] at collected
  have xRun : FnLift.x_args site.state site.lifted.input (UScalar.cast .U32 n) site.bytecode = ok (.Ok vals) := by
    simp only [FnLift.x_args, collected, bind_ok]
    try rfl
  have xBelow := xArgsBelow _ xRun
  -- the rows and values fit
  have retained := site.lifted.emitsIn_retained site.emission
  have rowsFit : site.state.blocks.val.length < 2 ^ 32 := by
    have bound : ssa.verify.NONE.val < 2 ^ 32 := by scalar_tac
    by_contra large
    have last : site.lifted.emitted.blocks.val.length < site.state.blocks.val.length := by omega
    obtain ⟨_, beyond, _⟩ := retained.1 _ _ (List.getElem?_eq_getElem last)
    exact Nat.lt_irrefl _ (List.getElem?_eq_some_iff.mp beyond).1
  have readRows : ready.blocks.val.length < 2 ^ 32 := by
    rw [read_constant_blocks (by simpa using constant) readRun]; exact rowsFit
  obtain ⟨-, typesKept, litsKept, -⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
  obtain ⟨tail, tailRun, tailCase⟩ := tailCase
  have tailRunState := tailRun
  rw [tailEq] at tailRunState
  rcases tailCase with ⟨pos, _, blocks, cur, finished, afterEq⟩ | ⟨notPos, skipZero, handler, exceptional,
    allocated, emitted, clobbered, d, row, edge, fresh, rowRun, emit, clobber, width, finish⟩
  · -- the lifter closed the row with `TailCallFun` after the read
    have terminated : FnLift.terminate ready (.TailCallFun closure vals) = ok after := by
      unfold ssa.lift.finish_tail_call at finished
      simp only [bind_ok] at finished
      unfold FnLift.terminate
      simp [lift, alloc.vec.Vec.deref_mut, finished, afterEq]
    obtain ⟨instrsEq, fetched⟩ := tail_term_fetch_read site projected unique fits stopAt within dispatch
      readActive rowAt grows terminated
      (fun ids out run => by simp [ssa.verify.remap_term] at run; exact run.symm)
      (tail := .reference (.control (.callClosure (CoreToFullSsa.operand site.entry.params.val closure)
        (vals.val.map (CoreToFullSsa.operand site.entry.params.val)) .tail)))
      (by simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term])
    have afterTypes : after.val_types = ready.val_types := by rw [afterEq]
    have afterLits : after.new_lits = ready.new_lits := by rw [afterEq]
    have typesPrefix : ready.val_types.val <+: site.fn.val_types.val := by rw [← afterTypes]; exact typesKept
    have litsPrefix : ready.new_lits.val <+: site.lifted.emitted.new_lits.val := by
      rw [← afterLits]; exact litsKept
    have later : readRow.instrs.val <+: site.original.instrs.val := by rw [instrsEq]
    let setup : Trace := []
    obtain ⟨u, pre, done, funRead⟩ := LiftReadPrefix.read_prefix site projected unique fits readRun
      decoded fnRead inRange linked litsPrefix rowAt later typesPrefix
    have reads := collected_reads collectedReady done.registers byte (by rw [sameLay]; exact xBelow)
    refine ⟨u, setup, _, _, pre, funRead, reads.trans valuesRead, .inl ⟨tail, tailRunState, pos, ?_⟩⟩
    rw [done.point]
    exact fetched
  · -- a kept call row after the read
    subst skipZero
    have rowEq : row = .CallFun d closure vals handler := by
      unfold ssa.lift.call_instr at rowRun
      exact (Result.ok_injective rowRun).symm
    subst rowEq
    let run : CallRowEmission ready after site.lifted.input (.CallFun d closure vals handler) :=
      ⟨handler, d, exceptional, allocated, emitted, clobbered, ⟨_, edge⟩, fresh, emit, clobber, width, finish⟩
    obtain ⟨afterTypes, afterLits⟩ := run.unprotected_types readEmpty
    have valuesFit : ready.val_types.val.length + 1 < 2 ^ 32 := by
      have fitAfter := site.lifted.values_fit typesKept
      have len := congrArg List.length afterTypes
      simp only [List.length_append, List.length_singleton] at len
      omega
    obtain ⟨-, -, -, -, ⟨nextRow, nextAt, nextBody⟩, -, -, -, protection⟩ :=
      run.effects readRows valuesFit readActive rowAt
    have handlerNone : handler = none := protection.mpr readEmpty
    subst handlerNone
    have typesPrefix : ready.val_types.val <+: site.fn.val_types.val :=
      (show ready.val_types.val <+: after.val_types.val by rw [afterTypes]; exact List.prefix_append _ _).trans
        typesKept
    have litsPrefix : ready.new_lits.val <+: site.lifted.emitted.new_lits.val := by
      rw [← afterLits]; exact litsKept
    obtain ⟨next, step, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
    have kept : nextRow.instrs.val <+: site.original.instrs.val := by
      obtain ⟨final, atFinal, _, body⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
      obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
      exact body
    have later : readRow.instrs.val <+: site.original.instrs.val :=
      (show readRow.instrs.val <+: nextRow.instrs.val by rw [nextBody]; exact List.prefix_append _ _).trans kept
    let setup : Trace := []
    obtain ⟨u, pre, done, funRead⟩ := LiftReadPrefix.read_prefix site projected unique fits readRun
      decoded fnRead inRange linked litsPrefix rowAt later typesPrefix
    have reads := collected_reads collectedReady done.registers byte (by rw [sameLay]; exact xBelow)
    have fetched := LiftB0Tuple.fetch_after_read site projected unique fits stopAt within dispatch nextAt grows
      nextBody (instruction := .CallFun d closure vals none) rfl
      (body := .control (.callClosure (CoreToFullSsa.operand site.entry.params.val closure)
        (vals.val.map (CoreToFullSsa.operand site.entry.params.val)) (.keep (CoreToFullSsa.slot site.entry.params.val d))))
      (by simp [CoreToFullSsa.instr])
    refine ⟨u, setup, _, _, pre, funRead, reads.trans valuesRead, .inr ⟨⟨tail, tailRunState, notPos⟩, CoreToFullSsa.slot site.entry.params.val d, ?_⟩⟩
    rw [done.point]
    exact fetched

/-- A constant (anything but a function) called as a closure faults with `badfun`. -/
theorem not_fn_faults {runtime : Runtime World} (exports : Exports) (funs : FunEntries) (values : List FullVal) {fn : FullVal}
    (notFn : ∀ target env, fn ≠ .fn target env) :
    ∃ exc, LiftIndirect.Resolution runtime exports funs values (.closure fn) (.fault exc) :=
  ⟨_, .badFun notFn⟩

/-- **A faulting closure dispatch behind a quiet target prefix is a stop site** (`fault_stop` with
the target's call row past the silent read of its closure). -/
theorem fault_stop_behind {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t u : State World}
    {setup : Trace} {values : List FullVal} {sourceMode targetMode : CallMode} {callee : LiftIndirect.Callee}
    {call : FullSsa.Term} {exc : Exception}
    (prelude : LiftBranchTrace.Prefix runtime program t u setup)
    (pair : LiftIndirect.CallPair source s u values sourceMode targetMode callee call)
    (fetched : program.fetch u.frame.point = some (.reference (.control call)))
    (beamFault : LiftIndirect.Resolution runtime source.tables.exports source.tables.funs values callee (.fault exc))
    (classes : ∀ m f a, LiftB0Resolve.classify program.tables.exports m f a =
      LiftB0Resolve.classify source.tables.exports m f a)
    (reverse : ∀ m index e', program.tables.funs m index = some e' →
      ∃ e, source.tables.funs m index = some e ∧ e.signature = e'.signature)
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (noNext : ∀ events s', LiftGuard.sourceStep runtime source s ≠ .next events s')
    (agree : StatesAgree core program s t) :
    LiftReverse.StopSite runtime program t (LiftGuard.sourceStep runtime source s) := by
  have ssaFault := LiftB0Resolve.resolution_transfer_fault (tgtFuns := program.tables.funs) beamFault classes reverse
  obtain ⟨tr, final, beam⟩ := fault_exits pair beamFault noNext
  have done : ((s.charge runtime 1).2.raise exc) = .done tr final := by
    simpa [State.raise, State.charge] using beam
  have uClear : u.frame.handlers = [] := prelude.handlers.trans targetClear
  have saved : List.Forall₂ (SavedFramesAgree core program) s.stack u.stack := by
    rw [prelude.stack]; exact agree.saved
  have ssa := paired_saved_exit saved (s.charge runtime 1).2.process (u.charge runtime 1).2.process exc
    s.frame u.frame sourceClear uClear beam
  have targetStep : LiftSsaExt.step runtime program u =
      .done (callee.faultTrace runtime u values ++ tr) final := by
    rw [pair.target_fault fetched ssaFault]
    change (unwind (u.charge runtime 1).2.process exc u.frame u.stack).prepend _ = _
    rw [ssa, TracedStep.prepend]
  have charged : ∀ st : State World,
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents (st.charge runtime 1).1 = [] := by
    intro st
    simp only [State.charge, Spec.charge]
    split <;> rfl
  rw [pair.source_fault beamFault, done, TracedStep.prepend]
  exact .done prelude.steps prelude.silent targetStep (by
    simp only [LiftIndirect.Callee.faultTrace, BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, charged])

end Targets

end BeamcProofs.Top.LiftClosureFaultStop
