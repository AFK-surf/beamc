import BeamcProofs.Top.LiftB0FunCalls
import BeamcProofs.Top.LiftB0Resolve
import BeamcProofs.Top.LiftF0Sites
import BeamcProofs.Sim.BeamToSsa.LiftStopSites

/-! # funs/apply: the fault end of a closure call is a stop site (`call_fun` 75, `call_fun2` 178)

A closure call whose dispatch fails (`badfun`, `badarity`, an undefined exported closure:
`LiftIndirect.Resolution … (.fault exc)`) raises at the call. With no handler in the frame and none
saved on the stack (`F0Unhandled`), the raise unwinds to a process exit. The target faults alike
(`LiftB0Resolve.resolution_transfer_fault`: the faults depend only on the callee's shape, the arity
and the export table's classification) and exits with the same exception
(`LiftReverse.StopSite.indirect_fault_exit`). This gives `PlacedOk`'s stop half for the closure
calls. -/

namespace BeamcProofs.Top.LiftClosureFaultStop

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed

variable {World : Type}

/-- A raise from a handler-free frame over a handler-free stack exits the process. -/
theorem raise_exits {runtime : Runtime World} (s : State World) (exc : Exception)
    (clear : s.frame.handlers = [])
    (stackClear : ∀ c ∈ s.stack, c.callHandler = none ∧ c.frame.handlers = []) :
    ∃ tr final, ((s.charge runtime 1).2.raise exc) = .done tr final := by
  obtain ⟨tr, final, done⟩ :=
    LiftF0Sites.unwind_done (s.charge runtime 1).2.process exc s.stack s.frame clear stackClear
  exact ⟨tr, final, by simpa [State.raise, State.charge] using done⟩

/-- **A faulting closure dispatch is a stop site.** The call pair and the target's call row at
`t`, the source's fault, the export tables classifying alike, and no handler on either side. -/
theorem fault_stop {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    {values : List FullVal} {sourceMode targetMode : CallMode} {callee : LiftIndirect.Callee}
    {call : FullSsa.Term} {exc : Exception}
    (pair : LiftIndirect.CallPair source s t values sourceMode targetMode callee call)
    (fetched : program.fetch t.frame.point = some (.reference (.control call)))
    (beamFault : LiftIndirect.Resolution source.tables.exports source.tables.funs values callee (.fault exc))
    (classes : ∀ m f a, LiftB0Resolve.classify program.tables.exports m f a =
      LiftB0Resolve.classify source.tables.exports m f a)
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (stackClear : ∀ c ∈ s.stack, c.callHandler = none ∧ c.frame.handlers = [])
    (agree : StatesAgree core program s t) :
    LiftReverse.StopSite runtime program t (LiftGuard.sourceStep runtime source s) := by
  have ssaFault := LiftB0Resolve.resolution_transfer_fault (tgtFuns := program.tables.funs) beamFault classes
  obtain ⟨tr, final, done⟩ := raise_exits (runtime := runtime) s exc sourceClear stackClear
  have exits : LiftGuard.sourceStep runtime source s =
      .done (callee.faultTrace runtime s values ++ tr) final := by
    rw [pair.source_fault beamFault, done]
    rfl
  exact LiftReverse.StopSite.indirect_fault_exit pair fetched beamFault ssaFault sourceClear targetClear
    agree exits


/-- **Where a closure call goes**: it enters code, faults, calls a BIF through an exported closure,
or is stuck (a local closure whose entry is missing or of another signature, a legacy fun). -/
theorem closure_call_cases (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) (values : List FullVal) (fn : FullVal) (mode : CallMode) :
    (∃ entry passed, LiftIndirect.Resolution exports funs values (.closure fn) (.enter entry passed)) ∨
    (∃ exc, LiftIndirect.Resolution exports funs values (.closure fn) (.fault exc)) ∨
    (∃ m f, LiftIndirect.ExportTarget values (.closure fn) m f ∧ exports m f values.length = .builtin) ∨
    (LiftIndirect.Callee.closure fn).call runtime exports funs s values mode = .stuck := by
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
    cases entryAt : funs m index with
    | none =>
      refine .inr (.inr (.inr ?_))
      simp [LiftIndirect.Callee.call, callFun, entryAt, TracedStep.prepend]
    | some entry =>
      by_cases sig : entry.signature = ⟨values.length, captures.length⟩
      · refine .inl ⟨⟨m, entry.pc⟩, values ++ captures, ?_⟩
        have shape : entry = ⟨entry.pc, ⟨values.length, captures.length⟩⟩ := by
          cases entry; simp only at sig; rw [sig]
        rw [shape] at entryAt
        exact .localEntry entryAt
      · refine .inr (.inr (.inr ?_))
        simp [LiftIndirect.Callee.call, callFun, entryAt, sig, TracedStep.prepend]
  | exported m f arity =>
    by_cases len : values.length = arity
    swap
    · exact .inr (.inl ⟨_, .badArity (by simpa using len)⟩)
    subst arity
    -- After R2c-b (G7): branch here on `runtime.isApply m f values.length` first. The `false` branch
    -- is this one (`exportEntry` / `undefinedClosure` then take a `notApply` argument); the `true`
    -- branch is G7's unboxing constructor. The stop / cont halves use only the four disjuncts.
    cases exported : exports m f values.length with
    | function pc => exact .inl ⟨_, _, .exportEntry exported⟩
    | undefined => exact .inr (.inl ⟨_, .undefinedClosure exported⟩)
    | builtin => exact .inr (.inr (.inl ⟨m, f, .closure m f captures, exported⟩))
  | legacy x =>
    refine .inr (.inr (.inr ?_))
    simp [LiftIndirect.Callee.call, callFun, TracedStep.prepend]

private theorem not_next_of {runtime : Runtime World} {source : LiftGuard.SourceProgram} {s : State World}
    (noNext : ∀ events s', LiftGuard.sourceStep runtime source s ≠ .next events s')
    {events : Trace} {s' : State World} (h : LiftGuard.sourceStep runtime source s = .next events s') : False :=
  noNext events s' h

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
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (stackClear : ∀ c ∈ s.stack, c.callHandler = none ∧ c.frame.handlers = [])
    (agree : StatesAgree core program s t) (sameModule : s.currentModule = t.currentModule)
    (noNext : ∀ events s', LiftGuard.sourceStep runtime source s ≠ .next events s')
    (notStuck : LiftGuard.sourceStep runtime source s ≠ .stuck) :
    LiftReverse.StopSite runtime program t (LiftGuard.sourceStep runtime source s) := by
  have pair : LiftIndirect.CallPair source s t values (.keep 0) (.keep dst) (.closure fn)
      (.callClosure funOp operands (.keep dst)) := .closure sourceAt fnRead funRead valuesRead targetRead
  have step := pair.source_step (runtime := runtime)
  rcases closure_call_cases runtime source.tables.exports source.tables.funs s values fn (.keep 0) with
    ⟨entry, passed, enters⟩ | ⟨exc, fault⟩ | ⟨m, f, target, exported⟩ | stuck
  · exfalso
    obtain ⟨e, s', h⟩ : ∃ e s', LiftGuard.sourceStep runtime source s = .next e s' := by
      rw [step, enters.execute]
      simp [enterCall, TracedStep.prepend]
    exact noNext e s' h
  · exact fault_stop pair fetched fault classes sourceClear targetClear stackClear agree
  · cases target with
    | closure m f captures =>
      have targetBuiltin : program.tables.exports m f values.length = .builtin := by
        have same := classes m f values.length
        simp only [LiftB0Resolve.classify, exported] at same
        cases e : program.tables.exports m f values.length <;> rw [e] at same <;> first | rfl | cases same
      cases invoked : runtime.bifStep s.process.world s.currentModule m f values with
      | mk outcome rest =>
        obtain ⟨world, bifTrace⟩ := rest
        have called := (LiftMixed.paired_sync_bif agree sameModule invoked).1
        cases outcome with
        | returned value =>
          exfalso
          have src := step.trans ((LiftIndirect.ExportTarget.closure (values := values) m f captures).execute
            runtime source.tables.exports source.tables.funs s (.keep 0))
          rw [invokeExport, exported, show (s.charge runtime 1).2.currentModule = s.currentModule from rfl,
            called] at src
          obtain ⟨e, s', h⟩ : ∃ e s', LiftGuard.sourceStep runtime source s = .next e s' := by
            rw [src]; simp [returnCall, TracedStep.prepend]
          exact noNext e s' h
        | raised exc =>
          obtain ⟨events, final, exits⟩ :=
            LiftF0Sites.unwind_done { (s.charge runtime 1).2.process with world } exc s.stack s.frame
              sourceClear stackClear
          exact LiftReverse.StopSite.export_builtin_raise
            (.closure funArg funOp args operands captures sourceAt valuesRead targetRead fnRead funRead)
            fetched agree sameModule exported targetBuiltin sourceClear targetClear invoked rfl exits
  · exact absurd (step.trans stuck) notStuck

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
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (stackClear : ∀ c ∈ s.stack, c.callHandler = none ∧ c.frame.handlers = [])
    (agree : StatesAgree core program s t) (sameModule : s.currentModule = t.currentModule)
    (noNext : ∀ events s', LiftGuard.sourceStep runtime source s ≠ .next events s')
    (notStuck : LiftGuard.sourceStep runtime source s ≠ .stuck) :
    LiftReverse.StopSite runtime program t (LiftGuard.sourceStep runtime source s) := by
  have pair : LiftIndirect.CallPair source s t values .tail .tail (.closure fn)
      (.callClosure funOp operands .tail) :=
    .foldedClosure sourceAt sourceClear rfl fnRead funRead valuesRead targetRead
  have step := pair.source_step (runtime := runtime)
  rcases closure_call_cases runtime source.tables.exports source.tables.funs s values fn .tail with
    ⟨entry, passed, enters⟩ | ⟨exc, fault⟩ | ⟨m, f, target, exported⟩ | stuck
  · exfalso
    obtain ⟨e, s', h⟩ : ∃ e s', LiftGuard.sourceStep runtime source s = .next e s' := by
      rw [step, enters.execute]
      simp [enterCall, TracedStep.prepend]
    exact noNext e s' h
  · exact fault_stop pair fetched fault classes sourceClear targetClear stackClear agree
  · cases target with
    | closure m f captures =>
      have exportTarget : LiftIndirect.ExportTarget values
          (.closure (.fn (.exported m f values.length) captures)) m f := .closure m f captures
      have targetBuiltin : program.tables.exports m f values.length = .builtin := by
        have same := classes m f values.length
        simp only [LiftB0Resolve.classify, exported] at same
        cases e : program.tables.exports m f values.length <;> rw [e] at same <;> first | rfl | cases same
      cases invoked : runtime.bifStep s.process.world s.currentModule m f values with
      | mk outcome rest =>
        obtain ⟨world, bifTrace⟩ := rest
        have called := (LiftMixed.paired_sync_bif agree sameModule invoked).1
        cases outcome with
        | returned value =>
          cases stack : s.stack with
          | nil =>
            exact LiftReverse.StopSite.indirect_tail_return pair exportTarget fetched exported targetBuiltin
              invoked agree sameModule stack
          | cons caller callers =>
            exfalso
            have src := step.trans (exportTarget.execute runtime source.tables.exports source.tables.funs s .tail)
            rw [invokeExport, exported, show (s.charge runtime 1).2.currentModule = s.currentModule from rfl,
              called] at src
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
          obtain ⟨events, final, exits⟩ :=
            LiftF0Sites.unwind_done { (s.charge runtime 1).2.process with world } exc s.stack s.frame
              sourceClear stackClear
          exact LiftReverse.StopSite.indirect_tail_raise pair exportTarget fetched exported targetBuiltin
            invoked agree sameModule sourceClear targetClear exits
  · exact absurd (step.trans stuck) notStuck

/-! ## The target's call row at a placed closure call -/

open BeamcProofs.Sim.BeamToSsa.LiftReachableFrames
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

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
     ((∀ tail, FnLift.tail_after site.state site.lifted.input site.bytecode site.block = ok tail →
        ¬ 0#usize < tail) ∧
      ∃ dst, program.fetch t.frame.point =
        some (.reference (.control (.callClosure funOp operands (.keep dst))))))

set_option maxHeartbeats 1600000 in
/-- **`call_fun` (75) at a frame placement outside a `try`: the target's call row.** -/
theorem closure_target {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    {program : LiftSsaExt.Program}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (valuesFit : site.state.val_types.val.length + 1 < 2 ^ 32)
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
  have collected := collected_args xArgs
  rw [← castEq] at collected
  have reads := collected_reads collected site.registers byte (by omega)
  have bound := LiftReadPrefix.reg_val_binding regRead
  have nVal : n32.val = n.val := by rw [← castEq]; exact arity_cast byte
  rw [nVal] at bound
  have funRead : (CoreToFullSsa.operand site.entry.params.val closure).read t.frame.regs = some fn := by
    show t.frame.regs (CoreToFullSsa.slot site.entry.params.val closure) = some fn
    rw [← site.registers.1 n.val xBank closure bound]
    exact fnRead
  refine ⟨_, _, funRead, reads.trans valuesRead, ?_⟩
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
    refine .inr ⟨fun tail' run' => by
      obtain rfl := Result.ok_injective (tailRun.symm.trans run'); exact notPos, ?_⟩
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

end Targets

end BeamcProofs.Top.LiftClosureFaultStop
