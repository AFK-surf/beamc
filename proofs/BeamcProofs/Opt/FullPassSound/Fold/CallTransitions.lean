import BeamcProofs.Opt.FullPassSound.Gvn.ReferencePreemption
import BeamcProofs.Opt.FullPassSound.Gvn.CallAgreement
import BeamcProofs.Spec.FullSsaSteps

namespace BeamcProofs.Opt.FullPassSound.Fold

open Spec FullMachine FullSsa Gvn

/-- A successful invocation either enters a declared function, writes a
builtin result, or returns that value through the dynamic tail call. -/
inductive ExportInvocation (runtime : Runtime World) (exports : Exports)
    (before : State World) (modAtom funAtom : Nat) (args : List FullVal) (mode : CallMode) :
    State World → Prop where
  | enter {pc : Nat} {after : State World} :
      exports modAtom funAtom args.length = .function pc →
      enterCall before ⟨modAtom, pc⟩ args mode = .next [] after →
      ExportInvocation runtime exports before modAtom funAtom args mode after
  | write {dst : Nat} {value : FullVal} {process : Process World} {event : Trace} :
      exports modAtom funAtom args.length = .builtin →
      runtime.callBif before.process before.currentModule modAtom funAtom args =
        (.returned value, process, event) →
      inlineReturnSlot mode = some dst →
      ExportInvocation runtime exports before modAtom funAtom args mode
        ({ before with process }.advance.withRegs (before.frame.regs.write dst value))
  | tail {value : FullVal} {process : Process World} {event : Trace}
      {trace : Trace} {after : State World} :
      exports modAtom funAtom args.length = .builtin →
      runtime.callBif before.process before.currentModule modAtom funAtom args =
        (.returned value, process, event) →
      mode = .tail →
      returnValues { before with process } [value] = .next trace after →
      ExportInvocation runtime exports before modAtom funAtom args mode after

/-- Without handlers, an invocation of the step classification (`FullSsa.Steps.Invocation`) does
not raise. -/
theorem ExportInvocation.of_steps {runtime : Runtime World} {exports : Exports} {before after : State World}
    {modAtom funAtom : Nat} {args : List FullVal} {mode : CallMode}
    (handlers : NoReferenceHandlers before)
    (invoked : FullSsa.Steps.Invocation runtime exports before modAtom funAtom args mode after) :
    ExportInvocation runtime exports before modAtom funAtom args mode after := by
  cases invoked with
  | enter resolved run => exact .enter resolved (FullSsa.Steps.enterCall_next_nil run)
  | write resolved called slot =>
    exact .write resolved called (by rcases slot with rfl | rfl <;> rfl)
  | tail resolved called tail run => exact .tail resolved called tail run
  | raised raised => exact (raised.false_of_clear handlers.1 handlers.2).elim

/-- **An external invocation, `erlang:apply/2,3` unwrapping included** (`APPLY-VIA-CALLFUN`, Fold
ruling B): a resolved invocation; or the runtime unwraps the call into another export key and
invokes it from the state the unwrapped levels charged; or it unwraps into a local fun and enters
its verified entry with the arguments followed by the captures. -/
inductive ExtExportInvocation (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (before : State World) (modAtom funAtom : Nat) (args : List FullVal) (mode : CallMode) :
    State World → Prop where
  | resolved {after : State World} :
      ExportInvocation runtime exports before modAtom funAtom args mode after →
      ExtExportInvocation runtime exports funs before modAtom funAtom args mode after
  | unwrapped {m' n' : Nat} {xs : List FullVal} {evs : Trace} {cost : Nat} {after : State World} :
      runtime.isApply modAtom funAtom args.length = true →
      unwrapApply runtime modAtom funAtom args = .call m' n' xs evs cost →
      ExportInvocation runtime exports (before.charge runtime cost).2 m' n' xs mode after →
      ExtExportInvocation runtime exports funs before modAtom funAtom args mode after
  | localFun {funVal : FullVal} {m' index arity : Nat} {captures xs : List FullVal} {evs : Trace}
      {cost : Nat} {entry : LocalFunEntry} {after : State World} :
      runtime.isApply modAtom funAtom args.length = true →
      unwrapApply runtime modAtom funAtom args = .localFun funVal m' index arity captures xs evs cost →
      xs.length = arity → funs m' index = some entry → entry.signature = ⟨arity, captures.length⟩ →
      enterCall (before.charge runtime cost).2 ⟨m', entry.pc⟩ (xs ++ captures) mode = .next [] after →
      ExtExportInvocation runtime exports funs before modAtom funAtom args mode after

/-- Without handlers, an external invocation of the step classification (`FullSsa.Steps.ExtInvocation`)
does not raise; it is an `ExtExportInvocation`. -/
theorem ExtExportInvocation.of_steps {runtime : Runtime World} {exports : Exports} {funs : FunEntries}
    {before after : State World} {modAtom funAtom : Nat} {args : List FullVal} {mode : CallMode}
    (handlers : NoReferenceHandlers before)
    (invoked : FullSsa.Steps.ExtInvocation runtime exports funs before modAtom funAtom args mode after) :
    ExtExportInvocation runtime exports funs before modAtom funAtom args mode after := by
  cases invoked with
  | resolved _ resolved => exact .resolved (.of_steps handlers resolved)
  | unwrapped isApp unwrapped invoked =>
    exact .unwrapped isApp unwrapped (.of_steps (before := (before.charge runtime _).2) handlers invoked)
  | localFun isApp unwrapped run =>
    unfold enterLocalFun at run
    split at run
    · exact ((FullSsa.Steps.raisedFrom_of_raise (s := (before.charge runtime _).2) run).2.false_of_clear
        handlers.1 handlers.2).elim
    · rename_i hne
      have count : _ := Classical.not_not.mp hne
      split at run
      · rename_i entry found
        split at run
        · rename_i signature
          exact .localFun isApp unwrapped count found signature (FullSsa.Steps.enterCall_next_nil run)
        · exact ((FullSsa.Steps.raisedFrom_of_raise (s := (before.charge runtime _).2) run).2.false_of_clear
            handlers.1 handlers.2).elim
      · exact ((FullSsa.Steps.raisedFrom_of_raise (s := (before.charge runtime _).2) run).2.false_of_clear
          handlers.1 handlers.2).elim
  | raised raised => exact (raised.false_of_clear handlers.1 handlers.2).elim

theorem export_invocation_next
    {runtime : Runtime World} {exports : Exports} {funs : FunEntries} {before after : State World}
    {modAtom funAtom : Nat} {args : List FullVal} {mode : CallMode} {trace : Trace}
    (handlers : NoReferenceHandlers before)
    (taken : invokeExport runtime exports funs before modAtom funAtom args mode = .next trace after) :
    ExtExportInvocation runtime exports funs before modAtom funAtom args mode after :=
  .of_steps handlers (FullSsa.Steps.invokeExport_next taken)

theorem external_call_next {runtime : Runtime World} {exports : Exports} {funs : FunEntries}
    {before after : State World}
    {modAtom funAtom : Nat} {args : List FullVal} {mode : CallMode} {trace : Trace}
    (handlers : NoReferenceHandlers before)
    (taken : callExt runtime exports funs before modAtom funAtom args mode = .next trace after) :
    ExtExportInvocation runtime exports funs (before.charge runtime 1).2 modAtom funAtom args mode after :=
  .of_steps (before := (before.charge runtime 1).2) handlers (FullSsa.Steps.callExt_next taken)

theorem apply_call_next {runtime : Runtime World} {exports : Exports} {funs : FunEntries}
    {before after : State World}
    {modValue funValue : FullVal} {args : List FullVal} {mode : CallMode} {trace : Trace}
    (handlers : NoReferenceHandlers before)
    (taken : FullMachine.apply runtime exports funs before modValue funValue args mode = .next trace after) :
    ∃ modAtom funAtom, modValue = .atom modAtom ∧ funValue = .atom funAtom ∧
      ExtExportInvocation runtime exports funs (before.charge runtime 1).2 modAtom funAtom args mode after := by
  cases FullSsa.Steps.apply_next taken with
  | invoke moduleAtom functionAtom invoked =>
    exact ⟨_, _, moduleAtom, functionAtom, .of_steps (before := (before.charge runtime 1).2) handlers invoked⟩
  | raised raised => exact (raised.false_of_clear handlers.1 handlers.2).elim

/-- The local closure's verified function entry receives the actual call
arguments followed by its captures. Exported handles use the export table. -/
inductive ClosureInvocation (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (before : State World) (closure : FullVal) (args : List FullVal) (mode : CallMode) :
    State World → Prop where
  | localFunction {m index arity : Nat} {captures : List FullVal} {entry : LocalFunEntry}
      {after : State World} :
      closure = .fn (.local m index arity) captures →
      args.length = arity →
      funs m index = some entry →
      entry.signature = ⟨arity, captures.length⟩ →
      enterCall (before.charge runtime 1).2 ⟨m, entry.pc⟩ (args ++ captures) mode = .next [] after →
      ClosureInvocation runtime exports funs before closure args mode after
  | exported {m n : Nat} {captures : List FullVal} {after : State World} :
      closure = .fn (.exported m n args.length) captures →
      ExtExportInvocation runtime exports funs (before.charge runtime 1).2 m n args mode after →
      ClosureInvocation runtime exports funs before closure args mode after


/-- Without handlers, a closure invocation of the step classification does not raise. -/
theorem ClosureInvocation.of_steps {runtime : Runtime World} {exports : Exports} {funs : FunEntries}
    {before after : State World} {closure : FullVal} {args : List FullVal} {mode : CallMode}
    (handlers : NoReferenceHandlers before)
    (invoked : FullSsa.Steps.ClosureInvocation runtime exports funs (before.charge runtime 1).2 closure args
      mode after) :
    ClosureInvocation runtime exports funs before closure args mode after := by
  cases invoked with
  | localFunction shape count found signature run =>
    exact .localFunction shape count found signature (FullSsa.Steps.enterCall_next_nil run)
  | exported shape invoked =>
    exact .exported shape (.of_steps (before := (before.charge runtime 1).2) handlers invoked)
  | raised raised => exact (raised.false_of_clear handlers.1 handlers.2).elim

theorem closure_call_next {runtime : Runtime World} {exports : Exports} {funs : FunEntries}
    {before after : State World} {closure : FullVal} {args : List FullVal}
    {mode : CallMode} {trace : Trace}
    (handlers : NoReferenceHandlers before)
    (taken : callFun runtime exports funs before closure args mode = .next trace after) :
    ClosureInvocation runtime exports funs before closure args mode after :=
  .of_steps handlers (FullSsa.Steps.callFun_next taken)

end BeamcProofs.Opt.FullPassSound.Fold
