import BeamcProofs.Opt.FullPassSound.Gvn.ReferencePreemption
import BeamcProofs.Opt.FullPassSound.Gvn.CallAgreement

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
  | write {dst : Nat} {value : FullVal} {process : Process World} {event : Event} :
      exports modAtom funAtom args.length = .builtin →
      runtime.callBif before.process before.currentModule modAtom funAtom args =
        (.returned value, process, event) →
      inlineReturnSlot mode = some dst →
      ExportInvocation runtime exports before modAtom funAtom args mode
        ({ before with process }.advance.withRegs (before.frame.regs.write dst value))
  | tail {value : FullVal} {process : Process World} {event : Event}
      {trace : Trace} {after : State World} :
      exports modAtom funAtom args.length = .builtin →
      runtime.callBif before.process before.currentModule modAtom funAtom args =
        (.returned value, process, event) →
      mode = .tail →
      returnValues { before with process } [value] = .next trace after →
      ExportInvocation runtime exports before modAtom funAtom args mode after

private theorem next_without_prefix {after : State World} {prefixTrace trace : Trace}
    {step : TracedStep (State World)} (taken : step.prepend prefixTrace = .next trace after) :
    ∃ events, step = .next events after := by
  cases step <;> simp only [TracedStep.prepend, TracedStep.next.injEq] at taken
  all_goals first | obtain ⟨_, rfl⟩ := taken; exact ⟨_, rfl⟩ | cases taken

private theorem no_success_raising {before after : State World} {trace : Trace}
    (handlers : NoReferenceHandlers before) (exception : Exception) :
    before.raise exception ≠ .next trace after := by
  change unwind before.process exception before.frame before.stack ≠ _
  rw [unwind_empty_handlers before.process exception handlers.1 handlers.2]
  intro impossible
  cases impossible

theorem export_invocation_next
    {runtime : Runtime World} {exports : Exports} {before after : State World}
    {modAtom funAtom : Nat} {args : List FullVal} {mode : CallMode} {trace : Trace}
    (handlers : NoReferenceHandlers before)
    (taken : invokeExport runtime exports before modAtom funAtom args mode = .next trace after) :
    ExportInvocation runtime exports before modAtom funAtom args mode after := by
  unfold invokeExport at taken
  cases resolved : exports modAtom funAtom args.length <;> rw [resolved] at taken
  case function pc =>
    have events : trace = [] := by
      cases mode <;> exact (TracedStep.next.inj taken).1.symm
    exact .enter resolved (events ▸ taken)
  case undefined =>
    exact (no_success_raising handlers _ taken).elim
  case builtin =>
    cases called : runtime.callBif before.process before.currentModule modAtom funAtom args with
    | mk outcome rest =>
      obtain ⟨process, event⟩ := rest
      rw [called] at taken
      obtain ⟨events, outcomeNext⟩ := next_without_prefix taken
      cases outcome with
      | raised exception =>
        exact (no_success_raising (before := { before with process }) handlers exception outcomeNext).elim
      | returned value =>
        cases mode with
        | tail => exact .tail resolved called rfl outcomeNext
        | keep dst =>
          cases (TracedStep.next.inj outcomeNext).2
          exact .write resolved called rfl
        | keepMany destinations =>
          cases destinations with
          | nil => cases outcomeNext
          | cons dst rest =>
            cases rest with
            | nil =>
              cases (TracedStep.next.inj outcomeNext).2
              exact .write resolved called rfl
            | cons _ _ => cases outcomeNext

theorem external_call_next {runtime : Runtime World} {exports : Exports} {before after : State World}
    {modAtom funAtom : Nat} {args : List FullVal} {mode : CallMode} {trace : Trace}
    (handlers : NoReferenceHandlers before)
    (taken : callExt runtime exports before modAtom funAtom args mode = .next trace after) :
    ExportInvocation runtime exports (before.charge runtime 1).2 modAtom funAtom args mode after := by
  obtain ⟨_, actual⟩ := next_without_prefix taken
  exact export_invocation_next handlers actual

theorem apply_call_next {runtime : Runtime World} {exports : Exports} {before after : State World}
    {modValue funValue : FullVal} {args : List FullVal} {mode : CallMode} {trace : Trace}
    (handlers : NoReferenceHandlers before)
    (taken : FullMachine.apply runtime exports before modValue funValue args mode = .next trace after) :
    ∃ modAtom funAtom, modValue = .atom modAtom ∧ funValue = .atom funAtom ∧
      ExportInvocation runtime exports (before.charge runtime 1).2 modAtom funAtom args mode after := by
  obtain ⟨_, actual⟩ := next_without_prefix taken
  cases modValue <;> try exact (no_success_raising (before := (before.charge runtime 1).2) handlers _ actual).elim
  case atom m =>
    cases funValue <;> try exact (no_success_raising (before := (before.charge runtime 1).2) handlers _ actual).elim
    case atom n =>
      obtain ⟨_, invoked⟩ := next_without_prefix actual
      exact ⟨m, n, rfl, rfl, export_invocation_next handlers invoked⟩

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
      ExportInvocation runtime exports (before.charge runtime 1).2 m n args mode after →
      ClosureInvocation runtime exports funs before closure args mode after

theorem closure_call_next {runtime : Runtime World} {exports : Exports} {funs : FunEntries}
    {before after : State World} {closure : FullVal} {args : List FullVal}
    {mode : CallMode} {trace : Trace}
    (handlers : NoReferenceHandlers before)
    (taken : callFun runtime exports funs before closure args mode = .next trace after) :
    ClosureInvocation runtime exports funs before closure args mode after := by
  obtain ⟨_, actual⟩ := next_without_prefix taken
  cases closure <;> try exact (no_success_raising (before := (before.charge runtime 1).2) handlers _ actual).elim
  case «fn» target captures =>
    obtain ⟨events, called⟩ := next_without_prefix actual
    cases target with
    | «local» m index arity =>
      change (if args.length ≠ arity then _ else _) = TracedStep.next events after at called
      split at called
      · exact (no_success_raising (before := (before.charge runtime 1).2) handlers _ called).elim
      · rename_i length
        have count : args.length = arity := Classical.not_not.mp length
        cases found : funs m index with
        | none => rw [found] at called; cases called
        | some entry =>
          rw [found] at called
          change (if entry.signature = ⟨arity, captures.length⟩ then
            enterCall (before.charge runtime 1).2 ⟨m, entry.pc⟩ (args ++ captures) mode
            else .stuck) = TracedStep.next events after at called
          split at called
          · rename_i signature
            have quiet : events = [] := by
              cases mode <;> exact (TracedStep.next.inj called).1.symm
            exact .localFunction rfl count found signature (quiet ▸ called)
          · cases called
    | exported m n arity =>
      change (if args.length = arity then _ else _) = TracedStep.next events after at called
      split at called
      · rename_i count
        subst arity
        exact .exported rfl (export_invocation_next handlers called)
      · exact (no_success_raising (before := (before.charge runtime 1).2) handlers _ called).elim
    | legacy _ => cases called

end BeamcProofs.Opt.FullPassSound.Fold
