import BeamcProofs.Opt.FullPassSound.Fold.InstalledExecution

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn

variable {core : ssa.SsaProgram} {facts : opt.facts.Facts} {program : Program}
  {runtime : Runtime World}

/-- Resolve the active frame or the builtin continuation from an actual
export, closure or apply invocation. -/
inductive InstalledInvocation (core : ssa.SsaProgram) (facts : opt.facts.Facts)
    (runtime : Runtime World) (program : Program) (before : State World) (term : Term) (mode : CallMode) :
    State World → Prop where
  | entered {after : State World} :
      InstalledActivation core facts runtime program after →
      after.stack = directCallStack before mode →
      NoBuiltinImport runtime program term →
      InstalledInvocation core facts runtime program before term mode after
  | write {dst : Nat} {value : FullVal} {process : Process World} :
      inlineReturnSlot mode = some dst →
      InstalledInvocation core facts runtime program before term mode
        ({ before with process }.advance.withRegs (before.frame.regs.write dst value))
  | tailReturn {process : Process World} {value : FullVal} {after : State World} {trace : Trace} :
      mode = .tail →
      returnValues { before with process } [value] = .next trace after →
      InstalledInvocation core facts runtime program before term mode after

/-- `installed_export_invocation` from any re-charged pre-call state (`{ before with process := p }`:
the call's own charge, and for `erlang:apply/2,3` the unwrapped levels' charge too). -/
theorem installed_resolved_invocation {external : Exports} {before after : State World} {p : Process World}
    {term : Term} {mode : CallMode} {m n : Nat} {args : List FullVal}
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (closed : FoldExternalEntries core external)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (installed : StableInstalledFacts core facts)
    (noBuiltin : ∀ pc, program.exports m n args.length = .function pc → NoBuiltinImport runtime program term)
    (called : ExportInvocation runtime program.exports { before with process := p } m n args mode after) :
    InstalledInvocation core facts runtime program before term mode after := by
  cases called with
  | enter resolved stepped =>
    obtain ⟨active, _, _, _, _, stack⟩ :=
      installed_activation_export (runtime := runtime) built closed indexed installed resolved stepped
    exact .entered active (stack.trans (by cases mode <;> rfl)) (noBuiltin _ resolved)
  | write _ _ slotAt => exact .write slotAt
  | tail _ _ modeAt returned => exact .tailReturn modeAt returned

/-- **An external invocation, `erlang:apply/2,3` unwrapping included** (`APPLY-VIA-CALLFUN`, Fold
ruling B), resolves the active frame or the builtin continuation. A call site the runtime unwraps
as `erlang:apply/2,3` imports no builtin (`NoBuiltinImport` is vacuous for apply keys). -/
theorem installed_export_invocation {external : Exports} {before after : State World} {term : Term}
    {mode : CallMode} {m n : Nat} {args : List FullVal}
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (closed : FoldExternalEntries core external)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (installed : StableInstalledFacts core facts)
    (noBuiltin : ∀ pc, program.exports m n args.length = .function pc → NoBuiltinImport runtime program term)
    (noBuiltinApply : runtime.isApply m n args.length = true → NoBuiltinImport runtime program term)
    (called : ExtExportInvocation runtime program.exports program.funs (before.charge runtime 1).2 m n args mode
      after) :
    InstalledInvocation core facts runtime program before term mode after := by
  cases called with
  | resolved called =>
    exact installed_resolved_invocation (p := (before.charge runtime 1).2.process)
      built closed indexed installed noBuiltin called
  | unwrapped isApp _ called =>
    exact installed_resolved_invocation
      (p := ((before.charge runtime 1).2.charge runtime _).2.process)
      built closed indexed installed (fun _ _ => noBuiltinApply isApp) called
  | localFun isApp _ count found signature entered =>
    obtain ⟨active, _, _, stack⟩ :=
      installed_activation_closure_at (runtime := runtime)
        (p := ((before.charge runtime 1).2.charge runtime _).2.process)
        built indexed installed found count signature entered
    exact .entered active (stack.trans (by cases mode <;> rfl)) (noBuiltinApply isApp)

theorem installed_closure_invocation {external : Exports} {before after : State World} {term : Term}
    {mode : CallMode} {closure : FullVal} {args : List FullVal}
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (closed : FoldExternalEntries core external)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (installed : StableInstalledFacts core facts)
    (noBuiltin : NoBuiltinImport runtime program term)
    (called : ClosureInvocation runtime program.exports program.funs before closure args mode after) :
    InstalledInvocation core facts runtime program before term mode after := by
  cases called with
  | localFunction _ count resolved signature entered =>
    obtain ⟨active, _, _, stack⟩ :=
      installed_activation_closure (runtime := runtime) built indexed installed resolved count signature entered
    exact .entered active stack noBuiltin
  | exported _ imported =>
    exact installed_export_invocation built closed indexed installed (fun _ _ => noBuiltin) (fun _ => noBuiltin)
      imported

theorem InstalledExecution.invoke {external : Exports} {before after : State World}
    {trace : Trace} {term : Term} {mode : CallMode}
    (execution : InstalledExecution core facts runtime program before)
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (installed : StableInstalledFacts core facts) (checks : InstalledReplayChecks execution.active)
    (reached : ProgramReachable runtime program before)
    (read : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control term))
    (modeAt : controlCallMode term = some mode)
    (invoked : InstalledInvocation core facts runtime program before term mode after)
    (taken : step runtime program before = .next trace after) :
    Nonempty (InstalledExecution core facts runtime program after) := by
  have takes : execTerm runtime program before term = .next trace after := by
    simpa only [step, read, exec] using taken
  cases execution.active.call_site checks.rows read modeAt with
  | direct atPc atCall compiled =>
    exact execution.direct_instruction built indexed installed checks atPc atCall compiled reached read takes
  | directTail atPc atEnd atCall compiled _ =>
    exact execution.direct_tail built indexed installed checks atPc atEnd atCall compiled takes
  | saving atPc atCall dynamic slots =>
    cases invoked with
    | entered entered stack noBuiltin =>
      exact execution.save_dynamic checks entered reached atPc atCall dynamic read modeAt slots noBuiltin stack
    | write slotAt => exact execution.inline_builtin checks reached atPc atCall dynamic read modeAt slotAt ⟨trace, taken⟩
    | tailReturn modeEq _ => rw [modeEq] at slots; cases slots
  | dynamicTail atPc _ dynamic _ modeEq =>
    subst mode
    cases invoked with
    | entered entered stack _ =>
      exact execution.dynamic_tail installed entered atPc dynamic stack
    | write slotAt => cases slotAt
    | @tailReturn newProcess _ _ _ _ returned =>
      exact execution.inline_tail installed (returning := { before with process := newProcess })
        atPc dynamic rfl (.next reached taken) returned

end BeamcProofs.Opt.FullPassSound.Fold
