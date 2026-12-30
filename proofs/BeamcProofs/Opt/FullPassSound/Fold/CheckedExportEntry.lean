import BeamcProofs.Opt.FullPassSound.Fold.CheckedEntryFacts

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn

/-- All external call forms share invokeExport. A successful function
binding enters the declared function with each actual argument in scope. -/
theorem ScopedFacts.enter_bound_export
    {core : ssa.SsaProgram} {external : Exports} {facts : opt.facts.Facts}
    {program : Program} {f : ssa.SsaFunction} {base m n : Nat} {id : ssa.FuncId}
    {code : ReferenceFunctionCode program f base} {table : alloc.vec.Vec witness.ValFact}
    {runtime : Runtime World} {before after : State World} {args : List FullVal}
    {events : Trace} {mode : CallMode}
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (closed : FoldExternalEntries core external)
    (claims : ExportParameterClaims core facts)
    (resolved : program.exports m n args.length = .function base)
    (named : (CoreToFullSsa.programLink (funIndex := none) core).exportId m n args.length = some id)
    (atFunction : core.functions.val[id.val]? = some f)
    (inModule : f.mod_atom.val = m)
    (stored : facts.vals.val[id.val]? = some table)
    (notApply : runtime.isApply m n args.length = false)
    (called : invokeExport runtime program.exports program.funs before m n args mode = .next events after) :
    after.frame.point = ⟨f.mod_atom.val, base⟩ ∧
      ScopedFacts code table.deref after.frame.point.pc after.frame.regs := by
  rw [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, resolved] at called
  change enterCall before ⟨m, base⟩ args mode = _ at called
  rw [← inModule, enterCall.eq_def] at called
  obtain ⟨_, rfl⟩ := TracedStep.next.inj called
  exact ⟨rfl, fun {_ _} scope read => ScopedFacts.enter_declared_export built closed claims resolved
    named atFunction stored before.process scope read⟩

/-- A successful exported root enters the same installed parameter table
as a call through the corresponding external export. -/
theorem ScopedFacts.enter_exported_root
    {core : ssa.SsaProgram} {external : Exports} {facts : opt.facts.Facts}
    {program : Program} {f : ssa.SsaFunction} {base : Nat} {id : ssa.FuncId}
    {code : ReferenceFunctionCode program f base} {table : alloc.vec.Vec witness.ValFact}
    {call : ExportedCall} {process : Process World}
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (closed : FoldExternalEntries core external)
    (claims : ExportParameterClaims core facts)
    (entry : call.entry program = some ⟨f.mod_atom.val, base⟩)
    (named : (CoreToFullSsa.programLink (funIndex := none) core).exportId call.modAtom call.funAtom call.args.length = some id)
    (atFunction : core.functions.val[id.val]? = some f)
    (stored : facts.vals.val[id.val]? = some table) :
    ScopedFacts code table.deref base
      (State.initial ⟨f.mod_atom.val, base⟩ process call.args).frame.regs := by
  unfold ExportedCall.entry at entry
  split at entry
  swap
  · cases entry
  cases resolved : program.exports call.modAtom call.funAtom call.args.length <;> rw [resolved] at entry
  all_goals try solve | cases entry
  case function pc =>
    have same := congrArg Point.pc (Option.some.inj entry)
    change pc = base at same
    subst pc
    exact fun {_ _} scope read => ScopedFacts.enter_declared_export built closed claims resolved
      named atFunction stored process scope read

end BeamcProofs.Opt.FullPassSound.Fold
