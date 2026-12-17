import BeamcProofs.Opt.FullPassSound.Fold.InstalledActivation
import BeamcProofs.Opt.FullPassSound.Fold.CheckedDirectTransition

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (operand slot)
open FactsCheckProofs (ParamsOK)

theorem entered_call_frame {before after : State World} {point : Point} {values : List FullVal} {mode : CallMode}
    (entered : enterCall before point values mode = .next [] after) :
    after = { State.initial point before.process values with stack := directCallStack before mode } := by
  cases mode <;> exact (TracedStep.next.inj entered).2.symm

theorem installed_activation_export
    {core : ssa.SsaProgram} {facts : opt.facts.Facts} {program : Program} {external : Exports}
    {runtime : Runtime World} {before after : State World} {m n pc : Nat}
    {args : List FullVal} {mode : CallMode}
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (closed : FoldExternalEntries core external)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (installed : StableInstalledFacts core facts)
    (resolved : program.exports m n args.length = .function pc)
    (entered : enterCall before ⟨m, pc⟩ args mode = .next [] after) :
    ∃ active : InstalledActivation core facts runtime program after,
      (CoreToFullSsa.programLink (funIndex := none) core).exportId m n args.length = some (UScalar.cast .U32 active.fi) ∧
      active.base = pc ∧ active.initial = before.process ∧ active.args = args ∧
      after.stack = directCallStack before mode := by
  obtain ⟨id, f, code, named, atFunction, moduleAt, resolver, link, placed, root⟩ :=
    fold_export_code built closed indexed resolved
  obtain ⟨table, stored, _⟩ := installed.rows atFunction
  have inside := (List.getElem?_eq_some_iff.mp atFunction).1
  let fi : Usize := UScalar.ofNatCore id.val (by scalar_tac)
  have scopedEntry : ScopedFacts code table.deref pc (State.initial
      ⟨f.mod_atom.val, pc⟩ before.process args).frame.regs :=
    fun {_ _} => ScopedFacts.enter_declared_export built closed installed.exports resolved named
      atFunction stored before.process
  have reachedFrame := entered_call_frame (moduleAt.symm ▸ entered)
  subst after
  obtain ⟨active, activeId, _, holdsBase, holdsProcess, holdsArgs⟩ :=
    installed_activation_entry (runtime := runtime) (fi := fi) (stack := directCallStack before mode)
      installed atFunction stored (.root inside root) resolver link placed
        (fun shapes => shapes.export_width named atFunction) scopedEntry
  refine ⟨active, ?_, holdsBase, holdsProcess, holdsArgs, rfl⟩
  rw [activeId]
  have exactId : UScalar.cast .U32 fi = id := by
    apply UScalar.eq_of_val_eq
    rw [InterfProofs.cast_u32 fi (by change id.val ≤ U32.max; scalar_tac)]
    rfl
  rwa [exactId]

/-- The actual local fun entry binds its captures after the supplied
arguments and checks the address-taken parameter facts of that same row. -/
theorem installed_activation_closure_at
    {core : ssa.SsaProgram} {facts : opt.facts.Facts} {program : Program} {external : Exports}
    {runtime : Runtime World} {before after : State World} {p : Process World} {m id arity : Nat} {entry : LocalFunEntry}
    {args captures : List FullVal} {mode : CallMode}
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (installed : StableInstalledFacts core facts)
    (resolved : program.funs m id = some entry)
    (count : args.length = arity) (signature : entry.signature = ⟨arity, captures.length⟩)
    (entered : enterCall { before with process := p } ⟨m, entry.pc⟩ (args ++ captures) mode = .next [] after) :
    ∃ active : InstalledActivation core facts runtime program after,
      active.fi.val = id ∧ active.args = args ++ captures ∧ after.stack = directCallStack before mode := by
  obtain ⟨f, code, found, moduleAt, resolver, link, placed, root⟩ := fold_closure_code built indexed resolved
  obtain ⟨actual, atActual, _, _, width, _⟩ := fold_linked_closure_declared built resolved
  cases Option.some.inj (atActual.symm.trans found)
  have argumentsFit : (args ++ captures).length = f.param_types.val.length := by
    simpa only [List.length_append, count, signature] using width
  obtain ⟨table, stored, _⟩ := installed.rows found
  have inside := (List.getElem?_eq_some_iff.mp found).1
  let fi : Usize := UScalar.ofNatCore id (by scalar_tac)
  let charged : State World := { before with process := p }
  have seeds : ScopedFacts code table.deref entry.pc (State.initial
      ⟨f.mod_atom.val, entry.pc⟩ charged.process (args ++ captures)).frame.regs :=
    fun {_ _} => ScopedFacts.enter_declared_closure (code := code) built installed.closures resolved found stored
  have afterEntry := entered_call_frame (moduleAt.symm ▸ entered)
  subst after
  obtain ⟨active, sameFn, _, _, _, sameArgs⟩ :=
    installed_activation_entry (runtime := runtime) (fi := fi) (stack := directCallStack charged mode)
      installed found stored (.root inside root) resolver link placed
        (fun shapes => argumentsFit.trans (shapes.parameters found code.entryRead).symm) seeds
  exact ⟨active, congrArg UScalar.val sameFn, sameArgs, by cases mode <;> rfl⟩

theorem installed_activation_closure
    {core : ssa.SsaProgram} {facts : opt.facts.Facts} {program : Program} {external : Exports}
    {runtime : Runtime World} {before after : State World} {m id arity : Nat} {entry : LocalFunEntry}
    {args captures : List FullVal} {mode : CallMode}
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (installed : StableInstalledFacts core facts)
    (resolved : program.funs m id = some entry)
    (count : args.length = arity) (signature : entry.signature = ⟨arity, captures.length⟩)
    (entered : enterCall (before.charge runtime 1).2 ⟨m, entry.pc⟩ (args ++ captures) mode = .next [] after) :
    ∃ active : InstalledActivation core facts runtime program after,
      active.fi.val = id ∧ active.args = args ++ captures ∧ after.stack = directCallStack before mode :=
  installed_activation_closure_at (runtime := runtime) (p := (before.charge runtime 1).2.process)
    built indexed installed resolved count signature entered

/-- The original direct call form identifies the exact function-table
index and argument list used by the static checker. -/
inductive DirectSourceCall {f : ssa.SsaFunction} (site : Licm.SourcePoint f)
    (callee : ssa.FuncId) (args : alloc.vec.Vec ssa.ValId) : Prop where
  | instruction {dsts : alloc.vec.Vec ssa.ValId} {fail : Option ssa.BlockId} :
      site.block.instrs.val[site.column]? = some (.CallDirect dsts callee args fail) →
      DirectSourceCall site callee args
  | tail :
      site.column = site.block.instrs.val.length →
      site.block.term = .TailCallDirect callee args →
      DirectSourceCall site callee args

theorem InstalledActivation.direct_call_arguments
    {core : ssa.SsaProgram} {facts : opt.facts.Facts} {program : Program}
    {runtime : Runtime World} {state : State World}
    (active : InstalledActivation core facts runtime program state)
    (installed : StableInstalledFacts core facts) {site : Licm.SourcePoint active.fn}
    {callee : ssa.FuncId} {args : alloc.vec.Vec ssa.ValId}
    (atPc : site.pc active.base = state.frame.point.pc)
    (atCall : DirectSourceCall site callee args)
    (inside : callee.val < core.functions.val.length) :
    FactLive core facts callee.val ∧
      (InterfProofs.bmem facts.accepted callee.val = true →
        ParamsOK core callee.val args.val active.table.val facts) := by
  have executable := active.executable_row installed atPc
  have outgoing := active.instruction_calls installed site.atRow executable
  cases atCall with
  | instruction found =>
    obtain ⟨inRow, opcode⟩ := List.getElem?_eq_some_iff.mp found
    refine ⟨.direct active.live active.source site.atRow executable (List.mem_of_getElem? found) inside,
      fun accepted => ?_⟩
    have valid := outgoing.1 site.column inRow _ _ _ _ opcode inside accepted
    simpa only [FactsCheckProofs.valsOf, active.stored, Option.map_some, Option.getD_some] using valid
  | tail _ term =>
    refine ⟨.tail active.live active.source site.atRow executable term inside, fun accepted => ?_⟩
    have valid := outgoing.2 _ _ term inside accepted
    simpa only [FactsCheckProofs.valsOf, active.stored, Option.map_some, Option.getD_some] using valid

/-- The actual direct call binds the checked arguments at the exact linked
callee. For a downgraded callee, the checker permits every argument. -/
theorem InstalledActivation.enter_direct
    {core : ssa.SsaProgram} {facts : opt.facts.Facts} {program : Program} {external : Exports}
    {runtime : Runtime World} {before after : State World} {trace : Trace}
    (active : InstalledActivation core facts runtime program before)
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (notApply : CalleesNotApply runtime core)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (installed : StableInstalledFacts core facts)
    {site : Licm.SourcePoint active.fn} {id : ssa.FuncId} {args : alloc.vec.Vec ssa.ValId}
    {callee : ssa.SsaFunction} {pc : Nat} {mode : CallMode} {term : Term}
    (atPc : site.pc active.base = before.frame.point.pc)
    (call : DirectSourceCall site id args)
    (resolved : (CoreToFullSsa.programLink (funIndex := none) core).callee id = some (callee, pc))
    (argumentsFit : callee.param_types.val.length = args.val.length)
    (compiled : DirectCallCode (CoreToFullSsa.programLink (funIndex := none) core) id before.currentModule
      callee.mod_atom.val pc callee.fun_atom.val args.val.length
      (args.val.map (operand active.code.entry.params.val)) mode term)
    (scopes : ∀ arg ∈ args.val, ReferenceValueInScope active.code arg before.frame.point.pc)
    (taken : execTerm runtime program before term = .next trace after) :
    ∃ next : InstalledActivation core facts runtime program after,
      next.fi.val = id.val ∧ next.fn = callee ∧ next.base = pc ∧ after.stack = directCallStack before mode := by
  have atFunction := direct_callee_table_row resolved
  have inside := (List.getElem?_eq_some_iff.mp atFunction).1
  obtain ⟨calleeCode, resolver, link, placed⟩ := fold_direct_code built indexed resolved
  obtain ⟨table, stored, _⟩ := installed.rows atFunction
  obtain ⟨live, valid⟩ := active.direct_call_arguments installed atPc call inside
  obtain ⟨values, read, _, entered⟩ := compiled.transition built notApply resolved (List.length_map _) taken
  let charged := (before.charge runtime 1).2
  have seeds : ScopedFacts calleeCode table.deref pc
      (State.initial ⟨callee.mod_atom.val, pc⟩ charged.process values).frame.regs := by
    cases accepted : InterfProofs.bmem facts.accepted id.val with
    | true =>
      exact fun {_ _} => ScopedFacts.enter_checked_call active.known scopes read atFunction stored (valid accepted)
    | false =>
      exact fun {_ _} => ScopedFacts.any (installed.downgraded atFunction stored accepted).1
  have valuesFit : values.length = callee.param_types.val.length := by
    have lengths := (List.mapM_eq_some_iff_forall₂.mp read).length_eq
    rw [List.length_map] at lengths
    exact lengths.symm.trans argumentsFit.symm
  have exactFrame := entered_call_frame entered
  subst after
  let fi : Usize := UScalar.ofNatCore id.val (by scalar_tac)
  obtain ⟨next, nextId, nextFn, nextBase, _, _⟩ :=
    installed_activation_entry (runtime := runtime) (fi := fi)
      (stack := directCallStack charged mode) installed atFunction stored live resolver link placed
      (fun shapes => valuesFit.trans (shapes.parameters atFunction calleeCode.entryRead).symm) seeds
  exact ⟨next, congrArg UScalar.val nextId, nextFn, nextBase, by cases mode <;> rfl⟩

private theorem InstalledActivation.checked_term
    {core : ssa.SsaProgram} {facts : opt.facts.Facts} {program : Program}
    {runtime : Runtime World} {state : State World}
    (active : InstalledActivation core facts runtime program state)
    (installed : StableInstalledFacts core facts)
    {site : Licm.SourcePoint active.fn} (atPc : site.pc active.base = state.frame.point.pc)
    (accepted : InterfProofs.bmem facts.accepted active.fi.val = true) :
    FactsCheckProofs.TermOK core active.fi.val site.block.term facts := by
  cases active.checked with
  | accepted check _ =>
    exact (check.blocks site.atRow (active.executable_row installed atPc)).2.2
  | downgraded rejected _ =>
    simp only [accepted] at rejected
    cases rejected

theorem InstalledActivation.direct_tail_contract
    {core : ssa.SsaProgram} {facts : opt.facts.Facts} {program : Program}
    {runtime : Runtime World} {state : State World}
    (active : InstalledActivation core facts runtime program state)
    (installed : StableInstalledFacts core facts)
    {site : Licm.SourcePoint active.fn} {args : alloc.vec.Vec ssa.ValId} {callee : ssa.FuncId}
    (atPc : site.pc active.base = state.frame.point.pc)
    (direct : site.block.term = .TailCallDirect callee args)
    (inside : callee.val < core.functions.val.length)
    {values : List FullVal} (returned : ReturnedFacts facts callee.val values) :
    ReturnedFacts facts active.fi.val values := by
  cases accepted : InterfProofs.bmem facts.accepted active.fi.val with
  | false =>
    exact fun {_ _} => ReturnedFacts.any (installed.downgraded active.source active.stored accepted).2.1
  | true =>
    have checked := active.checked_term installed atPc accepted
    rw [direct] at checked
    exact fun {_ _} => ReturnedFacts.tail_direct (fun {_ _} => returned) checked inside

theorem InstalledActivation.dynamic_tail_contract
    {core : ssa.SsaProgram} {facts : opt.facts.Facts} {program : Program}
    {runtime : Runtime World} {state : State World}
    (active : InstalledActivation core facts runtime program state)
    (installed : StableInstalledFacts core facts)
    {site : Licm.SourcePoint active.fn} (atPc : site.pc active.base = state.frame.point.pc)
    (dynamic : DynamicTailCall site.block.term) {values : List FullVal} :
    ReturnedFacts facts active.fi.val values := by
  cases accepted : InterfProofs.bmem facts.accepted active.fi.val with
  | false =>
    exact fun {_ _} => ReturnedFacts.any (installed.downgraded active.source active.stored accepted).2.1
  | true =>
    have checked := active.checked_term installed atPc accepted
    have unrestricted : ∀ fact ∈ FactsCheckProofs.retsOf facts active.fi.val, fact = .Any := by
      generalize site.block.term = source at dynamic checked
      cases dynamic <;> exact checked
    exact fun {_ _} => ReturnedFacts.any unrestricted

end BeamcProofs.Opt.FullPassSound.Fold
