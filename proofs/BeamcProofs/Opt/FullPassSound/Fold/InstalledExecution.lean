import BeamcProofs.Opt.FullPassSound.Fold.InstalledCallSites
import BeamcProofs.Opt.FullPassSound.Fold.InstalledStack

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn

structure InstalledExecution (core : ssa.SsaProgram) (facts : opt.facts.Facts)
    (runtime : Runtime World) (program : Program) (state : State World) where
  active : InstalledActivation core facts runtime program state
  callers : InstalledStack core facts runtime program active.fi.val state.stack

variable {core : ssa.SsaProgram} {facts : opt.facts.Facts} {program : Program}
  {runtime : Runtime World}

structure InstalledReplayChecks {state : State World}
    (active : InstalledActivation core facts runtime program state) : Prop where
  verified : ssa.verify.verify_code active.fn = ok 0#u8
  fits : instructionCount active.fn.blocks.val < 2 ^ 32
  rows : active.fn.blocks.val.length ≤ 2 ^ 32
  edgesFit : ∀ graph, ssa.verify.build_segments active.fn = ok graph → graph.slist.val.length < 2 ^ 32
  transfers : ReferenceTransferInput active.code runtime active.fi core
  builtins : BifDestinationFacts active.code runtime active.fi
  /-- No linked callee is `erlang:apply/2,3` to the runtime (in the certified build a program's
  `erlang:apply/2,3` export is shadowed, #1649), so a cross-module import of a program function
  enters it directly. -/
  calleesNotApply : CalleesNotApply runtime core
  float : ∀ {row column : Nat} {block : ssa.SsaBlock} {dsts args fail},
    active.fn.blocks.val[row]? = some block →
    block.instrs.val[column]? = some (.Prim dsts (.TypeTest .Float) args fail) →
    FloatTestOperandIsBoxed active.code runtime row column args active.table

theorem InstalledExecution.root {call : ExportedCall} {process : Process World}
    {point : Point} {external : Exports}
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (closed : FoldExternalEntries core external)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (installed : StableInstalledFacts core facts)
    (entered : call.entry program = some point) :
    Nonempty (InstalledExecution core facts runtime program (State.initial point process call.args)) := by
  obtain ⟨active⟩ := installed_activation_root built closed indexed installed entered
  exact ⟨⟨active, .empty⟩⟩

theorem InstalledExecution.local_step {before after : State World} {trace : Trace} {external : Exports}
    (execution : InstalledExecution core facts runtime program before)
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (checks : InstalledReplayChecks execution.active)
    (reached : ProgramReachable runtime program before)
    (takes : ssaLocalStep runtime program before = .next trace after) :
    Nonempty (InstalledExecution core facts runtime program after) := by
  obtain ⟨continued, sameId, _, _⟩ := execution.active.local_step built checks.verified checks.fits
    checks.rows checks.edgesFit checks.transfers checks.builtins checks.float reached takes
  exact ⟨⟨continued, by
    rw [sameId, ← (scopedStep_next.mp takes).2.2.1]
    exact execution.callers⟩⟩

theorem InstalledExecution.returned {before after : State World} {trace : Trace}
    (execution : InstalledExecution core facts runtime program before)
    (installed : StableInstalledFacts core facts) (checks : InstalledReplayChecks execution.active)
    {term : Term} {operands : List Operand} {values : List FullVal}
    (read : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control term))
    (shape : term = .retMany operands ∨ ∃ operand, term = .ret operand ∧ operands = [operand])
    (reads : operands.mapM (Operand.read before.frame.regs) = some values)
    (takes : returnValues before values = .next trace after)
    (reached : ProgramReachable runtime program after) :
    Nonempty (InstalledExecution core facts runtime program after) := by
  have proved : ReturnedFacts facts execution.active.fi.val values := fun {_ _} =>
    execution.active.observed_return installed checks.verified checks.fits checks.rows checks.edgesFit
      read shape reads
  obtain ⟨active, callers⟩ := execution.callers.return_values takes reached proved
  exact ⟨⟨active, callers⟩⟩

private theorem DirectCallCode.not_builtin
    {external : Exports} {id : ssa.FuncId} {f : ssa.SsaFunction} {pc caller functionName arity : Nat}
    {operands : List Operand} {mode : CallMode} {term : Term}
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (resolved : (CoreToFullSsa.programLink (funIndex := none) core).callee id = some (f, pc))
    (width : operands.length = arity)
    (call : DirectCallCode (CoreToFullSsa.programLink (funIndex := none) core) id caller f.mod_atom.val pc
      functionName arity operands mode term) : NoBuiltinImport runtime program term := by
  intro m n concrete callMode termAt _
  subst term
  obtain ⟨sameModule, _, sameOperands, _, declared⟩ := call
  subst m
  rw [sameOperands, width, direct_callee_export built resolved declared]
  intro impossible
  cases impossible

/-- A direct saving call uses the checked source argument row, starts the
actual linked function, and records the checked caller's return rule. -/
theorem InstalledExecution.direct_instruction
    {external : Exports} {before after : State World} {trace : Trace}
    (execution : InstalledExecution core facts runtime program before)
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (installed : StableInstalledFacts core facts) (checks : InstalledReplayChecks execution.active)
    {site : Licm.SourcePoint execution.active.fn} {dsts args : alloc.vec.Vec ssa.ValId}
    {callee : ssa.FuncId} {failure : Option ssa.BlockId} {term : Term}
    (atPc : site.pc execution.active.base = before.frame.point.pc)
    (atCall : site.block.instrs.val[site.column]? = some (.CallDirect dsts callee args failure))
    (compiled : CoreToFullSsa.instr execution.active.fn execution.active.base
      execution.active.code.entry.params.val (.CallDirect dsts callee args failure)
      execution.active.code.link = some (.control term))
    (reached : ProgramReachable runtime program before)
    (read : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control term))
    (takes : execTerm runtime program before term = .next trace after) :
    Nonempty (InstalledExecution core facts runtime program after) := by
  let active := execution.active
  have link := compiled
  rw [active.codeLink] at link
  obtain ⟨fn, pc, atFn, width, shape⟩ := checked_direct_instruction_code link
  have moduleAt : before.currentModule = active.fn.mod_atom.val := active.history.run.functionRun.inModule
  have scopes : ∀ id ∈ args.val, ReferenceValueInScope active.code id before.frame.point.pc := by
    intro id member
    rw [← atPc]
    apply active.code.instruction_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify checks.verified) checks.fits checks.edgesFit site.atRow atCall compiled
    change CoreToFullSsa.operand active.code.entry.params.val id ∈ controlOperands term
    rw [shape.operands]
    exact List.mem_map_of_mem member
  rw [← moduleAt] at shape
  obtain ⟨calleeFrame, sameId, _, _, stack⟩ :=
    active.enter_direct built checks.calleesNotApply indexed installed atPc (.instruction atCall) atFn width shape scopes takes
  have saved := execution.callers.save_direct active checks.verified checks.fits checks.rows checks.edgesFit
    reached atPc atCall read shape.mode (shape.not_builtin built atFn (List.length_map _))
  exact ⟨⟨calleeFrame, by rw [sameId, stack]; exact saved⟩⟩

theorem InstalledExecution.direct_tail
    {external : Exports} {before after : State World} {trace : Trace}
    (execution : InstalledExecution core facts runtime program before)
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (installed : StableInstalledFacts core facts) (checks : InstalledReplayChecks execution.active)
    {site : Licm.SourcePoint execution.active.fn} {args : alloc.vec.Vec ssa.ValId}
    {callee : ssa.FuncId} {term : Term}
    (atPc : site.pc execution.active.base = before.frame.point.pc)
    (atEnd : site.column = site.block.instrs.val.length)
    (atCall : site.block.term = .TailCallDirect callee args)
    (compiled : CoreToFullSsa.term execution.active.fn execution.active.base
      execution.active.code.entry.params.val execution.active.code.resolve site.block.term
      execution.active.code.link = some term)
    (takes : execTerm runtime program before term = .next trace after) :
    Nonempty (InstalledExecution core facts runtime program after) := by
  let active := execution.active
  have link := compiled
  rw [active.codeLink, active.codeResolve, atCall] at link
  obtain ⟨fn, pc, atFn, width, shape⟩ := checked_direct_tail_code link
  have moduleAt : before.currentModule = active.fn.mod_atom.val := active.history.run.functionRun.inModule
  have scopes : ∀ id ∈ args.val, ReferenceValueInScope active.code id before.frame.point.pc := by
    intro id member
    rw [← atPc, Licm.SourcePoint.pc, atEnd]
    apply active.code.terminator_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify checks.verified) checks.fits checks.edgesFit site.atRow compiled
    rw [shape.operands]
    exact List.mem_map_of_mem member
  rw [← moduleAt] at shape
  obtain ⟨calleeFrame, sameId, _, _, stack⟩ :=
    active.enter_direct built checks.calleesNotApply indexed installed atPc (.tail atEnd atCall) atFn width shape scopes takes
  have inside := (List.getElem?_eq_some_iff.mp (direct_callee_table_row atFn)).1
  have pending := execution.callers.tail (callee := callee.val)
    (fun {_} result {_ _} => active.direct_tail_contract installed atPc atCall inside result)
  exact ⟨⟨calleeFrame, by rw [sameId, stack]; exact pending⟩⟩

private theorem saving_call_frame {before : State World} {mode : CallMode} {destinations : List Nat}
    (slots : callDestinations mode = some destinations) :
    ∃ saved, directCallStack before mode = saved :: before.stack ∧
      saved.frame = before.advance.frame ∧ saved.workerDsts.getD [saved.dst] = destinations := by
  cases mode
  case tail => cases slots
  all_goals cases Option.some.inj slots
  all_goals exact ⟨_, rfl, rfl, rfl⟩

theorem InstalledExecution.save_dynamic {before after : State World}
    (execution : InstalledExecution core facts runtime program before)
    (checks : InstalledReplayChecks execution.active)
    (entered : InstalledActivation core facts runtime program after)
    {term : Term} {mode : CallMode} {destinations : List Nat} {opcode : ssa.SsaInstr}
    {site : Licm.SourcePoint execution.active.fn}
    (reached : ProgramReachable runtime program before)
    (atPc : site.pc execution.active.base = before.frame.point.pc)
    (atCall : site.block.instrs.val[site.column]? = some opcode)
    (dynamic : ∀ dsts callee args fail, opcode ≠ .CallDirect dsts callee args fail)
    (read : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control term))
    (modeAt : controlCallMode term = some mode)
    (slots : callDestinations mode = some destinations)
    (notBuiltin : NoBuiltinImport runtime program term)
    (stack : after.stack = directCallStack before mode) :
    Nonempty (InstalledExecution core facts runtime program after) := by
  obtain ⟨saved, pushed, frame, writes⟩ := saving_call_frame (before := before) slots
  have pending := execution.callers.save_non_direct (callee := entered.fi.val) execution.active
    checks.verified checks.fits checks.rows checks.edgesFit checks.transfers checks.builtins
    (fun eq => checks.float site.atRow (eq ▸ atCall)) reached atPc atCall dynamic read modeAt
    notBuiltin frame (writes.symm ▸ slots)
  exact ⟨⟨entered, by rw [stack, pushed]; exact pending⟩⟩

theorem InstalledExecution.dynamic_tail
    {before after : State World}
    (execution : InstalledExecution core facts runtime program before)
    (installed : StableInstalledFacts core facts)
    (entered : InstalledActivation core facts runtime program after)
    {site : Licm.SourcePoint execution.active.fn}
    (atPc : site.pc execution.active.base = before.frame.point.pc)
    (dynamic : DynamicTailCall site.block.term)
    (stack : after.stack = before.stack) :
    Nonempty (InstalledExecution core facts runtime program after) := by
  have pending := execution.callers.tail (callee := entered.fi.val)
    (fun {_} _ {_ _} => execution.active.dynamic_tail_contract installed atPc dynamic)
  exact ⟨⟨entered, by rw [stack]; exact pending⟩⟩

theorem InstalledExecution.inline_builtin {before : State World}
    (execution : InstalledExecution core facts runtime program before)
    (checks : InstalledReplayChecks execution.active)
    {site : Licm.SourcePoint execution.active.fn} {opcode : ssa.SsaInstr} {term : Term}
    {mode : CallMode} {dst : Nat} {value : FullVal} {process : Process World}
    (reached : ProgramReachable runtime program before)
    (atPc : site.pc execution.active.base = before.frame.point.pc)
    (atCall : site.block.instrs.val[site.column]? = some opcode)
    (dynamic : ∀ dsts callee args fail, opcode ≠ .CallDirect dsts callee args fail)
    (read : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control term))
    (modeAt : controlCallMode term = some mode)
    (slotAt : inlineReturnSlot mode = some dst)
    (advanced : ∃ trace, step runtime program before =
      .next trace ({ before with process }.advance.withRegs (before.frame.regs.write dst value))) :
    Nonempty (InstalledExecution core facts runtime program
      ({ before with process }.advance.withRegs (before.frame.regs.write dst value))) := by
  obtain ⟨resumed, sameId, _, _⟩ := execution.active.write_builtin_result
    checks.verified checks.fits checks.rows checks.edgesFit checks.transfers checks.builtins
    (fun eq => checks.float site.atRow (eq ▸ atCall)) reached atPc atCall dynamic read modeAt slotAt advanced
  exact ⟨⟨resumed, by rw [sameId]; exact execution.callers⟩⟩

theorem InstalledExecution.inline_tail {before returning after : State World} {trace : Trace}
    (execution : InstalledExecution core facts runtime program before)
    (installed : StableInstalledFacts core facts)
    {site : Licm.SourcePoint execution.active.fn} {values : List FullVal}
    (atPc : site.pc execution.active.base = before.frame.point.pc)
    (dynamic : DynamicTailCall site.block.term)
    (stack : returning.stack = before.stack)
    (reached : ProgramReachable runtime program after)
    (returns : returnValues returning values = .next trace after) :
    Nonempty (InstalledExecution core facts runtime program after) := by
  have pending : InstalledStack core facts runtime program execution.active.fi.val returning.stack :=
    stack.symm ▸ execution.callers
  obtain ⟨resumed, callers⟩ := pending.return_values returns reached
    (fun {_ _} => execution.active.dynamic_tail_contract installed atPc dynamic)
  exact ⟨⟨resumed, callers⟩⟩

end BeamcProofs.Opt.FullPassSound.Fold
