import BeamcProofs.Opt.FullPassSound.Fold.CheckedCallEntry
import BeamcProofs.Opt.FullPassSound.Fold.CheckedFactHistory
import BeamcProofs.Opt.FullPassSound.Fold.CheckedPrimitiveCommit
import BeamcProofs.Opt.FullPassSound.Gvn.CallAgreement

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn

/-- No linked callee of the program is `erlang:apply/2,3` to the runtime (which unwraps that
name before the export table): a cross-module import of a program function is entered directly.
In the certified build a program's `erlang:apply/2,3` export is shadowed (#1649:
`source_export_not_apply`, `core_exports_not_shadowed`). -/
def CalleesNotApply (runtime : Runtime World) (core : ssa.SsaProgram) : Prop :=
  ∀ m n k id, (CoreToFullSsa.programLink (funIndex := none) core).exportId m n k = some id → runtime.isApply m n k = false

/-- A program whose exports all have arity other than 2 and 3 has no apply callee, for every
runtime. -/
theorem CalleesNotApply.of_arity {core : ssa.SsaProgram}
    (off : ∀ e ∈ core.exports.val, e.2.2.1.val ≠ 2 ∧ e.2.2.1.val ≠ 3) (runtime : Runtime World) :
    CalleesNotApply runtime core := by
  intro m n k id found
  rw [CoreToFullSsa.programLink_exportId] at found
  obtain ⟨e, member, hit⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨two, three⟩ := off e member
  by_cases hm : e.1.val = m ∧ e.2.1.val = n ∧ e.2.2.1.val = k
  · obtain ⟨_, _, rfl⟩ := hm
    unfold Runtime.isApply
    simp [two, three]
  · simp [hm] at hit

/-- A successful linked direct call enters the exact production callee.
The reference step charges reductions and reads the original operands,
including worker calls and cross-module imports. -/
theorem DirectCallCode.transition {core : ssa.SsaProgram} {id : ssa.FuncId}
    {callee : ssa.SsaFunction} {pc argc : Nat} {operands : List Operand}
    {external : Exports} {program : Program} {runtime : Runtime World}
    {before after : State World} {actual : Term} {mode : CallMode} {trace : Trace}
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (notApply : CalleesNotApply runtime core)
    (found : (CoreToFullSsa.programLink (funIndex := none) core).callee id = some (callee, pc))
    (count : operands.length = argc)
    (call : DirectCallCode (CoreToFullSsa.programLink (funIndex := none) core) id before.currentModule
      callee.mod_atom.val pc callee.fun_atom.val argc operands mode actual)
    (stepAt : execTerm runtime program before actual = .next trace after) :
    ∃ args, operands.mapM (Operand.read before.frame.regs) = some args ∧
      trace = (before.charge runtime 1).1 ∧
      enterCall (before.charge runtime 1).2 ⟨callee.mod_atom.val, pc⟩ args mode = .next [] after := by
  have decode {args : List FullVal}
      (entered : (enterCall (before.charge runtime 1).2 ⟨callee.mod_atom.val, pc⟩ args mode).prepend
        (before.charge runtime 1).1 = .next trace after) :
      trace = (before.charge runtime 1).1 ∧
        enterCall (before.charge runtime 1).2 ⟨callee.mod_atom.val, pc⟩ args mode = .next [] after := by
    cases mode <;>
      simp only [enterCall, TracedStep.prepend, List.append_nil, TracedStep.next.injEq] at entered ⊢
    all_goals exact ⟨entered.1.symm, trivial, entered.2⟩
  have chargedModule : (before.charge runtime 1).2.currentModule = before.currentModule := rfl
  cases actual <;> try contradiction
  case callDirect destination args mode' =>
    obtain ⟨inModule, rfl, rfl, rfl⟩ := call
    cases read : args.mapM (Operand.read before.frame.regs) with
    | none => simp [execTerm, read] at stepAt
    | some values =>
      simp only [execTerm, read, callLocal, chargedModule, ← inModule] at stepAt
      exact ⟨values, rfl, decode stepAt⟩
  case callWorker destination params args mode' =>
    obtain ⟨inModule, rfl, rfl, rfl⟩ := call
    cases read : args.mapM (Operand.read before.frame.regs) with
    | none => simp [execTerm, read] at stepAt
    | some values =>
      simp only [execTerm, read] at stepAt
      split at stepAt
      · simp only [callLocal, chargedModule, ← inModule] at stepAt
        exact ⟨values, rfl, decode stepAt⟩
      · cases stepAt
  case callImport m n args mode' =>
    obtain ⟨rfl, rfl, rfl, rfl, declared⟩ := call
    cases read : args.mapM (Operand.read before.frame.regs) with
    | none => simp [execTerm, read] at stepAt
    | some values =>
      have width := (List.mapM_eq_some_iff_forall₂.mp read).length_eq
      have bound := direct_callee_export built found declared
      have notApply' : runtime.isApply callee.mod_atom.val callee.fun_atom.val values.length = false := by
        rw [← width, count]
        exact notApply _ _ _ _ declared
      simp only [execTerm, read, callExt, invokeExport_of_not_apply _ _ _ _ _ notApply',
        invokeResolved, ← width, count, bound] at stepAt
      exact ⟨values, rfl, decode stepAt⟩

theorem DirectCallCode.operands
    {link : CoreToFullSsa.Link} {id : ssa.FuncId}
    {caller callee pc funAtom argc : Nat} {expected : List Operand}
    {mode : CallMode} {actual : Term}
    (call : DirectCallCode link id caller callee pc funAtom argc expected mode actual) :
    controlOperands actual = expected := by
  cases actual <;> try contradiction
  case callDirect => exact call.2.2.1
  case callWorker => exact call.2.2.1
  case callImport => exact call.2.2.1

def directCallStack (before : State World) : CallMode → List Continuation
  | .keep dst => ⟨before.advance.frame, dst, none, none⟩ :: before.stack
  | .keepMany dsts => ⟨before.advance.frame, 0, some dsts, none⟩ :: before.stack
  | .tail => before.stack

/-- Recover the argument tuple from the successful reference step, then
establish the checked facts in the actual callee frame. -/
theorem ScopedFacts.enter_direct_transition
    {core : ssa.SsaProgram} {facts : opt.facts.Facts} {external : Exports}
    {program : Program} {caller callee : ssa.SsaFunction} {base pc : Nat} {id : ssa.FuncId}
    {callerCode : ReferenceFunctionCode program caller base}
    {calleeCode : ReferenceFunctionCode program callee pc}
    {runtime : Runtime World} {before after : State World} {actual : Term} {mode : CallMode} {trace : Trace}
    {callerFacts calleeFacts : alloc.vec.Vec witness.ValFact} {arguments : List ssa.ValId}
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (notApply : CalleesNotApply runtime core)
    (found : (CoreToFullSsa.programLink (funIndex := none) core).callee id = some (callee, pc))
    (call : DirectCallCode (CoreToFullSsa.programLink (funIndex := none) core) id before.currentModule
      callee.mod_atom.val pc callee.fun_atom.val arguments.length
      (arguments.map (CoreToFullSsa.operand callerCode.entry.params.val)) mode actual)
    (stepAt : execTerm runtime program before actual = .next trace after)
    (known : ScopedFacts callerCode callerFacts.deref before.frame.point.pc before.frame.regs)
    (scopes : ∀ id ∈ arguments, ReferenceValueInScope callerCode id before.frame.point.pc)
    (tableAt : facts.vals.val[id.val]? = some calleeFacts)
    (checked : FactsCheckProofs.ParamsOK core id.val arguments callerFacts.val facts) :
    after.frame.point = ⟨callee.mod_atom.val, pc⟩ ∧
      after.stack = directCallStack before mode ∧
      ScopedFacts calleeCode calleeFacts.deref after.frame.point.pc after.frame.regs := by
  obtain ⟨args, read, _, entered⟩ := call.transition built notApply found (List.length_map _) stepAt
  have initial : ScopedFacts calleeCode calleeFacts.deref pc
      (State.initial ⟨callee.mod_atom.val, pc⟩ (before.charge runtime 1).2.process args).frame.regs :=
    known.enter_checked_call (calleeCode := calleeCode)
    scopes read (direct_callee_table_row found) tableAt checked
  cases mode
  all_goals
    obtain ⟨_, rfl⟩ := TracedStep.next.inj entered
    exact ⟨rfl, rfl, fun {_ _} scope read => initial scope read⟩

/-- A checked direct call starts the callee fact invariant at the frame
created by an actual machine step. -/
theorem CheckedActivation.enter_direct_instruction
    {core : ssa.SsaProgram} {facts : opt.facts.Facts} {fi : Nat} {external : Exports}
    {program : Program} {caller callee : ssa.SsaFunction} {base pc : Nat} {id : ssa.FuncId}
    {callerCode : ReferenceFunctionCode program caller base}
    {calleeCode : ReferenceFunctionCode program callee pc}
    {runtime : Runtime World} {before after : State World} {trace : Trace}
    {callerFacts calleeFacts : alloc.vec.Vec witness.ValFact} {defs : Slice opt.cfg.DefSite}
    {destinations arguments : alloc.vec.Vec ssa.ValId} {failure : Option ssa.BlockId}
    (active : CheckedActivation callerCode callerFacts.deref defs before)
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (notApply : CalleesNotApply runtime core)
    (link : callerCode.link = CoreToFullSsa.programLink (funIndex := none) core)
    (found : (CoreToFullSsa.programLink (funIndex := none) core).callee id = some (callee, pc))
    (inModule : before.currentModule = caller.mod_atom.val)
    (verified : ssa.verify.verify_code caller = ok 0#u8)
    (codeFit : instructionCount caller.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments caller = ok graph → graph.slist.val.length < 2 ^ 32)
    (atCall : active.point.block.instrs.val[active.point.column]? =
      some (.CallDirect destinations id arguments failure))
    (taken : step runtime program before = .next trace after)
    (callerTable : facts.vals.val[fi]? = some callerFacts)
    (calleeTable : facts.vals.val[id.val]? = some calleeFacts)
    (validated : FactsCheckProofs.InstrOK core fi (.CallDirect destinations id arguments failure) facts)
    (accepted : InterfProofs.bmem facts.accepted id.val = true) :
    after.frame.point = ⟨callee.mod_atom.val, pc⟩ ∧
      after.stack = ⟨before.advance.frame, 0, some (destinations.val.map
        (CoreToFullSsa.slot callerCode.entry.params.val)), none⟩ :: before.stack ∧
      ScopedFacts calleeCode calleeFacts.deref after.frame.point.pc after.frame.regs := by
  obtain ⟨block, read, compiled⟩ := callerCode.instruction_at active.point.atRow atCall
  have control : ∃ actual, block = .control actual := by
    cases failure with
    | none =>
      obtain ⟨actual, _, equal⟩ := Option.map_eq_some_iff.mp compiled
      exact ⟨actual, equal.symm⟩
    | some _ => cases compiled
  obtain ⟨actual, rfl⟩ := control
  have scope : ∀ arg ∈ arguments.val, ReferenceValueInScope callerCode arg before.frame.point.pc := by
    intro arg used
    have decoded := compiled
    rw [link] at decoded
    obtain ⟨_, _, _, _, call⟩ := checked_direct_instruction_code decoded
    have member : CoreToFullSsa.operand callerCode.entry.params.val arg ∈ controlOperands actual := by
      rw [call.operands]
      exact List.mem_map_of_mem used
    rw [← active.pc]
    exact callerCode.instruction_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit edgesFit active.point.atRow atCall compiled member
  have takenTerm : execTerm runtime program before actual = .next trace after := by
    have actualAt :
        (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control actual) := by
      rw [inModule, ← active.pc]
      exact read
    simpa only [step, actualAt, exec] using taken
  rw [link] at compiled
  obtain ⟨g, entry, calleeAt, _, call⟩ := checked_direct_instruction_code compiled
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (calleeAt.symm.trans found))
  rw [← inModule] at call
  obtain ⟨_, actualTable, _, _, _, tableAt, _, _, _, calls⟩ := validated
  cases Option.some.inj (tableAt.symm.trans callerTable)
  have params := calls destinations id arguments failure rfl
    (List.getElem?_eq_some_iff.mp (direct_callee_table_row found)).1 accepted
  exact ScopedFacts.enter_direct_transition built notApply found call takenTerm (fun {_ _} => active.known) scope calleeTable params

theorem DirectCallCode.mode
    {link : CoreToFullSsa.Link} {id : ssa.FuncId}
    {caller callee pc funAtom argc : Nat} {operands : List Operand}
    {mode : CallMode} {actual : Term}
    (call : DirectCallCode link id caller callee pc funAtom argc operands mode actual) :
    controlCallMode actual = some mode := by
  cases actual <;> try contradiction
  case callDirect => exact congrArg some call.2.2.2
  case callWorker => exact congrArg some call.2.2.2
  case callImport => exact congrArg some call.2.2.2.1

/-- A saved checked activation resumes from its actual frame. The
return tuple is validated against the callee contract before its values
are written back into the checked caller. -/
theorem CheckedFactTable.resume_direct_return
    {core : ssa.SsaProgram} {facts : opt.facts.Facts} {fi : Usize}
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base}
    {runtime : Runtime World} {before after returning : State World} {trace : Trace}
    {table : alloc.vec.Vec witness.ValFact} {defs : alloc.vec.Vec opt.cfg.DefSite}
    {destinations arguments : alloc.vec.Vec ssa.ValId} {id : ssa.FuncId} {failure : Option ssa.BlockId}
    {actual : Term} {results : List FullVal} {process : Process World} {args : List FullVal}
    (checked : CheckedFactTable core facts fi f table defs)
    (active : CheckedActivation code table.deref defs.deref before)
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (rows : f.blocks.val.length ≤ 2 ^ 32)
    (codeFit : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (atCall : active.point.block.instrs.val[active.point.column]? =
      some (.CallDirect destinations id arguments failure))
    (loaded : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control actual))
    (modeAt : controlCallMode actual =
      some (.keepMany (destinations.val.map (CoreToFullSsa.slot code.entry.params.val))))
    (history : ReachableReferenceRun code.cfg runtime program process args before.stack before)
    (stack : returning.stack = ⟨before.advance.frame, 0, some (destinations.val.map
      (CoreToFullSsa.slot code.entry.params.val)), none⟩ :: before.stack)
    (returned : returnValues returning results = .next trace after)
    (proved : ReturnedFacts facts id.val results) :
    Nonempty (CheckedActivation code table.deref defs.deref after) := by
  let writes := destinations.val.map (CoreToFullSsa.slot code.entry.params.val)
  have continues := call_continuation modeAt rfl before.frame.point.pc
  have nextPc : after.frame.point.pc = before.frame.point.pc + 1 :=
    congrArg Point.pc (returnValues_register_effect _ _ stack returned).1
  have now : before.currentModule = f.mod_atom.val := history.run.functionRun.inModule
  have edge : code.cfg.edge before.frame.point.pc after.frame.point.pc writes := by
    change (after.frame.point.pc, writes) ∈
      (FunctionCfg.ofProgram program f.mod_atom.val base (base + code.compiled.size) []).successors
        before.frame.point.pc
    rw [now] at loaded
    simpa only [FunctionCfg.ofProgram, loaded, nextPc] using continues
  have transfer : ReferenceTransfer runtime program before after writes :=
    .controlStep loaded (call_mode_nonlocal modeAt) (.resumed stack rfl returned)
  refine active.move verified rows codeFit edgesFit checked.definitions checked.functionAt checked.tableAt
    checked.accepted checked.walked checked.block history.run edge transfer ?_
  intro opcode opcodeAt validated _ id' value scope read
  cases Option.some.inj (opcodeAt.symm.trans atCall)
  exact ScopedFacts.resume_checked_direct rows atCall active.pc.symm
    (checked_destinations_unique verified codeFit active.point.atRow atCall)
    edge rfl rfl stack returned active.known
    (LocalDefinitionFacts.of_instr_ok validated checked.functionAt checked.tableAt checked.accepted)
    proved scope read

private theorem CheckedFactTable.active_term {core : ssa.SsaProgram} {facts : opt.facts.Facts} {fi : Usize}
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {state : State World}
    {table : alloc.vec.Vec witness.ValFact} {defs : alloc.vec.Vec opt.cfg.DefSite}
    (checked : CheckedFactTable core facts fi f table defs)
    (active : CheckedActivation code table.deref defs.deref state) :
    FactsCheckProofs.TermOK core fi.val active.point.block.term facts := by
  have root : f.blocks.val[0]? = some code.entry := by
    simpa only [List.head?_eq_getElem?] using code.entryRead
  have seen := checked.walked.covers (List.getElem?_eq_some_iff.mp root).1 active.executable
  exact (checked.block active.point.atRow seen).2.2

/-- The result tuple certified by the checker is precisely the tuple passed
to the reference return transition. -/
theorem CheckedFactTable.returned_by_step
    {core : ssa.SsaProgram} {facts : opt.facts.Facts} {fi : Usize}
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {runtime : Runtime World}
    {before after : State World} {trace : Trace}
    {table : alloc.vec.Vec witness.ValFact} {defs : alloc.vec.Vec opt.cfg.DefSite}
    {outputs : alloc.vec.Vec ssa.ValId}
    (checked : CheckedFactTable core facts fi f table defs)
    (active : CheckedActivation code table.deref defs.deref before)
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (codeFit : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (inModule : before.currentModule = f.mod_atom.val)
    (atEnd : active.point.column = active.point.block.instrs.val.length)
    (term : active.point.block.term = .Return outputs)
    (taken : step runtime program before = .next trace after) :
    ∃ results, returnValues before results = .next trace after ∧ ReturnedFacts facts fi.val results := by
  have pc : before.frame.point.pc = CoreToFullSsa.blockPc f base active.point.row.val +
      active.point.block.instrs.val.length := by rw [← active.pc, Licm.SourcePoint.pc, atEnd]
  obtain ⟨actual, loaded, translated⟩ := code.terminator_at active.point.atRow
  rw [term] at translated
  cases Option.some.inj translated
  simp only [step, inModule, pc, loaded, exec] at taken
  let operands := outputs.val.map (CoreToFullSsa.operand code.entry.params.val)
  change (match operands.mapM (Operand.read before.frame.regs) with
    | some results => returnValues before results
    | none => .stuck) = .next trace after at taken
  cases reads : operands.mapM (Operand.read before.frame.regs) with
  | none => rw [reads] at taken; cases taken
  | some results =>
    simp only [reads] at taken
    exact ⟨results, taken, ScopedFacts.return_values verified codeFit edgesFit active.point.atRow pc term
      checked.tableAt active.known (checked.active_term active) reads⟩

/-- A direct tail call establishes the target activation's entry facts and
transports its return contract to the caller that it replaces. -/
theorem CheckedFactTable.enter_direct_tail
    {core : ssa.SsaProgram} {facts : opt.facts.Facts} {fi : Usize} {external : Exports}
    {program : Program} {f callee : ssa.SsaFunction} {base pc : Nat} {id : ssa.FuncId}
    {code : ReferenceFunctionCode program f base} {calleeCode : ReferenceFunctionCode program callee pc}
    {runtime : Runtime World} {before after : State World} {trace : Trace}
    {table calleeFacts : alloc.vec.Vec witness.ValFact} {defs : alloc.vec.Vec opt.cfg.DefSite}
    {arguments : alloc.vec.Vec ssa.ValId}
    (checked : CheckedFactTable core facts fi f table defs)
    (active : CheckedActivation code table.deref defs.deref before)
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (notApply : CalleesNotApply runtime core)
    (link : code.link = CoreToFullSsa.programLink (funIndex := none) core) (resolve : code.resolve = fun _ => none)
    (found : (CoreToFullSsa.programLink (funIndex := none) core).callee id = some (callee, pc))
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (codeFit : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (inModule : before.currentModule = f.mod_atom.val)
    (atEnd : active.point.column = active.point.block.instrs.val.length)
    (term : active.point.block.term = .TailCallDirect id arguments)
    (taken : step runtime program before = .next trace after)
    (calleeTable : facts.vals.val[id.val]? = some calleeFacts)
    (accepted : InterfProofs.bmem facts.accepted id.val = true) :
    after.frame.point = ⟨callee.mod_atom.val, pc⟩ ∧ after.stack = before.stack ∧
      ScopedFacts calleeCode calleeFacts.deref after.frame.point.pc after.frame.regs ∧
      ∀ {values}, ReturnedFacts facts id.val values → ReturnedFacts facts fi.val values := by
  have beforePc : before.frame.point.pc = CoreToFullSsa.blockPc f base active.point.row.val +
      active.point.block.instrs.val.length := by rw [← active.pc, Licm.SourcePoint.pc, atEnd]
  obtain ⟨actual, loaded, translated⟩ := code.terminator_at active.point.atRow
  have callCode := translated
  rw [term, resolve, link] at callCode
  obtain ⟨_, _, calleeAt, _, call⟩ := checked_direct_tail_code callCode
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (calleeAt.symm.trans found))
  have scopes : ∀ arg ∈ arguments.val, ReferenceValueInScope code arg before.frame.point.pc := by
    intro arg used
    rw [beforePc]
    apply code.terminator_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit edgesFit active.point.atRow translated
    rw [call.operands]
    exact List.mem_map_of_mem used
  have followed : execTerm runtime program before actual = .next trace after := by
    simpa only [step, inModule, beforePc, loaded, exec] using taken
  have wellTyped := checked.active_term active
  rw [term] at wellTyped
  have inside := (List.getElem?_eq_some_iff.mp (direct_callee_table_row found)).1
  have params := (wellTyped inside).1 accepted
  rw [FactsCheckProofs.valsOf, checked.tableAt, Option.map_some, Option.getD_some] at params
  rw [← inModule] at call
  obtain ⟨point, stack, holds⟩ := ScopedFacts.enter_direct_transition built notApply found call followed
    (fun {_ _} => active.known) scopes calleeTable params
  refine ⟨point, stack, holds, ?_⟩
  intro values results index value read
  exact ReturnedFacts.tail_direct (fun {_ _} => results) wellTyped inside read


/-- The non-direct tail calls for which the witness checker requires each
pending return claim to be unrestricted. -/
inductive DynamicTailCall : ssa.SsaTerm → Prop where
  | apply {m n args} : DynamicTailCall (.TailCallApply m n args)
  | closure {closure args} : DynamicTailCall (.TailCallFun closure args)
  | builtin {m n args} : DynamicTailCall (.TailCallBif m n args)

theorem CheckedFactTable.dynamic_tail_returns
    {core : ssa.SsaProgram} {facts : opt.facts.Facts} {fi : Usize}
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {state : State World}
    {table : alloc.vec.Vec witness.ValFact} {defs : alloc.vec.Vec opt.cfg.DefSite}
    (checked : CheckedFactTable core facts fi f table defs)
    (active : CheckedActivation code table.deref defs.deref state)
    (dynamic : DynamicTailCall active.point.block.term) :
    ∀ {results : List FullVal}, ReturnedFacts facts fi.val results := by
  have contract := checked.active_term active
  generalize active.point.block.term = term at contract dynamic
  cases dynamic <;> exact fun {_ _ _} => ReturnedFacts.any contract

end BeamcProofs.Opt.FullPassSound.Fold
