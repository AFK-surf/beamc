import BeamcProofs.Opt.FullPassSound.Fold.InstalledCalls
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeDispatch
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceCallSites

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (slot)

variable {core : ssa.SsaProgram} {facts : opt.facts.Facts} {program : Program}
  {runtime : Runtime World}

theorem InstalledActivation.resume_frame {caller returning after : State World}
    (active : InstalledActivation core facts runtime program caller)
    {term : Term} {saved : Continuation} {values : List FullVal} {trace : Trace}
    (reached : ProgramReachable runtime program caller)
    (read : (program.blocks caller.currentModule)[caller.frame.point.pc]? = some (.control term))
    (nonlocal : ssaLocalBlock (.control term) = false)
    (observed : ReferenceBuiltinTransition runtime program caller after)
    (frame : saved.frame = caller.advance.frame)
    (continuation : (caller.frame.point.pc + 1, saved.workerDsts.getD [saved.dst]) ∈
      controlSuccessors caller.frame.point.pc [] term)
    (stack : returning.stack = saved :: caller.stack)
    (returns : returnValues returning values = .next trace after)
    (verified : ssa.verify.verify_code active.fn = ok 0#u8)
    (fits : instructionCount active.fn.blocks.val < 2 ^ 32)
    (committed : DirectCallCommit active.code facts.rets caller.frame.point.pc after.frame.regs)
    (checked : InstalledFrame core facts active.code active.fi active.table after) :
    ∃ resumed : InstalledActivation core facts runtime program after,
      resumed.fi = active.fi ∧ resumed.fn = active.fn ∧ resumed.base = active.base := by
  have resumption := returnValues_register_effect returning values stack returns
  have restored := resumption.2.1
  have afterPc : after.frame.point.pc = caller.frame.point.pc + 1 := by
    rw [congrArg Point.pc resumption.1, frame]
    rfl
  have moduleAt : caller.currentModule = active.fn.mod_atom.val := active.history.run.functionRun.inModule
  have edge : active.code.cfg.edge caller.frame.point.pc after.frame.point.pc
      (saved.workerDsts.getD [saved.dst]) := by
    change (after.frame.point.pc, saved.workerDsts.getD [saved.dst]) ∈
      (FunctionCfg.ofProgram program active.fn.mod_atom.val active.base
        (active.base + active.code.compiled.size) []).successors caller.frame.point.pc
    have loaded := read
    rw [moduleAt] at loaded
    simpa only [FunctionCfg.ofProgram, loaded, afterPc] using continuation
  have transfer : ReferenceTransfer runtime program caller after (saved.workerDsts.getD [saved.dst]) :=
    .controlStep read nonlocal (.resumed stack frame returns)
  have result : ScopedCallReturns active.code facts.rets after.frame.point.pc after.frame.regs :=
    ScopedCallReturns.move verified fits (active.returned verified fits)
      (active.history.run.functionRun.inFunction active.code.closed) edge transfer.registers.registers committed
  refine ⟨{ active with history := ?_, checked, returned := fun _ _ => result }, rfl, rfl, rfl⟩
  rw [restored]
  exact active.history.resume_call active.code reached read nonlocal observed continuation stack frame returns

/-- Resuming a direct call consumes the actual ordered return contract;
the rest of the checked frame is still the caller's previous activation. -/
theorem InstalledActivation.resume_direct {caller returning after : State World}
    (active : InstalledActivation core facts runtime program caller)
    {site : Licm.SourcePoint active.fn} {term : Term} {values : List FullVal} {trace : Trace}
    {destinations arguments : alloc.vec.Vec ssa.ValId} {id : ssa.FuncId} {failure : Option ssa.BlockId}
    (verified : ssa.verify.verify_code active.fn = ok 0#u8)
    (fits : instructionCount active.fn.blocks.val < 2 ^ 32) (rows : active.fn.blocks.val.length ≤ 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments active.fn = ok graph → graph.slist.val.length < 2 ^ 32)
    (reached : ProgramReachable runtime program caller)
    (atPc : site.pc active.base = caller.frame.point.pc)
    (atCall : site.block.instrs.val[site.column]? = some (.CallDirect destinations id arguments failure))
    (read : (program.blocks caller.currentModule)[caller.frame.point.pc]? = some (.control term))
    (mode : controlCallMode term = some (.keepMany (destinations.val.map (slot active.code.entry.params.val))))
    (notBuiltin : NoBuiltinImport runtime program term)
    (stack : returning.stack = directCallStack caller (.keepMany (destinations.val.map (slot active.code.entry.params.val))))
    (returns : returnValues returning values = .next trace after)
    (returned : ReturnedFacts facts id.val values) :
    ∃ resumed : InstalledActivation core facts runtime program after,
      resumed.fi = active.fi ∧ resumed.fn = active.fn ∧ resumed.base = active.base := by
  let dsts := destinations.val.map (slot active.code.entry.params.val)
  let saved : Continuation := ⟨caller.advance.frame, 0, some dsts, none⟩
  have stacked : returning.stack = saved :: caller.stack := stack
  have checked : InstalledFrame core facts active.code active.fi active.table after := by
    cases active.checked with
    | downgraded noFacts allowed => exact .downgraded noFacts allowed
    | accepted checked evidence =>
      obtain ⟨current⟩ := evidence
      have same := Licm.SourcePoint.pc_injective (atPc.trans current.pc.symm)
      cases same
      exact .accepted checked (checked.resume_direct_return current verified rows fits edgesFit atCall
        read mode active.history stacked returns returned)
  exact active.resume_frame reached read (call_mode_nonlocal mode)
    (ReferenceBuiltinTransition.no_import read notBuiltin) (saved := saved) rfl
    (call_continuation mode rfl _) stacked returns verified fits (by
      intro row column block dsts args callee fail index dst value atRow atDirect found fromPc observed
      have actual := call_opcode_at_same_pc rows atRow atDirect (atPc.trans fromPc)
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ssa.SsaInstr.CallDirect.inj (Option.some.inj (atCall.symm.trans actual))
      exact direct_return_value_at (code := active.code) (checked_destinations_unique verified fits site.atRow atCall)
        stack returns returned found observed) checked

/-- A non-direct call can write a builtin result immediately or resume
from another activation. In both cases its actual write is checked by the
same instruction transfer used for ordinary source instructions. -/
theorem InstalledActivation.resume_non_direct {caller returning after : State World}
    (active : InstalledActivation core facts runtime program caller)
    {site : Licm.SourcePoint active.fn} {opcode : ssa.SsaInstr} {term : Term}
    {saved : Continuation} {values : List FullVal} {trace : Trace}
    (verified : ssa.verify.verify_code active.fn = ok 0#u8)
    (fits : instructionCount active.fn.blocks.val < 2 ^ 32) (rows : active.fn.blocks.val.length ≤ 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments active.fn = ok graph → graph.slist.val.length < 2 ^ 32)
    (domain : ReferenceTransferInput active.code runtime active.fi core)
    (builtins : BifDestinationFacts active.code runtime active.fi)
    (float : ∀ {dsts args fail}, opcode = .Prim dsts (.TypeTest .Float) args fail →
      FloatTestOperandIsBoxed active.code runtime site.row.val site.column args active.table)
    (reached : ProgramReachable runtime program caller) (afterReached : ProgramReachable runtime program after)
    (atPc : site.pc active.base = caller.frame.point.pc)
    (atCall : site.block.instrs.val[site.column]? = some opcode)
    (nonDirect : ∀ dsts callee args failure, opcode ≠ .CallDirect dsts callee args failure)
    (read : (program.blocks caller.currentModule)[caller.frame.point.pc]? = some (.control term))
    (nonlocal : ssaLocalBlock (.control term) = false)
    (observed : ReferenceBuiltinTransition runtime program caller after)
    (frame : saved.frame = caller.advance.frame)
    (continuation : (caller.frame.point.pc + 1, saved.workerDsts.getD [saved.dst]) ∈
      controlSuccessors caller.frame.point.pc [] term)
    (stack : returning.stack = saved :: caller.stack)
    (returns : returnValues returning values = .next trace after) :
    ∃ resumed : InstalledActivation core facts runtime program after,
      resumed.fi = active.fi ∧ resumed.fn = active.fn ∧ resumed.base = active.base := by
  let writes := saved.workerDsts.getD [saved.dst]
  have retPc : after.frame.point.pc = caller.frame.point.pc + 1 := by
    rw [congrArg Point.pc (returnValues_register_effect returning values stack returns).1, frame]
    rfl
  have moduleAt : caller.currentModule = active.fn.mod_atom.val := active.history.run.functionRun.inModule
  have edge : active.code.cfg.edge caller.frame.point.pc after.frame.point.pc writes := by
    change (after.frame.point.pc, writes) ∈
      (FunctionCfg.ofProgram program active.fn.mod_atom.val active.base
        (active.base + active.code.compiled.size) []).successors caller.frame.point.pc
    rw [moduleAt] at read
    simpa only [FunctionCfg.ofProgram, read, retPc, writes] using continuation
  have transfer : ReferenceTransfer runtime program caller after writes :=
    .controlStep read nonlocal (.resumed stack frame returns)
  have factsAfter : InstalledFrame core facts active.code active.fi active.table after := by
    cases active.checked with
    | downgraded noFacts valid => exact .downgraded noFacts valid
    | accepted checked evidence =>
      obtain ⟨current⟩ := evidence
      have same := Licm.SourcePoint.pc_injective (atPc.trans current.pc.symm)
      cases same
      refine .accepted checked (current.move verified rows fits edgesFit checked.definitions checked.functionAt
        checked.tableAt checked.accepted checked.walked checked.block active.history.run edge transfer ?_)
      intro currentOpcode currentAt checkedStep adjacent id result scope valueRead
      cases Option.some.inj (currentAt.symm.trans atCall)
      refine ScopedFacts.commit_checked_instruction verified fits rows edgesFit atCall active.codeLink
        atPc.symm adjacent active.history edge transfer observed reached afterReached (fun {_ _} => current.known)
        checked.tableFits
        (LocalDefinitionFacts.of_instr_ok checkedStep checked.functionAt checked.tableAt checked.accepted)
        domain builtins ?_ float scope valueRead
      intro dsts args callee failure _ _ _ isDirect _ _ _
      exact (nonDirect dsts callee args failure isDirect).elim
  exact active.resume_frame reached read nonlocal observed frame continuation stack returns verified fits (by
    intro row column block dsts args callee fail index dst value atRow atDirect _ fromPc _
    have actual := call_opcode_at_same_pc rows atRow atDirect (atPc.trans fromPc)
    exact (nonDirect dsts callee args fail (Option.some.inj (atCall.symm.trans actual))).elim) factsAfter

theorem InstalledActivation.write_builtin_result {caller : State World}
    (active : InstalledActivation core facts runtime program caller)
    {site : Licm.SourcePoint active.fn} {opcode : ssa.SsaInstr} {term : Term}
    {mode : CallMode} {dst : Nat} {value : FullVal} {process : Process World}
    (verified : ssa.verify.verify_code active.fn = ok 0#u8)
    (fits : instructionCount active.fn.blocks.val < 2 ^ 32) (rows : active.fn.blocks.val.length ≤ 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments active.fn = ok graph → graph.slist.val.length < 2 ^ 32)
    (domain : ReferenceTransferInput active.code runtime active.fi core)
    (builtins : BifDestinationFacts active.code runtime active.fi)
    (float : ∀ {dsts args fail}, opcode = .Prim dsts (.TypeTest .Float) args fail →
      FloatTestOperandIsBoxed active.code runtime site.row.val site.column args active.table)
    (reached : ProgramReachable runtime program caller)
    (atPc : site.pc active.base = caller.frame.point.pc)
    (atCall : site.block.instrs.val[site.column]? = some opcode)
    (nonDirect : ∀ dsts callee args failure, opcode ≠ .CallDirect dsts callee args failure)
    (read : (program.blocks caller.currentModule)[caller.frame.point.pc]? = some (.control term))
    (modeAt : controlCallMode term = some mode) (slotAt : inlineReturnSlot mode = some dst)
    (advanced : ∃ trace, step runtime program caller =
      .next trace ({ caller with process }.advance.withRegs (caller.frame.regs.write dst value))) :
    ∃ resumed : InstalledActivation core facts runtime program
      ({ caller with process }.advance.withRegs (caller.frame.regs.write dst value)),
      resumed.fi = active.fi ∧ resumed.fn = active.fn ∧ resumed.base = active.base := by
  let saved : Continuation := ⟨caller.advance.frame, dst, none, none⟩
  let returning : State World := { caller with process, stack := saved :: caller.stack }
  have written : returnValues returning [value] =
      .next [] ({ caller with process }.advance.withRegs (caller.frame.regs.write dst value)) := rfl
  obtain ⟨_, takes⟩ := advanced
  exact active.resume_non_direct verified fits rows edgesFit domain builtins float reached
    (.next reached takes) atPc atCall nonDirect read (call_mode_nonlocal modeAt)
    (fun _ _ _ => ⟨_, takes⟩) (saved := saved) rfl
    (call_continuation modeAt (inline_call_destination slotAt) _) rfl written

/-- Only `Return` can successfully supply a tuple to a caller. The
reference lowering of Unreachable reads the reserved invalid operand. -/
theorem InstalledActivation.observed_return {state : State World}
    (active : InstalledActivation core facts runtime program state)
    (installed : StableInstalledFacts core facts)
    {term : Term} {operands : List Operand} {values : List FullVal}
    (verified : ssa.verify.verify_code active.fn = ok 0#u8)
    (fits : instructionCount active.fn.blocks.val < 2 ^ 32) (rows : active.fn.blocks.val.length ≤ 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments active.fn = ok graph → graph.slist.val.length < 2 ^ 32)
    (read : (program.blocks state.currentModule)[state.frame.point.pc]? = some (.control term))
    (shape : term = .retMany operands ∨ ∃ operand, term = .ret operand ∧ operands = [operand])
    (reads : operands.mapM (Operand.read state.frame.regs) = some values) :
    ReturnedFacts facts active.fi.val values := by
  have returns : (∃ operands, term = .retMany operands) ∨ ∃ operand, term = .ret operand :=
    shape.elim (fun many => .inl ⟨_, many⟩) (fun ⟨single, ret, _⟩ => .inr ⟨single, ret⟩)
  obtain ⟨actual, loaded, location⟩ := active.location
  cases Option.some.inj (loaded.symm.trans read)
  cases location with
  | instruction row column block opcode actual rowAt opcodeAt atPc compiled =>
    exact ((instruction_control compiled).1.not_return returns).elim
  | terminator row block term rowAt atPc compiled =>
    rcases lowered_return_opcode compiled returns with ⟨outputs, atReturn⟩ | unreachable
    · rw [atReturn, CoreToFullSsa.term] at compiled
      cases Option.some.inj compiled
      rcases shape with many | ⟨_, impossible, _⟩
      · cases Term.retMany.inj many
        let index : U32 := UScalar.ofNatCore row (by
          have inside := (List.getElem?_eq_some_iff.mp rowAt).1
          scalar_tac)
        let site : Licm.SourcePoint active.fn :=
          ⟨index, block, rowAt, block.instrs.val.length, Nat.le_refl _⟩
        exact fun {_ _} => active.return_facts installed verified fits edgesFit (site := site)
          atPc.symm rfl atReturn reads
      · cases impossible
    · rw [unreachable, CoreToFullSsa.term] at compiled
      cases Option.some.inj compiled
      rcases shape with impossible | ⟨argument, equality, rfl⟩
      · cases impossible
      · cases Term.ret.inj equality
        cases reads

end BeamcProofs.Opt.FullPassSound.Fold
