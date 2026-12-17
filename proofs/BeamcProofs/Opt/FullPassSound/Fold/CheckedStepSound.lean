import BeamcProofs.Opt.FullPassSound.Fold.CheckedSequential
import BeamcProofs.Opt.FullPassSound.Fold.CheckedFactHistory
import BeamcProofs.Opt.FullPassSound.Fold.CheckedConstantCommit
import BeamcProofs.Opt.FullPassSound.Fold.CheckedNumericCommit
import BeamcProofs.Opt.FullPassSound.Fold.CheckedUnaryCommit
import BeamcProofs.Opt.FullPassSound.Fold.RederiveReference

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (operand slot)
open FactsCheckProofs (getP)
open BeamcProofs.Ssa (bind_eq_ok push_ok)

private theorem checked_term_step_result
    {core : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction} {program : Program} {base : Nat}
    {code : ReferenceFunctionCode program f base} {site : Licm.SourcePoint f}
    {runtime : Runtime World} {before after : State World} {process : Process World} {args : List FullVal}
    {callers : List Continuation} {op : I64Op} {dst lhs rhs : ssa.ValId} {fail : ssa.BlockId}
    {body : PrimBlock} {consumed results : List FullVal} {finalProcess : Process World} {trace : Trace}
    {value : FullVal}
    (domain : ReferenceTransferInput code runtime fi core)
    (found : site.block.instrs.val[site.column]? = some (arithmeticInstruction op dst lhs rhs (some fail)))
    (lowered : CoreToFullSsa.instr f base code.entry.params.val
      (arithmeticInstruction op dst lhs rhs (some fail)) code.link = some (.prim body))
    (current : before.frame.point.pc = site.pc base) (adjacent : after.frame.point.pc = site.pc base + 1)
    (inModule : before.currentModule = f.mod_atom.val)
    (reached : ProgramReachable runtime program after)
    (history : ReachableReferenceRun code.cfg runtime program process args callers after)
    (transfer : ReferenceTransfer runtime program before after [(slot code.entry.params.val dst)])
    (typed : opt.facts.is_term f dst = ok true)
    (reads : body.args.mapM (Operand.read before.frame.regs) = some consumed)
    (evaluated : body.op.eval runtime before.currentModule before.process consumed = .values results finalProcess trace)
    (member : value ∈ results) :
    ∃ z, factValue value = .int z ∧ fixMin ≤ z ∧ z ≤ fixMax := by
  obtain ⟨actual, loaded, translated⟩ := code.instruction_at site.atRow found
  cases Option.some.inj (translated.symm.trans lowered)
  have atBlock : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.prim body) := by
    rw [inModule, current]
    exact loaded
  obtain ⟨stepEvents, handlers, localStep⟩ := transfer.primitive atBlock
  obtain ⟨taken, _, stack, _⟩ := scopedStep_next.mp localStep
  rw [FullSsa.step, atBlock] at taken
  obtain ⟨exit, bodyShape⟩ := reference_arithmetic_body lowered
  have slots : body.replacements = [slot code.entry.params.val dst] :=
    congrArg PrimBlock.replacements (Block.prim.inj bodyShape)
  obtain ⟨actualArgs, output, returned, exactRead, exactEval, effect⟩ :=
    code.sequential_primitive_evaluates site.atRow found lowered current (current.symm ▸ adjacent)
      slots handlers stack.symm taken
  cases Option.some.inj (exactRead.symm.trans reads)
  have outputs := (PrimOutcome.values.inj (evaluated.symm.trans exactEval)).1
  rw [outputs] at member
  cases List.mem_singleton.mp member
  have scope := reference_sequential_destination_scope code found adjacent (show dst ∈ verifierDestinations
    (arithmeticInstruction op dst lhs rhs (some fail)) by cases op <;> exact List.mem_cons_self)
  have written : (operand code.entry.params.val dst).read after.frame.regs = some value := by
    rw [effect]
    simp [operand, Operand.read, State.withRegs, RegFile.write]
  exact domain.checked (op := op) site.atRow found typed
    ⟨rfl, dst, process, args, callers, after, rfl, reached, history, scope, written⟩

private theorem ScopedFacts.commit_direct_observed
    {core : ssa.SsaProgram} {returns : Slice (alloc.vec.Vec witness.ValFact)}
    {f : ssa.SsaFunction} {program : Program} {base : Nat}
    {code : ReferenceFunctionCode program f base} {site : Licm.SourcePoint f}
    {runtime : Runtime World} {before after : State World}
    {dsts operands : alloc.vec.Vec ssa.ValId} {callee : ssa.FuncId}
    {failure : Option ssa.BlockId} {table : alloc.vec.Vec witness.ValFact}
    (rows : f.blocks.val.length ≤ 2 ^ 32)
    (found : site.block.instrs.val[site.column]? = some (.CallDirect dsts callee operands failure))
    (adjacent : after.frame.point.pc = site.pc base + 1)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc (dsts.val.map (slot code.entry.params.val)))
    (transfer : ReferenceTransfer runtime program before after (dsts.val.map (slot code.entry.params.val)))
    (known : ScopedFacts code table.deref before.frame.point.pc before.frame.regs)
    (checked : LocalDefinitionFacts f core.literals.deref table.deref returns (.CallDirect dsts callee operands failure))
    (returned : ∀ {index id value}, dsts.val[index]? = some id →
      ReferenceValueInScope code id after.frame.point.pc →
      (operand code.entry.params.val id).read after.frame.regs = some value →
      FactsProofs.gamma (directReturnFact returns callee.val index) (factValue value)) :
    ScopedFacts code table.deref after.frame.point.pc after.frame.regs := by
  intro id value scope read
  refine known.commit_observed rows found adjacent edge transfer ?_ scope read
  intro dst value member scope read
  obtain ⟨index, destination⟩ := List.mem_iff_getElem?.mp (show dst ∈ dsts.val from member)
  rw [FactsCheckProofs.deref_val]
  exact checked_direct_return_destination checked destination (returned destination scope read)

private theorem ScopedFacts.commit_generic_primitive
    {core : ssa.SsaProgram} {returns : Slice (alloc.vec.Vec witness.ValFact)}
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {site : Licm.SourcePoint f}
    {dsts args : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {fail : Option ssa.BlockId}
    {table : alloc.vec.Vec witness.ValFact} {body : PrimBlock}
    {runtime : Runtime World} {before after : State World}
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (rows : f.blocks.val.length ≤ 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (found : site.block.instrs.val[site.column]? = some (.Prim dsts op args fail))
    (lowered : CoreToFullSsa.instr f base code.entry.params.val (.Prim dsts op args fail) code.link = some (.prim body))
    (current : before.frame.point.pc = site.pc base) (adjacent : after.frame.point.pc = site.pc base + 1)
    (inModule : before.currentModule = f.mod_atom.val)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc (dsts.val.map (slot code.entry.params.val)))
    (transfer : ReferenceTransfer runtime program before after (dsts.val.map (slot code.entry.params.val)))
    (known : ScopedFacts code table.deref before.frame.point.pc before.frame.regs)
    (checked : LocalDefinitionFacts f core.literals.deref table.deref returns (.Prim dsts op args fail))
    (boxed : ∀ {id input}, op = .TypeTest .Float → args.val = [id] → opt.facts.get table.deref id = ok .Float →
      (operand code.entry.params.val id).read before.frame.regs = some input →
      ∃ bits, input = .floatBits bits) :
    ScopedFacts code table.deref after.frame.point.pc after.frame.regs := by
  intro id value scope read
  refine known.commit_primitive verified fits rows found lowered current adjacent inModule edge transfer ?_
    scope read
  intro args results process trace reads evaluated length index dst value target written
  rw [FactsCheckProofs.deref_val]
  exact checked_primitive_result verified fits edgesFit found lowered current known checked
    reads evaluated length target written boxed


private theorem lowered_checked_constant_is_primitive {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {opcode : ssa.SsaInstr} {dst : ssa.ValId}
    {actual : Block} (constant : CheckedConstantOpcode f dst opcode)
    (lowered : CoreToFullSsa.instr f base entry opcode link = some actual) :
    ∃ body : PrimBlock, actual = .prim body := by
  cases constant with
  | small typed =>
    cases actual with
    | ext _ => exact (CoreToFullSsa.instr_not_ext lowered).elim
    | prim body => exact ⟨body, rfl⟩
    | control term =>
      obtain ⟨_, _, impossible⟩ := Option.bind_eq_some_iff.mp lowered
      cases impossible
  | atom | nil | tuple => cases Option.some.inj lowered; exact ⟨_, rfl⟩
  | @literal literal =>
    cases actual with
    | ext _ => exact (CoreToFullSsa.instr_not_ext lowered).elim
    | prim body => exact ⟨body, rfl⟩
    | control term =>
      simp only [CoreToFullSsa.instr] at lowered
      obtain ⟨ty, _, lowered⟩ := Option.bind_eq_some_iff.mp lowered
      cases ty <;> try solve | cases lowered
      obtain ⟨_, _, impossible⟩ := Option.bind_eq_some_iff.mp lowered
      cases impossible
  | @float bits =>
    simp only [CoreToFullSsa.instr] at lowered
    split at lowered <;> first | solve | cases lowered | (cases Option.some.inj lowered; exact ⟨_, rfl⟩)

private theorem lowered_checked_conversion_is_primitive {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {opcode : ssa.SsaInstr} {dst src : ssa.ValId}
    {actual : Block} (conversion : CheckedConversionOpcode dst src opcode)
    (lowered : CoreToFullSsa.instr f base entry opcode link = some actual) :
    ∃ body : PrimBlock, actual = .prim body := by
  cases conversion with
  | box => cases Option.some.inj lowered; exact ⟨_, rfl⟩
  | unbox failure =>
    obtain ⟨_, _, shape⟩ := Option.bind_eq_some_iff.mp lowered
    exact ⟨_, (Option.some.inj shape).symm⟩

private theorem lowered_checked_numeric_is_primitive {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {opcode : ssa.SsaInstr}
    {actual : Block} (numeric : CheckedNumericOpcode opcode)
    (lowered : CoreToFullSsa.instr f base entry opcode link = some actual) :
    ∃ body : PrimBlock, actual = .prim body := by
  cases numeric with
  | compare equality dst lhs rhs =>
    cases equality <;> simp only [CoreToFullSsa.instr, Bool.false_eq_true, ite_true, ite_false] at lowered
    all_goals
      split at lowered
      · obtain ⟨_, _, shape⟩ := Option.map_eq_some_iff.mp lowered
        exact ⟨_, shape.symm⟩
      · cases lowered
  | divide rem dst lhs rhs failure =>
    obtain ⟨_, _, shape⟩ := reference_division_body (rem := rem) lowered
    exact ⟨_, shape⟩
  | arithmetic op dst lhs rhs failure =>
    obtain ⟨_, shape⟩ := reference_arithmetic_body (op := op) lowered
    exact ⟨_, shape⟩

/-- Every successful sequential write at a checked source instruction
preserves its table. Calls and the two approved term domains use only the
value evidence at the current write or operand read. -/
theorem ScopedFacts.commit_checked_instruction
    {core : ssa.SsaProgram} {fi : Usize} {returnRows : FactRows}
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {site : Licm.SourcePoint f}
    {opcode : ssa.SsaInstr} {table : alloc.vec.Vec witness.ValFact}
    {runtime : Runtime World} {before after : State World}
    {initial : Process World} {args : List FullVal} {callers : List Continuation} {writes : List Nat}
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (rows : f.blocks.val.length ≤ 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (found : site.block.instrs.val[site.column]? = some opcode)
    (link : code.link = CoreToFullSsa.programLink (funIndex := none) core)
    (current : before.frame.point.pc = site.pc base) (adjacent : after.frame.point.pc = site.pc base + 1)
    (prior : ReachableReferenceRun code.cfg runtime program initial args callers before)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc writes)
    (transfer : ReferenceTransfer runtime program before after writes)
    (observed : ReferenceBuiltinTransition runtime program before after)
    (beforeReached : ProgramReachable runtime program before) (afterReached : ProgramReachable runtime program after)
    (known : ScopedFacts code table.deref before.frame.point.pc before.frame.regs)
    (tableFits : ∀ fact ∈ table.val, FactWellFormed fact)
    (checked : LocalDefinitionFacts f core.literals.deref table.deref returnRows.deref opcode)
    (domain : ReferenceTransferInput code runtime fi core)
    (builtins : BifDestinationFacts code runtime fi)
    (returns : ∀ {dsts operands : alloc.vec.Vec ssa.ValId} {callee : ssa.FuncId}
      {failure : Option ssa.BlockId} {index : Nat} {dst : ssa.ValId} {value : FullVal},
      opcode = .CallDirect dsts callee operands failure → dsts.val[index]? = some dst →
      ReferenceValueInScope code dst after.frame.point.pc →
      (operand code.entry.params.val dst).read after.frame.regs = some value →
      FactsProofs.gamma (directReturnFact returnRows.deref callee.val index) (factValue value))
    (float : ∀ {dsts args fail}, opcode = .Prim dsts (.TypeTest .Float) args fail →
      FloatTestOperandIsBoxed code runtime site.row.val site.column args table) :
    ScopedFacts code table.deref after.frame.point.pc after.frame.regs := by
  have cont := reference_sequential_writes code found current adjacent edge
  subst writes
  have inModule := prior.run.functionRun.inModule
  have history := ReachableReferenceRun.take prior beforeReached transfer observed edge
  obtain ⟨actual, _, lowered⟩ := code.instruction_at site.atRow found
  have useConstant (dst : ssa.ValId) (kind : CheckedConstantOpcode f dst opcode) :
      ScopedFacts code table.deref after.frame.point.pc after.frame.regs := by
    obtain ⟨body, rfl⟩ := lowered_checked_constant_is_primitive kind lowered
    exact fun {_ _} scope read => known.commit_constant verified fits rows found kind lowered link current adjacent
      inModule edge transfer checked (fun _ _ atLiteral => domain.literalFits atLiteral) scope read
  have useNumeric (kind : CheckedNumericOpcode opcode) :
      ScopedFacts code table.deref after.frame.point.pc after.frame.regs := by
    obtain ⟨body, rfl⟩ := lowered_checked_numeric_is_primitive kind lowered
    refine fun {_ _} scope read => known.commit_numeric verified fits rows edgesFit found kind lowered current
      adjacent inModule edge transfer checked ?_ scope read
    intro op dst lhs rhs failure consumed results finalProcess trace shape reads evaluated someFailure typed value member
    subst opcode
    cases failure with
    | none => cases someFailure
    | some fail =>
      have writes : (verifierDestinations (arithmeticInstruction op dst lhs rhs (some fail))).map
          (slot code.entry.params.val) = [slot code.entry.params.val dst] := by cases op <;> rfl
      rw [writes] at transfer
      exact checked_term_step_result domain found lowered current adjacent inModule afterReached history
        transfer typed reads evaluated member
  have useConversion (dst src : ssa.ValId) (kind : CheckedConversionOpcode dst src opcode) :
      ScopedFacts code table.deref after.frame.point.pc after.frame.regs := by
    obtain ⟨body, rfl⟩ := lowered_checked_conversion_is_primitive kind lowered
    exact fun {_ _} scope read => known.commit_conversion verified fits rows edgesFit found kind lowered current
      adjacent inModule edge transfer checked scope read
  have useUnknown (unrestricted : ∀ {outputs : alloc.vec.Vec witness.ValFact},
      opt.facts.transfer f core.literals.deref opcode table.deref returnRows.deref
        (alloc.vec.Vec.new witness.ValFact) = ok outputs → ∀ fact ∈ outputs.val, fact = .Any) :
      ScopedFacts code table.deref after.frame.point.pc after.frame.regs := by
    exact fun {_ _} scope read => known.commit_unknown rows found adjacent edge transfer
      (fun id dst => by
        rw [FactsCheckProofs.deref_val]
        exact checked_unknown_destination checked dst unrestricted) scope read
  cases opcode with
  | ConstSmall dst number => exact fun {_ _} => useConstant dst (.small (domain.small site.atRow found))
  | ConstAtom dst atom => exact fun {_ _} => useConstant dst (.atom dst atom)
  | ConstNil dst => exact fun {_ _} => useConstant dst (.nil dst)
  | ConstLiteral dst id => exact fun {_ _} => useConstant dst (.literal dst id)
  | ConstFloatBits dst bits => exact fun {_ _} => useConstant dst (.float dst bits)
  | MakeTuple dst operands stack => exact fun {_ _} => useConstant dst (.tuple (domain.tupleFits site.atRow found))
  | BoxI64 dst src => exact fun {_ _} => useConversion dst src .box
  | UnboxI64 dst src fail => exact fun {_ _} => useConversion dst src (.unbox fail)
  | Add dst lhs rhs exit => exact fun {_ _} => useNumeric (.arithmetic .add dst lhs rhs exit)
  | Sub dst lhs rhs exit => exact fun {_ _} => useNumeric (.arithmetic .sub dst lhs rhs exit)
  | Mul dst lhs rhs exit => exact fun {_ _} => useNumeric (.arithmetic .mul dst lhs rhs exit)
  | IntDiv dst lhs rhs exit => exact fun {_ _} => useNumeric (.divide false dst lhs rhs exit)
  | IntRem dst lhs rhs exit => exact fun {_ _} => useNumeric (.divide true dst lhs rhs exit)
  | CmpEq dst lhs rhs => exact fun {_ _} => useNumeric (.compare true dst lhs rhs)
  | CmpLt dst lhs rhs => exact fun {_ _} => useNumeric (.compare false dst lhs rhs)
  | CallDirect destinations callee operands fail =>
    exact fun {_ _} => known.commit_direct_observed rows found adjacent edge transfer checked
      (fun {_ _ _} destination scope read => returns rfl destination scope read)
  | Prim dsts op operands fail =>
    cases actual with
    | ext _ => exact fun {_ _} => (CoreToFullSsa.instr_not_ext lowered).elim
    | prim body =>
      refine fun {_ _} scope read => known.commit_generic_primitive verified fits rows edgesFit found lowered current
        adjacent inModule edge transfer checked ?_ scope read
      intro id input atOp singleton claim valueRead
      exact float (congrArg (fun primitive => ssa.SsaInstr.Prim dsts primitive operands fail) atOp)
        singleton claim before input beforeReached current valueRead
    | control term =>
      cases op <;> try solve
        | simp only [CoreToFullSsa.instr] at lowered
          obtain ⟨_, _, continuation⟩ := Option.bind_eq_some_iff.mp lowered
          obtain ⟨_, _, impossible⟩ := Option.bind_eq_some_iff.mp continuation
          cases impossible
      case Bif intrinsic m n =>
        exact fun {_ _} => known.commit_builtin verified fits rows edgesFit found current inModule adjacent
          edge transfer observed beforeReached tableFits checked builtins
  | _ =>
    refine fun {_ _} scope read => useUnknown ?_ scope read
    intro outputs inferred fact member
    simp only [opt.facts.transfer, bind_eq_ok] at inferred
    first
    | obtain ⟨one, step, appended⟩ := inferred
      rw [push_ok _ _ _ appended, push_ok _ _ _ step] at member
      simpa using member
    | rw [push_ok _ _ _ inferred] at member
      exact List.mem_singleton.mp member
    | cases Result.ok_injective inferred
      cases member


/-- Once the entry and returned tuple values are supplied by the call
stack, every step in the actual activation derives its own checked facts. -/
theorem CheckedFactTable.activation_of_entry
    {core : ssa.SsaProgram} {facts : opt.facts.Facts} {fi : Usize}
    {f : ssa.SsaFunction} {program : Program} {base : Nat}
    {code : ReferenceFunctionCode program f base} {runtime : Runtime World}
    {table : alloc.vec.Vec witness.ValFact} {defs : alloc.vec.Vec opt.cfg.DefSite}
    {process : Process World} {args : List FullVal} {callers : List Continuation} {state : State World}
    (checked : CheckedFactTable core facts fi f table defs)
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (rows : f.blocks.val.length ≤ 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (link : code.link = CoreToFullSsa.programLink (funIndex := none) core)
    (domain : ReferenceTransferInput code runtime fi core)
    (builtins : BifDestinationFacts code runtime fi)
    (returned : CallDestinationFacts code runtime fi facts.rets)
    (float : ∀ {row column : Nat} {block : ssa.SsaBlock} {dsts args fail},
      f.blocks.val[row]? = some block →
      block.instrs.val[column]? = some (.Prim dsts (.TypeTest .Float) args fail) →
      FloatTestOperandIsBoxed code runtime row column args table)
    (seeds : ScopedFacts code table.deref base
      (State.initial ⟨f.mod_atom.val, base⟩ process args).frame.regs)
    (history : ReachableReferenceRun code.cfg runtime program process args callers state)
    (reached : ProgramReachable runtime program state) :
    Nonempty (CheckedActivation code table.deref defs.deref state) := by
  refine checked_activation_history checked verified rows fits edgesFit seeds ?_ reached history
  intro before after writes active prior beforeReached afterReached transfer observed edge
    opcode found acceptedStep adjacent id value scope read
  exact ScopedFacts.commit_checked_instruction verified fits rows edgesFit found link
    active.pc.symm adjacent prior edge transfer observed beforeReached afterReached (fun {_ _} => active.known)
    checked.tableFits
    (LocalDefinitionFacts.of_instr_ok acceptedStep checked.functionAt checked.tableAt checked.accepted)
    domain builtins
    (fun same destination scope read => returned active.point.atRow (same ▸ found) destination
      ⟨rfl, _, process, args, callers, after, rfl, afterReached,
        .take prior beforeReached transfer observed edge, scope, read⟩)
    (fun eq => float active.point.atRow (eq ▸ found)) scope read

end BeamcProofs.Opt.FullPassSound.Fold
