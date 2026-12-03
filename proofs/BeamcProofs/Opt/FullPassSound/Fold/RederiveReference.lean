import BeamcProofs.Opt.FullPassSound.Fold.ConcreteTransfers
import BeamcProofs.Opt.FullPassSound.Fold.Rederive
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceParameters
import BeamcProofs.Opt.FullPassSound.Fold.ReturnFacts

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok cast_usize push_ok)
open Spec FullMachine FullSsa Extracted Gvn
open FactsProofs (gamma)

variable {p : ssa.SsaProgram} {program : Program} {f : ssa.SsaFunction} {fi : Usize}
  {base : Nat} {code : ReferenceFunctionCode program f base} {runtime : Runtime World}

/-- The original function's constant instructions and term arithmetic use
the production encoding and the reference bridge's checked-Term domain. -/
structure ReferenceTransferInput (code : ReferenceFunctionCode program f base)
    (runtime : Runtime World) (fi : Usize) (p : ssa.SsaProgram) : Prop where
  small : ∀ {row column : Nat} {block : ssa.SsaBlock} {dst : ssa.ValId} {n : I64}, f.blocks.val[row]? = some block →
    block.instrs.val[column]? = some (.ConstSmall dst n) →
    (f.val_types.val[dst.val]? = some .Term ∨ f.val_types.val[dst.val]? = some .I64) ∧
      ∃ word, abi.encode_small n = ok (some word)
  checked : ∀ {row column : Nat} {block : ssa.SsaBlock} {dst lhs rhs : ssa.ValId}
    {op : I64Op} {exit : ssa.BlockId} {value : FullVal}, f.blocks.val[row]? = some block →
    block.instrs.val[column]? = some (arithmeticInstruction op dst lhs rhs (some exit)) →
    opt.facts.is_term f dst = ok true →
    ReferenceSlotValues code runtime fi fi.val dst.val value →
    ∃ z, factValue value = .int z ∧ fixMin ≤ z ∧ z ≤ fixMax
  tupleFits : ∀ {row column : Nat} {block : ssa.SsaBlock} {dst : ssa.ValId}
    {elements : alloc.vec.Vec ssa.ValId} {needsCheck : Bool}, f.blocks.val[row]? = some block →
    block.instrs.val[column]? = some (.MakeTuple dst elements needsCheck) → elements.val.length < 2 ^ 32
  literalFits : ∀ {id : Nat} {elements : alloc.vec.Vec U32}, p.literals.val[id]? = some (.Tuple elements) →
    elements.val.length < 2 ^ 32

/-- Only the fact tables reached by the original production scan are
tested for the boxed-float representation condition. -/
def FoldFloatTestsAreBoxed (code : ReferenceFunctionCode program f base) (runtime : Runtime World)
    (p : ssa.SsaProgram) (fi : Usize) (initial : opt.facts.Facts) : Prop :=
  ∀ {row : Usize} {block : ssa.SsaBlock} {start cursor : RederiveCursor}
    {args dsts : alloc.vec.Vec ssa.ValId} {fail : Option ssa.BlockId} {table : TransferOutputs},
    f.blocks.val[row.val]? = some block →
    RederiveRowVisit p fi initial f row block start →
    Relation.ReflTransGen (rederiveInstructionStep fi f p.literals block.instrs) start cursor →
    block.instrs.val[cursor.2.2.2.val]? = some (.Prim dsts (.TypeTest .Float) args fail) →
    cursor.1.vals.val[fi.val]? = some table →
    FloatTestOperandIsBoxed code runtime row.val cursor.2.2.2.val args table

/-- The interprocedural input to value rederivation refers to the specific
return fact actually copied to the corresponding call result. -/
def CallDestinationFacts (code : ReferenceFunctionCode program f base) (runtime : Runtime World)
    (fi : Usize) (returns : FactRows) : Prop :=
  ∀ {row column : Nat} {block : ssa.SsaBlock} {dsts args : alloc.vec.Vec ssa.ValId}
    {callee : ssa.FuncId} {failure : Option ssa.BlockId} {index : Nat} {dst : ssa.ValId}
    {value : FullVal},
    f.blocks.val[row]? = some block →
    block.instrs.val[column]? = some (.CallDirect dsts callee args failure) →
    dsts.val[index]? = some dst →
    ReferenceSlotValues code runtime fi fi.val dst.val value →
    gamma (directReturnFact returns.deref callee.val index) (factValue value)

private theorem any_transfer {realized : Nat → Nat → FullVal → Prop} {fi : Usize}
    {out : TransferOutputs} {dsts : TransferDestinations}
    (known : ∀ fact ∈ out.val, fact = .Any) :
    TransferFacts realized fi dsts out := by
  intro index dst fact value atDest atFact read
  cases known fact (List.mem_of_getElem? atFact)
  trivial

private theorem reference_call_transfer {literals : alloc.vec.Vec ssa.LitNode}
    {row column : Nat} {block : ssa.SsaBlock} {facts : opt.facts.Facts}
    {table : TransferOutputs} {out : TransferOutputs} {definitions : TransferDestinations}
    {dsts args : alloc.vec.Vec ssa.ValId} {callee : ssa.FuncId} {failure : Option ssa.BlockId}
    (returned : CallDestinationFacts code runtime fi facts.rets)
    (atRow : f.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[column]? = some (.CallDirect dsts callee args failure))
    (run : opt.facts.transfer f literals.deref (.CallDirect dsts callee args failure)
      table.deref facts.rets.deref (alloc.vec.Vec.new witness.ValFact) = ok out)
    (defines : opt.ir.instr_defs (.CallDirect dsts callee args failure)
      (alloc.vec.Vec.new ssa.ValId) = ok definitions) :
    TransferFacts (ReferenceSlotValues code runtime fi) fi definitions out := by
  intro index dst fact value atDest atFact seen
  have computed : opt.facts.transfer_loop0 dsts facts.rets.deref
      (alloc.vec.Vec.new witness.ValFact) (UScalar.cast .Usize callee) 0#usize = ok out := by
    simpa only [opt.facts.transfer, lift, bind_ok] using run
  have learned := direct_return_facts computed atFact
  rw [cast_usize] at learned
  rw [Dce.production_destinations defines] at atDest
  rw [learned]
  exact returned atRow atInstruction atDest seen

private theorem reference_instruction_transfer {initial : opt.facts.Facts}
    {row : Usize} {block : ssa.SsaBlock} {start : RederiveCursor}
    (link : code.link = CoreToFullSsa.programLink p)
    (checked : ssa.verify.verify_code f = ok 0#u8)
    (fit : instructionCount f.blocks.val < 2 ^ 32)
    (edgeFit : ∀ g, ssa.verify.build_segments f = ok g → g.slist.val.length < 2 ^ 32)
    (valid : ReferenceTransferInput code runtime fi p)
    (builtins : BifDestinationFacts code runtime fi)
    (float : FoldFloatTestsAreBoxed code runtime p fi initial)
    (returned : CallDestinationFacts code runtime fi initial.rets)
    (atRow : f.blocks.val[row.val]? = some block)
    (atTable : RederiveRowVisit p fi initial f row block start) :
    InstructionTransfer (ReferenceSlotValues code runtime fi) fi f p.literals block.instrs start initial.rets := by
  intro cursor instruction table out definitions visited known returns atInstruction atFacts run defines
  cases instruction with
  | ConstSmall dst number =>
    obtain ⟨typed, word, encoded⟩ := valid.small atRow atInstruction
    exact @transfer_const_small _ fi _ _ _ _ _ _ _ _ defines run (fun _ seen =>
      reference_transfer_const_small checked fit atRow atInstruction typed encoded seen)
  | ConstAtom dst atom =>
    exact @transfer_const_atom _ fi _ _ _ _ _ _ _ _ defines run (fun _ seen =>
      reference_transfer_const_atom checked fit atRow atInstruction seen)
  | ConstNil dst =>
    exact @transfer_const_nil _ fi _ _ _ _ _ _ _ defines run (fun _ seen =>
      reference_transfer_const_nil checked fit atRow atInstruction seen)
  | ConstFloatBits dst bits =>
    exact @transfer_const_float _ fi _ _ _ _ _ _ _ _ defines run (fun _ seen =>
      reference_transfer_const_float checked fit atRow atInstruction seen)
  | ConstLiteral dst id =>
    simp only [opt.facts.transfer, bind_eq_ok] at run
    obtain ⟨fact, learned, stored⟩ := run
    exact @singleton_transfer_facts _ fi dst fact definitions out defines stored (fun _ seen =>
      reference_transfer_literal checked fit atRow atInstruction link learned (fun _ found => valid.literalFits found) seen)
  | MakeTuple dst elements needsCheck =>
    simp only [opt.facts.transfer, lift, bind_ok] at run
    refine @singleton_transfer_facts _ fi dst _ definitions out defines run ?_
    intro value seen
    rw [reference_transfer_make_tuple checked fit atRow atInstruction seen]
    change elements.val.length = (UScalar.cast .U32 elements.len).val
    have fits := valid.tupleFits atRow atInstruction
    symm
    exact InterfProofs.cast_u32 elements.len (by
      change elements.val.length ≤ U32.max
      scalar_tac)
  | BoxI64 dst src =>
    exact @transfer_box_i64 _ fi _ _ _ _ _ _ _ _ defines run (fun read seen =>
      reference_transfer_box_i64 checked fit edgeFit atRow atInstruction known atFacts read seen)
  | UnboxI64 dst src fail =>
    refine @transfer_unbox_i64 _ fi _ _ _ _ _ _ _ _ _ defines run ?_ ?_
    · intro fact value read seen
      exact (reference_transfer_unbox_i64 checked fit edgeFit atRow atInstruction known atFacts seen).1 fact read
    · intro value seen
      exact (reference_transfer_unbox_i64 checked fit edgeFit atRow atInstruction known atFacts seen).2
  | Add dst lhs rhs failure =>
    refine reference_arithmetic_transfer (op := .add) checked fit edgeFit atRow atInstruction known atFacts
      run defines ?_
    intro value enabled typed seen
    cases failure with
    | none => cases enabled
    | some exit => exact valid.checked (op := .add) atRow atInstruction typed seen
  | Sub dst lhs rhs failure =>
    refine reference_arithmetic_transfer (op := .sub) checked fit edgeFit atRow atInstruction known atFacts
      run defines ?_
    intro value enabled typed seen
    cases failure with
    | none => cases enabled
    | some exit => exact valid.checked (op := .sub) atRow atInstruction typed seen
  | Mul dst lhs rhs failure =>
    refine reference_arithmetic_transfer (op := .mul) checked fit edgeFit atRow atInstruction known atFacts
      run defines ?_
    intro value enabled typed seen
    cases failure with
    | none => cases enabled
    | some exit => exact valid.checked (op := .mul) atRow atInstruction typed seen
  | IntDiv dst lhs rhs fail =>
    exact reference_division_transfer (rem := false) checked fit edgeFit atRow atInstruction known atFacts run defines
  | IntRem dst lhs rhs fail =>
    exact reference_division_transfer (rem := true) checked fit edgeFit atRow atInstruction known atFacts run defines
  | CmpEq dst lhs rhs =>
    exact reference_comparison_transfer (equality := true) checked fit edgeFit atRow atInstruction known atFacts run defines
  | CmpLt dst lhs rhs =>
    exact reference_comparison_transfer (equality := false) checked fit edgeFit atRow atInstruction known atFacts run defines
  | CallDirect dsts callee args failure =>
    exact reference_call_transfer (returns.symm ▸ returned) atRow atInstruction run defines
  | Prim dsts op args fail =>
    refine reference_transfer_primitive checked fit edgeFit atRow atInstruction known atFacts ?_ builtins run defines
    intro isFloat
    subst op
    exact float atRow atTable visited atInstruction atFacts
  | _ =>
    apply any_transfer
    intro fact member
    simp only [opt.facts.transfer, bind_eq_ok] at run
    first
    | obtain ⟨one, written, appended⟩ := run
      rw [push_ok _ _ _ appended, push_ok _ _ _ written] at member
      simpa using member
    | rw [push_ok _ _ _ run] at member
      exact List.mem_singleton.mp member
    | cases Result.ok_injective run
      cases member

/-- The reference writes and incoming edges justify each actual transfer. -/
theorem reference_rederive_transfers {initial : opt.facts.Facts}
    (functionAt : p.functions.val[fi.val]? = some f)
    (link : code.link = CoreToFullSsa.programLink p)
    (checked : ssa.verify.verify_code f = ok 0#u8)
    (fit : instructionCount f.blocks.val < 2 ^ 32)
    (rowFit : f.blocks.val.length < 2 ^ 32)
    (edgeFit : ∀ g, ssa.verify.build_segments f = ok g → g.slist.val.length < 2 ^ 32)
    (orderFit : ∀ cfg, opt.cfg.build f = ok cfg → cfg.rpo.val.length < 2 ^ 32)
    (valid : ReferenceTransferInput code runtime fi p)
    (builtins : BifDestinationFacts code runtime fi)
    (float : FoldFloatTestsAreBoxed code runtime p fi initial)
    (returned : CallDestinationFacts code runtime fi initial.rets) :
    RederiveTransfers (ReferenceSlotValues code runtime fi) p fi initial := by
  constructor
  · intro original row block start found atRow atTable
    cases Option.some.inj (found.symm.trans functionAt)
    exact @reference_instruction_transfer _ p program f fi base code runtime initial row block start
      link checked fit edgeFit valid builtins float returned atRow atTable
  · intro original graph defs edges row block found built definitions predecessors nonentry atRow
    cases Option.some.inj (found.symm.trans functionAt)
    exact @reference_parameter_transfer _ program f base code runtime fi graph row block defs edges checked
      fit rowFit edgeFit built (orderFit graph built) definitions predecessors nonentry atRow

/-- Discharge the production rederivation from source writes, actual incoming
edges and the caller's initial return table. -/
theorem reference_rederive {initial final : opt.facts.Facts}
    (functionAt : p.functions.val[fi.val]? = some f)
    (link : code.link = CoreToFullSsa.programLink p)
    (checked : ssa.verify.verify_code f = ok 0#u8)
    (fit : instructionCount f.blocks.val < 2 ^ 32)
    (rowFit : f.blocks.val.length < 2 ^ 32)
    (edgeFit : ∀ g, ssa.verify.build_segments f = ok g → g.slist.val.length < 2 ^ 32)
    (orderFit : ∀ cfg, opt.cfg.build f = ok cfg → cfg.rpo.val.length < 2 ^ 32)
    (valid : ReferenceTransferInput code runtime fi p)
    (builtins : BifDestinationFacts code runtime fi)
    (float : FoldFloatTestsAreBoxed code runtime p fi initial)
    (returned : CallDestinationFacts code runtime fi initial.rets)
    (known : ValueFacts (ReferenceSlotValues code runtime fi) initial.vals)
    (run : opt.fold.rederive p fi initial = ok final) :
    ValueFacts (ReferenceSlotValues code runtime fi) final.vals :=
  (production_rederive (reference_rederive_transfers functionAt link checked fit rowFit edgeFit orderFit
    valid builtins float returned) known run).1

end BeamcProofs.Opt.FullPassSound.Fold
