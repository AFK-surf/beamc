import BeamcProofs.Opt.FullPassSound.Fold.ConcreteTransfers
import BeamcProofs.Opt.FullPassSound.Fold.Rederive
import BeamcProofs.Opt.FullPassSound.Fold.RederiveTransferRanges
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
    f.val_types.val[dst.val]? = some .Term ∨ f.val_types.val[dst.val]? = some .I64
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

private theorem rederive_instruction_step_ranges (code : ReferenceFunctionCode program f base)
    {row : Nat} {block : ssa.SsaBlock} {a b : RederiveCursor}
    (constants : ∀ {row column : Nat} {block : ssa.SsaBlock} {dst : ssa.ValId} {n : I64},
      f.blocks.val[row]? = some block → block.instrs.val[column]? = some (.ConstSmall dst n) →
      fixMin ≤ n.val ∧ n.val ≤ fixMax)
    (atRow : f.blocks.val[row]? = some block)
    (step : rederiveInstructionStep fi f p.literals block.instrs a b)
    (ranges : FactsWellFormed a.1) : FactsWellFormed b.1 := by
  obtain ⟨instruction, table, atInstruction, atFacts, computed, _, updates, returns, _, _⟩ := step.transfer
  have tableFits : ∀ item ∈ table.val, FactWellFormed item := by
    intro item member
    obtain ⟨index, atSlot⟩ := List.mem_iff_getElem?.mp member
    exact ranges.1 atFacts atSlot
  refine ⟨merge_instruction_slot_facts (holds := fun _ _ => FactWellFormed) ranges.1
    ?_ meet_well_formed updates, returns.symm ▸ ranges.2⟩
  intro index destination fact defined atResult
  exact rederive_transfer_ranges (code := code) atRow atInstruction
    (fun _ _ shape => constants atRow (shape ▸ atInstruction)) tableFits ranges.2 computed atResult

private theorem rederive_loop1_ranges (code : ReferenceFunctionCode program f base)
    {row : Nat} {block : ssa.SsaBlock}
    {before after : opt.facts.Facts} {out out' : TransferOutputs}
    {dsts dsts' : TransferDestinations} {i : Usize}
    (constants : ∀ {row column : Nat} {block : ssa.SsaBlock} {dst : ssa.ValId} {n : I64},
      f.blocks.val[row]? = some block → block.instrs.val[column]? = some (.ConstSmall dst n) →
      fixMin ≤ n.val ∧ n.val ≤ fixMax)
    (atRow : f.blocks.val[row]? = some block)
    (ranges : FactsWellFormed before)
    (run : opt.fold.rederive_loop0_loop1 p.literals fi before f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types out dsts block.instrs i = ok (after, out', dsts')) :
    FactsWellFormed after := by
  unfold opt.fold.rederive_loop0_loop1 at run
  refine Extracted.loop_partial _ (fun state : RederiveCursor => FactsWellFormed state.1)
    (fun result => FactsWellFormed result.1) ?_ _ ranges _ run
  rintro ⟨current, curOut, curDsts, cursor⟩ curRanges
  constructor
  · rintro ⟨doneFacts, doneOut, doneDsts⟩ ended
    change opt.fold.rederive_loop0_loop1.body p.literals fi f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types block.instrs current curOut curDsts cursor =
      ok (.done (doneFacts, doneOut, doneDsts)) at ended
    simp only [opt.fold.rederive_loop0_loop1.body] at ended
    split at ended
    · simp only [bind_eq_ok] at ended
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ended⟩ := ended
      cases Result.ok_injective ended
    · cases Result.ok_injective ended
      exact curRanges
  · rintro ⟨nextFacts, nextOut, nextDsts, nextCursor⟩ step
    have hstep : rederiveInstructionStep fi f p.literals block.instrs
        (current, curOut, curDsts, cursor) (nextFacts, nextOut, nextDsts, nextCursor) := step
    exact rederive_instruction_step_ranges code constants atRow hstep curRanges

private theorem rederive_param_loop_keeps_instrs {cfg : opt.cfg.Cfg} {defs : alloc.vec.Vec opt.cfg.DefSite}
    {edges : RederiveIncoming} {row k : Usize} {block : ssa.SsaBlock}
    {before after : opt.facts.Facts} {instrs : alloc.vec.Vec ssa.SsaInstr}
    (run : opt.fold.rederive_loop0_loop0 fi before f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types cfg.succs cfg.preds cfg.rpo cfg.rpo_index
      cfg.idom cfg.dom_pre cfg.dom_last defs edges row block k = ok (after, instrs)) :
    instrs = block.instrs := by
  unfold opt.fold.rederive_loop0_loop0 at run
  refine Extracted.loop_partial _ (fun _ : opt.facts.Facts × Usize => True)
    (fun result => result.2 = block.instrs) ?_ _ trivial _ run
  rintro ⟨cur, idx⟩ _
  constructor
  · rintro ⟨doneFacts, doneInstrs⟩ ended
    simp only [opt.fold.rederive_loop0_loop0.body] at ended
    split at ended
    · simp [bind_eq_ok] at ended
    · cases Result.ok_injective ended; rfl
  · intro _ _; trivial

private theorem rederive_row_step_ranges (code : ReferenceFunctionCode program f base)
    {cfg : opt.cfg.Cfg} {defs : alloc.vec.Vec opt.cfg.DefSite}
    {edges : RederiveIncoming} {before after : RederiveCursor}
    (constants : ∀ {row column : Nat} {block : ssa.SsaBlock} {dst : ssa.ValId} {n : I64},
      f.blocks.val[row]? = some block → block.instrs.val[column]? = some (.ConstSmall dst n) →
      fixMin ≤ n.val ∧ n.val ≤ fixMax)
    (ranges : FactsWellFormed before.1)
    (step : rederiveRowStep p fi f cfg defs edges before after) :
    FactsWellFormed after.1 := by
  obtain ⟨beforeFacts, out, dsts, r⟩ := before
  obtain ⟨afterFacts, out', dsts', next⟩ := after
  have run := step
  unfold rederiveRowStep at run
  simp only [opt.fold.rederive_loop0.body] at run
  split at run
  swap
  · cases Result.ok_injective run
  rw [bind_eq_ok] at run
  obtain ⟨number, _, run⟩ := run
  simp only [lift, bind_ok] at run
  rw [bind_eq_ok] at run
  obtain ⟨block, stored, run⟩ := run
  let index : Usize := UScalar.cast .Usize number
  have blockAt : f.blocks.val[index.val]? = some block := vector_index.mp stored
  by_cases entry : index = 0#usize
  · have test : (index != 0#usize) = false := by simp [entry]
    change (if (index != 0#usize) = true then _ else _) = _ at run
    rw [test] at run
    simp only [Bool.false_eq_true, ↓reduceIte, rederive_entry_loop] at run
    rw [bind_eq_ok] at run
    obtain ⟨⟨learned, outputs, written⟩, scanned, run⟩ := run
    change Std.bind (r + 1#usize) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨_, _, run⟩ := run
    cases Result.ok_injective run
    exact rederive_loop1_ranges code constants blockAt ranges scanned
  · have test : (index != 0#usize) = true := by simp [entry]
    change (if (index != 0#usize) = true then _ else _) = _ at run
    rw [test, ite_eq_left (rfl : true = true), bind_eq_ok] at run
    obtain ⟨⟨updated, instrs⟩, parameters, run⟩ := run
    have paramRanges := rederive_parameter_ranges (f := f) (cfg := cfg) ranges parameters
    have instrsEq := rederive_param_loop_keeps_instrs parameters
    subst instrs
    change Std.bind (opt.fold.rederive_loop0_loop1 p.literals fi updated f.id f.mod_atom f.fun_atom
      f.arity f.conv f.param_types f.ret_types f.blocks f.val_types out dsts block.instrs 0#usize) _ =
      _ at run
    rw [bind_eq_ok] at run
    obtain ⟨⟨learned, outputs, written⟩, scanned, run⟩ := run
    change Std.bind (r + 1#usize) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨_, _, run⟩ := run
    cases Result.ok_injective run
    exact rederive_loop1_ranges code constants blockAt paramRanges scanned

private theorem rederive_row_walk_ranges (code : ReferenceFunctionCode program f base)
    {cfg : opt.cfg.Cfg} {defs : alloc.vec.Vec opt.cfg.DefSite}
    {edges : RederiveIncoming} {start before : RederiveCursor}
    (constants : ∀ {row column : Nat} {block : ssa.SsaBlock} {dst : ssa.ValId} {n : I64},
      f.blocks.val[row]? = some block → block.instrs.val[column]? = some (.ConstSmall dst n) →
      fixMin ≤ n.val ∧ n.val ≤ fixMax)
    (startRanges : FactsWellFormed start.1)
    (walk : Relation.ReflTransGen (rederiveRowStep p fi f cfg defs edges) start before) :
    FactsWellFormed before.1 := by
  induction walk with
  | refl => exact startRanges
  | tail _ step ih => exact rederive_row_step_ranges code constants ih step

private theorem rederive_row_visit_ranges (code : ReferenceFunctionCode program f base)
    {initial : opt.facts.Facts}
    {row : Usize} {block : ssa.SsaBlock} {start cursor : RederiveCursor}
    (constants : ∀ {row column : Nat} {block : ssa.SsaBlock} {dst : ssa.ValId} {n : I64},
      f.blocks.val[row]? = some block → block.instrs.val[column]? = some (.ConstSmall dst n) →
      fixMin ≤ n.val ∧ n.val ≤ fixMax)
    (initialRanges : FactsWellFormed initial)
    (atRow : f.blocks.val[row.val]? = some block)
    (atTable : RederiveRowVisit p fi initial f row block start)
    (visited : Relation.ReflTransGen (rederiveInstructionStep fi f p.literals block.instrs) start cursor) :
    FactsWellFormed cursor.1 := by
  obtain ⟨cfg, defs, edges, before, id, _, _, _, rowWalk, _, _, entry⟩ := atTable
  have beforeRanges : FactsWellFormed before.1 :=
    rederive_row_walk_ranges code constants initialRanges rowWalk
  have startRanges : FactsWellFormed start.1 := by
    have hEntry := entry.2.2.2
    split at hEntry
    · exact hEntry.symm ▸ beforeRanges
    · exact rederive_parameter_ranges (f := f) (cfg := cfg) beforeRanges hEntry
  induction visited with
  | refl => exact startRanges
  | tail _ step ih => exact rederive_instruction_step_ranges code constants atRow step ih

private theorem reference_instruction_transfer {initial : opt.facts.Facts}
    {row : Usize} {block : ssa.SsaBlock} {start : RederiveCursor}
    (link : code.link = CoreToFullSsa.programLink (funIndex := none) p)
    (checked : ssa.verify.verify_code f = ok 0#u8)
    (fit : instructionCount f.blocks.val < 2 ^ 32)
    (edgeFit : ∀ g, ssa.verify.build_segments f = ok g → g.slist.val.length < 2 ^ 32)
    (valid : ReferenceTransferInput code runtime fi p)
    (builtins : BifDestinationFacts code runtime fi)
    (float : FoldFloatTestsAreBoxed code runtime p fi initial)
    (returned : CallDestinationFacts code runtime fi initial.rets)
    (constants : ∀ {row column : Nat} {block : ssa.SsaBlock} {dst : ssa.ValId} {n : I64},
      f.blocks.val[row]? = some block → block.instrs.val[column]? = some (.ConstSmall dst n) →
      fixMin ≤ n.val ∧ n.val ≤ fixMax)
    (initialRanges : FactsWellFormed initial)
    (atRow : f.blocks.val[row.val]? = some block)
    (atTable : RederiveRowVisit p fi initial f row block start) :
    InstructionTransfer (ReferenceSlotValues code runtime fi) fi f p.literals block.instrs start initial.rets := by
  intro cursor instruction table out definitions visited known returns atInstruction atFacts run defines
  cases instruction with
  | ConstSmall dst number =>
    have typed := valid.small atRow atInstruction
    exact @transfer_const_small _ fi _ _ _ _ _ _ _ _ defines run (fun _ seen =>
      reference_transfer_const_small checked fit atRow atInstruction typed seen)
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
    have cursorRanges := rederive_row_visit_ranges code constants initialRanges atRow atTable visited
    have tableFits : ∀ fact ∈ table.val, FactWellFormed fact := fun fact hf =>
      let ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hf; cursorRanges.1 atFacts hidx
    refine fun {_ _ _ _} => reference_transfer_primitive checked fit edgeFit atRow atInstruction known atFacts tableFits ?_ builtins run defines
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
    (link : code.link = CoreToFullSsa.programLink (funIndex := none) p)
    (checked : ssa.verify.verify_code f = ok 0#u8)
    (fit : instructionCount f.blocks.val < 2 ^ 32)
    (rowFit : f.blocks.val.length < 2 ^ 32)
    (edgeFit : ∀ g, ssa.verify.build_segments f = ok g → g.slist.val.length < 2 ^ 32)
    (orderFit : ∀ cfg, opt.cfg.build f = ok cfg → cfg.rpo.val.length < 2 ^ 32)
    (valid : ReferenceTransferInput code runtime fi p)
    (builtins : BifDestinationFacts code runtime fi)
    (float : FoldFloatTestsAreBoxed code runtime p fi initial)
    (returned : CallDestinationFacts code runtime fi initial.rets)
    (constants : ∀ {row column : Nat} {block : ssa.SsaBlock} {dst : ssa.ValId} {n : I64},
      f.blocks.val[row]? = some block → block.instrs.val[column]? = some (.ConstSmall dst n) →
      fixMin ≤ n.val ∧ n.val ≤ fixMax)
    (initialRanges : FactsWellFormed initial) :
    RederiveTransfers (ReferenceSlotValues code runtime fi) p fi initial := by
  constructor
  · intro original row block start found atRow atTable
    cases Option.some.inj (found.symm.trans functionAt)
    exact @reference_instruction_transfer _ p program f fi base code runtime initial row block start
      link checked fit edgeFit valid builtins float returned constants initialRanges atRow atTable
  · intro original graph defs edges row block found built definitions predecessors nonentry atRow
    cases Option.some.inj (found.symm.trans functionAt)
    exact @reference_parameter_transfer _ program f base code runtime fi graph row block defs edges checked
      fit rowFit edgeFit built (orderFit graph built) definitions predecessors nonentry atRow

/-- Discharge the production rederivation from source writes, actual incoming
edges and the caller's initial return table. -/
theorem reference_rederive {initial final : opt.facts.Facts}
    (functionAt : p.functions.val[fi.val]? = some f)
    (link : code.link = CoreToFullSsa.programLink (funIndex := none) p)
    (checked : ssa.verify.verify_code f = ok 0#u8)
    (fit : instructionCount f.blocks.val < 2 ^ 32)
    (rowFit : f.blocks.val.length < 2 ^ 32)
    (edgeFit : ∀ g, ssa.verify.build_segments f = ok g → g.slist.val.length < 2 ^ 32)
    (orderFit : ∀ cfg, opt.cfg.build f = ok cfg → cfg.rpo.val.length < 2 ^ 32)
    (valid : ReferenceTransferInput code runtime fi p)
    (builtins : BifDestinationFacts code runtime fi)
    (float : FoldFloatTestsAreBoxed code runtime p fi initial)
    (returned : CallDestinationFacts code runtime fi initial.rets)
    (constants : ∀ {row column : Nat} {block : ssa.SsaBlock} {dst : ssa.ValId} {n : I64},
      f.blocks.val[row]? = some block → block.instrs.val[column]? = some (.ConstSmall dst n) →
      fixMin ≤ n.val ∧ n.val ≤ fixMax)
    (initialRanges : FactsWellFormed initial)
    (known : ValueFacts (ReferenceSlotValues code runtime fi) initial.vals)
    (run : opt.fold.rederive p fi initial = ok final) :
    ValueFacts (ReferenceSlotValues code runtime fi) final.vals :=
  (production_rederive (reference_rederive_transfers functionAt link checked fit rowFit edgeFit orderFit
    valid builtins float returned constants initialRanges) known run).1

end BeamcProofs.Opt.FullPassSound.Fold
