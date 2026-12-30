import BeamcProofs.Opt.FullPassSound.Fold.ReferenceNumericTransfers
import BeamcProofs.Opt.FullPassSound.Fold.PrimitiveTransfer

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (operand slot)
open FactsProofs (gamma)

variable {program : Program} {f : ssa.SsaFunction} {base row column : Nat}
  {code : ReferenceFunctionCode program f base} {runtime : Runtime World} {fi : Usize}
  {block : ssa.SsaBlock} {dst lhs rhs : ssa.ValId} {value : FullVal}
  {facts : opt.facts.Facts} {table : alloc.vec.Vec witness.ValFact}
  {results : alloc.vec.Vec witness.ValFact} {destinations : alloc.vec.Vec ssa.ValId}
  {literals : alloc.vec.Vec ssa.LitNode}

local elab "coreLowering%" helper:ident : term => do
  let ns := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore ns (ns.append helper.getId))

/-- The two lowerings of ConstFloatBits have the same production fact. -/
theorem reference_transfer_const_float {bits : U64}
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[column]? = some (.ConstFloatBits dst bits))
    (realized : ReferenceSlotValues code runtime fi fi.val dst.val value) :
    factValue value = .float := by
  obtain ⟨actual, _, lowered⟩ := code.instruction_at atRow atInstruction
  simp only [CoreToFullSsa.instr] at lowered
  match kind : (coreLowering% valueType) f dst with
  | some .Term =>
    have compiled : CoreToFullSsa.instr f base code.entry.params.val
        (.ConstFloatBits dst bits) code.link = some (.prim
          ⟨.move, [.constant (.floatBits (UInt64.ofNat bits.val))], [slot code.entry.params.val dst], none⟩) := by
      simp only [CoreToFullSsa.instr, kind]
      rfl
    rw [reference_constant_write (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits atRow atInstruction List.mem_cons_self compiled realized]
    rfl
  | some .F64 =>
    have compiled : CoreToFullSsa.instr f base code.entry.params.val
        (.ConstFloatBits dst bits) code.link = some (.prim
          ⟨.move, [.constant (.f64 (UInt64.ofNat bits.val))], [slot code.entry.params.val dst], none⟩) := by
      simp only [CoreToFullSsa.instr, kind]
      rfl
    rw [reference_constant_write (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits atRow atInstruction List.mem_cons_self compiled realized]
    rfl
  | none => rw [kind] at lowered; cases lowered
  | some .I64 => rw [kind] at lowered; cases lowered
  | some .Bool => rw [kind] at lowered; cases lowered
  | some .RawHeapPtr => rw [kind] at lowered; cases lowered

/-- A tuple's fact counts the actual arguments consumed by the original
reference instruction. -/
theorem reference_transfer_make_tuple {elements : alloc.vec.Vec ssa.ValId} {needsCheck : Bool}
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[column]? = some (.MakeTuple dst elements needsCheck))
    (realized : ReferenceSlotValues code runtime fi fi.val dst.val value) :
    factValue value = .tuple elements.val.length := by
  have compiled : CoreToFullSsa.instr f base code.entry.params.val (.MakeTuple dst elements needsCheck)
      code.link = some (.prim ⟨.makeTuple, elements.val.map (operand code.entry.params.val),
        [slot code.entry.params.val dst], none⟩) := rfl
  obtain ⟨_, _, _, _, values, _, _, _, _, _, reads, evaluated⟩ :=
    reference_slot_write (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits atRow atInstruction List.mem_cons_self compiled rfl realized
  have same := (List.cons.inj (PrimOutcome.values.inj evaluated).1).1
  rw [← same]
  change FactsProofs.V.tuple values.length = _
  have length := (List.mapM_eq_some_iff_forall₂.mp reads).length_eq
  rw [List.length_map] at length
  rw [length]

/-- The single output of the concrete comparison transfer has the fact
proved from its actual two operand reads. -/
theorem reference_comparison_transfer {equality : Bool}
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments f = ok g → g.slist.val.length < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[column]? =
      some (if equality then .CmpEq dst lhs rhs else .CmpLt dst lhs rhs))
    (known : ValueFacts (ReferenceSlotValues code runtime fi) facts.vals)
    (stored : facts.vals.val[fi.val]? = some table)
    (transfer : opt.facts.transfer f literals.deref
      (if equality then .CmpEq dst lhs rhs else .CmpLt dst lhs rhs)
      table.deref facts.rets.deref (alloc.vec.Vec.new witness.ValFact) = ok results)
    (defines : opt.ir.instr_defs (if equality then .CmpEq dst lhs rhs else .CmpLt dst lhs rhs)
      (alloc.vec.Vec.new ssa.ValId) = ok destinations) :
    TransferFacts (ReferenceSlotValues code runtime fi) fi destinations results := by
  have pushDef : alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) dst = ok destinations := by
    cases equality <;> exact defines
  have computed : (do
      let left ← opt.facts.get table.deref lhs
      let right ← opt.facts.get table.deref rhs
      let test ← if equality then opt.facts.decide_eq left right else opt.facts.decide_lt left right
      let fact ← opt.facts.bool_fact test
      alloc.vec.Vec.push (alloc.vec.Vec.new witness.ValFact) fact) = ok results := by
    cases equality <;> exact transfer
  simp only [bind_eq_ok] at computed
  obtain ⟨left, readsLeft, right, readsRight, test, tested, fact, learned, pushed⟩ := computed
  refine @singleton_transfer_facts (ReferenceSlotValues code runtime fi)
    fi dst _ destinations results pushDef pushed ?_
  intro _ seen
  exact reference_transfer_comparison verified fits edgesFit atRow atInstruction known stored
      readsLeft readsRight tested learned seen

/-- The signed division and remainder transfers use the exact production
table reads and signed operation at the original instruction. -/
theorem reference_division_transfer {rem : Bool} {failure : ssa.BlockId}
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments f = ok g → g.slist.val.length < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[column]? =
      some (if rem then .IntRem dst lhs rhs failure else .IntDiv dst lhs rhs failure))
    (known : ValueFacts (ReferenceSlotValues code runtime fi) facts.vals)
    (stored : facts.vals.val[fi.val]? = some table)
    (transfer : opt.facts.transfer f literals.deref
      (if rem then .IntRem dst lhs rhs failure else .IntDiv dst lhs rhs failure)
      table.deref facts.rets.deref (alloc.vec.Vec.new witness.ValFact) = ok results)
    (defines : opt.ir.instr_defs (if rem then .IntRem dst lhs rhs failure else .IntDiv dst lhs rhs failure)
      (alloc.vec.Vec.new ssa.ValId) = ok destinations) :
    TransferFacts (ReferenceSlotValues code runtime fi) fi destinations results := by
  have pushDef : alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) dst = ok destinations := by
    cases rem <;> exact defines
  have computed : (do
      let left ← opt.facts.get table.deref lhs
      let right ← opt.facts.get table.deref rhs
      let fact ← divisionFact rem left right
      alloc.vec.Vec.push (alloc.vec.Vec.new witness.ValFact) fact) = ok results := by
    cases rem <;> exact transfer
  simp only [bind_eq_ok] at computed
  obtain ⟨left, readsLeft, right, readsRight, fact, learned, pushed⟩ := computed
  refine @singleton_transfer_facts (ReferenceSlotValues code runtime fi)
    fi dst _ destinations results pushDef pushed ?_
  intro _ seen
  exact (reference_transfer_division verified fits edgesFit atRow atInstruction known stored
      readsLeft readsRight learned seen).1

/-- Add/Sub/Mul take the checked-Term transfer only when production sees
an overflow continuation and a Term destination. -/
theorem reference_arithmetic_transfer {op : I64Op} {failure : Option ssa.BlockId}
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments f = ok g → g.slist.val.length < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[column]? = some (arithmeticInstruction op dst lhs rhs failure))
    (known : ValueFacts (ReferenceSlotValues code runtime fi) facts.vals)
    (stored : facts.vals.val[fi.val]? = some table)
    (transfer : opt.facts.transfer f literals.deref (arithmeticInstruction op dst lhs rhs failure)
      table.deref facts.rets.deref (alloc.vec.Vec.new witness.ValFact) = ok results)
    (defines : opt.ir.instr_defs (arithmeticInstruction op dst lhs rhs failure)
      (alloc.vec.Vec.new ssa.ValId) = ok destinations)
    (bounded : ∀ value, failure.isSome = true → opt.facts.is_term f dst = ok true →
      ReferenceSlotValues code runtime fi fi.val dst.val value →
      ∃ z, factValue value = .int z ∧ fixMin ≤ z ∧ z ≤ fixMax) :
    TransferFacts (ReferenceSlotValues code runtime fi) fi destinations results := by
  have pushDef : alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) dst = ok destinations := by
    cases op <;> exact defines
  let checked := if failure.isSome then opt.facts.is_term f dst else ok false
  have computed : (do
      let left ← opt.facts.get table.deref lhs
      let right ← opt.facts.get table.deref rhs
      let term ← checked
      let fact ← opt.facts.arith_fact (i64ArithmeticCode op) left right term
      alloc.vec.Vec.push (alloc.vec.Vec.new witness.ValFact) fact) = ok results := by
    cases op <;> cases failure <;>
      simpa [checked, arithmeticInstruction, i64ArithmeticCode, opt.facts.transfer,
        core.option.Option.is_some, Std.bind_assoc] using transfer
  simp only [bind_eq_ok] at computed
  obtain ⟨left, readsLeft, right, readsRight, term, typed, fact, learned, pushed⟩ := computed
  refine @singleton_transfer_facts (ReferenceSlotValues code runtime fi)
    fi dst _ destinations results pushDef pushed ?_
  intro value seen
  exact reference_transfer_arithmetic verified fits edgesFit atRow atInstruction known stored
      readsLeft readsRight learned (fun h => by
        subst term
        by_cases has : failure.isSome = true
        · exact bounded value has (by simpa only [checked, has, ite_true] using typed) seen
        · have invalid : (ok false : Result Bool) = ok true := by
            simpa only [checked, ite_eq_right has] using typed
          cases Result.ok_injective invalid) (fun hn => by
        have hs : failure.isSome = false := by cases failure <;> simp_all
        have unchecked : (ok false : Result Bool) = ok term := by
          simpa only [checked, hs, Bool.false_eq_true, ite_false] using typed
        exact (Result.ok_injective unchecked).symm) seen

end BeamcProofs.Opt.FullPassSound.Fold
