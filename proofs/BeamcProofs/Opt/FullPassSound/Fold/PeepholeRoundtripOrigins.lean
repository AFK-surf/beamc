import BeamcProofs.Opt.FullPassSound.Fold.PeepholeOriginReads
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeValues

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand slot)

variable {program : Program} {f : ssa.SsaFunction} {base row column : Nat}
  {code : ReferenceFunctionCode program f base} {runtime : Runtime World} {block : ssa.SsaBlock}
  {dst src : ssa.ValId} {state : State World} {process : Process World}
  {args : List FullVal} {callers : List Continuation}

private theorem unary_origin {instruction : ssa.SsaInstr} {op : Prim} {fail : Option Nat}
    {relates : Option FullVal → Option FullVal → Prop}
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[column]? = some instruction)
    (defines : dst ∈ verifierDestinations instruction)
    (lowered : CoreToFullSsa.instr f base code.entry.params.val instruction code.link =
      some (.prim ⟨op, [operand code.entry.params.val src], [slot code.entry.params.val dst], fail⟩))
    (distinct : dst ≠ src)
    (history : ReferenceRun code.cfg runtime program process args callers state)
    (available : ReferenceValueInScope code dst state.frame.point.pc)
    (inputScope : ReferenceValueInScope code src (blockPc f base row + column))
    (arity : ∀ (before : State World) values result after trace,
      op.eval runtime before.currentModule before.process values = .values [result] after trace → values.length = 1)
    (valid : ∀ (before : State World) value result after trace,
      op.eval runtime before.currentModule before.process [value] = .values [result] after trace →
      relates (some result) (some value)) :
    relates (state.frame.regs (slot code.entry.params.val dst))
      (state.frame.regs (slot code.entry.params.val src)) := by
  refine reference_primitive_operand_origin (operandIndex := 0) code verified fits atRow atInstruction
    defines lowered rfl rfl distinct ?_ history available inputScope
  intro before operands value result after trace atValue acted
  cases operands with
  | nil => cases atValue
  | cons first rest =>
    have same : first = value := Option.some.inj atValue
    subst first
    cases rest with
    | nil => exact valid before value result after trace acted
    | cons second tail =>
      have width := arity before (value :: second :: tail) result after trace acted
      simp at width

/-- At a dominated use of a real BoxI64 definition, the original registers
still contain the very raw integer and boxed value from that write. -/
theorem reference_integer_box_origin
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[column]? = some (.BoxI64 dst src))
    (distinct : dst ≠ src)
    (history : ReferenceRun code.cfg runtime program process args callers state)
    (available : ReferenceValueInScope code dst state.frame.point.pc)
    (inputScope : ReferenceValueInScope code src (blockPc f base row + column)) :
    ∃ raw : Int64,
      (operand code.entry.params.val dst).read state.frame.regs = some (.int raw.toInt) ∧
      (operand code.entry.params.val src).read state.frame.regs = some (.i64 raw) := by
  apply unary_origin (op := .boxI64) (relates := fun boxed raw => ∃ n : Int64,
    boxed = some (.int n.toInt) ∧ raw = some (.i64 n)) verified fits atRow atInstruction
    List.mem_cons_self rfl distinct history available inputScope
  · intro before values result after trace evaluated
    cases values with
    | nil => cases evaluated
    | cons first rest =>
      cases rest with
      | nil => rfl
      | cons second tail => cases first <;> simp [Prim.eval] at evaluated
  intro before value result after trace evaluated
  cases value <;> try solve | cases evaluated
  rename_i raw
  cases evaluated
  exact ⟨raw, rfl, rfl⟩

/-- At a dominated use of a real UnboxI64 definition, the original term
can be recovered from the raw value and the established fixnum bounds. -/
theorem reference_integer_unbox_origin {failure : ssa.BlockId} {fail : Option Nat}
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[column]? = some (.UnboxI64 dst src failure))
    (lowered : CoreToFullSsa.instr f base code.entry.params.val (.UnboxI64 dst src failure) code.link =
      some (.prim ⟨.unboxI64, [operand code.entry.params.val src], [slot code.entry.params.val dst], fail⟩))
    (distinct : dst ≠ src)
    (history : ReferenceRun code.cfg runtime program process args callers state)
    (available : ReferenceValueInScope code dst state.frame.point.pc)
    (inputScope : ReferenceValueInScope code src (blockPc f base row + column)) :
    ∃ raw : Int64,
      (operand code.entry.params.val dst).read state.frame.regs = some (.i64 raw) ∧
      (operand code.entry.params.val src).read state.frame.regs = some (.int raw.toInt) := by
  apply unary_origin (relates := fun raw boxed => ∃ n : Int64,
    raw = some (.i64 n) ∧ boxed = some (.int n.toInt)) verified fits atRow atInstruction
    List.mem_cons_self lowered distinct history available inputScope
  · intro before values result after trace evaluated
    cases values with
    | nil => cases evaluated
    | cons first rest =>
      cases rest with
      | nil => rfl
      | cons second tail => cases first <;> simp [Prim.eval] at evaluated
  intro before value result after trace evaluated
  cases value <;> try solve | cases evaluated
  rename_i term
  change (if fixMin ≤ term ∧ term ≤ fixMax
    then PrimOutcome.values [.i64 (Int64.ofInt term)] before.process []
    else PrimOutcome.failed ⟨.error, .atom atomBadarg, .nil⟩ before.process []) = _ at evaluated
  split at evaluated
  · rename_i bounds
    cases evaluated
    refine ⟨Int64.ofInt term, rfl, ?_⟩
    have exactCast := Int64.toInt_ofInt_of_le (n := term)
      (by unfold fixMin at bounds; omega) (by unfold fixMax at bounds; omega)
    simp only [exactCast]
  · cases evaluated

private theorem unary_float_arity (unbox : Bool) (runtime : Runtime World) (caller : Nat)
    (before : Process World) (values : List FullVal) {result : FullVal} {after : Process World} {trace : Trace}
    (eval : Prim.eval runtime caller before (if unbox then .floatUnbox else .floatBox) values =
      .values [result] after trace) : values.length = 1 := by
  cases unbox <;> cases values with
  | nil => cases eval
  | cons first rest =>
    cases rest with
    | nil => rfl
    | cons second tail => cases first <;> simp [Prim.eval] at eval

/-- Both raw and boxed registers at a dominated use still contain the
same floating-point bits observed by the actual conversion. -/
theorem reference_float_conversion_origin {dsts operands : alloc.vec.Vec ssa.ValId}
    {fail : Option ssa.BlockId} {exit : Option Nat} (unbox : Bool)
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[column]? =
      some (.Prim dsts (if unbox then .FloatUnbox else .FloatBox) operands fail))
    (written : dsts.val = [dst])
    (lowered : CoreToFullSsa.instr f base code.entry.params.val
      (.Prim dsts (if unbox then .FloatUnbox else .FloatBox) operands fail) code.link =
      some (.prim ⟨if unbox then .floatUnbox else .floatBox,
        [operand code.entry.params.val src], [slot code.entry.params.val dst], exit⟩))
    (distinct : dst ≠ src)
    (history : ReferenceRun code.cfg runtime program process args callers state)
    (available : ReferenceValueInScope code dst state.frame.point.pc)
    (inputScope : ReferenceValueInScope code src (blockPc f base row + column)) :
    ∃ bits : UInt64,
      (operand code.entry.params.val dst).read state.frame.regs =
        some (if unbox then .f64 bits else .floatBits bits) ∧
      (operand code.entry.params.val src).read state.frame.regs =
        some (if unbox then .floatBits bits else .f64 bits) := by
  refine unary_origin (relates := fun result input => ∃ bits : UInt64,
    result = some (if unbox then .f64 bits else .floatBits bits) ∧
    input = some (if unbox then .floatBits bits else .f64 bits)) verified fits atRow atInstruction
    (by simp [verifierDestinations, written]) lowered distinct history available inputScope ?_ ?_
  · intro before values result after trace eval
    exact unary_float_arity unbox runtime before.currentModule before.process values eval
  intro before value result after trace eval
  cases unbox <;> cases value <;> try solve | cases eval
  all_goals
    rename_i bits
    cases eval
    exact ⟨bits, rfl, rfl⟩

end BeamcProofs.Opt.FullPassSound.Fold
