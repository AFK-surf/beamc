import BeamcProofs.Opt.Extracted.SpecLoopFast
import BeamcProofs.Opt.Extracted.DualAbiSimulation
import BeamcProofs.Opt.Extracted.SpecretRefinement

namespace BeamcProofs.Opt.Extracted.SpecLoop

open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open ProgramSimulation ForwardRewrite
open Aeneas.Std BeamcCore.Opt

variable {World : Type}

def arithmeticOp (code : U8) : I64Op :=
  if code = 0#u8 then .add else if code = 1#u8 then .sub else .mul

def boxedOp : I64Op → Prim
  | .add => .add
  | .sub => .sub
  | .mul => .mul

theorem boxed_arithmetic (runtime : Runtime World) (caller : Nat) (process : Process World)
    (op : I64Op) (a b : Int64) :
    (boxedOp op).eval runtime caller process [.int a.toInt, .int b.toInt] =
      .values [.int (op.eval a.toInt b.toInt)] process := by
  have same : boxedOp op = op.boxedPrim := by cases op <;> rfl
  rw [same]
  exact Prim.eval_boxedPrim_int _ _ _ op _ _ (intFits_int64_op op a b)

/-- The raw result and its boxed copy agree with the Erlang integer
operation, including results beyond the fixnum range. -/
theorem checked_arithmetic (runtime : Runtime World) (caller : Nat) (process : Process World)
    (op : I64Op) (a b : Int64)
    (bounds : Int64.minValue.toInt ≤ op.eval a.toInt b.toInt ∧
      op.eval a.toInt b.toInt ≤ Int64.maxValue.toInt) :
    ∃ raw, (.checkedI64 op : Prim).eval runtime caller process [.i64 a, .i64 b] = .values [.i64 raw] process ∧
      Prim.boxI64.eval runtime caller process [.i64 raw] =
        (boxedOp op).eval runtime caller process [.int a.toInt, .int b.toInt] := by
  rw [boxed_arithmetic]
  exact Specret.checked_shadow runtime caller process op a b bounds

def recoveryState (runtime : Runtime World) (s : State World) (destination : Nat) : State World :=
  let cost := if destination ≤ s.frame.point.pc then 1 else 0
  let budget := (charge runtime.sliceReds s.process.reds cost).2
  { s.atPc destination with process := { s.process with reds := budget } }

/-- Run the actual checked overflow edge without advancing the source
iteration. The charge on a backward edge remains in the target's budget. -/
theorem overflow_step {runtime : Runtime World} {program : Program} {s : State World}
    {op : I64Op} {lhs rhs : Operand} {dst deopt : Nat} {a b : Int64}
    (code : CoreToFullSsa.codeAt program s = some (.prim ⟨.checkedI64 op, [lhs, rhs], [dst], some deopt⟩))
    (left : lhs.read s.frame.regs = some (.i64 a)) (right : rhs.read s.frame.regs = some (.i64 b))
    (overflow : ¬ (Int64.minValue.toInt ≤ op.eval a.toInt b.toInt ∧
      op.eval a.toInt b.toInt ≤ Int64.maxValue.toInt)) :
    Specret.ReplayStep runtime program s (recoveryState runtime s deopt) :=
  Specret.ReplayStep.failure code (by simp [left, right])
    (Specret.checked_abandon runtime s.currentModule s.process op a b overflow) rfl

theorem checked_step {runtime : Runtime World} {program : Program} {s : State World}
    {op : I64Op} {lhs rhs : Operand} {dst : Nat} {failure : Option Nat} {a b : Int64}
    (code : CoreToFullSsa.codeAt program s = some (.prim ⟨.checkedI64 op, [lhs, rhs], [dst], failure⟩))
    (left : lhs.read s.frame.regs = some (.i64 a)) (right : rhs.read s.frame.regs = some (.i64 b))
    (bounds : Int64.minValue.toInt ≤ op.eval a.toInt b.toInt ∧
      op.eval a.toInt b.toInt ≤ Int64.maxValue.toInt) :
    Specret.ReplayStep runtime program s (s.advance.withRegs
      (s.frame.regs.write dst (.i64 (Int64.ofInt (op.eval a.toInt b.toInt))))) := by
  refine Specret.ReplayStep.primitive (args := [.i64 a, .i64 b])
    (values := [.i64 (Int64.ofInt (op.eval a.toInt b.toInt))]) code (by simp [left, right]) ?_ rfl
  · change (if _ then _ else _) = _
    rw [ite_eq_left bounds]

/-- An exit-free (wrapping) I64 row replays as one silent step; in range it
writes the exact result. -/
theorem wrap_step {runtime : Runtime World} {program : Program} {s : State World}
    {op : I64Op} {lhs rhs : Operand} {dst : Nat} {failure : Option Nat} {a b : Int64}
    (code : CoreToFullSsa.codeAt program s = some (.prim ⟨.wrapI64 op, [lhs, rhs], [dst], failure⟩))
    (left : lhs.read s.frame.regs = some (.i64 a)) (right : rhs.read s.frame.regs = some (.i64 b)) :
    Specret.ReplayStep runtime program s (s.advance.withRegs
      (s.frame.regs.write dst (.i64 (Int64.ofInt (op.eval a.toInt b.toInt))))) :=
  Specret.ReplayStep.primitive (args := [.i64 a, .i64 b])
    (values := [.i64 (Int64.ofInt (op.eval a.toInt b.toInt))]) code (by simp [left, right]) rfl rfl

theorem entry_step {runtime : Runtime World} {program : Program} {s : State World}
    {operand : Operand} {dst failure : Nat} {n : Int}
    (code : CoreToFullSsa.codeAt program s = some (.prim ⟨.unboxI64, [operand], [dst], some failure⟩))
    (read : operand.read s.frame.regs = some (.int n))
    (bounds : fixMin ≤ n ∧ n ≤ fixMax) :
    Specret.ReplayStep runtime program s (s.advance.withRegs (s.frame.regs.write dst (.i64 (Int64.ofInt n)))) ∧
      (Int64.ofInt n).toInt = n := by
  have eval : Prim.unboxI64.eval runtime s.currentModule s.process [.int n] =
      .values [.i64 (Int64.ofInt n)] s.process := by
    change (if _ then _ else _) = _
    rw [ite_eq_left bounds]
  exact ⟨DualAbi.conversion_step code read eval rfl,
    FullVal.int.inj (Specret.unbox_shadow (value := .int n) runtime s.currentModule s.process eval).symm⟩

theorem box_step {runtime : Runtime World} {program : Program} {s : State World}
    {operand : Operand} {dst : Nat} {raw : Int64}
    (code : CoreToFullSsa.codeAt program s = some (.prim ⟨.boxI64, [operand], [dst], none⟩))
    (read : operand.read s.frame.regs = some (.i64 raw)) :
    Specret.ReplayStep runtime program s (s.advance.withRegs (s.frame.regs.write dst (.int raw.toInt))) :=
  DualAbi.conversion_step code read rfl rfl

/-- Enter the appended resume worker with the ordered recovery arguments,
keeping the caller's continuation. The only event is a scheduler charge. -/
theorem resume_tail_step {runtime : Runtime World} {program : Program} {s : State World}
    {pc : Nat} {reps : List CallRep} {args : List Operand} {values : List FullVal}
    (code : CoreToFullSsa.codeAt program s = some (.control (.callWorker pc reps args .tail)))
    (read : args.mapM (Operand.read s.frame.regs) = some values)
    (abi : CallRep.acceptsAll reps values = true) :
    Specret.ReplayStep runtime program s (DualAbi.entered runtime s pc values .tail) := by
  apply Specret.ReplayStep.control (cost := 1)
  · refine ⟨?_, rfl⟩
    change (match CoreToFullSsa.codeAt program s with
      | none => TracedStep.stuck | some row => exec runtime program s row) = _
    rw [code]
    simp only [exec, execTerm, read, abi, ↓reduceIte, callLocal, enterCall, DualAbi.entered,
      TracedStep.prepend, List.append_nil]
    rfl
  · rfl

theorem match_reduction_check {runtime : Runtime World} {source target : Program}
    {related : State World → State World → Prop} {s t : State World} {cost : U32}
    (left : CoreToFullSsa.codeAt source s = some (.control (.checkReductions cost.val)))
    (right : CoreToFullSsa.codeAt target t = some (.control (.checkReductions cost.val)))
    (joined : related (s.charge runtime cost.val).2.advance (t.charge runtime cost.val).2.advance) :
    MatchStep (step runtime source) related s (step runtime target t) :=
  InlineSimulation.match_transfer
    (UnrollSimulation.check_step runtime source s cost.val left)
    (UnrollSimulation.check_step runtime target t cost.val right) joined

end BeamcProofs.Opt.Extracted.SpecLoop
