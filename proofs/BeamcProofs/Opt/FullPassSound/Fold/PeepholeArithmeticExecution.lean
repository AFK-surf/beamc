import BeamcProofs.Opt.FullPassSound.Fold.PeepholeArithmetic
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceRules
import BeamcProofs.Opt.FullPassSound.Stuttering

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa

theorem prim_step_with_result {runtime : Runtime World} {program : Program}
    {state : State World} {body : PrimBlock} {arguments : List FullVal} {result : FullVal}
    {slot : Nat} (loaded : (program.blocks state.currentModule)[state.frame.point.pc]? = some (.prim body))
    (read : body.args.mapM (Operand.read state.frame.regs) = some arguments)
    (value : body.op.eval runtime state.currentModule state.process arguments =
      .values [result] state.process [])
    (destination : body.replacements = [slot]) :
    step runtime program state = .next [] (state.advance.withRegs (state.frame.regs.write slot result)) := by
  simp only [step, loaded, exec, execPrim, read, value, destination]
  rfl

/-- The actual lowered raw operation and box execute a silent two-step
segment. They write exactly the raw result and the original boxed result. -/
theorem specialized_arithmetic_segment (runtime : Runtime World) (program : Program) (state : State World)
    (op : I64Op) (left right : Int64) (leftArg rightArg : Operand) (rawSlot dstSlot : Nat)
    {al ah bl bh low high : I64}
    (certified : opt.facts.arith_interval (i64ArithmeticCode op) (al, ah) (bl, bh) =
      ok (some (low, high)))
    (leftRange : al.val ≤ left.toInt ∧ left.toInt ≤ ah.val)
    (rightRange : bl.val ≤ right.toInt ∧ right.toInt ≤ bh.val)
    (leftRead : leftArg.read state.frame.regs = some (.i64 left))
    (rightRead : rightArg.read state.frame.regs = some (.i64 right))
    (rawCode : (program.blocks state.currentModule)[state.frame.point.pc]? =
      some (.prim ⟨.wrapI64 op, [leftArg, rightArg], [rawSlot], none⟩))
    (boxedCode : (program.blocks state.currentModule)[state.frame.point.pc + 1]? =
      some (.prim ⟨.boxI64, [.param (rawSlot + 1)], [dstSlot], none⟩)) :
    ∃ raw : Int64,
      raw.toInt = op.eval left.toInt right.toInt ∧
      let written := state.frame.regs.write rawSlot (.i64 raw)
      let final := state.advance.advance.withRegs
        (written.write dstSlot (.int (op.eval left.toInt right.toInt)))
      Segment (step runtime program) state 2 [] final := by
  obtain ⟨raw, evaluated, boxed, represented⟩ :=
    specialized_arithmetic_value op left right certified leftRange rightRange
      runtime state.currentModule state.process
  let middle := state.advance.withRegs (state.frame.regs.write rawSlot (.i64 raw))
  have rawRead : [leftArg, rightArg].mapM (Operand.read state.frame.regs) =
      some [.i64 left, .i64 right] := by simp [leftRead, rightRead]
  have first : step runtime program state = .next [] middle :=
    prim_step_with_result rawCode rawRead (Prim.eval_wrapI64_of_checked evaluated) rfl
  have atBox : (program.blocks middle.currentModule)[middle.frame.point.pc]? =
      some (.prim ⟨.boxI64, [.param (rawSlot + 1)], [dstSlot], none⟩) := boxedCode
  have boxRead : [Operand.param (rawSlot + 1)].mapM (Operand.read middle.frame.regs) = some [.i64 raw] := by
    simp [middle, State.withRegs, RegFile.write, Operand.read]
  have last := prim_step_with_result atBox boxRead boxed rfl
  exact ⟨raw, represented, .cons first (.cons last (.nil _))⟩

end BeamcProofs.Opt.FullPassSound.Fold
