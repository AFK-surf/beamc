import BeamcProofs.Opt.FullPassSound.Licm

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa

/-- The reference primitive at an actual insertion point has readable arguments,
returns one value without events, and leaves the process unchanged. -/
def SilentHoist (runtime : Runtime World) (state : State World) (body : PrimBlock) : Prop :=
  ∃ dst args value, body.replacements = [dst] ∧
    body.args.mapM (Operand.read state.frame.regs) = some args ∧
    body.op.eval runtime state.currentModule state.process args = .values [value] state.process []

theorem SilentHoist.exec {runtime : Runtime World} {state : State World} {body : PrimBlock}
    (silent : SilentHoist runtime state body) :
    ∃ dst value, execPrim runtime state body =
      .next [] (state.advance.withRegs (state.frame.regs.write dst value)) := by
  obtain ⟨dst, args, value, result, read, runs⟩ := silent
  refine ⟨dst, value, ?_⟩
  simp only [execPrim, read, runs, bindResults, result]
  rfl

/-- The checked range fact rules out a reference overflow at the LICM
insertion point, where the raw operands realize those facts. -/
theorem facts_implies_licm_silent (runtime : Runtime World) (state : State World)
    (op : I64Op) (left right : Int64) {args : List Operand} {dst : Nat}
    {leftFact rightFact resultFact : witness.ValFact}
    (read : args.mapM (Operand.read state.frame.regs) = some [.i64 left, .i64 right])
    (certified : opt.facts.arith_proven_small (i64ArithmeticCode op) leftFact rightFact =
      ok (some resultFact))
    (leftValid : FactsProofs.gamma leftFact (.int left.toInt))
    (rightValid : FactsProofs.gamma rightFact (.int right.toInt)) :
    SilentHoist runtime state ⟨.checkedI64 op, args, [dst], none⟩ :=
  ⟨dst, [.i64 left, .i64 right], .i64 (Int64.ofInt (op.eval left.toInt right.toInt)), rfl,
    read, checked_i64_eval_of_facts op left right certified leftValid rightValid
      runtime state.currentModule state.process⟩

theorem replay_hoist_evaluation {runtime : Runtime World} {op : Prim}
    {moduleIndex : Nat} {early late : Process World} {args : List FullVal} {value : FullVal}
    (eligible : op.valueNumberable = true ∨ op = .boxI64)
    (ran : op.eval runtime moduleIndex early args = .values [value] early []) :
    op.eval runtime moduleIndex late args = .values [value] late [] := by
  rcases eligible with numbered | boxing
  · exact op.replay_numbered_success numbered runtime moduleIndex
      early late args [value] ran
  · rw [boxing] at ran ⊢
    cases args with
    | nil => cases ran
    | cons arg rest =>
      cases rest with
      | cons _ _ => cases arg <;> cases ran
      | nil =>
        (cases arg <;> cases ran)
        rfl

/-- Once the original operands have been shown equal, an actual moved
primitive may be replayed with the current process and budget. -/
theorem replay_silent_hoist {runtime : Runtime World} {early late : State World}
    {body : PrimBlock} (silent : SilentHoist runtime early body)
    (eligible : body.op.valueNumberable = true ∨ body.op = .boxI64)
    (sameModule : late.currentModule = early.currentModule)
    (sameReads : body.args.mapM (Operand.read late.frame.regs) =
      body.args.mapM (Operand.read early.frame.regs)) :
    ∃ dst value,
      execPrim runtime early body =
        .next [] (early.advance.withRegs (early.frame.regs.write dst value)) ∧
      execPrim runtime late body =
        .next [] (late.advance.withRegs (late.frame.regs.write dst value)) := by
  obtain ⟨dst, args, value, destination, read, ran⟩ := silent
  have reads := sameReads.trans read
  have replayed : body.op.eval runtime late.currentModule late.process args =
      .values [value] late.process [] := by
    rw [sameModule]
    exact replay_hoist_evaluation eligible ran
  refine ⟨dst, value, ?_, ?_⟩
  · simp only [execPrim, read, ran, bindResults, destination]
    rfl
  · simp only [execPrim, reads, replayed, bindResults, destination]
    rfl

end BeamcProofs.Opt.FullPassSound.Licm
