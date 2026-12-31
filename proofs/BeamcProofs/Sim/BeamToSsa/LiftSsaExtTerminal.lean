import Batteries.Tactic.OpenPrivate
import BeamcProofs.Opt.Extracted.OptimizerTerminal
import BeamcProofs.Sim.BeamToSsa.LiftSsaExt

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.BeamToSsa.LiftSsaExt

open Spec FullMachine
open BeamcProofs.Opt.FullPassSound

open private primitiveHasNoTerminal eval_terminal prepend_terminal
  term_terminal exec_terminal wait_terminal from BeamcProofs.Opt.Extracted.OptimizerTerminal
open private execPrimitive execCaughtCall installCallHandler
  from BeamcProofs.Sim.BeamToSsa.LiftSsaExt

/-- A test row records the events of its primitive, or none when it fails. -/
private theorem test_eval_terminal (runtime : Runtime World) (caller : Nat)
    (process : Process World) (op : Spec.Prim) (boxed : Bool) (args : List FullVal) :
    primitiveHasNoTerminal ((Primitive.test op boxed).eval runtime caller process args) := by
  have h := eval_terminal runtime caller process op args
  simp only [Primitive.eval, FullSsa.ExtPrim.eval]
  split <;> simp_all [primitiveHasNoTerminal] <;> rfl

/-- A boxed Boolean row records the events of its inner primitive. -/
private theorem boxBool_eval_terminal (runtime : Runtime World) (caller : Nat)
    (process : Process World) (inner : Primitive) (args : List FullVal)
    (ih : primitiveHasNoTerminal (inner.eval runtime caller process args)) :
    primitiveHasNoTerminal ((Primitive.boxBool inner).eval runtime caller process args) := by
  simp only [Primitive.eval]
  split
  · rename_i equal
    rw [equal] at ih
    exact ih
  · exact ih

private theorem primitive_eval_terminal (runtime : Runtime World) (caller : Nat)
    (process : Process World) (op : Primitive) (args : List FullVal) :
    primitiveHasNoTerminal (op.eval runtime caller process args) := by
  induction op generalizing args
  case boxBool inner ih => exact boxBool_eval_terminal runtime caller process inner args (ih args)
  case test op boxed => exact test_eval_terminal runtime caller process op boxed args
  all_goals unfold Primitive.eval
  all_goals (try split)
  all_goals
    first
    | exact eval_terminal _ _ _ _ _
    | rfl
    | trivial
    | (split <;> (first | rfl | trivial))
    | exact test_eval_terminal runtime caller process _ _ args

private theorem primitive_terminal (runtime : Runtime World) (s : State World) (op : Primitive)
    (args : List FullSsa.Operand) (writes : List Nat)
    (fail : State World → Exception → TracedStep (State World))
    (failure : ∀ next exc, MarksFinal (fail next exc)) :
    MarksFinal (execPrimitive runtime s op args writes fail) := by
  simp only [execPrimitive]
  cases read : args.mapM (FullSsa.Operand.read s.frame.regs) with
  | none => trivial
  | some values =>
    have noExit := primitive_eval_terminal runtime s.currentModule s.process op values
    cases evaluated : op.eval runtime s.currentModule s.process values with
    | malformed => simp only [evaluated]; trivial
    | values defs process events =>
      simp only [evaluated] at noExit ⊢
      split
      · trivial
      · exact noExit
    | failed exc process events =>
      simp only [evaluated] at noExit ⊢
      exact prepend_terminal noExit (failure _ _)

private theorem finish_tail_terminal (p : Program) (s : State World) (returns : Bool)
    (result : TracedStep (State World))
    (marked : MarksFinal result) : MarksFinal (p.finishTailCall s returns result) := by
  cases result <;> simp only [Program.finishTailCall]
  case next events next => split <;> first | exact marked | (split <;> exact marked)
  all_goals exact marked

private theorem reference_terminal (runtime : Runtime World) (p : Program) (s : State World)
    (block : FullSsa.Block) : MarksFinal (exec runtime p s (.reference block)) := by
  cases block with
  | ext body =>
    cases body with
    | nifStart => exact finish_tail_terminal _ _ _ _ (exec_terminal runtime p.tables s _)
    | _ => simpa only [exec] using exec_terminal runtime p.tables s _
  | prim body => simpa only [exec] using exec_terminal runtime p.tables s (.prim body)
  | control term =>
    cases term with
    | ret | retMany =>
      simp only [exec]
      exact term_terminal _ _ _ _
    | callImport _ _ _ mode | callApply _ _ _ mode | callClosure _ _ mode =>
      cases mode <;> simp only [exec, FullSsa.exec] <;> first
        | exact finish_tail_terminal _ _ _ _ (term_terminal _ _ _ _)
        | exact term_terminal _ _ _ _
    | _ =>
      simp only [exec, FullSsa.exec]
      exact term_terminal _ _ _ _

private theorem edge_terminal (runtime : Runtime World) (s : State World) (edge : FullSsa.Edge) :
    MarksFinal (FullSsa.execEdge runtime s edge) := by
  unfold FullSsa.execEdge
  split
  · trivial
  · exact jump_terminal _ _ _

private theorem exec_wait_terminal (runtime : Runtime World) (p : Program) (s : State World)
    (value : FullVal) (timedOut : Option Nat) : MarksFinal (execWait runtime p s value timedOut) := by
  have marked := wait_terminal runtime s s.advance.frame.point.pc value
  cases result : waitTimeout runtime s s.advance.frame.point.pc value with
  | next trace next =>
    simp only [result, MarksFinal] at marked
    simp only [execWait, result]
    split
    · exact marked
    · split
      · exact marked
      · split
        · exact prepend_terminal marked (edge_terminal _ _ _)
        · trivial
  | blocked | done | stuck =>
    simpa only [execWait, result] using marked

private theorem exec_terminal_extended (runtime : Runtime World) (p : Program) (s : State World)
    (block : Block) : MarksFinal (exec runtime p s block) := by
  cases block with
  | reference body => exact reference_terminal _ _ _ body
  | primitive op args writes failure =>
    simp only [exec]
    apply primitive_terminal
    intro next exc
    cases failure
    · exact raise_terminal _ _
    · exact jump_terminal _ _ _
  | caughtPrimitive op args writes handler =>
    simp only [exec]
    exact primitive_terminal _ _ _ _ _ _ (fun _ _ => rfl)
  | caughtCall call handler =>
    simp only [exec, execCaughtCall]
    split
    · trivial
    · have marked := term_terminal runtime p.tables (installCallHandler s handler) call
      cases result : FullSsa.execTerm runtime p.tables (installCallHandler s handler) call <;>
        simp only [result, FullSsa.finishCaughtCall, MarksFinal] at marked ⊢ <;> exact marked
  | select kind operand cases fallback =>
    simp only [exec]
    split
    · trivial
    · exact edge_terminal _ _ _
  | recvPeek => rfl
  | recvWait duration timedOut =>
    simp only [exec]
    split
    · exact exec_wait_terminal _ _ _ _ _
    · trivial
  | recvWaitForever =>
    exact exec_wait_terminal _ _ _ _ _
  | landing kind writes =>
    simp only [exec]
    repeat first | rfl | trivial | split

/-- Extended calls and primitives mark termination just like ordinary
rows. An exception delivered to a local landing stays a continuing step. -/
theorem step_terminal (runtime : Runtime World) (p : Program) (s : State World) :
    MarksFinal (step runtime p s) := by
  cases p with
  | reference code => exact ssa_step_terminal _ _ _
  | extended tables rows =>
    cases fetched : (rows s.currentModule)[s.frame.point.pc]? with
    | none => simp only [step, fetched]; trivial
    | some body => simpa only [step, fetched] using
        exec_terminal_extended runtime (.extended tables rows) s body

end BeamcProofs.Sim.BeamToSsa.LiftSsaExt
