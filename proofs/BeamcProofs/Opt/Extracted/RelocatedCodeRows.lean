import BeamcProofs.Opt.FullPassSound.Layout
import Batteries.Tactic.OpenPrivate

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.RelocatedCodeRegion

open Spec FullMachine FullSsa FullPassSound
open private rewriteControl rewriteEdge from BeamcProofs.Opt.FullPassSound.Layout

/-- A physical successor is used by primitives, handlers, receive timeouts,
reduction checks, and calls with a saved return address. For calls we check
adjacency in every mode so the same condition also covers builtin returns. -/
def HasFallthrough : Block → Prop
  | .prim _
  | .control (.installHandler ..) | .control (.removeTry ..)
  | .control (.landingPad ..) | .control (.finishCatch ..)
  | .control (.checkReductions ..) | .control (.recvWait ..) | .control (.recvWaitForever ..)
  | .control (.callDirect ..) | .control (.callWorker ..)
  | .control (.callImport ..) | .control (.callClosure ..) | .control (.callApply ..)
  | .ext _ => True
  | _ => False

/-- Only jump edges whose direction is inspected by the machine must
preserve the forward-versus-backward distinction. -/
def JumpTarget (row : Block) (destination : Nat) : Prop :=
  match row with
  | .prim body => destination ∈ body.failBlock
  | .control (.branch target) | .control (.recvWait target _)
  | .control (.recvWaitForever target) => destination = target
  | .control (.condBr _ yes no) => destination = yes.target ∨ destination = no.target
  | .ext _ => True
  | _ => False

def RowLayout (layout : PcLayout) (point : Point) (row : Block) : Prop :=
  (RelocatedCodeRegion.HasFallthrough row → layout point.modAtom (point.pc + 1) = layout point.modAtom point.pc + 1) ∧
  (∀ dest, RelocatedCodeRegion.JumpTarget row dest →
    (layout point.modAtom dest ≤ layout point.modAtom point.pc ↔ dest ≤ point.pc)) ∧
  ∀ body, row = .ext body → body.waits → ∀ dest,
    (layout point.modAtom dest ≤ layout point.modAtom (point.pc + 1) ↔ dest ≤ point.pc + 1)

/-- A retained row runs the same instruction with its control addresses
relocated. The two premises of the row check preserve fallthrough and
reduction charging, including receive resumption and primitive failures. -/
theorem exec_relocated {World : Type} (layout : PcLayout) (runtime : Runtime World)
    (source target : Program) (state : State World) (row : Block)
    (exports : target.exports = layout.exports source.exports)
    (funs : target.funs = layout.closures source.funs)
    (checked : RowLayout layout state.frame.point row) :
    exec runtime target (layout.state state) (rewriteBlock (layout state.currentModule) id row) =
      layout.result (exec runtime source state row) := by
  have adjacent := checked.1
  have direction := checked.2.1
  have regs : (layout.state state).frame.regs = state.frame.regs := rfl
  cases row with
  | ext body =>
    exact layout.execExt runtime source target state body id exports funs (fun _ _ => rfl)
      (fun _ => adjacent trivial) (fun dest _ => direction dest trivial) (checked.2.2 body rfl)
  | prim body =>
    exact layout.execPrim runtime state body id (by simp only [List.map_id, regs])
      (adjacent trivial) direction
  | control term =>
    cases term with
    | branch pc => exact layout.jump runtime state pc (direction pc rfl)
    | condBr condition yes no =>
      refine layout.conditional runtime source target state condition yes no id rfl (by intros; rfl) ?_
      intro edge member
      have destinations : edge = yes ∨ edge = no := by simpa using member
      rcases destinations with eq | eq
      · subst edge
        exact direction yes.target (Or.inl rfl)
      · subst edge
        exact direction no.target (Or.inr rfl)
    | installHandler slot pc kind => exact layout.pushHandler state slot pc kind (adjacent trivial)
    | removeTry slot => exact layout.tryEnd state slot (adjacent trivial)
    | landingPad slot => exact layout.tryCase state slot (adjacent trivial)
    | finishCatch slot => exact layout.catchEnd runtime state slot (adjacent trivial)
    | raiseTryClause operand =>
      simp only [exec, rewriteBlock, execTerm, rewriteControl, id_eq, regs]
      cases operand.read state.frame.regs
      · rfl
      · exact layout.raise state _
    | throwException cls reason stacktrace =>
      simp only [exec, rewriteBlock, execTerm, rewriteControl, id_eq, regs]
      cases reason.read state.frame.regs <;> cases stacktrace.read state.frame.regs
      all_goals first | rfl | exact layout.raise state _
    | callDirect pc args mode =>
      simp only [exec, rewriteBlock, execTerm, rewriteControl, List.map_id, regs]
      cases args.mapM (Operand.read state.frame.regs)
      · rfl
      · exact layout.callLocal runtime state pc _ mode (fun _ => adjacent trivial)
    | reenterLocal pc args =>
      simp only [exec, rewriteBlock, execTerm, rewriteControl, List.map_id, regs]
      cases args.mapM (Operand.read state.frame.regs) <;> rfl
    | callWorker pc params args mode =>
      simp only [exec, rewriteBlock, execTerm, rewriteControl, List.map_id, regs]
      cases args.mapM (Operand.read state.frame.regs) with
      | none => rfl
      | some values =>
        by_cases accepted : CallRep.acceptsAll params values
        · simp only [ite_eq_left accepted]
          exact layout.callLocal runtime state pc values mode (fun _ => adjacent trivial)
        · simp only [ite_eq_right accepted, PcLayout.result]
    | callImport m n args mode =>
      simp only [exec, rewriteBlock, execTerm, rewriteControl, List.map_id, regs, exports, funs]
      cases args.mapM (Operand.read state.frame.regs)
      · rfl
      · exact layout.callExt runtime source.exports source.funs state m n _ mode (fun _ => adjacent trivial)
    | callClosure closure args mode =>
      simp only [exec, rewriteBlock, execTerm, rewriteControl, id_eq, List.map_id, regs, exports, funs]
      cases closure.read state.frame.regs <;> cases args.mapM (Operand.read state.frame.regs)
      all_goals first | rfl | exact layout.callFun runtime state source.exports source.funs _ _ mode (fun _ => adjacent trivial)
    | callApply m n args mode =>
      simp only [exec, rewriteBlock, execTerm, rewriteControl, id_eq, List.map_id, regs, exports, funs]
      cases m.read state.frame.regs <;> cases n.read state.frame.regs <;>
        cases args.mapM (Operand.read state.frame.regs)
      all_goals first | rfl | exact layout.applyCall runtime source.exports source.funs state _ _ _ mode (fun _ => adjacent trivial)
    | recvWait resume timeout =>
      simp only [exec, rewriteBlock, execTerm, rewriteControl, id_eq, regs]
      cases timeout.read state.frame.regs
      · rfl
      · exact layout.waitTimeout runtime state resume _ (adjacent trivial) (direction resume rfl)
    | recvWaitForever resume =>
      simp only [exec, rewriteBlock, execTerm, rewriteControl, id_eq, regs]
      exact layout.waitTimeout runtime state resume _ (adjacent trivial) (direction resume rfl)
    | checkReductions cost =>
      exact congrArg (TracedStep.next (state.charge runtime cost).1)
        (layout.advance (state.charge runtime cost).2 (adjacent trivial))
    | ret operand =>
      simp only [exec, rewriteBlock, execTerm, rewriteControl, id_eq, regs]
      cases operand.read state.frame.regs
      · rfl
      · exact layout.returnValues state [_]
    | retMany operands =>
      simp only [exec, rewriteBlock, execTerm, rewriteControl, List.map_id, regs]
      cases operands.mapM (Operand.read state.frame.regs)
      · rfl
      · exact layout.returnValues state _

theorem rewriteBlock_identity (row : Block) : rewriteBlock id id row = row := by
  cases row with
  | ext body =>
    have edgeIdentity (edge : Edge) : edge.relocate id id = edge := by
      cases edge
      simp [Edge.relocate]
    cases body with
    | caughtCall call handler =>
      cases call <;> simp [rewriteBlock, ExtBlock.relocate, ExceptionTarget.relocate, rewriteControl]
      case condBr condition yes no =>
        cases yes
        cases no
        simp [rewriteEdge]
    | select kind value cases fallback =>
      simp [rewriteBlock, ExtBlock.relocate, edgeIdentity]
    | recvWait duration timedOut resume =>
      simp [rewriteBlock, ExtBlock.relocate, edgeIdentity]
    | recvWaitForever resume =>
      simp [rewriteBlock, ExtBlock.relocate, edgeIdentity]
    | _ => simp [rewriteBlock, ExtBlock.relocate, ExceptionTarget.relocate]
  | prim body => simp [rewriteBlock]
  | control term =>
    cases term <;> simp [rewriteBlock, rewriteControl]
    case condBr condition yes no =>
      cases yes
      cases no
      simp [rewriteEdge]

end BeamcProofs.Opt.Extracted.RelocatedCodeRegion
