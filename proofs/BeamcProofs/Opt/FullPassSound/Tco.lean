import BeamcProofs.Opt.FullPassSound.Trace

namespace BeamcProofs.Opt.FullPassSound

open Spec FullMachine FullSsa

/-- Replace a local tail call by a charged re-entry that reuses the continuation
stack. Re-entry charges once even when the destination point is forward. -/
def tcoBlock : Block → Block
  | .control (.callDirect target args .tail) => .control (.reenterLocal target args)
  | block => block

def eliminateLocalTailCalls (source : Program) : Program :=
  { source with blocks := fun modAtom => (source.blocks modAtom).map tcoBlock }

theorem reenterLocal_eq_tailCall (runtime : Runtime World) (program : Program)
    (state : State World) (target : Nat) (args : List Operand) :
    execTerm runtime program state (.reenterLocal target args) =
      execTerm runtime program state (.callDirect target args .tail) := by
  simp only [execTerm]
  cases args.mapM (Operand.read state.frame.regs)
  · rfl
  · simp [callLocal, enterCall, TracedStep.prepend, State.charge, State.currentModule]

theorem tcoBlock_exec (runtime : Runtime World) (program : Program) (state : State World)
    (block : Block) :
    exec runtime (eliminateLocalTailCalls program) state (tcoBlock block) =
      exec runtime program state block := by
  cases block with
  | prim _ => rfl
  | ext body => exact execExt_congr runtime _ body rfl rfl
  | control term =>
    cases term <;> try rfl
    case callDirect target args mode =>
      cases mode <;> try rfl
      exact reenterLocal_eq_tailCall runtime program state target args

theorem eliminateLocalTailCalls_step (runtime : Runtime World) (program : Program)
    (state : State World) :
    step runtime (eliminateLocalTailCalls program) state = step runtime program state := by
  simp only [step, eliminateLocalTailCalls, Array.getElem?_map]
  cases (program.blocks state.currentModule)[state.frame.point.pc]? with
  | none => rfl
  | some block => exact tcoBlock_exec runtime program state block

theorem eliminateLocalTailCalls_external_trace_refines (runtime : Runtime World)
    (program : Program) (state : State World) :
    ExternalTraceRefines (executionTraces runtime (eliminateLocalTailCalls program) state)
      (executionTraces runtime program state) := by
  apply ExternalTraceRefines.of_traceRefines
  rintro trace ⟨fuel, run⟩
  refine ⟨fuel, ?_⟩
  rw [show step runtime (eliminateLocalTailCalls program) = step runtime program from
    funext (eliminateLocalTailCalls_step runtime program)] at run
  exact run

end BeamcProofs.Opt.FullPassSound
