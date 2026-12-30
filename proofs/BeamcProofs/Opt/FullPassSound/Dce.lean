import BeamcProofs.Opt.FullPassSound.Trace

namespace BeamcProofs.Opt.FullPassSound

open Spec FullMachine FullSsa

/-- A self-copy has no live result. Preserve validation of the input even
when execution starts at an arbitrary program point. -/
def eliminateSelfCopy : Block → Block
  | .prim body@⟨.move, [.param (slot + 1)], [dst], _⟩ =>
    if slot = dst then .prim { body with op := .discard, replacements := [] }
    else .prim body
  | block => block

def eliminateSelfCopies (program : Program) : Program :=
  { program with blocks := fun modAtom => (program.blocks modAtom).map eliminateSelfCopy }

private theorem write_eq_self {regs : RegFile} {slot : Nat} {value : FullVal}
    (read : regs slot = some value) : regs.write slot value = regs := by
  funext i
  by_cases equal : slot = i
  · subst i
    simp [RegFile.write, read]
  · simp [RegFile.write, equal]

theorem discard_selfCopy (runtime : Runtime World) (state : State World)
    (slot : Nat) (failBlock : Option Nat) :
    execPrim runtime state ⟨.discard, [.param (slot + 1)], [], failBlock⟩ =
      execPrim runtime state ⟨.move, [.param (slot + 1)], [slot], failBlock⟩ := by
  cases read : state.frame.regs slot with
  | none => simp [execPrim, Operand.read, read]
  | some value =>
    simp [execPrim, Operand.read, Prim.eval, bindResults, read, write_eq_self read]

theorem eliminateSelfCopy_exec (runtime : Runtime World) (program : Program) (state : State World)
    (block : Block) :
    exec runtime (eliminateSelfCopies program) state (eliminateSelfCopy block) =
      exec runtime program state block := by
  cases block with
  | ext body => exact execExt_congr runtime _ body rfl rfl
  | control term => cases term <;> rfl
  | prim body =>
    rcases body with ⟨op, args, dsts, failBlock⟩
    simp only [eliminateSelfCopy]
    split
    · rename_i slot dst failure hshape
      rw [hshape]
      split
      · subst dst
        exact discard_selfCopy runtime state slot failure
      · rfl
    · rfl

theorem eliminateSelfCopies_step (runtime : Runtime World) (program : Program)
    (state : State World) :
    step runtime (eliminateSelfCopies program) state = step runtime program state := by
  simp only [step, eliminateSelfCopies, Array.getElem?_map]
  cases (program.blocks state.currentModule)[state.frame.point.pc]? with
  | none => rfl
  | some block => exact eliminateSelfCopy_exec runtime program state block

theorem eliminateSelfCopies_external_trace_refines (runtime : Runtime World)
    (program : Program) (state : State World) :
    ExternalTraceRefines (executionTraces runtime (eliminateSelfCopies program) state)
      (executionTraces runtime program state) := by
  apply ExternalTraceRefines.of_traceRefines
  rintro trace ⟨fuel, run⟩
  rw [show step runtime (eliminateSelfCopies program) = step runtime program from
    funext (eliminateSelfCopies_step runtime program)] at run
  exact ⟨fuel, run⟩

end BeamcProofs.Opt.FullPassSound
