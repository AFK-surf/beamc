import BeamcProofs.Opt.FullPassSound.Trace

namespace BeamcProofs.Opt.FullPassSound

open Spec FullSsa FullMachine

/-- Fold two constant integers using the BEAM integer operations of FullSsa. -/
def foldIntPrim (body : PrimBlock) : PrimBlock :=
  match body.args with
  | [.constant (.int lhs), .constant (.int rhs)] =>
    -- A result that is not an integer term raises `system_limit`: leave it to the primitive.
    let replace (value : Int) : PrimBlock :=
      if intFits value then { body with op := .move, args := [.constant (.int value)] } else body
    match body.op with
    | .add => replace (lhs + rhs)
    | .sub => replace (lhs - rhs)
    | .mul => replace (lhs * rhs)
    | _ => body
  | _ => body

def foldIntBlock : Block → Block
  | .prim body => .prim (foldIntPrim body)
  | block => block

def foldIntegers (source : Program) : Program :=
  { source with blocks := fun moduleId => (source.blocks moduleId).map foldIntBlock }

/-- The replacement binds the same result with the same full process state.
The primitive produces no trace and has no failure edge on these operands. -/
theorem foldIntPrim_exec (runtime : Runtime World) (state : State World) (body : PrimBlock) :
    execPrim runtime state (foldIntPrim body) = execPrim runtime state body := by
  rcases body with ⟨op, args, replacements, failBlock⟩
  simp only [foldIntPrim]
  split
  · rename_i lhs rhs
    have folded (iop : I64Op) (fits : intFits (iop.eval lhs rhs) = true) :
        execPrim runtime state ⟨.move, [.constant (.int (iop.eval lhs rhs))], replacements, failBlock⟩ =
          execPrim runtime state
            ⟨iop.boxedPrim, [.constant (.int lhs), .constant (.int rhs)], replacements, failBlock⟩ := by
      have boxed := Prim.eval_boxedPrim_int runtime state.currentModule state.process iop lhs rhs fits
      have move : Prim.eval runtime state.currentModule state.process .move
          [.int (iop.eval lhs rhs)] = .values [.int (iop.eval lhs rhs)] state.process [] := rfl
      simp [execPrim, Operand.read, boxed, move]
    cases op
    case add =>
      dsimp only
      split
      · exact folded .add ‹_›
      · rfl
    case sub =>
      dsimp only
      split
      · exact folded .sub ‹_›
      · rfl
    case mul =>
      dsimp only
      split
      · exact folded .mul ‹_›
      · rfl
    all_goals rfl
  · rfl

theorem foldIntBlock_exec (runtime : Runtime World) (program : Program) (state : State World)
    (block : Block) :
    exec runtime (foldIntegers program) state (foldIntBlock block) =
      exec runtime program state block := by
  cases block with
  | prim body => exact foldIntPrim_exec runtime state body
  | ext body => exact execExt_congr runtime _ body rfl rfl
  | control term =>
    cases term <;> rfl

/-- Execution agrees at each step, with the same full state and scheduler events. -/
theorem foldIntegers_step (runtime : Runtime World) (program : Program) (state : State World) :
    step runtime (foldIntegers program) state = step runtime program state := by
  simp only [step, foldIntegers, Array.getElem?_map]
  cases (program.blocks state.currentModule)[state.frame.point.pc]? with
  | none => rfl
  | some block => exact foldIntBlock_exec runtime program state block

theorem foldIntegers_run (runtime : Runtime World) (source : Program) (initial : State World)
    (fuel : Nat) :
    TracedStep.run (step runtime (foldIntegers source)) fuel initial =
      TracedStep.run (step runtime source) fuel initial := by
  rw [show step runtime (foldIntegers source) = step runtime source from
    funext (foldIntegers_step runtime source)]

theorem foldIntegers_trace_refines (runtime : Runtime World) (source : Program)
    (initial : State World) :
    TraceRefines (executionTraces runtime (foldIntegers source) initial)
      (executionTraces runtime source initial) := by
  rintro trace ⟨fuel, produces⟩
  exact ⟨fuel, by simpa only [foldIntegers_run] using produces⟩

theorem foldIntegers_external_trace_refines (runtime : Runtime World) (source : Program)
    (initial : State World) :
    ExternalTraceRefines (executionTraces runtime (foldIntegers source) initial)
      (executionTraces runtime source initial) :=
  ExternalTraceRefines.of_traceRefines (foldIntegers_trace_refines runtime source initial)

end BeamcProofs.Opt.FullPassSound
