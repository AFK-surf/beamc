import BeamcProofs.Opt.FullPassSound.Pipeline

namespace BeamcProofs.Opt.FullPassSound

open Spec FullMachine FullSsa

/-- Rematerialize the raw representation directly when a literal proves the
unbox check. A bignum literal retains its original failure edge. -/
def unboxLiteralPrim (body : PrimBlock) : PrimBlock :=
  match body.op, body.args with
  | .unboxI64, [.constant (.int value)] =>
    if fixMin ≤ value ∧ value ≤ fixMax then
      { body with op := .move, args := [.constant (.i64 (Int64.ofInt value))] }
    else body
  | .floatUnbox, [.constant (.floatBits bits)] =>
    { body with op := .move, args := [.constant (.f64 bits)] }
  | _, _ => body

private def unboxLiteralBlock : Block → Block
  | .prim body => .prim (unboxLiteralPrim body)
  | block => block

def unboxLiterals (program : Program) : Program :=
  { program with blocks := fun modAtom => (program.blocks modAtom).map unboxLiteralBlock }

theorem unboxLiteralPrim_exec (runtime : Runtime World) (state : State World) (body : PrimBlock) :
    execPrim runtime state (unboxLiteralPrim body) = execPrim runtime state body := by
  rcases body with ⟨op, args, destinations, failure⟩
  simp only [unboxLiteralPrim]
  split
  · split
    · rename_i fits
      simp [execPrim, Operand.read, Prim.eval, fits]
    · rfl
  · rfl
  · rfl

theorem unboxLiterals_step (runtime : Runtime World) (program : Program) (state : State World) :
    step runtime (unboxLiterals program) state = step runtime program state := by
  simp only [step, unboxLiterals, Array.getElem?_map]
  cases (program.blocks state.currentModule)[state.frame.point.pc]? with
  | none => rfl
  | some block =>
    cases block with
    | prim body => exact unboxLiteralPrim_exec runtime state body
    | ext body => exact execExt_congr runtime state body rfl rfl
    | control term => cases term <;> rfl

theorem unboxLiterals_localPoint (program : Program) :
    (ssaLocalPoint (unboxLiterals program) : State World → Bool) = ssaLocalPoint program :=
  ssaLocalPoint_map unboxLiteralBlock (fun _ => rfl) (by intro block; cases block <;> rfl)

def literalUnboxPass : CertifiedPass :=
  CertifiedPass.ofStepEquality unboxLiterals unboxLiterals_step

theorem unboxLiterals_observable_refines (runtime : Runtime World) (program : Program)
    (initial : State World) :
    ObservableTraceRefines (executionTraces runtime (unboxLiterals program) initial)
      (executionTraces runtime program initial) :=
  (full_opt_pipeline_sound [literalUnboxPass] runtime program).finite initial

end BeamcProofs.Opt.FullPassSound
