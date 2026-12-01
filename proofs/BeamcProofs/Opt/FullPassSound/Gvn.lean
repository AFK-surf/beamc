import BeamcProofs.Opt.FullPassSound.ReachingDefs

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Spec FullMachine FullSsa

/-- An available expression has succeeded on its current operands, and
its representative slot still holds that result. -/
structure Available (runtime : Runtime World) (modAtom : Nat) (regs : RegFile)
    (representative : Nat) (op : Prim) (operands : List Operand) : Prop where
  result : ∃ args value process,
    operands.mapM (Operand.read regs) = some args ∧
    regs representative = some value ∧
    op.eval runtime modAtom process args = .values [value] process []

/-- Passing an edge preserves a cached result when the edge redefines
neither the representative nor an operand. -/
theorem Available.transfer {runtime : Runtime World}
    (available : Available runtime modAtom before representative op operands)
    (effect : RegisterEffect before after writes)
    (keepsRepresentative : representative ∉ writes)
    (keepsOperands : ∀ slot ∈ operands.flatMap operandSlots, slot ∉ writes) :
    Available runtime modAtom after representative op operands := by
  obtain ⟨args, value, process, reads, result, evaluated⟩ := available.result
  exact ⟨⟨args, value, process,
    (effect.unaffectedOperands operands keepsOperands).trans reads,
    (effect.unchanged representative keepsRepresentative).trans result, evaluated⟩⟩

/-- Only an actual success can add a value-number entry. A side exit
leaves the result unavailable. -/
theorem available_of_success (runtime : Runtime World) (state : State World)
    (op : Prim) (operands : List Operand) (representative : Nat)
    (reads : operands.mapM (Operand.read state.frame.regs) = some args)
    (evaluated : op.eval runtime state.currentModule state.process args =
      .values [value] state.process [])
    (freshForOperands : representative ∉ operands.flatMap operandSlots) :
    Available runtime state.currentModule (state.frame.regs.write representative value)
      representative op operands := by
  have effect := RegisterEffect.write state.frame.regs representative value
  have unmodified := effect.unaffectedOperands operands (by
    intro slot used hit
    have eq : slot = representative := by simpa using hit
    exact freshForOperands (eq ▸ used))
  exact ⟨⟨args, value, state.process, unmodified.trans reads, by simp [RegFile.write], evaluated⟩⟩

/-- The register-preserving form of eliminating a redundant calculation
reads the already available result. The final substitution/compaction
can use this equality when mapping the redundant result to its representative. -/
def reuse (body : PrimBlock) (representative : Nat) : PrimBlock :=
  { body with op := .move, args := [.param (representative + 1)], failBlock := none }

theorem reuse_exec (runtime : Runtime World) (state : State World) (body : PrimBlock)
    (representative : Nat) (eligible : body.op.valueNumberable = true)
    (available : Available runtime state.currentModule state.frame.regs
      representative body.op body.args) :
    execPrim runtime state (reuse body representative) = execPrim runtime state body := by
  obtain ⟨args, value, process, reads, result, evaluated⟩ := available.result
  have same := body.op.replay_numbered_success eligible runtime state.currentModule
    process state.process args [value] evaluated
  have cached : ([.param (representative + 1)] : List Operand).mapM
      (Operand.read state.frame.regs) = some [value] := by
    simp [Operand.read, result]
  simp only [reuse, execPrim, cached, reads, same]
  rfl

end BeamcProofs.Opt.FullPassSound.Gvn
