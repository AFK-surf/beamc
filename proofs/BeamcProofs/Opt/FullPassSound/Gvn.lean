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

/-- Resolve a register read through the substitution used when removing a
duplicate SSA definition. The parameter at index zero denotes no register. -/
def substituteOperand (redundant representative : Nat) : Operand → Operand
  | .param (slot + 1) =>
    if slot = redundant then .param (representative + 1) else .param (slot + 1)
  | operand => operand

def restoreAlias (regs : RegFile) (redundant representative : Nat) : RegFile :=
  fun slot => regs (if slot = redundant then representative else slot)

theorem substituteOperand_read (regs : RegFile) (redundant representative : Nat)
    (arg : Operand) :
    (substituteOperand redundant representative arg).read regs =
      arg.read (restoreAlias regs redundant representative) := by
  cases arg with
  | constant _ => rfl
  | param index =>
    cases index with
    | zero => rfl
    | succ slot =>
      by_cases alias : slot = redundant <;> simp [substituteOperand, Operand.read, restoreAlias, alias]

theorem substituteOperands_read (regs : RegFile) (redundant representative : Nat)
    (args : List Operand) :
    (args.map (substituteOperand redundant representative)).mapM (Operand.read regs) =
      args.mapM (Operand.read (restoreAlias regs redundant representative)) := by
  induction args with
  | nil => rfl
  | cons arg args ih =>
    simp only [List.map_cons, List.mapM_cons, substituteOperand_read, ih]

/-- The alias relation survives any simultaneous writes that leave both
slots alone. Operand rewrites can therefore use it across CFG edges. -/
theorem restoreAlias_effect {before after : RegFile} {writes : List Nat}
    (effect : RegisterEffect before after writes)
    (redundantStable : redundant ∉ writes) (representativeStable : representative ∉ writes) :
    RegisterEffect (restoreAlias before redundant representative)
      (restoreAlias after redundant representative) writes := by
  constructor
  · intro slot stable
    by_cases alias : slot = redundant
    · simpa only [restoreAlias, ite_eq_left alias] using effect.unchanged _ representativeStable
    · simpa only [restoreAlias, ite_eq_right alias] using effect.unchanged _ stable
  · intro slot written
    have different : slot ≠ redundant := fun same => redundantStable (same ▸ written)
    simpa only [restoreAlias, ite_eq_right different] using effect.defined slot written

/-- The deleted source instruction advances silently. The target keeps
only the representative and rewrites later reads of the redundant slot. -/
theorem erase_duplicate (runtime : Runtime World) (state : State World)
    (op : Prim) (args : List Operand) (redundant representative : Nat)
    (failure : Option Nat) (eligible : op.valueNumberable = true)
    (available : Available runtime state.currentModule state.frame.regs representative op args) :
    execPrim runtime state ⟨op, args, [redundant], failure⟩ =
      .next [] (state.advance.withRegs (restoreAlias state.frame.regs redundant representative)) := by
  obtain ⟨values, result, process, reads, cached, evaluated⟩ := available.result
  have replay := op.replay_numbered_success eligible runtime state.currentModule
    process state.process values [result] evaluated
  have restored : state.frame.regs.write redundant result =
      restoreAlias state.frame.regs redundant representative := by
    funext slot
    by_cases alias : slot = redundant
    · subst slot
      simp [RegFile.write, restoreAlias, cached]
    · simp [RegFile.write, restoreAlias, alias, Ne.symm alias]
  simp only [execPrim, reads, replay, bindResults]
  change TracedStep.next [] (state.advance.withRegs (state.frame.regs.write redundant result)) = _
  rw [restored]

end BeamcProofs.Opt.FullPassSound.Gvn
