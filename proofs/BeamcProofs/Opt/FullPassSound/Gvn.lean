import BeamcProofs.Opt.FullPassSound.ReachingDefs
import BeamcProofs.Opt.FullPassSound.Layout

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

/-- The GVN key sorts the operands of boxed addition and multiplication.
Their results, process and events agree under that ordering. -/
theorem boxed_add_mul_operand_order (runtime : Runtime World) (modAtom : Nat)
    (process : Process World) (left right : Int) :
    Prim.eval runtime modAtom process .add [.int left, .int right] =
      Prim.eval runtime modAtom process .add [.int right, .int left] ∧
    Prim.eval runtime modAtom process .mul [.int left, .int right] =
      Prim.eval runtime modAtom process .mul [.int right, .int left] := by
  constructor
  · change PrimOutcome.values [.int (left + right)] process [] =
      PrimOutcome.values [.int (right + left)] process []
    rw [Int.add_comm]
  · change PrimOutcome.values [.int (left * right)] process [] =
      PrimOutcome.values [.int (right * left)] process []
    rw [Int.mul_comm]

theorem checked_add_mul_operand_order (runtime : Runtime World) (modAtom : Nat)
    (process : Process World) (op : I64Op) (left right : Int64)
    (commutative : op = .add ∨ op = .mul) :
    Prim.eval runtime modAtom process (.checkedI64 op) [.i64 left, .i64 right] =
      Prim.eval runtime modAtom process (.checkedI64 op) [.i64 right, .i64 left] := by
  let finish (value : Int) : PrimOutcome World :=
    if Int64.minValue.toInt ≤ value ∧ value ≤ Int64.maxValue.toInt then
      .values [.i64 (Int64.ofInt value)] process []
    else .failed ⟨.error, .atom atomBadarith, .nil⟩ process []
  change finish (op.eval left.toInt right.toInt) = finish (op.eval right.toInt left.toInt)
  apply congrArg finish
  rcases commutative with rfl | rfl
  · exact Int.add_comm _ _
  · exact Int.mul_comm _ _

theorem wrap_add_mul_operand_order (runtime : Runtime World) (modAtom : Nat)
    (process : Process World) (op : I64Op) (left right : Int64)
    (commutative : op = .add ∨ op = .mul) :
    Prim.eval runtime modAtom process (.wrapI64 op) [.i64 left, .i64 right] =
      Prim.eval runtime modAtom process (.wrapI64 op) [.i64 right, .i64 left] := by
  change PrimOutcome.values [.i64 (Int64.ofInt (op.eval left.toInt right.toInt))] process [] =
    PrimOutcome.values [.i64 (Int64.ofInt (op.eval right.toInt left.toInt))] process []
  rcases commutative with rfl | rfl
  · simp only [I64Op.eval, Int.add_comm]
  · simp only [I64Op.eval, Int.mul_comm]

theorem raw_eq_operand_order (runtime : Runtime World) (modAtom : Nat)
    (process : Process World) (left right : Int64) :
    Prim.eval runtime modAtom process .cmpI64Eq [.i64 left, .i64 right] =
      Prim.eval runtime modAtom process .cmpI64Eq [.i64 right, .i64 left] := by
  change PrimOutcome.values [.bool (left == right)] process [] =
    PrimOutcome.values [.bool (right == left)] process []
  by_cases equal : left = right
  · rw [equal]
  · simp [BEq.beq, equal, Ne.symm equal]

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

/-- A successful concrete primitive step generates an available expression
at its successor. Its failure edge never generates the expression. -/
theorem available_of_success_step (runtime : Runtime World) (state : State World)
    (op : Prim) (operands : List Operand) (representative : Nat) (failure : Option Nat)
    (reads : operands.mapM (Operand.read state.frame.regs) = some inputs)
    (evaluated : op.eval runtime state.currentModule state.process inputs = .values [value] state.process [])
    (fresh : representative ∉ operands.flatMap operandSlots)
    (takes : execPrim runtime state ⟨op, operands, [representative], failure⟩ = .next trace after) :
    Available runtime after.currentModule after.frame.regs representative op operands := by
  simp only [execPrim, reads, evaluated, bindResults] at takes
  change TracedStep.next [] (state.advance.withRegs (state.frame.regs.write representative value)) =
    .next trace after at takes
  obtain ⟨_, rfl⟩ := TracedStep.next.inj takes
  exact available_of_success runtime state op operands representative reads evaluated fresh

/-- At a marked point, each incoming execution either establishes the
expression or preserves a previous occurrence without clobbering it. -/
theorem available_on_function_run {cfg : FunctionCfg} {runtime : Runtime World} {program : Program}
    {state : State World} (run : FunctionRun cfg runtime program process args callers state)
    (op : Prim) (operands : List Operand) (representative : Nat)
    (marked : Nat → Prop) (initial : ¬marked cfg.entry)
    (incoming : ∀ {before after writes}, cfg.edge before.frame.point.pc after.frame.point.pc writes →
      FunctionTransfer runtime program before after writes → marked after.frame.point.pc →
      Available runtime after.currentModule after.frame.regs representative op operands ∨
        (marked before.frame.point.pc ∧ representative ∉ writes ∧
          ∀ slot ∈ operands.flatMap operandSlots, slot ∉ writes)) :
    marked state.frame.point.pc → Available runtime state.currentModule state.frame.regs representative op operands := by
  apply run.invariant (fun s => marked s.frame.point.pc →
    Available runtime s.currentModule s.frame.regs representative op operands)
  · exact fun entry => (initial entry).elim
  · intro before after writes edge transfer known markedAfter
    rcases incoming edge transfer markedAfter with generated | ⟨markedBefore, keepsResult, keepsOperands⟩
    · exact generated
    · rw [← transfer.module]
      exact (known markedBefore).transfer transfer.registers keepsResult keepsOperands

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
      by_cases sameSlot : slot = redundant <;> simp [substituteOperand, Operand.read, restoreAlias, sameSlot]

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
    by_cases sameSlot : slot = redundant
    · simpa only [restoreAlias, ite_eq_left sameSlot] using effect.unchanged _ representativeStable
    · simpa only [restoreAlias, ite_eq_right sameSlot] using effect.unchanged _ stable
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
    by_cases sameSlot : slot = redundant
    · subst slot
      simp [RegFile.write, restoreAlias, cached]
    · simp [RegFile.write, restoreAlias, sameSlot, Ne.symm sameSlot]
  simp only [execPrim, reads, replay, bindResults]
  change TracedStep.next [] (state.advance.withRegs (state.frame.regs.write redundant result)) = _
  rw [restored]

/-- Compaction skips the deleted duplicate at the same target address.
The source contributes one silent step, and the alias supplies its result
for every subsequent operand read. -/
theorem erase_duplicate_at_pc (runtime : Runtime World) (program : Program) (state : State World)
    (body : PrimBlock) (redundant representative : Nat) (keep : Nat → Bool)
    (lookup : (program.blocks state.currentModule)[state.frame.point.pc]? = some (.prim body))
    (output : body.replacements = [redundant]) (eligible : body.op.valueNumberable = true)
    (available : Available runtime state.currentModule state.frame.regs representative body.op body.args)
    (removed : keep state.frame.point.pc = false) :
    let after := state.advance.withRegs (restoreAlias state.frame.regs redundant representative)
    Segment (step runtime program) state 1 [] after ∧
      Compaction.position keep after.frame.point.pc = Compaction.position keep state.frame.point.pc := by
  rcases body with ⟨op, args, destinations, failure⟩
  change destinations = [redundant] at output
  subst destinations
  have next := erase_duplicate runtime state op args redundant representative failure eligible available
  have sourceStep : step runtime program state =
      .next [] (state.advance.withRegs (restoreAlias state.frame.regs redundant representative)) := by
    simpa only [step, lookup, exec] using next
  refine ⟨Segment.cons sourceStep (.nil _), ?_⟩
  change Compaction.position keep (state.frame.point.pc + 1) = _
  simp [Compaction.position_next, removed]


/-- A register whose only remaining reads use its representative can be
forgotten when relating an original frame to a compacted one. -/
def forgetRegister (redundant : Nat) (regs : RegFile) : RegFile :=
  fun slot => if slot = redundant then none else regs slot

theorem read_substituted_after_forgetting (regs : RegFile) {redundant representative : Nat}
    (distinct : representative ≠ redundant) (operand : Operand) :
    (substituteOperand redundant representative operand).read (forgetRegister redundant regs) =
      operand.read (restoreAlias regs redundant representative) := by
  cases operand with
  | constant _ => rfl
  | param index =>
    cases index with
    | zero => rfl
    | succ slot =>
      by_cases sameSlot : slot = redundant <;>
        simp [substituteOperand, Operand.read, forgetRegister, restoreAlias, sameSlot, distinct]

/-- The written result of an omitted duplicate is invisible to the
compacted frame once the redundant register is forgotten. -/
theorem erase_duplicate_projected_at_pc (runtime : Runtime World) (program : Program) (state : State World)
    (body : PrimBlock) (redundant representative : Nat) (keep : Nat → Nat → Bool)
    (lookup : (program.blocks state.currentModule)[state.frame.point.pc]? = some (.prim body))
    (output : body.replacements = [redundant]) (eligible : body.op.valueNumberable = true)
    (available : Available runtime state.currentModule state.frame.regs representative body.op body.args)
    (removed : keep state.currentModule state.frame.point.pc = false) :
    let layout : PcLayout := fun modAtom => Compaction.position (keep modAtom)
    let project := fun (source : State World) =>
      layout.state (source.withRegs (forgetRegister redundant source.frame.regs))
    ∃ after, step runtime program state = .next [] after ∧ project after = project state ∧
      after.currentModule = state.currentModule ∧ after.frame.point.pc = state.frame.point.pc + 1 := by
  rcases body with ⟨op, args, destinations, failure⟩
  change destinations = [redundant] at output
  subst destinations
  let restored := restoreAlias state.frame.regs redundant representative
  let after := state.advance.withRegs restored
  have replay := erase_duplicate runtime state op args redundant representative failure eligible available
  have takes : step runtime program state = .next [] after := by
    simpa only [step, lookup, exec, after, restored] using replay
  have forgotten : forgetRegister redundant restored = forgetRegister redundant state.frame.regs := by
    funext slot
    by_cases sameSlot : slot = redundant <;> simp [forgetRegister, restored, restoreAlias, sameSlot]
  refine ⟨after, takes, ?_, rfl, rfl⟩
  let layout : PcLayout := fun modAtom => Compaction.position (keep modAtom)
  change layout.state (state.advance.withRegs (forgetRegister redundant restored)) =
    layout.state (state.withRegs (forgetRegister redundant state.frame.regs))
  rw [forgotten]
  exact Compaction.omitted_advance keep (state.withRegs (forgetRegister redundant state.frame.regs)) removed

end BeamcProofs.Opt.FullPassSound.Gvn
