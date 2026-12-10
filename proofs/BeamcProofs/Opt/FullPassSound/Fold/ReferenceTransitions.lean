import BeamcProofs.Opt.FullPassSound.Fold.CallTransitions
import BeamcProofs.Opt.FullPassSound.Gvn.WholeExecution

namespace BeamcProofs.Opt.FullPassSound.Fold

open Spec FullMachine FullSsa Extracted Gvn

/-- The source fact invariant follows the actual instruction and its
concrete effects on the active frame and stack. -/
inductive ReferenceTransition (runtime : Runtime World) (program : Program)
    (before after : State World) : Prop where
  | localStep {trace : Trace} :
      ssaLocalStep runtime program before = .next trace after →
      ReferenceTransition runtime program before after
  | direct {term : Term} {pc : Nat} {args : List Operand} {mode : CallMode} {values : List FullVal} :
      (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control term) →
      (term = .callDirect pc args mode ∨ ∃ reps, term = .callWorker pc reps args mode ∧ CallRep.acceptsAll reps values = true) →
      args.mapM (Operand.read before.frame.regs) = some values →
      enterCall (before.charge runtime 1).2 ⟨before.currentModule, pc⟩ values mode = .next [] after →
      ReferenceTransition runtime program before after
  | importCall {m n : Nat} {args : List Operand} {mode : CallMode} {values : List FullVal} :
      (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control (.callImport m n args mode)) →
      args.mapM (Operand.read before.frame.regs) = some values →
      ExportInvocation runtime program.exports (before.charge runtime 1).2 m n values mode after →
      ReferenceTransition runtime program before after
  | closureCall {closure : Operand} {args : List Operand} {mode : CallMode}
      {handle : FullVal} {values : List FullVal} :
      (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control (.callClosure closure args mode)) →
      closure.read before.frame.regs = some handle →
      args.mapM (Operand.read before.frame.regs) = some values →
      ClosureInvocation runtime program.exports program.funs before handle values mode after →
      ReferenceTransition runtime program before after
  | applyCall {m n : Operand} {args : List Operand} {mode : CallMode}
      {moduleName functionName : Nat} {values : List FullVal} :
      (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control (.callApply m n args mode)) →
      m.read before.frame.regs = some (.atom moduleName) →
      n.read before.frame.regs = some (.atom functionName) →
      args.mapM (Operand.read before.frame.regs) = some values →
      ExportInvocation runtime program.exports (before.charge runtime 1).2 moduleName functionName values mode after →
      ReferenceTransition runtime program before after
  | returned {term : Term} {operands : List Operand} {values : List FullVal} {trace : Trace} :
      (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control term) →
      (term = .retMany operands ∨ ∃ operand, term = .ret operand ∧ operands = [operand]) →
      operands.mapM (Operand.read before.frame.regs) = some values →
      returnValues before values = .next trace after →
      ReferenceTransition runtime program before after

private theorem local_transition {runtime : Runtime World} {program : Program}
    {before after : State World} {trace : Trace} {block : Block}
    (read : (program.blocks before.currentModule)[before.frame.point.pc]? = some block)
    (localBlock : ssaLocalBlock block = true)
    (localResult : LocalResult before (exec runtime program before block))
    (taken : exec runtime program before block = .next trace after) :
    ReferenceTransition runtime program before after := by
  have samePlace : before.stack = after.stack ∧ before.currentModule = after.currentModule := by
    simpa only [taken, LocalResult] using localResult
  have atLocal : ssaLocalPoint program before = true := by
    simpa only [ssaLocalPoint, read, Option.any_some] using localBlock
  exact .localStep (scopedStep_next.mpr ⟨by rw [step, read]; exact taken, atLocal, samePlace⟩)

private theorem local_call_enters {runtime : Runtime World} {before after : State World}
    {pc : Nat} {values : List FullVal} {mode : CallMode} {trace : Trace}
    (taken : callLocal runtime before pc values mode = .next trace after) :
    enterCall (before.charge runtime 1).2 ⟨before.currentModule, pc⟩ values mode = .next [] after := by
  cases mode <;>
    exact (TracedStep.next.inj taken).2 ▸ rfl

/-- Partition a successful lowered step without making a claim about a
possible other callee or fabricating a return continuation. -/
theorem reference_transition_next {core : BeamcCore.Opt.ssa.SsaProgram} {external : Exports}
    {runtime : Runtime World} {program : Program} {before after : State World} {trace : Trace}
    (built : CoreToFullSsa.program core external = some program)
    (reached : ProgramReachable runtime program before)
    (taken : step runtime program before = .next trace after) :
    ReferenceTransition runtime program before after := by
  have handlers := empty_reference_handlers built reached
  cases fetched : (program.blocks before.currentModule)[before.frame.point.pc]? with
  | none => rw [step, fetched] at taken; cases taken
  | some block =>
    have supported := reference_code_shape built fetched
    rw [step, fetched] at taken
    cases block with
    | ext _ => exact False.elim supported
    | prim body => exact local_transition fetched rfl (local_primitive runtime before handlers body) taken
    | control term =>
      change execTerm runtime program before term = .next trace after at taken
      cases term <;> try solve | cases supported
      case condBr condition yes no =>
        exact local_transition fetched rfl (local_conditional runtime program before condition yes no) taken
      case checkReductions cost =>
        exact local_transition fetched rfl (show LocalResult before (execTerm runtime program before (.checkReductions cost)) from ⟨rfl, rfl⟩) taken
      case callDirect pc args mode =>
        rw [execTerm] at taken
        cases read : args.mapM (Operand.read before.frame.regs) <;> rw [read] at taken
        · cases taken
        · exact .direct fetched (.inl rfl) read (local_call_enters taken)
      case callWorker pc reps args mode =>
        rw [execTerm] at taken
        cases read : args.mapM (Operand.read before.frame.regs) <;> rw [read] at taken
        · cases taken
        · rename_i values
          change (if CallRep.acceptsAll reps values then _ else _) = TracedStep.next trace after at taken
          split at taken
          · rename_i accepted
            exact .direct fetched (.inr ⟨reps, rfl, accepted⟩) read (local_call_enters taken)
          · cases taken
      case callImport m n args mode =>
        rw [execTerm] at taken
        cases read : args.mapM (Operand.read before.frame.regs) <;> rw [read] at taken
        · cases taken
        · exact .importCall fetched read (external_call_next handlers taken)
      case callClosure closure args mode =>
        rw [execTerm] at taken
        cases funRead : closure.read before.frame.regs <;> rw [funRead] at taken
        · cases taken
        · cases read : args.mapM (Operand.read before.frame.regs) <;> rw [read] at taken
          · cases taken
          · exact .closureCall fetched funRead read (closure_call_next handlers taken)
      case callApply modOperand funOperand args mode =>
        rw [execTerm] at taken
        cases modRead : modOperand.read before.frame.regs <;> rw [modRead] at taken
        · cases taken
        · cases funRead : funOperand.read before.frame.regs <;> rw [funRead] at taken
          · cases taken
          · cases read : args.mapM (Operand.read before.frame.regs) <;> rw [read] at taken
            · cases taken
            · obtain ⟨m, n, rfl, rfl, invoked⟩ := apply_call_next handlers taken
              exact .applyCall fetched modRead funRead read invoked
      case ret operand =>
        rw [execTerm] at taken
        cases read : operand.read before.frame.regs <;> rw [read] at taken
        · cases taken
        · exact .returned fetched (.inr ⟨operand, rfl, rfl⟩)
            (by simp only [List.mapM_cons, List.mapM_nil, read]; rfl) taken
      case retMany operands =>
        rw [execTerm] at taken
        cases read : operands.mapM (Operand.read before.frame.regs) <;> rw [read] at taken
        · cases taken
        · exact .returned fetched (.inl rfl) read taken

end BeamcProofs.Opt.FullPassSound.Fold
