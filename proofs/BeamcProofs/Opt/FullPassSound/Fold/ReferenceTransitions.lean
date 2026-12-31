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
      ExtExportInvocation runtime program.exports program.funs (before.charge runtime 1).2 m n values mode after →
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
      ExtExportInvocation runtime program.exports program.funs (before.charge runtime 1).2 moduleName functionName values mode after →
      ReferenceTransition runtime program before after
  | returned {term : Term} {operands : List Operand} {values : List FullVal} {trace : Trace} :
      (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control term) →
      (term = .retMany operands ∨ ∃ operand, term = .ret operand ∧ operands = [operand]) →
      operands.mapM (Operand.read before.frame.regs) = some values →
      returnValues before values = .next trace after →
      ReferenceTransition runtime program before after

/-- Partition a successful lowered step without making a claim about a
possible other callee or fabricating a return continuation: the step classification of the
specification (`FullSsa.Steps.ext_transition_next`) on reference code, whose states have no
handlers and whose rows are `ReferenceBlock`s. -/
theorem reference_transition_next {core : BeamcCore.Opt.ssa.SsaProgram} {external : Exports}
    {runtime : Runtime World} {program : Program} {before after : State World} {trace : Trace}
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (reached : ProgramReachable runtime program before)
    (taken : step runtime program before = .next trace after) :
    ReferenceTransition runtime program before after := by
  have handlers := empty_reference_handlers built reached
  cases FullSsa.Steps.ext_transition_next taken with
  | localStep fetched localBlock run stack moduleEq =>
    exact .localStep (ssaLocalStep_of_local fetched localBlock run stack moduleEq)
  | raised _ _ raised => exact (raised.false_of_clear handlers.1 handlers.2).elim
  | direct fetched shape read entered => exact .direct fetched shape read entered
  | reenter fetched _ _ => exact (reference_code_shape built fetched).elim
  | importCall fetched read invoked =>
    exact .importCall fetched read (.of_steps (before := (before.charge runtime 1).2) handlers invoked)
  | closureCall fetched handle read invoked =>
    exact .closureCall fetched handle read (.of_steps handlers invoked)
  | applyCall fetched modRead funRead read invoked =>
    cases invoked with
    | invoke moduleAtom functionAtom invoked =>
      subst moduleAtom functionAtom
      exact .applyCall fetched modRead funRead read (.of_steps (before := (before.charge runtime 1).2) handlers invoked)
    | raised raised => exact (raised.false_of_clear handlers.1 handlers.2).elim
  | returned fetched shape read run => exact .returned fetched shape read run
  | caughtCall fetched _ _ _ _ => exact (reference_code_shape built fetched).elim
  | nifStart fetched _ => exact (reference_code_shape built fetched).elim

end BeamcProofs.Opt.FullPassSound.Fold
