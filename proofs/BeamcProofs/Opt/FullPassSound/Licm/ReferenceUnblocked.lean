import BeamcProofs.Opt.FullPassSound.Gvn.ReferencePreemption

namespace BeamcProofs.Opt.FullPassSound.Licm

open Spec FullMachine FullSsa Gvn
open BeamcCore.Opt

private def Unblocked : TracedStep (State World) → Prop
  | .blocked .. => False
  | _ => True

private theorem Unblocked.prepend {step : TracedStep (State World)} (plain : Unblocked step)
    (trace : Trace) : Unblocked (step.prepend trace) := by cases step <;> exact plain

private theorem jump_unblocked (runtime : Runtime World) (state : State World) (pc : Nat) :
    Unblocked (jump runtime state pc) := by
  unfold jump
  split <;> trivial

private theorem raise_unblocked {state : State World} (valid : NoReferenceHandlers state)
    (exc : Exception) : Unblocked (state.raise exc) := by
  unfold State.raise
  rw [unwind_empty_handlers _ _ valid.1 valid.2]
  trivial

private theorem return_unblocked (state : State World) (values : List FullVal) :
    Unblocked (returnValues state values) := by
  unfold returnValues
  split <;> split <;> trivial

private theorem enter_unblocked (state : State World) (point : Point) (args : List FullVal) (mode : CallMode) :
    Unblocked (enterCall state point args mode) := True.intro

open Lean Elab Tactic in
local elab "unfoldReturnCall" : tactic => do
  let moduleName := `BeamcProofs.Spec.FullMachine
  let decl := mkIdent (Lean.mkPrivateNameCore moduleName (moduleName.append `returnCall))
  evalTactic (← `(tactic| unfold $decl:ident))

private theorem export_unblocked (runtime : Runtime World) (exports : Exports) (state : State World)
    (valid : NoReferenceHandlers state) (modAtom funAtom : Nat) (args : List FullVal) (mode : CallMode) :
    Unblocked (invokeExport runtime exports state modAtom funAtom args mode) := by
  unfold invokeExport
  split
  · exact enter_unblocked _ _ _ _
  · dsimp only
    apply Unblocked.prepend
    split
    · unfoldReturnCall
      split <;> first | exact True.intro | exact return_unblocked _ _
    · apply raise_unblocked
      exact valid
  · exact raise_unblocked valid _

private theorem call_fun_unblocked (runtime : Runtime World) (program : Program) (state : State World)
    (valid : NoReferenceHandlers state) (value : FullVal) (args : List FullVal) (mode : CallMode) :
    Unblocked (callFun runtime program.exports program.funs state value args mode) := by
  unfold callFun
  dsimp only
  have charged : NoReferenceHandlers (state.charge runtime 1).2 := valid
  repeat' first
    | exact True.intro
    | exact raise_unblocked charged _
    | exact export_unblocked runtime _ _ charged _ _ _ _
    | apply Unblocked.prepend
    | split

private theorem call_apply_unblocked (runtime : Runtime World) (program : Program) (state : State World)
    (valid : NoReferenceHandlers state) (moduleValue functionValue : FullVal)
    (args : List FullVal) (mode : CallMode) :
    Unblocked (FullMachine.apply runtime program.exports state moduleValue functionValue args mode) := by
  unfold FullMachine.apply
  dsimp only
  apply Unblocked.prepend
  have charged : NoReferenceHandlers (state.charge runtime 1).2 := valid
  split
  · exact (export_unblocked runtime _ _ charged _ _ _ _).prepend _
  · exact raise_unblocked charged _

private theorem reference_exec_unblocked (runtime : Runtime World) (program : Program)
    (state : State World) (valid : NoReferenceHandlers state) (block : Block)
    (supported : ReferenceBlock block) :
    Unblocked (exec runtime program state block) := by
  cases block with
  | ext _ => exact False.elim supported
  | prim body =>
    simp only [exec, execPrim]
    repeat' first
      | exact True.intro
      | apply raise_unblocked; exact valid
      | exact jump_unblocked _ _ _
      | apply Unblocked.prepend
      | split
  | control body =>
    cases body <;> first | exact False.elim supported | simp only [exec, execTerm]
    all_goals
      repeat' first
        | exact True.intro
        | exact call_apply_unblocked runtime program state valid _ _ _ _
        | exact call_fun_unblocked runtime program state valid _ _ _
        | exact return_unblocked _ _
        | unfold returnValue
        | unfold execEdge
        | exact jump_unblocked _ _ _
        | unfold callLocal callExt
        | apply export_unblocked; exact valid
        | apply Unblocked.prepend
        | dsimp (config := {failIfUnchanged := true}) only
        | split

/-- Reference-lowered code contains no receive wait. Its only external
call interface returns a value or raises, so no machine step suspends. -/
theorem reference_step_unblocked {core : ssa.SsaProgram} {external : Exports}
    {program : Program} (lowered : BeamcProofs.Opt.Extracted.CoreToFullSsa.program core external = some program)
    {runtime : Runtime World} {before after : State World} {trace : Trace}
    (reached : ProgramReachable runtime program before) :
    FullSsa.step runtime program before ≠ .blocked trace after := by
  unfold FullSsa.step
  cases read : (program.blocks before.currentModule)[before.frame.point.pc]? with
  | none => simp
  | some body =>
    have executes := reference_exec_unblocked runtime program before
      (empty_reference_handlers lowered reached) body (reference_code_shape lowered read)
    intro suspended
    change exec runtime program before body = _ at suspended
    rw [suspended] at executes
    exact executes

end BeamcProofs.Opt.FullPassSound.Licm
