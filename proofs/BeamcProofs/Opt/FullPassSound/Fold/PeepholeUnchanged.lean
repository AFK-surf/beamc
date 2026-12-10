import BeamcProofs.Opt.FullPassSound.Fold.PeepholeCanonical
import BeamcProofs.Opt.FullPassSound.Licm.SelectedEdge

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc)

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final} {source target : Program}
  {external : Exports} {coordinates : PeepholeCoordinates run} {runtime : Runtime World}

open Lean Elab Tactic in
local elab "unfold_control_relocation" : tactic => do
  let mod := `BeamcProofs.Opt.FullPassSound.Layout
  let ns := `BeamcProofs.Opt.FullPassSound
  let control := mkIdent (Lean.mkPrivateNameCore mod (ns.append `rewriteControl))
  let edge := mkIdent (Lean.mkPrivateNameCore mod (ns.append `rewriteEdge))
  evalTactic (← `(tactic| simp only [rewriteBlock, exec, $control:ident, $edge:ident]))

theorem reference_local_result {program : Program} {state : State World} {body : Block}
    (shape : ReferenceBlock body) (localCode : ssaLocalBlock body = true)
    (handlers : NoReferenceHandlers state) :
    LocalResult state (exec runtime program state body) := by
  cases body with
  | ext _ => exact False.elim shape
  | prim primitive => exact local_primitive runtime state handlers primitive
  | control term =>
    cases term <;> first
      | contradiction
      | exact local_conditional runtime program state _ _ _
      | exact ⟨rfl, rfl⟩

/-- Local steps in a function preserved by this invocation have unchanged
operands and a constant PC shift throughout the current activation. -/
theorem replay_unchanged_local
    {linked : LinkedPeephole run coordinates source target external} {before compared : State World}
    (paired : PairedPeephole linked runtime before compared)
    (positioned : ReplacementActivation run.replacement source target runtime before)
    (away : positioned.start ≠ ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩)
    {body : Block} (read : (source.blocks before.currentModule)[before.frame.point.pc]? = some body)
    (localCode : ssaLocalBlock body = true) :
    MatchedMachineResult (fun s t => ProgramReachable runtime source s → PairedPeephole linked runtime s t)
      (step runtime source before) (step runtime target compared) := by
  obtain ⟨active, masks, reachable, callers, same, _⟩ := paired
  have different := ReplacementActivation.ne_selected_of_other (linked := linked) active positioned away
  obtain ⟨actual, loaded, position⟩ := active.location
  cases Option.some.inj (loaded.symm.trans read)
  have targetPc : compared.frame.point.pc = coordinates.layout before.currentModule before.frame.point.pc :=
    congrArg Point.pc same.point
  have loadedTargetAt := linked.unchanged_code active different position
  have loadedTarget :
      (target.blocks compared.currentModule)[compared.frame.point.pc]? =
        some (rewriteBlock (coordinates.layout before.currentModule) id body) := by
    rwa [same.moduleAtom, targetPc]
  have shape := reference_code_shape linked.sourceTranslation read
  have sourceHandlers := empty_reference_handlers linked.sourceTranslation reachable
  have targetHandlers := same.empty_handlers sourceHandlers
  have moduleAt : before.currentModule = active.originalFunction.mod_atom.val :=
    active.history.functionRun.inModule
  have within {pc : Nat} {writes : List Nat}
      (edge : (pc, writes) ∈ referenceSuccessors before.frame.point.pc body) :
      active.before.cfg.contains pc :=
    active.before.closed.successor (active.history.functionRun.inFunction active.before.closed)
      (Licm.ReferenceFunctionCode.actual_edge active.before (moduleAt ▸ read) edge)
  have adjacent {writes : List Nat}
      (edge : (before.frame.point.pc + 1, writes) ∈ referenceSuccessors before.frame.point.pc body) :
      coordinates.layout before.currentModule (before.frame.point.pc + 1) = compared.frame.point.pc + 1 := by
    rw [targetPc]
    exact linked.unchanged_next active different (within edge)
  have direction {pc : Nat} {writes : List Nat}
      (edge : (pc, writes) ∈ referenceSuccessors before.frame.point.pc body) :
      coordinates.layout before.currentModule pc ≤ compared.frame.point.pc ↔ pc ≤ before.frame.point.pc := by
    rw [targetPc]
    exact linked.unchanged_direction active different (within edge)
  have reads (arg : Operand) : (id arg).read compared.frame.regs = arg.read before.frame.regs :=
    (same.frame.registers.read (operand := arg) (fun _ _ => by simp [LinkedPeephole.maskAt, different])).symm
  have localResult := reference_local_result (runtime := runtime) (program := source) shape localCode sourceHandlers
  have targetShape := reference_code_shape linked.targetTranslation loadedTarget
  have targetLocal : ssaLocalBlock (rewriteBlock (coordinates.layout before.currentModule) id body) = true :=
    (rewriteBlock_local _ _ _).trans localCode
  have localTargetResult := reference_local_result (runtime := runtime) (program := target)
    targetShape targetLocal targetHandlers
  have unchanged : StepAgreement coordinates.layout (linked.maskAt active.start) masks
      (exec runtime source before body)
      (exec runtime target compared (rewriteBlock (coordinates.layout before.currentModule) id body)) := by
    cases body with
    | ext _ => exact False.elim shape
    | prim primitive =>
      simp only [exec, rewriteBlock]
      apply same.prim runtime primitive id sourceHandlers.1 targetHandlers.1 sourceHandlers.2 targetHandlers.2
      · exact adjacent (writes := primitive.replacements) (by simp [referenceSuccessors, primitiveSuccessors])
      · intro pc atFail
        exact direction (writes := []) (by simp [referenceSuccessors, primitiveSuccessors, atFail])
      · exact fun arg _ => reads arg
    | control term =>
      cases term <;> try contradiction
      case condBr condition yes no =>
        unfold_control_relocation
        apply same.conditional runtime condition yes no id
        · intro pc atTarget
          rcases atTarget with rfl | rfl
          · exact direction (writes := yes.arguments.map Prod.fst) (by simp [referenceSuccessors, controlSuccessors])
          · exact direction (writes := no.arguments.map Prod.fst) (by simp [referenceSuccessors, controlSuccessors])
        · exact fun arg _ => reads arg
      case checkReductions cost =>
        unfold_control_relocation
        exact same.checkReductions runtime cost (adjacent (writes := []) (by simp [referenceSuccessors, controlSuccessors]))
  rw [step, step, read, loadedTarget]
  refine unchanged.mapBoth ?_ ?_
  · intro trace after next taken targetTaken agreed _
    have full : step runtime source before = .next trace after := by rwa [step, read]
    have point : ssaLocalPoint source before = true := by simpa only [ssaLocalPoint, read, Option.any_some] using localCode
    have place : before.stack = after.stack ∧ before.currentModule = after.currentModule := by
      simpa only [taken, LocalResult] using localResult
    have targetPlace : compared.stack = next.stack ∧ compared.currentModule = next.currentModule := by
      simpa only [targetTaken, LocalResult] using localTargetResult
    exact PairedPeephole.take_local active reachable callers (scopedStep_next.mpr ⟨full, point, place⟩)
      targetPlace.1.symm agreed (fun selected => (different selected).elim) (fun selected => (different selected).elim)
  · intro trace after next blocked _ _
    rw [blocked] at localResult
    exact localResult.elim

end BeamcProofs.Opt.FullPassSound.Fold
