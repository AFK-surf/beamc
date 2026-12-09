import BeamcProofs.Opt.Extracted.ForwardRewrite

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted

open Spec FullMachine FullSsa FullPassSound

private def pointAt (point : Point) (pc : Nat) : Point := { point with pc }

/-- Check the successors of an instruction without inspecting machine states.
An uncaught exception or return ends the current execution. -/
def ClosedInstruction (inside : Point → Prop) (point : Point) : Block → Prop
  | .prim body =>
    inside (pointAt point (point.pc + 1)) ∧ ∀ pc, body.failBlock = some pc → inside (pointAt point pc)
  | .control (.branch pc) => inside (pointAt point pc)
  | .control (.condBr _ yes no) => inside (pointAt point yes.target) ∧ inside (pointAt point no.target)
  | .control (.reenterLocal pc _) => inside (pointAt point pc)
  | .control (.checkReductions _) => inside (pointAt point (point.pc + 1))
  | .control (.throwException ..) | .control (.ret ..) | .control (.retMany ..) => True
  | _ => False

/-- The retained rows of an isolated, call-free entry agree at their linked
addresses. Code outside this region may be rewritten or removed. -/
structure ClosedCodeRegion (source target : Program) where
  inside : Point → Prop
  agree : ∀ point, inside point → (source.blocks point.modAtom)[point.pc]? =
    (target.blocks point.modAtom)[point.pc]?
  closed : ∀ point, inside point → ∀ row,
    (source.blocks point.modAtom)[point.pc]? = some row → ClosedInstruction inside point row

def ClosedCodeRegion.Starts {World : Type} {source target : Program}
    (region : ClosedCodeRegion source target) (state : State World) : Prop :=
  region.inside state.frame.point ∧ state.frame.handlers = [] ∧ state.stack = []

private def Stays {World : Type} (inside : Point → Prop) : TracedStep (State World) → Prop
  | .next _ state => inside state.frame.point ∧ state.frame.handlers = [] ∧ state.stack = []
  | _ => True

private theorem prepend_stays {World : Type} {inside : Point → Prop}
    {step : TracedStep (State World)} (stays : Stays inside step) (trace : Trace) :
    Stays inside (step.prepend trace) := by
  cases step <;> exact stays

private theorem jump_stays {World : Type} {runtime : Runtime World} {inside : Point → Prop}
    {s : State World} {pc : Nat} (insideTarget : inside (pointAt s.frame.point pc))
    (handlers : s.frame.handlers = []) (stack : s.stack = []) :
    Stays inside (jump runtime s pc) := by
  unfold jump
  split <;> exact ⟨insideTarget, handlers, stack⟩

private theorem edge_stays {World : Type} {runtime : Runtime World} {inside : Point → Prop}
    {s : State World} {edge : Edge} (insideTarget : inside (pointAt s.frame.point edge.target))
    (handlers : s.frame.handlers = []) (stack : s.stack = []) :
    Stays inside (execEdge runtime s edge) := by
  unfold execEdge
  split
  · trivial
  · exact jump_stays insideTarget handlers stack

private theorem raise_stays {World : Type} {inside : Point → Prop} {s : State World}
    {exception : Exception} (handlers : s.frame.handlers = []) (stack : s.stack = []) :
    Stays inside (s.raise exception) := by
  simp [State.raise, unwind, handlers, stack, Stays]

private theorem prim_stays {World : Type} {runtime : Runtime World} {inside : Point → Prop}
    {s : State World} {body : PrimBlock} (closed : ClosedInstruction inside s.frame.point (.prim body))
    (handlers : s.frame.handlers = []) (stack : s.stack = []) :
    Stays inside (execPrim runtime s body) := by
  unfold execPrim
  split
  · trivial
  · split
    · trivial
    · dsimp only
      split
      · exact ⟨closed.1, handlers, stack⟩
      · trivial
    · apply prepend_stays
      split
      · rename_i pc failed
        exact jump_stays (closed.2 pc failed) handlers stack
      · exact raise_stays handlers stack

private theorem exec_agrees {World : Type} (runtime : Runtime World) {source target : Program}
    {s : State World} {inside : Point → Prop} {row : Block}
    (closed : ClosedInstruction inside s.frame.point row) :
    exec runtime source s row = exec runtime target s row := by
  cases row with
  | prim => rfl
  | control term => cases term <;> first | rfl | exact False.elim closed

private theorem exec_stays {World : Type} {runtime : Runtime World} {code : Program}
    {inside : Point → Prop} {s : State World} {row : Block}
    (closed : ClosedInstruction inside s.frame.point row)
    (handlers : s.frame.handlers = []) (stack : s.stack = []) :
    Stays inside (exec runtime code s row) := by
  cases row with
  | prim => exact prim_stays closed handlers stack
  | control term =>
    change Stays inside (execTerm runtime code s term)
    cases term with
    | branch pc => exact jump_stays closed handlers stack
    | condBr condition yes no =>
      simp only [execTerm]
      split
      · rename_i value _
        cases value
        · exact edge_stays closed.2 handlers stack
        · exact edge_stays closed.1 handlers stack
      · trivial
    | reenterLocal pc args =>
      simp only [execTerm]
      split
      · trivial
      · exact ⟨closed, rfl, stack⟩
    | checkReductions cost => exact ⟨closed, handlers, stack⟩
    | throwException =>
      simp only [execTerm]
      split
      · exact raise_stays handlers stack
      · trivial
    | ret =>
      simp only [execTerm]
      split
      · simp [returnValue, returnValues, stack, Stays]
      · trivial
    | retMany =>
      simp only [execTerm]
      split
      · simp only [returnValues, stack]
        split <;> trivial
      · trivial
    | _ => exact False.elim closed

private theorem step_agrees_and_stays {World : Type} (runtime : Runtime World)
    {source target : Program} (region : ClosedCodeRegion source target)
    {s : State World} (started : region.Starts s) :
    step runtime source s = step runtime target s ∧ Stays region.inside (step runtime source s) := by
  simp only [step, State.currentModule]
  have same := region.agree s.frame.point started.1
  cases fetched : (source.blocks s.frame.point.modAtom)[s.frame.point.pc]? with
  | none => simp only [← same, fetched, Stays, and_self]
  | some row =>
    have closed := region.closed s.frame.point started.1 row fetched
    simp only [← same, fetched]
    exact ⟨exec_agrees runtime closed, exec_stays closed started.2.1 started.2.2⟩

/-- Every fuel budget has exactly the same trace and result in the two
projections when started in the checked region. -/
theorem ClosedCodeRegion.run_eq {World : Type} {runtime : Runtime World}
    {source target : Program} (region : ClosedCodeRegion source target)
    {start : State World} (started : region.Starts start) (fuel : Nat) :
    TracedStep.run (step runtime source) fuel start = TracedStep.run (step runtime target) fuel start := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨same, stays⟩ := step_agrees_and_stays runtime region started
    simp only [TracedStep.run, ← same]
    cases next : step runtime source start with
    | next trace state =>
      rw [next] at stays
      dsimp only
      rw [ih stays]
    | _ => rfl

theorem ClosedCodeRegion.refines {World : Type} {runtime : Runtime World}
    {source target : Program} (region : ClosedCodeRegion source target)
    {start : State World} (started : region.Starts start) :
    ForwardRewrite.Refines runtime source target start start := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨events, ⟨fuel, ran⟩, visible⟩
    exact ⟨events, ⟨fuel, (congrArg Prod.fst (region.run_eq started fuel)).trans ran⟩, visible⟩
  · intro fuel trace _ ran
    exact ⟨fuel, trace, (region.run_eq started fuel).trans ran, rfl⟩

end BeamcProofs.Opt.Extracted
