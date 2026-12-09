import BeamcProofs.Opt.Extracted.ForwardRewrite
import BeamcProofs.Opt.Extracted.ClosedCodeFrames

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted

open Spec FullMachine FullSsa FullPassSound
open ClosedCodeRegion

private def pointAt (point : Point) (pc : Nat) : Point := { point with pc }

/-- Check the instruction's explicit targets and fallthrough statically.
Returns and exceptions use the addresses tracked in the frames. -/
def ClosedInstruction (inside : Point → Prop) (point : Point) : Block → Prop
  | .prim body =>
    inside (pointAt point (point.pc + 1)) ∧ ∀ pc, body.failBlock = some pc → inside (pointAt point pc)
  | .control (.branch pc) => inside (pointAt point pc)
  | .control (.condBr _ yes no) => inside (pointAt point yes.target) ∧ inside (pointAt point no.target)
  | .control (.reenterLocal pc _) => inside (pointAt point pc)
  | .control (.callDirect pc _ mode) | .control (.callWorker pc _ _ mode) =>
    inside (pointAt point pc) ∧ ReturnAddressInside inside point mode
  | .control (.installHandler _ target _) =>
    inside (pointAt point (point.pc + 1)) ∧ inside (pointAt point target)
  | .control (.removeTry _) | .control (.landingPad _) | .control (.finishCatch _)
  | .control (.checkReductions _) => inside (pointAt point (point.pc + 1))
  | .control (.raiseTryClause _) | .control (.throwException ..)
  | .control (.ret ..) | .control (.retMany ..) => True
  | _ => False

/-- Retained rows agree at their linked addresses. Code outside the region
may be rewritten or removed. -/
structure ClosedCodeRegion (source target : Program) where
  inside : Point → Prop
  agree : ∀ point, inside point → (source.blocks point.modAtom)[point.pc]? =
    (target.blocks point.modAtom)[point.pc]?
  closed : ∀ point, inside point → ∀ row,
    (source.blocks point.modAtom)[point.pc]? = some row → ClosedInstruction inside point row

def ClosedCodeRegion.Starts {World : Type} {source target : Program}
    (region : ClosedCodeRegion source target) (state : State World) : Prop :=
  StateInside region.inside state

theorem ClosedCodeRegion.starts_initial {World : Type} {source target : Program}
    (region : ClosedCodeRegion source target) {point : Point} (inside : region.inside point)
    (process : Process World) (args : List FullVal) :
    region.Starts (State.initial point process args) :=
  ⟨⟨inside, by simp [State.initial]⟩, by simp [State.initial]⟩

private theorem edge_stays {World : Type} {runtime : Runtime World} {inside : Point → Prop}
    {s : State World} {edge : Edge} (insideTarget : inside (pointAt s.frame.point edge.target))
    (started : StateInside inside s) :
    Stays inside (execEdge runtime s edge) := by
  unfold execEdge
  split
  · trivial
  · refine StateInside.jump (runtime := runtime) ?_ insideTarget
    exact ⟨⟨started.frame.point, started.frame.handlers⟩, started.callers⟩

private theorem prim_stays {World : Type} {runtime : Runtime World} {inside : Point → Prop}
    {s : State World} {body : PrimBlock} (closed : ClosedInstruction inside s.frame.point (.prim body))
    (started : StateInside inside s) :
    Stays inside (execPrim runtime s body) := by
  unfold execPrim
  split
  · trivial
  · split
    · trivial
    · dsimp only
      split
      · exact ⟨⟨closed.1, started.frame.handlers⟩, started.callers⟩
      · trivial
    · apply Stays.prepend
      split
      · rename_i pc failed
        refine StateInside.jump (runtime := runtime) ?_ (closed.2 pc failed)
        exact ⟨started.frame, started.callers⟩
      · refine StateInside.raise ?_ _
        exact ⟨started.frame, started.callers⟩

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
    (started : StateInside inside s) :
    Stays inside (exec runtime code s row) := by
  cases row with
  | prim => exact prim_stays closed started
  | control term =>
    change Stays inside (execTerm runtime code s term)
    cases term with
    | branch pc => exact started.jump runtime closed
    | condBr condition yes no =>
      simp only [execTerm]
      split
      · rename_i value _
        cases value
        · exact edge_stays closed.2 started
        · exact edge_stays closed.1 started
      · trivial
    | reenterLocal pc args =>
      simp only [execTerm]
      split
      · trivial
      · exact ⟨⟨closed, by simp⟩, started.callers⟩
    | callDirect pc args mode =>
      simp only [execTerm]
      split
      · exact started.callLocal runtime closed.1 _ mode closed.2
      · trivial
    | callWorker pc params args mode =>
      simp only [execTerm]
      split
      · split
        · exact started.callLocal runtime closed.1 _ mode closed.2
        · trivial
      · trivial
    | installHandler slot target kind => exact started.pushHandler slot target kind closed.1 closed.2
    | removeTry slot => exact started.tryEnd slot closed
    | landingPad slot => exact started.tryCase slot closed
    | finishCatch slot => exact started.catchEnd runtime slot closed
    | raiseTryClause =>
      simp only [execTerm]
      split
      · exact started.raise _
      · trivial
    | checkReductions cost => exact ⟨⟨closed, started.frame.handlers⟩, started.callers⟩
    | throwException =>
      simp only [execTerm]
      split
      · exact started.raise _
      · trivial
    | ret =>
      simp only [execTerm]
      split
      · exact started.returnValues _
      · trivial
    | retMany =>
      simp only [execTerm]
      split
      · exact started.returnValues _
      · trivial
    | _ => exact False.elim closed

private theorem step_agrees_and_stays {World : Type} (runtime : Runtime World)
    {source target : Program} (region : ClosedCodeRegion source target)
    {s : State World} (started : region.Starts s) :
    step runtime source s = step runtime target s ∧ Stays region.inside (step runtime source s) := by
  simp only [step, State.currentModule]
  have same := region.agree s.frame.point started.frame.point
  cases fetched : (source.blocks s.frame.point.modAtom)[s.frame.point.pc]? with
  | none => simp only [← same, fetched, Stays, and_self]
  | some row =>
    have closed := region.closed s.frame.point started.frame.point row fetched
    simp only [← same, fetched]
    exact ⟨exec_agrees runtime closed, exec_stays closed started⟩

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
