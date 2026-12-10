import BeamcProofs.Opt.FullPassSound.Stuttering
import BeamcProofs.Sim.BeamToSsa.FullTrace
import BeamcProofs.Spec.FullSsaSteps

namespace BeamcProofs.Opt.FullPassSound

open Spec FullMachine

/-- The same activation can take a local edge, execute a primitive, or enter
a handler in the current frame. Calls (including tail calls), returns, and
cross-frame unwind are outside the intraprocedural scheduler view. -/
def ActivationLocal (isLocal : State World → Bool) (before after : State World) : Prop :=
  isLocal before = true ∧ before.stack = after.stack ∧ before.currentModule = after.currentModule

/-- Retain the actual observations of a continuing step in the chosen scope.
The reduction certificate only measures continuing steps in this view. -/
noncomputable def scopedStep (step : StepFn (State World)) (isLocal : State World → Bool) :
    StepFn (State World) := by
  classical
  exact fun before =>
    match step before with
    | .next trace after => if ActivationLocal isLocal before after then .next trace after else .stuck
    | result => result

theorem scopedStep_next {step : StepFn (State World)} {isLocal : State World → Bool}
    {before after : State World} {trace : Trace} :
    scopedStep step isLocal before = .next trace after ↔
      step before = .next trace after ∧ ActivationLocal isLocal before after := by
  classical
  unfold scopedStep
  cases step before with
  | stuck | blocked | done => simp
  | next observed updated =>
    by_cases scope : ActivationLocal isLocal before updated
    · simp only [ite_eq_left scope, TracedStep.next.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨rfl, rfl⟩, scope⟩
      · rintro ⟨⟨rfl, rfl⟩, _⟩
        exact ⟨rfl, rfl⟩
    · simp only [ite_eq_right scope, reduceCtorEq, TracedStep.next.injEq, false_iff]
      rintro ⟨⟨_, rfl⟩, localScope⟩
      exact scope localScope

def ssaLocalBlock : FullSsa.Block → Bool
  | .control (.callDirect ..) | .control (.reenterLocal ..) | .control (.callWorker ..)
  | .control (.callImport ..) | .control (.callClosure ..) | .control (.callApply ..)
  | .control (.ret ..) | .control (.retMany ..) | .ext (.caughtCall ..) => false
  | _ => true

/-- `ssaLocalBlock` is the specification's `Block.isLocal` (`Spec/FullSsaSteps.lean`). -/
theorem ssaLocalBlock_eq_isLocal (block : FullSsa.Block) : ssaLocalBlock block = block.isLocal := by
  cases block with
  | prim => rfl
  | control term => cases term <;> rfl
  | ext body => cases body <;> rfl

def ssaLocalPoint (program : FullSsa.Program) (s : State World) : Bool :=
  ((program.blocks s.currentModule)[s.frame.point.pc]?).any ssaLocalBlock

noncomputable def ssaLocalStep (runtime : Runtime World) (program : FullSsa.Program) :
    StepFn (State World) :=
  scopedStep (FullSsa.step runtime program) (ssaLocalPoint program)

/-- A `localStep` of the step classification (`FullSsa.Steps.ExtTransition`) is an
`ssaLocalStep`. -/
theorem ssaLocalStep_of_local {runtime : Runtime World} {program : FullSsa.Program}
    {before after : State World} {trace : Trace} {block : FullSsa.Block}
    (fetched : (program.blocks before.currentModule)[before.frame.point.pc]? = some block)
    (localBlock : block.isLocal = true)
    (taken : FullSsa.step runtime program before = .next trace after)
    (stack : before.stack = after.stack) (moduleEq : before.currentModule = after.currentModule) :
    ssaLocalStep runtime program before = .next trace after :=
  scopedStep_next.mpr ⟨taken, by
    simp only [ssaLocalPoint, fetched, Option.any_some, ssaLocalBlock_eq_isLocal, localBlock], stack,
    moduleEq⟩

theorem ssaLocalPoint_map {source target : FullSsa.Program}
    (transform : FullSsa.Block → FullSsa.Block)
    (mapped : ∀ modAtom, target.blocks modAtom = (source.blocks modAtom).map transform)
    (same : ∀ block, ssaLocalBlock (transform block) = ssaLocalBlock block) :
    (ssaLocalPoint target : State World → Bool) = ssaLocalPoint source := by
  funext state
  simp only [ssaLocalPoint, mapped, Array.getElem?_map]
  cases (source.blocks state.currentModule)[state.frame.point.pc]? with
  | none => rfl
  | some block => exact same block

theorem ssaLocalStep_congr {runtime : Runtime World} {target source : FullSsa.Program}
    (sameStep : FullSsa.step runtime target = FullSsa.step runtime source)
    (samePoint : (ssaLocalPoint target : State World → Bool) = ssaLocalPoint source) :
    ssaLocalStep runtime target = ssaLocalStep runtime source := by
  simp only [ssaLocalStep, sameStep, samePoint]

def beamLocalInstr : FullBeam.Instr → Bool
  | .callLocal .. | .callExt .. | .callFun .. | .apply .. | .ret .. => false
  | _ => true

def beamLocalPoint (program : FullBeam.Program) (s : State World) : Bool :=
  ((program.code s.currentModule)[s.frame.point.pc]?).any beamLocalInstr

noncomputable def beamLocalStep (runtime : Runtime World) (program : FullBeam.Program) :
    StepFn (State World) :=
  scopedStep (FullBeam.step runtime program) (beamLocalPoint program)

theorem compile_localStep (runtime : Runtime World) (source : FullBeam.Program) :
    ssaLocalStep runtime (Sim.BeamToSsa.FullTrace.compile source) = beamLocalStep runtime source := by
  let p := Sim.BeamToSsa.FullTrace.compile source
  have sameStep : FullSsa.step runtime p = FullBeam.step runtime source :=
    funext (Sim.BeamToSsa.FullTrace.step_simulates runtime source)
  have samePoint : ssaLocalPoint p = (beamLocalPoint source : State World → Bool) := by
    funext state
    simp only [ssaLocalPoint, beamLocalPoint, p, Sim.BeamToSsa.FullTrace.compile,
      Array.getElem?_map]
    cases (source.code state.currentModule)[state.frame.point.pc]? with
    | none => rfl
    | some instr => cases instr <;> rfl
  unfold ssaLocalStep beamLocalStep
  rw [sameStep, samePoint]

end BeamcProofs.Opt.FullPassSound
