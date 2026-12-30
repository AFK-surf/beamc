import BeamcProofs.Opt.FullPassSound.Scope
import BeamcProofs.Sim.BeamToSsa.FullPreemption

namespace BeamcProofs.Opt.FullPassSound

open Spec FullMachine FullSsa
open Sim.BeamToSsa.FullTrace (reductionMachine schedulerObs)
open Mach (QuietRun ReductionCertificate RedsContract mach_bounded_preemption)

private def threadDestination (blocks : Array Block) (pc : Nat) : Block → Option Nat
  | .control (.branch mid) =>
    if pc < mid then
      match blocks[mid]? with
      | some (.control (.branch dest)) => if mid < dest then some dest else none
      | _ => none
    else none
  | _ => none

private theorem threadDestination_sound {blocks : Array Block} {pc dest : Nat} {block : Block}
    (h : threadDestination blocks pc block = some dest) :
    ∃ mid, block = .control (.branch mid) ∧
      blocks[mid]? = some (.control (.branch dest)) ∧ pc < mid ∧ mid < dest := by
  cases block with
  | prim block => simp [threadDestination] at h
  | ext block => simp [threadDestination] at h
  | control term =>
    cases term <;> simp only [threadDestination] at h <;> try contradiction
    case branch mid =>
      split at h
      · rename_i forward
        split at h
        · rename_i next hblock
          split at h
          · rename_i forwardAgain
            cases h
            exact ⟨mid, rfl, hblock, forward, forwardAgain⟩
          · contradiction
        · contradiction
      · contradiction

/-- Thread a pair of forward, argument-free branches during CFG cleanup.
Backward edges retain their original reduction checks. -/
def threadForwardBranches (program : Program) : Program :=
  { program with blocks := fun modAtom =>
      let blocks := program.blocks modAtom
      blocks.mapIdx fun pc block =>
        (threadDestination blocks pc block).elim block fun dest => .control (.branch dest) }

private theorem state_atPc_atPc (state : State World) (first second : Nat) :
    (state.atPc first).atPc second = state.atPc second := rfl

private theorem jump_forward (runtime : Runtime World) (state : State World) (pc : Nat)
    (forward : state.frame.point.pc < pc) :
    jump runtime state pc = .next [] (state.atPc pc) := by
  simp [jump, Nat.not_le.mpr forward]

private inductive BranchReplay (step : StepFn S) (within : S → S → Prop) (state : S) :
    TracedStep S → Prop
  | exactStep {result : TracedStep S} :
    step state = result → BranchReplay step within state result
  | twoSteps {mid final : S} :
    step state = .next [] mid → step mid = .next [] final → within state mid → within mid final →
    BranchReplay step within state (.next [] final)

private theorem exec_threadForwardBranches (runtime : Runtime World) (program : Program)
    (state : State World) (block : Block) :
    exec runtime (threadForwardBranches program) state block = exec runtime program state block := by
  cases block with
  | prim _ => rfl
  | ext body => exact execExt_congr runtime state body rfl rfl
  | control term => cases term <;> rfl

private theorem threadForwardBranches_replay (runtime : Runtime World) (program : Program)
    (state : State World) :
    BranchReplay (step runtime program) (ActivationLocal (ssaLocalPoint program)) state
      (step runtime (threadForwardBranches program) state) := by
  let blocks := program.blocks state.currentModule
  let pc := state.frame.point.pc
  have projected :
      ((threadForwardBranches program).blocks state.currentModule)[pc]? =
        (blocks[pc]?).map (fun b => (threadDestination blocks pc b).elim b
          fun dest => .control (.branch dest)) := Array.getElem?_mapIdx
  change BranchReplay (step runtime program) (ActivationLocal (ssaLocalPoint program)) state
    (match ((threadForwardBranches program).blocks state.currentModule)[pc]? with
    | none => .stuck
    | some block => exec runtime (threadForwardBranches program) state block)
  rw [projected]
  cases lookup : blocks[pc]? with
  | none =>
    exact .exactStep (by simp [step, blocks, pc, lookup])
  | some block =>
    have sourceStep : step runtime program state = exec runtime program state block := by
      simp [step, blocks, pc, lookup]
    cases lowered : threadDestination blocks pc block with
    | none =>
      simp only [Option.map_some, lowered, Option.elim, exec_threadForwardBranches]
      exact .exactStep sourceStep
    | some destination =>
      obtain ⟨mid, rfl, nextBlock, first, second⟩ := threadDestination_sound lowered
      simp only [Option.map_some, lowered, Option.elim, exec, execTerm]
      rw [jump_forward runtime state destination (Nat.lt_trans first second)]
      apply BranchReplay.twoSteps (mid := state.atPc mid)
      · rw [sourceStep]
        exact jump_forward runtime state mid first
      · unfold step
        change (match blocks[mid]? with
          | none => @TracedStep.stuck (State World)
          | some block => exec runtime program (state.atPc mid) block) = _
        rw [nextBlock]
        exact (jump_forward runtime (state.atPc mid) destination second).trans
          (congrArg (TracedStep.next []) (state_atPc_atPc state mid destination))
      · refine ⟨?_, rfl, rfl⟩
        change (blocks[pc]?).any ssaLocalBlock = true
        rw [lookup]
        rfl
      · refine ⟨?_, rfl, rfl⟩
        change (blocks[mid]?).any ssaLocalBlock = true
        rw [nextBlock]
        rfl

def threadForwardBranches_simulation (runtime : Runtime World) (program : Program) :
    StutteringSimulation (step runtime (threadForwardBranches program)) (step runtime program) where
  related := Eq
  rank := fun _ _ => 0
  continuing := by
    intro target source equal output after h
    subst target
    have replay := threadForwardBranches_replay runtime program source
    rw [h] at replay
    cases replay with
    | exactStep same =>
      exact ⟨1, output, after, by simpa using Segment.cons same (.nil after), rfl, rfl,
        by decide⟩
    | twoSteps first second _ _ =>
      exact ⟨2, [], after, Segment.cons first (.cons second (.nil after)), rfl, rfl, by decide⟩
  finished := by
    intro target source equal output final h
    subst target
    have replay := threadForwardBranches_replay runtime program source
    rw [h] at replay
    cases replay with
    | exactStep same => exact ⟨0, [], output, source, .nil source, same, rfl⟩
  suspended := by
    intro target source equal output after h
    subst target
    have replay := threadForwardBranches_replay runtime program source
    rw [h] at replay
    cases replay with
    | exactStep same => exact ⟨0, [], output, source, after, .nil source, same, rfl, rfl⟩

theorem threadForwardBranches_observable_refines (runtime : Runtime World) (program : Program)
    (initial : State World) :
    ObservableTraceRefines (executionTraces runtime (threadForwardBranches program) initial)
      (executionTraces runtime program initial) :=
  (threadForwardBranches_simulation runtime program).finite rfl

theorem threadForwardBranches_quietRun (runtime : Runtime World) (program : Program)
    (pointId : State World → Nat) (edges : Nat → Nat → Prop) (checks : Nat → Prop)
    {n : Nat} {before after : State World}
    (run : QuietRun
      (reductionMachine (step runtime (threadForwardBranches program)) pointId edges checks)
      n before after) :
    ∃ k, n ≤ k ∧ QuietRun (reductionMachine (step runtime program) pointId edges checks)
      k before after := by
  refine QuietRun.rec
    (M := reductionMachine (step runtime (threadForwardBranches program)) pointId edges checks)
    (motive := fun steps start finish _ =>
    ∃ k, steps ≤ k ∧ QuietRun (reductionMachine (step runtime program) pointId edges checks)
      k start finish) ?_ ?_ run
  · intro state
    exact ⟨0, Nat.le_refl _,
      QuietRun.zero (M := reductionMachine (step runtime program) pointId edges checks) state⟩
  · intro n s s' s'' first _ ih
    obtain ⟨trace, taken, quiet⟩ := first
    obtain ⟨k, length, rest⟩ := ih
    have replay := threadForwardBranches_replay runtime program s
    rw [taken] at replay
    cases replay with
    | exactStep same => exact ⟨k + 1, by omega, .succ ⟨trace, same, quiet⟩ rest⟩
    | twoSteps first second _ _ =>
      exact ⟨k + 2, by omega, .succ ⟨[], first, rfl⟩ (.succ ⟨[], second, rfl⟩ rest)⟩

private theorem threadForwardBranches_localPoint (program : Program) (state : State World) :
    ssaLocalPoint (threadForwardBranches program) state = ssaLocalPoint program state := by
  let blocks := program.blocks state.currentModule
  let pc := state.frame.point.pc
  have projected :
      ((threadForwardBranches program).blocks state.currentModule)[pc]? =
        (blocks[pc]?).map (fun b => (threadDestination blocks pc b).elim b
          fun dest => .control (.branch dest)) := Array.getElem?_mapIdx
  change (((threadForwardBranches program).blocks state.currentModule)[pc]?).any ssaLocalBlock =
    (blocks[pc]?).any ssaLocalBlock
  rw [projected]
  cases lookup : blocks[pc]? with
  | none => rfl
  | some block =>
    cases lowered : threadDestination blocks pc block with
    | none => simp only [Option.map_some, lowered, Option.elim]
    | some destination =>
      obtain ⟨_, rfl, _, _, _⟩ := threadDestination_sound lowered
      simp only [Option.map_some, lowered, Option.elim, Option.any_some, ssaLocalBlock, Spec.FullSsa.Block.isLocal]

/-- Replaying a threaded local branch stays within the current activation.
The scheduler scope is preserved even for the skipped intermediate point. -/
theorem threadForwardBranches_localQuietRun (runtime : Runtime World) (program : Program)
    (pointId : State World → Nat) (edges : Nat → Nat → Prop) (checks : Nat → Prop)
    {n : Nat} {before after : State World}
    (run : QuietRun
      (reductionMachine (ssaLocalStep runtime (threadForwardBranches program)) pointId edges checks)
      n before after) :
    ∃ k, n ≤ k ∧ QuietRun (reductionMachine (ssaLocalStep runtime program) pointId edges checks)
      k before after := by
  let view := reductionMachine (ssaLocalStep runtime program) pointId edges checks
  refine QuietRun.rec
    (M := reductionMachine (ssaLocalStep runtime (threadForwardBranches program)) pointId edges checks)
    (motive := fun steps start finish _ => ∃ k, steps ≤ k ∧ QuietRun view k start finish) ?_ ?_ run
  · intro state
    exact ⟨0, Nat.le_refl _, QuietRun.zero (M := view) state⟩
  · intro n s s' s'' first _ ih
    obtain ⟨trace, taken, quiet⟩ := first
    obtain ⟨taken, localScope⟩ := scopedStep_next.mp taken
    obtain ⟨k, length, rest⟩ := ih
    have replay := threadForwardBranches_replay runtime program s
    rw [taken] at replay
    cases replay with
    | exactStep same =>
      have scope : ActivationLocal (ssaLocalPoint program) s s' := by
        have atSource := localScope.1
        change ssaLocalPoint (threadForwardBranches program) s = true at atSource
        rw [threadForwardBranches_localPoint program s] at atSource
        exact ⟨atSource, localScope.2⟩
      exact ⟨k + 1, by omega, .succ ⟨trace, scopedStep_next.mpr ⟨same, scope⟩, quiet⟩ rest⟩
    | twoSteps first second firstLocal secondLocal =>
      exact ⟨k + 2, by omega,
        .succ ⟨[], scopedStep_next.mpr ⟨first, firstLocal⟩, rfl⟩
          (.succ ⟨[], scopedStep_next.mpr ⟨second, secondLocal⟩, rfl⟩ rest)⟩

theorem threadForwardBranches_bounded_preemption (runtime : Runtime World) (program : Program)
    (pointId : State World → Nat) (edges : Nat → Nat → Prop) (checks : Nat → Prop) (rankBound : Nat)
    (cert : ReductionCertificate (reductionMachine (step runtime program) pointId edges checks)
      rankBound)
    (contract : RedsContract (reductionMachine (step runtime program) pointId edges checks))
    {n : Nat} {before after : State World}
    (run : QuietRun
      (reductionMachine (step runtime (threadForwardBranches program)) pointId edges checks)
      n before after) :
    n ≤ before.process.reds * (rankBound + 1) + rankBound := by
  obtain ⟨k, length, path⟩ := threadForwardBranches_quietRun runtime program pointId edges checks run
  exact Nat.le_trans length (mach_bounded_preemption _ rankBound cert contract k before after path)

end BeamcProofs.Opt.FullPassSound
