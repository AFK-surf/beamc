/-
# Step bundles are resumable hops

Several pass proofs (remove-unreachable, TCO, unbox, …) prove, for every pair of states in their
relation, a `MatchStep` (finished and blocked target steps) together with a ranked progress
lemma (continuing target steps), and collapse both into `ForwardRewrite.Refines` and
`InfiniteTraceRefinesAt` from the entry states. When the bundle holds for every related pair (not
only for pairs reached from the entry states) it is already a stuttering simulation of the raw
semantics, whose `suspended` case is the bundle's blocked case: `StutteringSimulation.ofMatchStep`.
With a lemma matching a stuck target with a source that gets stuck after some steps (`Segment`
constrains no trace; at once for a lockstep bundle) it is a resumable hop. Stuck matching is what
lets source safety (`SafeFrom`) transfer down the chain:
`ResumableHop.ofMatchStep`.
-/
import BeamcProofs.Opt.Extracted.ProgramSimulation
import BeamcProofs.Refine.Resumable

namespace BeamcProofs.Opt.FullPassSound

open Spec FullMachine
open Opt.Extracted

theorem Steps.toSegment {World : Type} {step : StepFn (State World)} {a b : State World} {trace : Trace}
    (steps : ProgramSimulation.Steps step a trace b) : ∃ n, Segment step a n trace b := by
  induction steps with
  | refl state => exact ⟨0, .nil state⟩
  | next first _ ih =>
    obtain ⟨n, rest⟩ := ih
    exact ⟨n + 1, .cons first rest⟩

/-- A step bundle holding on every related pair is a stuttering simulation: continuing target
steps by `progress`, finished and blocked ones by `MatchStep`. -/
def StutteringSimulation.ofMatchStep {World : Type} {source target : StepFn (State World)}
    (related : State World → State World → Prop) (rank : State World → State World → Nat)
    (matched : ∀ {s t}, related s t → ProgramSimulation.MatchStep source related s (target t))
    (progress : ∀ {s t}, related s t → ∀ {obs t'}, target t = .next obs t' →
      ∃ n trace s', Segment source s n trace s' ∧ related s' t' ∧
        eraseInternalEvents trace = eraseInternalEvents obs ∧ (n = 0 → rank t' s' < rank t s)) :
    StutteringSimulation target source where
  related := fun t s => related s t
  rank := rank
  continuing := by
    intro t s rel output t' executed
    exact progress rel executed
  finished := by
    intro t s rel output final executed
    have step := matched rel
    rw [executed] at step
    obtain ⟨before, last, atEnd, steps, terminal, events⟩ := step
    obtain ⟨n, segment⟩ := Steps.toSegment steps
    exact ⟨n, before, last, atEnd, segment, terminal, events⟩
  suspended := by
    intro t s rel output t' executed
    have step := matched rel
    rw [executed] at step
    obtain ⟨before, last, atWait, suspended, steps, terminal, events, after⟩ := step
    obtain ⟨n, segment⟩ := Steps.toSegment steps
    exact ⟨n, before, last, atWait, suspended, segment, terminal, after, events⟩

/-- A step bundle with lockstep stuck matching is a resumable hop from any related pair. -/
noncomputable def ResumableHop.ofMatchStep {World : Type} {source target : StepFn (State World)}
    (related : State World → State World → Prop) (rank : State World → State World → Nat)
    (matched : ∀ {s t}, related s t → ProgramSimulation.MatchStep source related s (target t))
    (progress : ∀ {s t}, related s t → ∀ {obs t'}, target t = .next obs t' →
      ∃ n trace s', Segment source s n trace s' ∧ related s' t' ∧
        eraseInternalEvents trace = eraseInternalEvents obs ∧ (n = 0 → rank t' s' < rank t s))
    (stuck : ∀ {s t}, related s t → target t = .stuck →
      ∃ n trace s', Segment source s n trace s' ∧ source s' = .stuck)
    {s₀ t₀ : State World} (start : related s₀ t₀) :
    Top.ResumableHop target source t₀ s₀ :=
  Top.ResumableHop.ofStuttering (StutteringSimulation.ofMatchStep related rank matched progress) start
    (fun rel targetStuck => by
      obtain ⟨n, trace, s', path, sourceStuck⟩ := stuck rel targetStuck
      exact ⟨n, trace, s', path.resume, sourceStuck⟩)

end BeamcProofs.Opt.FullPassSound
