import BeamcProofs.Sim.BeamToSsa.LiftReverse
import BeamcProofs.Opt.Extracted.MergeBlocks

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimized

open Spec FullMachine LiftGuard LiftReverse
open BeamcProofs.Opt.FullPassSound (Segment eraseInternalEvents)
open BeamcProofs.Opt.Extracted
open ProgramSimulation (Reachable Steps)
open Aeneas Aeneas.Std Result BeamcCore.Opt

variable {World : Type}

private theorem merge_count_step {count next : U32} (increment : count + 1#u32 = ok next) :
    next.val = count.val + 1 := by
  have shape := UScalar.add_equiv count 1#u32
  rw [increment] at shape
  exact shape.2.1

private theorem merge_count_increases {preds : alloc.vec.Vec U32}
    {first last : alloc.vec.Vec ssa.SsaBlock × U32 × alloc.vec.Vec ssa.ValId}
    (history : MergeBlocks.History preds first last) : first.2.1.val ≤ last.2.1.val := by
  induction history with
  | refl => rfl
  | join past edit nonEntry incoming increment ih =>
    have next := merge_count_step increment
    dsimp at ih ⊢
    omega

private theorem merge_unchanged {preds : alloc.vec.Vec U32}
    {first last : alloc.vec.Vec ssa.SsaBlock × U32 × alloc.vec.Vec ssa.ValId}
    (history : MergeBlocks.History preds first last)
    (sameCount : first.2.1.val = last.2.1.val) : last = first := by
  cases history with
  | refl => rfl
  | join past edit nonEntry incoming increment =>
    have prior := merge_count_increases past
    have next := merge_count_step increment
    dsimp at sameCount prior
    omega

/-- A production merge history with count one has a single recorded splice. -/
theorem single_merge_history {preds : alloc.vec.Vec U32} {initial : alloc.vec.Vec ssa.ValId}
    {input : alloc.vec.Vec ssa.SsaBlock}
    {finish : alloc.vec.Vec ssa.SsaBlock × U32 × alloc.vec.Vec ssa.ValId}
    (history : MergeBlocks.History preds (input, 0#u32, initial) finish)
    (one : finish.2.1.val = 1) :
    ∃ a, ∃ edit : MergeBlocks.Join input finish.1 a initial finish.2.2,
      preds.val[edit.b.val]? = some 1#u32 := by
  cases history with
  | refl => cases one
  | @join before after prior final old new a priorHistory edit _ oneIncoming increment =>
    have add := merge_count_step increment
    change final.val = 1 at one
    have priorZero : prior.val = 0 := by omega
    have same := merge_unchanged priorHistory priorZero.symm
    obtain rfl := (Prod.mk.inj same).1
    obtain rfl := (Prod.mk.inj (Prod.mk.inj same).2).2
    exact ⟨a, edit, oneIncoming⟩

/-- The source label and the linked ABI prologue can run before the
first shared instruction site. Both paths retain their actual observations. -/
def EntryAlignment (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (runtime : Runtime World) (source : SourceProgram)
    (target : LiftSsaExt.Program) (beam abiEntry : State World) : Prop :=
  ∃ s t ns nt sourceEvents targetEvents,
    Segment (sourceStep runtime source) beam ns sourceEvents s ∧ eraseInternalEvents sourceEvents = [] ∧
    Segment (LiftSsaExt.step runtime target) abiEntry nt targetEvents t ∧ eraseInternalEvents targetEvents = [] ∧
    Nonempty (CoupledCoverage core runtime source target s t)

theorem EntryAlignment.atSite {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {runtime : Runtime World}
    {source : SourceProgram} {target : LiftSsaExt.Program} {s t : State World}
    (agreement : LiftMixed.StatesAgree core target s t)
    (coverage : Coverage core runtime source target s) :
    EntryAlignment core runtime source target s t :=
  ⟨s, t, 0, 0, [], [], .nil _, rfl, .nil _, rfl, ⟨coverage.restrict.couple agreement⟩⟩

/-- Reachability along a deterministic finite path ending in a return
is bounded by the supplied sequence of actual machine steps. -/
theorem reachable_index {World : Type} {step : State World → TracedStep (State World)}
    {states : Nat → State World} {last : Nat}
    (continues : ∀ i < last, ∃ events, step (states i) = .next events (states (i + 1)))
    (stops : ∃ trace final, step (states last) = .done trace final)
    {i : Nat} (bound : i ≤ last) {s : State World} (reached : Reachable step (states i) s) :
    ∃ j, i ≤ j ∧ j ≤ last ∧ s = states j := by
  have follows {a b : State World} {trace : Trace} (path : Steps step a trace b) :
      ∀ n ≤ last, a = states n → ∃ j, n ≤ j ∧ j ≤ last ∧ b = states j := by
    induction path with
    | refl => exact fun n hn same => ⟨n, Nat.le_refl _, hn, same⟩
    | next next _ ih =>
      intro n hn same
      rw [same] at next
      by_cases before : n < last
      · obtain ⟨_, take⟩ := continues n before
        rw [take] at next
        obtain ⟨_, atNext⟩ := TracedStep.next.inj next
        obtain ⟨j, lower, upper, atEnd⟩ := ih (n + 1) (by omega) atNext.symm
        exact ⟨j, by omega, upper, atEnd⟩
      · obtain rfl : n = last := by omega
        obtain ⟨_, _, stop⟩ := stops
        rw [stop] at next
        cases next
  obtain ⟨_, path⟩ := reached
  exact follows path i bound rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimized
