import BeamcProofs.Opt.FullPassSound.All12.MatchProgress
import BeamcProofs.Opt.Extracted.BsmRefinement

namespace BeamcProofs.Opt.FullPassSound

open Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine
open Opt.Extracted

/-- **Single-Edit Infinite-Trace Refinement from `Bsm.WholeFunctionLink` (closes Carbon #497 P2-1):**
Uses `WholeFunctionSite.stepProgress` with the 2-valued rank `if Nonempty (InsertedAt target t edit) then 1 else 0`
to discharge `InfiniteTraceRefinesAt` constructively with ZERO caller-supplied rank or `PairedStepProgress`! -/
theorem bsmWholeFunctionLink_infinite {World : Type} {runtime : Runtime World}
    {source target : FullSsa.Program} {s₀ t₀ : State World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Bsm.Hoist before after facts next fi h}
    {hsole : Bsm.SoleUseAtStart before h edit.index edit.parameter}
    (wf : Bsm.WholeFunctionLink runtime source target s₀ t₀ edit hsole) :
    InfiniteTraceRefinesAt (FullSsa.step runtime target) (FullSsa.step runtime source) t₀ s₀ := by
  classical
  let rank : State World → State World → Nat := fun t _ =>
    if Nonempty (Bsm.InsertedAt target t edit) then 1 else 0
  refine infinite_refines_of_paired_stutter (rank := rank) wf.entry ?_
  intro s t hreach hrel output t' ht
  rcases (wf.classify s t hreach hrel).stepProgress ht with
    ⟨first, mid, rest, nextS, h1, h2, hobs, hrel'⟩ | ⟨rfl, hrel', hIns, hNotIns⟩
  · obtain ⟨m, seg⟩ := steps_to_segment h2
    exact ⟨m + 1, first ++ rest, nextS, Segment.cons h1 seg, hrel', hobs, fun h0 => by omega⟩
  · refine ⟨0, [], s, .nil s, hrel', rfl, fun _ => ?_⟩
    simp only [rank, hIns, hNotIns, ↓reduceIte]
    omega

end BeamcProofs.Opt.FullPassSound
