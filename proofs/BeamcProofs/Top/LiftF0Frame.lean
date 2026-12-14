/-
# The `frame` family on F0 (P2, test_heap switch)

With `test_heap` (16) in the narrow allowlist, the only `frame`-family instruction an F0 program
reaches is the GC safepoint `test_heap` lowers to. Its site is `LiftB0Heap.testHeap_site` (L1,
#1483): a `heapSafepoint` local step to the next placement.
-/
import BeamcProofs.Top.LiftF0Sites
import BeamcProofs.Top.LiftB0Heap

namespace BeamcProofs.Top.LiftF0Sites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric

/-- **`FamilySitesF0 .frame`**: on an F0 program the only `frame` instruction is the GC safepoint
of a `test_heap`, a continuing site (`LiftB0Heap.testHeap_site`). -/
theorem frame_f0 (inputs : F0Inputs) (placedOrLabel : F0PlacedOrLabel) : FamilySitesF0 .frame := by
  intro bridge pending World runtime core _inst real lifted folded entry linkedEntry setting allowed _noApply
    _tailBif _codeFits noHandlers uncaught empty _safe entryAgree s t s' events instruction reached
    _targetReached fetched family agree _step
  rcases placedOrLabel runtime core real lifted folded entry linkedEntry setting allowed noHandlers uncaught
    empty entryAgree s t reached agree with placed | label
  · obtain ⟨site⟩ := placed
    obtain ⟨ins, first, rest, found, lowered, image⟩ :=
      bridge runtime core real lifted folded s t instruction setting allowed site fetched
    have f0 := inputs.placed runtime core real lifted folded s.frame t.frame ins setting allowed site found
    rcases f0_lowered f0 lowered with ⟨_, shape⟩ | ⟨_, shape⟩ | ⟨_, _, shape⟩ |
        ⟨_, _, _, _, _, _, _, _, shape⟩ | ⟨_, _, _, _, _, _, _, _, shape⟩ |
        ⟨_, _, _, _, _, _, _, shape⟩ | ⟨_, _, _, _, _, _, _, shape⟩ | ⟨op, heap, live, w, args, need, shape⟩
    rotate_right
    · obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      rw [image_gcSafepoint image] at fetched
      have opcode16 : ins.opcode = 16#u16 := UScalar.eq_of_val_eq (by simpa using op)
      obtain ⟨stop, stopAt, within⟩ := inputs.inside runtime core real lifted folded s t setting site ins found
        (by rw [opcode16]; with_unfolding_all decide)
      have offset := inputs.inBlock runtime core real lifted folded s t ins _ setting allowed site found lowered
      exact LiftB0Heap.testHeap_site site setting.links (inputs.uniqueIds core real)
        (inputs.fits runtime core real lifted folded s.frame t.frame setting site) found opcode16 args need
        fetched stopAt within offset
    all_goals
      obtain ⟨rfl, -⟩ := List.cons.inj shape
      simp only [SourceImage, LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction,
        LiftSourceNames.canonicalPrimitive, Option.map_some, Option.getD_some] at image
      subst image
      simp [LiftIndirect.foldInstruction, instrFamily, primFamily] at family
  · have jumpFamily := pendingBlockLabel_familyF0 pending setting allowed label fetched
    rw [family] at jumpFamily
    cases jumpFamily

end BeamcProofs.Top.LiftF0Sites
