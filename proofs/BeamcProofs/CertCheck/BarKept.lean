import BeamcProofs.CertCheck.FinishBarrierRun

/-!
# What an accepted barrier adds to the boundary's facts (HEAP-ZONE's `newT` / `subT` / `subZ`, LV)

After its collection step `finish_barrier` starts an epoch, appends the event's term facts and binds the results.
So the tag and size facts are the collection's, and a term fact is the collection's or one of the event's
(`HeapZoneOf.heapZone_of_boundary` reads them so).
-/

namespace BeamcProofs.CertCheck.BarKept

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.RegFile
open BeamcProofs.CertCheck.FinishBarrier
open BeamcProofs.CertCheck.FinishBarrierRun

/-- The tag and size facts after a barrier are its collection step's, and the event's terms are appended. -/
theorem finishRun_facts {s : opt_verify.seg.Segment} {ar : Arena} {st : MState} {step : U32}
    {results terms : Slice U32} {ar' : Arena} {st' : MState} {stp : opt_verify.seg.SymStep}
    {ws : alloc.vec.Vec SegWrite} {c : alloc.vec.Vec (U32 × U8 × U32)} {ar1 : Arena} {st1 : MState}
    {st2 : MState} {v : alloc.vec.Vec U32} {st3 : MState}
    (h : FinishRun s ar st step results terms ar' st' stp ws c ar1 st1 st2 v st3) :
    st'.tags = st1.tags ∧ st'.sizes = st1.sizes ∧ st'.terms.val = st1.terms.val ++ terms.val := by
  obtain ⟨-, -, hne, hv, ⟨-, e3, -⟩, ⟨v1, -, rfl⟩, -⟩ := h
  obtain ⟨i, w, -, -, rfl⟩ := new_epoch_eq hne
  rw [e3]
  exact ⟨rfl, rfl, hv⟩

/-- `heapZone_of_boundary`'s `newT`, `subT` and `subZ` at an accepted barrier. `newR`: an event's term is a result
(`term_subset`), which on a value node the base does not name (BAR-RES-NEW, `BarResNew.resNew_val`). -/
theorem finishRun_kept {s : opt_verify.seg.Segment} {ar : Arena} {st : MState} {step : U32}
    {results terms : Slice U32} {ar' : Arena} {st' : MState} {stp : opt_verify.seg.SymStep}
    {ws : alloc.vec.Vec SegWrite} {c : alloc.vec.Vec (U32 × U8 × U32)} {ar1 : Arena} {st1 : MState}
    {st2 : MState} {v : alloc.vec.Vec U32} {st3 : MState}
    (h : FinishRun s ar st step results terms ar' st' stp ws c ar1 st1 st2 v st3)
    {P : U32 → Prop} (newR : ∀ b ∈ terms.val, P b) :
    (∀ b ∈ st'.terms.val, b ∈ st1.terms.val ∨ P b) ∧
      (∀ e ∈ st'.tags.val, e ∈ st1.tags.val) ∧ (∀ e ∈ st'.sizes.val, e ∈ st1.sizes.val) := by
  obtain ⟨ht, hz, hm⟩ := finishRun_facts h
  refine ⟨fun b hb => ?_, fun e he => ht ▸ he, fun e he => hz ▸ he⟩
  rw [hm] at hb
  exact (List.mem_append.mp hb).imp id (newR b)

end BeamcProofs.CertCheck.BarKept
