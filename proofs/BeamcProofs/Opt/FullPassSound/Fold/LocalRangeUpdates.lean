import BeamcProofs.Opt.FullPassSound.Fold.LocalWiden

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)

private theorem set_range {table : List witness.ValFact} {index : Nat} {incoming : witness.ValFact}
    (prior : ∀ fact ∈ table, FactWellFormed fact) (fit : FactWellFormed incoming) :
    ∀ fact ∈ table.set index incoming, FactWellFormed fact := by
  intro fact member
  obtain ⟨position, read⟩ := List.mem_iff_getElem?.mp member
  by_cases same : position = index
  · subst position
    have inside : index < table.length := by
      simpa only [List.length_set] using (List.getElem?_eq_some_iff.mp read).1
    rw [List.getElem?_set_self inside] at read
    exact Option.some.inj read ▸ fit
  · rw [List.getElem?_set_ne (Ne.symm same)] at read
    exact prior fact (List.mem_of_getElem? read)

theorem slice_update_ranges {before after : Slice witness.ValFact} {index : Usize}
    {incoming : witness.ValFact} (prior : ∀ fact ∈ before.val, FactWellFormed fact)
    (fit : FactWellFormed incoming) (written : Slice.update before index incoming = ok after) :
    ∀ fact ∈ after.val, FactWellFormed fact := by
  obtain ⟨_, written⟩ := InterfProofs.update_ok _ _ _ _ written
  rw [written]
  exact set_range prior fit

theorem vec_set_ranges {before : alloc.vec.Vec witness.ValFact} {index : Usize}
    {incoming : witness.ValFact} (prior : ∀ fact ∈ before.val, FactWellFormed fact)
    (fit : FactWellFormed incoming) :
    ∀ fact ∈ (before.set index incoming).val, FactWellFormed fact := by
  rw [alloc.vec.Vec.set_val_eq]
  exact set_range prior fit

/-- Keep the fixnum bounds through the solver's actual first-write, join
and threshold-widening paths. -/
theorem local_upd_ranges
    {before after : Slice witness.ValFact} {known nextKnown : opt.util.BitSet}
    {counts nextCounts : Slice U32} {thresholds : Slice I64} {dst : ssa.ValId}
    {incoming : witness.ValFact} {changed : Bool}
    (prior : ∀ fact ∈ before.val, FactWellFormed fact) (fit : FactWellFormed incoming)
    (run : opt.fold.upd before known counts dst incoming thresholds =
      ok (changed, after, nextKnown, nextCounts)) :
    ∀ fact ∈ after.val, FactWellFormed fact := by
  unfold opt.fold.upd at run
  rw [bind_eq_ok] at run
  obtain ⟨slot, _, run⟩ := run
  obtain ⟨marks, insert, _⟩ := InterfProofs.insert_spec known slot
  rw [insert, bind_ok] at run
  cases earlier : InterfProofs.bmem known slot.val
  · simp only [earlier, Bool.not_false] at run
    change Std.bind (Slice.update before slot incoming) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨updated, write, run⟩ := run
    cases Result.ok_injective run
    exact slice_update_ranges prior fit write
  · simp only [earlier, Bool.not_true] at run
    change Std.bind (Slice.index_usize before slot) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨previous, read, run⟩ := run
    change Std.bind (opt.facts.leq incoming previous) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨already, _, run⟩ := run
    cases already
    swap
    · rw [ite_eq_left rfl] at run
      cases Result.ok_injective run
      exact prior
    rw [ite_eq_right Bool.false_ne_true] at run
    simp only [bind_eq_ok] at run
    obtain ⟨_, _, _, _, _, _, _, _, merged, merge, _, write, _, _, _, _, run⟩ := run
    obtain ⟨inside, found⟩ := InterfProofs.sidx_ok _ _ _ read
    have previousFit := prior previous (List.mem_of_getElem? (List.getElem?_eq_some_iff.mpr ⟨inside, found.symm⟩))
    have mergedFit : FactWellFormed merged := by
      split at merge
      · exact (local_widen_sound previousFit fit merge).1
      · exact join_well_formed previousFit fit merge
    cases Result.ok_injective run
    exact slice_update_ranges prior mergedFit write

end BeamcProofs.Opt.FullPassSound.Fold
