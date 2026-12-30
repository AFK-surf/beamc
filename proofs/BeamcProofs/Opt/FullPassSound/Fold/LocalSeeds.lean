import BeamcProofs.Opt.FullPassSound.Fold.LocalFacts
import BeamcProofs.Opt.FullPassSound.Fold.LocalWiden

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

private theorem local_fact_index (id : ssa.ValId) {index : Usize}
    (cast : lift (UScalar.cast .Usize id) = ok index) : index.val = id.val := by
  cases Result.ok_injective cast
  exact U32.cast_Usize_val_eq id

/-- Every already seeded entry parameter has the original installed fact.
The solver uses this bitset to distinguish seed joins from first writes. -/
theorem local_entry_seeds {fx : opt.facts.Facts} {fi : Usize} {rows : alloc.vec.Vec ssa.SsaBlock}
    {entry : ssa.SsaBlock} {initial seeded : alloc.vec.Vec witness.ValFact}
    {oldKnown known : opt.util.BitSet}
    (atEntry : rows.val[0]? = some entry)
    (ran : opt.fold.local_fixpoint_loop0 fi fx rows initial oldKnown 0#usize = ok (seeded, known)) :
    ∀ {id : ssa.ValId}, id ∈ entry.params.val →
      InterfProofs.bmem known id.val = true ∧
      ∃ fact, opt.facts.Facts.val fx fi id = ok fact ∧ seeded.val[id.val]? = some fact := by
  let seededPrefix (table : alloc.vec.Vec witness.ValFact) (marks : opt.util.BitSet) (length : Nat) :=
    ∀ {index : Nat} {id : ssa.ValId}, entry.params.val[index]? = some id → index < length →
      InterfProofs.bmem marks id.val = true ∧
      ∃ fact, opt.facts.Facts.val fx fi id = ok fact ∧ table.val[id.val]? = some fact
  have entryRead : alloc.vec.Vec.index
      (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) rows 0#usize = ok entry :=
    vector_index.mpr (by simpa using atEntry)
  unfold opt.fold.local_fixpoint_loop0 at ran
  have seededEntry : seededPrefix seeded known entry.params.val.length := by
    refine Extracted.loop_partial _ (fun state => seededPrefix state.1 state.2.1 state.2.2.val)
      (fun state => seededPrefix state.1 state.2 entry.params.val.length) ?_ _ ?_ _ ran
    swap
    · intro index id stored before
      have outside : ¬ index < (0#usize : Usize).val := by simp
      contradiction
    rintro ⟨current, bits, column⟩ seen
    change seededPrefix current bits column.val at seen
    constructor
    · rintro ⟨table, marks⟩ stopped
      simp only [opt.fold.local_fixpoint_loop0.body, entryRead, bind_ok] at stopped
      split at stopped
      · simp [bind_eq_ok] at stopped
      · rename_i finished
        cases Result.ok_injective stopped
        intro index id stored less
        exact seen stored (Nat.lt_of_lt_of_le less (Nat.le_of_not_gt finished))
    · rintro ⟨table, marks, ending⟩ advanced
      simp only [opt.fold.local_fixpoint_loop0.body, entryRead, bind_ok] at advanced
      split at advanced
      swap
      · cases Result.ok_injective advanced
      simp only [bind_eq_ok] at advanced
      obtain ⟨id, idAt, fact, fetched, slot, castSlot, ⟨value, update⟩, opened, advanced⟩ := advanced
      change Std.bind (lift (UScalar.cast .Usize id)) _ = _ at advanced
      simp only [bind_eq_ok] at advanced
      obtain ⟨bit, castBit, ⟨fresh, added⟩, mark, advanced⟩ := advanced
      change Std.bind (column + 1#usize) _ = _ at advanced
      rw [bind_eq_ok] at advanced
      obtain ⟨next, increment, advanced⟩ := advanced
      obtain ⟨actual, insert, setBit⟩ := InterfProofs.insert_spec bits bit
      rw [insert] at mark
      have marksEqual := (Prod.mk.inj (Result.ok_injective mark)).2
      subst added
      have slotVal := local_fact_index id castSlot
      have bitVal := local_fact_index id castBit
      obtain ⟨slotInside, _, rfl⟩ := vidx_mut_ok _ _ _ _ opened
      have nextVal := InterfProofs.add1_ok column next increment
      cases Result.ok_injective advanced
      intro index observed atIndex limit
      rw [nextVal] at limit
      have atColumn := vector_index.mp idAt
      by_cases same : observed = id
      · subst observed
        refine ⟨by rw [setBit, bitVal]; simp, fact, fetched, ?_⟩
        rw [← slotVal]
        rw [alloc.vec.Vec.set_val_eq]
        exact List.getElem?_set_self slotInside
      · have differentIndex : index ≠ column.val := by
          intro equal
          subst index
          exact same (Option.some.inj (atIndex.symm.trans atColumn))
        obtain ⟨wasKnown, previous, read, stored⟩ := seen atIndex (by omega)
        have differentSlot : observed.val ≠ slot.val := by
          rw [slotVal]
          intro sameVal
          exact same (UScalar.eq_of_val_eq sameVal)
        refine ⟨by rw [setBit, wasKnown]; rfl, previous, read, ?_⟩
        change (current.set slot fact).val[observed.val]? = some previous
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm differentSlot)]
        exact stored
  intro id member
  obtain ⟨index, stored⟩ := List.mem_iff_getElem?.mp member
  exact seededEntry stored (List.getElem?_eq_some_iff.mp stored).1

private theorem seed_read_after_write {before after : Slice witness.ValFact} {updated : witness.ValFact}
    {slot : Usize} {id : ssa.ValId} {old : witness.ValFact}
    (read : before.val[id.val]? = some old) (written : Slice.update before slot updated = ok after) :
    after.val[id.val]? = some (if id.val = slot.val then updated else old) := by
  obtain ⟨inside, set⟩ := InterfProofs.update_ok before slot updated after written
  rw [set]
  split
  · rename_i there
    rw [there, List.getElem?_set_self inside]
  · rename_i elsewhere
    rw [List.getElem?_set_ne (Ne.symm elsewhere), read]

/-- A known entry slot stays marked and its previous entry claim remains
covered across the extracted solver's first, join and widening paths. -/
theorem local_upd_preserves_seed
    {before after : Slice witness.ValFact} {known nextKnown : opt.util.BitSet}
    {counts nextCounts : Slice U32} {thresholds : Slice I64} {dst id : ssa.ValId}
    {new seed old : witness.ValFact} {changed : Bool}
    (run : opt.fold.upd before known counts dst new thresholds = ok (changed, after, nextKnown, nextCounts))
    (marked : InterfProofs.bmem known id.val = true)
    (stored : before.val[id.val]? = some old)
    (checked : FactWellFormed seed) (covered : opt.facts.leq seed old = ok true) :
    InterfProofs.bmem nextKnown id.val = true ∧
      ∃ current, after.val[id.val]? = some current ∧ opt.facts.leq seed current = ok true := by
  unfold opt.fold.upd at run
  rw [bind_eq_ok] at run
  obtain ⟨slot, cast, run⟩ := run
  obtain ⟨marks, insert, added⟩ := InterfProofs.insert_spec known slot
  rw [insert, bind_ok] at run
  have remains : InterfProofs.bmem marks id.val = true := by simp [added, marked]
  cases earlier : InterfProofs.bmem known slot.val
  · simp only [earlier, Bool.not_false] at run
    change Std.bind (Slice.update before slot new) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨updated, wrote, run⟩ := run
    cases Result.ok_injective run
    have other : id.val ≠ slot.val := by
      intro same
      rw [same, earlier] at marked
      contradiction
    exact ⟨remains, old, by simpa only [ite_eq_right other] using seed_read_after_write stored wrote, covered⟩
  · simp only [earlier, Bool.not_true] at run
    change Std.bind (Slice.index_usize before slot) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨previous, read, run⟩ := run
    change Std.bind (opt.facts.leq new previous) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨already, _, run⟩ := run
    cases already
    swap
    · rw [ite_eq_left rfl] at run
      cases Result.ok_injective run
      exact ⟨remains, old, stored, covered⟩
    rw [ite_eq_right Bool.false_ne_true] at run
    simp only [bind_eq_ok] at run
    obtain ⟨count, _, increment, _, countsWritten, _, countAfter, _, merged, merge,
      updated, wrote, value, _, different, _, run⟩ := run
    cases Result.ok_injective run
    refine ⟨remains, _, seed_read_after_write stored wrote, ?_⟩
    split
    swap
    · exact covered
    rename_i same
    have storedHere : before.val[slot.val]? = some old := by simpa only [same] using stored
    obtain ⟨inside, found⟩ := InterfProofs.sidx_ok _ _ _ read
    have prior : previous = old := found.trans (List.getElem?_eq_some_iff.mp storedHere).2
    rw [prior] at merge
    split at merge
    · exact local_widen_preserves_seed checked covered merge
    · obtain ⟨joined, computed, left, _⟩ := FactsProofs.join_spec old new
      cases Result.ok_injective (computed.symm.trans merge)
      exact FactsProofs.leq_trans _ _ _ covered left

end BeamcProofs.Opt.FullPassSound.Fold
