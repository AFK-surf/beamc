import BeamcProofs.Opt.FullPassSound.Fold.LocalFacts

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

/-- Repair only assigns values in slots that were previously unknown. -/
theorem local_repair_preserves_known
    {before after : Slice witness.ValFact} {known nextKnown : opt.util.BitSet}
    {values : Slice ssa.ValId} {replacement old : witness.ValFact} {id : Nat}
    {fixed changed : Bool} {index : Usize}
    (run : opt.fold.repair_local_values_loop known before values replacement fixed index =
      ok (changed, nextKnown, after))
    (marked : InterfProofs.bmem known id = true) (found : before.val[id]? = some old) :
    InterfProofs.bmem nextKnown id = true ∧ after.val[id]? = some old := by
  unfold opt.fold.repair_local_values_loop at run
  refine Extracted.loop_partial _
    (fun st => InterfProofs.bmem st.1 id = true ∧ st.2.1.val[id]? = some old)
    (fun st => InterfProofs.bmem st.2.1 id = true ∧ st.2.2.val[id]? = some old)
    ?_ _ ⟨marked, found⟩ _ run
  rintro ⟨bits, current, wasFixed, pos⟩ ⟨present, stored⟩
  constructor
  · rintro ⟨done, flags, table⟩ stopped
    simp only [opt.fold.repair_local_values_loop.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact ⟨present, stored⟩
  · rintro ⟨flags, table, isFixed, next⟩ advance
    simp only [opt.fold.repair_local_values_loop.body] at advance
    split at advance
    swap
    · cases Result.ok_injective advance
    simp only [bind_eq_ok] at advance
    obtain ⟨slot, _, physical, _, ⟨fresh, added⟩, insert, advance⟩ := advance
    change Std.bind (if fresh = true then
      Std.bind (Slice.update current physical replacement) (fun values => ok (values, true))
      else ok (current, wasFixed)) _ = _ at advance
    rw [bind_eq_ok] at advance
    obtain ⟨⟨updated, markedFixed⟩, update, advance⟩ := advance
    change Std.bind (pos + 1#usize) _ = _ at advance
    rw [bind_eq_ok] at advance
    obtain ⟨endIndex, _, advance⟩ := advance
    obtain ⟨modified, actual, mark⟩ := InterfProofs.insert_spec bits physical
    have newMark : InterfProofs.bmem modified id = true := by simp [mark, present]
    rw [actual] at insert
    cases Result.ok_injective insert
    cases Result.ok_injective advance
    split at update
    · rename_i unmarked
      rw [bind_eq_ok] at update
      obtain ⟨written, write, update⟩ := update
      obtain ⟨_, replaced⟩ := InterfProofs.update_ok _ _ _ _ write
      have other : id ≠ physical.val := by
        intro equal
        have atSlot : InterfProofs.bmem bits physical.val = true := equal ▸ present
        simp [atSlot] at unmarked
      have remains : written.val[id]? = some old := by
        rw [replaced, List.getElem?_set_ne (Ne.symm other)]
        exact stored
      cases Result.ok_injective update
      exact ⟨newMark, remains⟩
    · cases Result.ok_injective update
      exact ⟨newMark, stored⟩

/-- Finalizing unknown local slots preserves the fact for every marked
entry argument. -/
theorem local_finalize_keeps_known
    {before after : alloc.vec.Vec witness.ValFact} {known : opt.util.BitSet} {width index : Usize}
    {id : Nat} {old : witness.ValFact}
    (run : opt.fold.local_fixpoint_loop2 width before known index = ok after)
    (marked : InterfProofs.bmem known id = true) (found : before.val[id]? = some old) :
    after.val[id]? = some old := by
  unfold opt.fold.local_fixpoint_loop2 at run
  refine Extracted.loop_partial _ (fun st => st.1.val[id]? = some old)
    (fun table => table.val[id]? = some old) ?_ _ found _ run
  rintro ⟨current, pos⟩ stored
  constructor
  · intro last stopped
    simp only [opt.fold.local_fixpoint_loop2.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact stored
  · rintro ⟨table, next⟩ advanced
    simp only [opt.fold.local_fixpoint_loop2.body] at advanced
    split at advanced
    swap
    · cases Result.ok_injective advanced
    simp only [InterfProofs.contains_eq, bind_ok, bind_eq_ok] at advanced
    obtain ⟨updated, update, endIndex, _, advanced⟩ := advanced
    cases Result.ok_injective advanced
    split at update
    · cases Result.ok_injective update
      exact stored
    · rename_i unmarked
      rw [bind_eq_ok] at update
      obtain ⟨⟨_, put⟩, write, update⟩ := update
      obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ write
      cases Result.ok_injective update
      have other : id ≠ pos.val := by
        intro equal
        rw [← equal, marked] at unmarked
        exact unmarked rfl
      change (current.set pos .Any).val[id]? = some old
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm other)]
      exact stored


private theorem local_repair_instructions_keeps_known
    {before after : Slice witness.ValFact} {known nextKnown : opt.util.BitSet}
    {block : alloc.vec.Vec ssa.SsaInstr} {defs resultingDefs : alloc.vec.Vec ssa.ValId}
    {old : witness.ValFact} {id : Nat} {fixed changed : Bool} {index : Usize}
    (run : opt.fold.repair_local_block_loop block known before defs fixed index =
      ok (changed, nextKnown, after, resultingDefs))
    (marked : InterfProofs.bmem known id = true) (found : before.val[id]? = some old) :
    InterfProofs.bmem nextKnown id = true ∧ after.val[id]? = some old := by
  unfold opt.fold.repair_local_block_loop at run
  refine Extracted.loop_partial _
    (fun st => InterfProofs.bmem st.1 id = true ∧ st.2.1.val[id]? = some old)
    (fun st => InterfProofs.bmem st.2.1 id = true ∧ st.2.2.1.val[id]? = some old)
    ?_ _ ⟨marked, found⟩ _ run
  rintro ⟨bits, current, destinations, wasFixed, pos⟩ ⟨present, stored⟩
  constructor
  · rintro ⟨done, flags, table, updated⟩ stopped
    simp only [opt.fold.repair_local_block_loop.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact ⟨present, stored⟩
  · rintro ⟨flags, table, updated, isFixed, next⟩ advance
    simp only [opt.fold.repair_local_block_loop.body] at advance
    split at advance
    swap
    · cases Result.ok_injective advance
    simp only [bind_eq_ok] at advance
    obtain ⟨empty, _, instr, _, ds, _, ⟨repaired, knownAfter, written⟩, repair, advance⟩ := advance
    change Std.bind (pos + 1#usize) _ = _ at advance
    rw [bind_eq_ok] at advance
    obtain ⟨_, _, advance⟩ := advance
    cases Result.ok_injective advance
    exact local_repair_preserves_known repair present stored

theorem local_repair_block_keeps_known
    {before after : Slice witness.ValFact} {known nextKnown : opt.util.BitSet}
    {block : ssa.SsaBlock} {defs resultingDefs : alloc.vec.Vec ssa.ValId}
    {old : witness.ValFact} {id : Nat} {changed : Bool}
    (run : opt.fold.repair_local_block block known before defs = ok (changed, nextKnown, after, resultingDefs))
    (marked : InterfProofs.bmem known id = true) (found : before.val[id]? = some old) :
    InterfProofs.bmem nextKnown id = true ∧ after.val[id]? = some old := by
  unfold opt.fold.repair_local_block at run
  rw [bind_eq_ok] at run
  obtain ⟨⟨adjusted, bits, current⟩, repair, instructions⟩ := run
  obtain ⟨present, stored⟩ := local_repair_preserves_known repair marked found
  exact local_repair_instructions_keeps_known instructions present stored

theorem local_repair_rows_keeps_known
    {before after : alloc.vec.Vec witness.ValFact} {known nextKnown exec : opt.util.BitSet}
    {body : alloc.vec.Vec ssa.SsaBlock} {defs resultingDefs : alloc.vec.Vec ssa.ValId}
    {old : witness.ValFact} {id : Nat} {fixed changed : Bool} {width index : Usize}
    (run : opt.fold.local_fixpoint_loop1_loop1 body width before known exec defs fixed index =
      ok (after, nextKnown, resultingDefs, changed))
    (marked : InterfProofs.bmem known id = true) (found : before.val[id]? = some old) :
    InterfProofs.bmem nextKnown id = true ∧ after.val[id]? = some old := by
  unfold opt.fold.local_fixpoint_loop1_loop1 at run
  refine Extracted.loop_partial _
    (fun st => InterfProofs.bmem st.2.1 id = true ∧ st.1.val[id]? = some old)
    (fun st => InterfProofs.bmem st.2.1 id = true ∧ st.1.val[id]? = some old)
    ?_ _ ⟨marked, found⟩ _ run
  rintro ⟨current, bits, destinations, wasFixed, pos⟩ ⟨present, stored⟩
  constructor
  · rintro ⟨table, marks, ds, result⟩ stopped
    simp only [opt.fold.local_fixpoint_loop1_loop1.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact ⟨present, stored⟩
  · rintro ⟨table, marks, ds, result, next⟩ advance
    simp only [opt.fold.local_fixpoint_loop1_loop1.body] at advance
    split at advance
    swap
    · cases Result.ok_injective advance
    simp only [bind_eq_ok] at advance
    obtain ⟨active, _, ⟨updated, newMarks, newDefs, newFixed⟩, repair, advance⟩ := advance
    change Std.bind (pos + 1#usize) _ = _ at advance
    rw [bind_eq_ok] at advance
    obtain ⟨_, _, advance⟩ := advance
    cases Result.ok_injective advance
    split at repair
    · rw [bind_eq_ok] at repair
      obtain ⟨block, _, repair⟩ := repair
      simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at repair
      change Std.bind (opt.fold.repair_local_block block bits current.slice destinations) _ = _ at repair
      rw [bind_eq_ok] at repair
      obtain ⟨⟨fixedBlock, bitsAfter, writes, defsAfter⟩, ran, repair⟩ := repair
      cases Result.ok_injective repair
      exact local_repair_block_keeps_known ran present stored
    · cases Result.ok_injective repair
      exact ⟨present, stored⟩

end BeamcProofs.Opt.FullPassSound.Fold
