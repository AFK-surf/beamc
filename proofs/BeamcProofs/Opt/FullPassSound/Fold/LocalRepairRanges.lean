import BeamcProofs.Opt.FullPassSound.Fold.LocalRangeUpdates
import BeamcProofs.Opt.FullPassSound.Fold.LocalSeedRepair

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

private theorem local_repair_values_ranges
    {before after : Slice witness.ValFact} {known nextKnown : opt.util.BitSet}
    {values : Slice ssa.ValId} {replacement : witness.ValFact} {fixed changed : Bool} {index : Usize}
    (prior : ∀ fact ∈ before.val, FactWellFormed fact) (fit : FactWellFormed replacement)
    (run : opt.fold.repair_local_values_loop known before values replacement fixed index =
      ok (changed, nextKnown, after)) : ∀ fact ∈ after.val, FactWellFormed fact := by
  unfold opt.fold.repair_local_values_loop at run
  refine Extracted.loop_partial _ (fun state => ∀ fact ∈ state.2.1.val, FactWellFormed fact)
    (fun result => ∀ fact ∈ result.2.2.val, FactWellFormed fact) ?_ _ prior _ run
  rintro ⟨bits, current, wasFixed, pos⟩ ranges
  constructor
  · rintro ⟨done, marks, table⟩ stopped
    simp only [opt.fold.repair_local_values_loop.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact ranges
  · rintro ⟨flags, table, isFixed, next⟩ advance
    simp only [opt.fold.repair_local_values_loop.body] at advance
    split at advance
    swap
    · cases Result.ok_injective advance
    simp only [bind_eq_ok] at advance
    obtain ⟨_, _, physical, _, ⟨fresh, _⟩, _, advance⟩ := advance
    change Std.bind (if fresh = true then
      Std.bind (Slice.update current physical replacement) (fun values => ok (values, true))
      else ok (current, wasFixed)) _ = _ at advance
    rw [bind_eq_ok] at advance
    obtain ⟨⟨updated, markedFixed⟩, update, advance⟩ := advance
    change Std.bind (pos + 1#usize) _ = _ at advance
    rw [bind_eq_ok] at advance
    obtain ⟨_, _, advance⟩ := advance
    cases Result.ok_injective advance
    split at update
    · rw [bind_eq_ok] at update
      obtain ⟨written, write, update⟩ := update
      cases Result.ok_injective update
      exact slice_update_ranges ranges fit write
    · cases Result.ok_injective update
      exact ranges

private theorem local_repair_instructions_ranges
    {before after : Slice witness.ValFact} {known nextKnown : opt.util.BitSet}
    {block : alloc.vec.Vec ssa.SsaInstr} {defs resultingDefs : alloc.vec.Vec ssa.ValId}
    {fixed changed : Bool} {index : Usize} (prior : ∀ fact ∈ before.val, FactWellFormed fact)
    (run : opt.fold.repair_local_block_loop block known before defs fixed index =
      ok (changed, nextKnown, after, resultingDefs)) : ∀ fact ∈ after.val, FactWellFormed fact := by
  unfold opt.fold.repair_local_block_loop at run
  refine Extracted.loop_partial _ (fun state => ∀ fact ∈ state.2.1.val, FactWellFormed fact)
    (fun result => ∀ fact ∈ result.2.2.1.val, FactWellFormed fact) ?_ _ prior _ run
  rintro ⟨bits, current, destinations, wasFixed, pos⟩ ranges
  constructor
  · rintro ⟨done, flags, table, updated⟩ stopped
    simp only [opt.fold.repair_local_block_loop.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact ranges
  · rintro ⟨flags, table, updated, isFixed, next⟩ advance
    simp only [opt.fold.repair_local_block_loop.body] at advance
    split at advance
    swap
    · cases Result.ok_injective advance
    simp only [bind_eq_ok] at advance
    obtain ⟨_, _, _, _, _, _, ⟨_, _, _⟩, repair, advance⟩ := advance
    change Std.bind (pos + 1#usize) _ = _ at advance
    rw [bind_eq_ok] at advance
    obtain ⟨_, _, advance⟩ := advance
    cases Result.ok_injective advance
    exact local_repair_values_ranges ranges (by trivial) repair

private theorem local_repair_block_ranges
    {before after : Slice witness.ValFact} {known nextKnown : opt.util.BitSet}
    {block : ssa.SsaBlock} {defs resultingDefs : alloc.vec.Vec ssa.ValId} {changed : Bool}
    (prior : ∀ fact ∈ before.val, FactWellFormed fact)
    (run : opt.fold.repair_local_block block known before defs = ok (changed, nextKnown, after, resultingDefs)) :
    ∀ fact ∈ after.val, FactWellFormed fact := by
  unfold opt.fold.repair_local_block at run
  rw [bind_eq_ok] at run
  obtain ⟨⟨_, _, _⟩, repair, instructions⟩ := run
  exact local_repair_instructions_ranges (local_repair_values_ranges prior (by trivial) repair) instructions

theorem local_repair_rows_ranges
    {before after : alloc.vec.Vec witness.ValFact} {known nextKnown exec : opt.util.BitSet}
    {body : alloc.vec.Vec ssa.SsaBlock} {defs resultingDefs : alloc.vec.Vec ssa.ValId}
    {fixed changed : Bool} {width index : Usize} (prior : ∀ fact ∈ before.val, FactWellFormed fact)
    (run : opt.fold.local_fixpoint_loop1_loop1 body width before known exec defs fixed index =
      ok (after, nextKnown, resultingDefs, changed)) : ∀ fact ∈ after.val, FactWellFormed fact := by
  unfold opt.fold.local_fixpoint_loop1_loop1 at run
  refine Extracted.loop_partial _ (fun state => ∀ fact ∈ state.1.val, FactWellFormed fact)
    (fun result => ∀ fact ∈ result.1.val, FactWellFormed fact) ?_ _ prior _ run
  rintro ⟨current, bits, destinations, wasFixed, pos⟩ ranges
  constructor
  · rintro ⟨table, marks, ds, result⟩ stopped
    simp only [opt.fold.local_fixpoint_loop1_loop1.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact ranges
  · rintro ⟨table, marks, ds, result, next⟩ advance
    simp only [opt.fold.local_fixpoint_loop1_loop1.body] at advance
    split at advance
    swap
    · cases Result.ok_injective advance
    simp only [bind_eq_ok] at advance
    obtain ⟨_, _, ⟨_, _, _, _⟩, repair, advance⟩ := advance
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
      obtain ⟨⟨_, _, _, _⟩, ran, repair⟩ := repair
      cases Result.ok_injective repair
      exact local_repair_block_ranges ranges ran
    · cases Result.ok_injective repair
      exact ranges

theorem local_finalize_ranges
    {before after : alloc.vec.Vec witness.ValFact} {known : opt.util.BitSet} {width index : Usize}
    (prior : ∀ fact ∈ before.val, FactWellFormed fact)
    (run : opt.fold.local_fixpoint_loop2 width before known index = ok after) :
    ∀ fact ∈ after.val, FactWellFormed fact := by
  unfold opt.fold.local_fixpoint_loop2 at run
  refine Extracted.loop_partial _ (fun state => ∀ fact ∈ state.1.val, FactWellFormed fact)
    (fun result => ∀ fact ∈ result.val, FactWellFormed fact) ?_ _ prior _ run
  rintro ⟨current, pos⟩ ranges
  constructor
  · intro last stopped
    simp only [opt.fold.local_fixpoint_loop2.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact ranges
  · rintro ⟨table, next⟩ advanced
    simp only [opt.fold.local_fixpoint_loop2.body] at advanced
    split at advanced
    swap
    · cases Result.ok_injective advanced
    simp only [InterfProofs.contains_eq, bind_ok, bind_eq_ok] at advanced
    obtain ⟨_, update, _, _, advanced⟩ := advanced
    cases Result.ok_injective advanced
    split at update
    · cases Result.ok_injective update
      exact ranges
    · rw [bind_eq_ok] at update
      obtain ⟨⟨_, put⟩, write, update⟩ := update
      obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ write
      cases Result.ok_injective update
      exact vec_set_ranges ranges (by trivial)

end BeamcProofs.Opt.FullPassSound.Fold
