import BeamcProofs.Opt.FullPassSound.Fold.LocalRepairRanges
import BeamcProofs.Opt.FullPassSound.Fold.LocalSeedUpdates
import BeamcProofs.Opt.FullPassSound.Fold.RederiveTransferRanges
import BeamcProofs.Opt.FullPassSound.Fold.ArmRanges
import BeamcProofs.Opt.FullPassSound.Fold.SmallLiterals

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullSsa Gvn
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

theorem fact_lookup_ranges {facts : opt.facts.Facts} {index : Usize} {id : ssa.ValId}
    {fact : witness.ValFact} (known : FactRowsWellFormed facts.vals)
    (read : opt.facts.Facts.val facts index id = ok fact) : FactWellFormed fact := by
  unfold opt.facts.Facts.val at read
  rw [bind_eq_ok] at read
  obtain ⟨row, rowAt, read⟩ := read
  rw [FactsCheckProofs.get_eq, FactsCheckProofs.getP, FactsCheckProofs.deref_val,
    List.getD_eq_getElem?_getD] at read
  cases found : row.val[id.val]? with
  | none => rw [found] at read; cases Result.ok_injective read; trivial
  | some value =>
    rw [found] at read
    cases Result.ok_injective read
    exact known (vector_index.mp rowAt) found

private theorem local_entry_seed_ranges {f : ssa.SsaFunction}
    {installed : opt.facts.Facts} {fi index : Usize} {entry : ssa.SsaBlock}
    {before after : alloc.vec.Vec witness.ValFact} {known marked : opt.util.BitSet}
    (entryAt : f.blocks.val[0]? = some entry)
    (ranges : FactRowsWellFormed installed.vals)
    (prior : ∀ fact ∈ before.val, FactWellFormed fact)
    (run : opt.fold.local_fixpoint_loop0 fi installed f.blocks before known index = ok (after, marked)) :
    ∀ fact ∈ after.val, FactWellFormed fact := by
  have entryRead : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
      f.blocks 0#usize = ok entry := vector_index.mpr (by simpa using entryAt)
  unfold opt.fold.local_fixpoint_loop0 at run
  refine Extracted.loop_partial _ (fun state => ∀ fact ∈ state.1.val, FactWellFormed fact)
    (fun result => ∀ fact ∈ result.1.val, FactWellFormed fact) ?_ _ prior _ run
  rintro ⟨current, bits, cursor⟩ valid
  constructor
  · rintro ⟨table, marks⟩ stopped
    simp only [opt.fold.local_fixpoint_loop0.body, entryRead, bind_ok] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact valid
  · rintro ⟨table, marks, next⟩ advanced
    simp only [opt.fold.local_fixpoint_loop0.body, entryRead, bind_ok] at advanced
    split at advanced
    swap
    · cases Result.ok_injective advanced
    simp only [bind_eq_ok] at advanced
    obtain ⟨id, _, fact, fetched, slot, _, ⟨_, update⟩, opened, advanced⟩ := advanced
    change Std.bind (lift (UScalar.cast .Usize id)) _ = _ at advanced
    simp only [bind_eq_ok] at advanced
    obtain ⟨_, _, ⟨_, _⟩, _, advanced⟩ := advanced
    change Std.bind (cursor + 1#usize) _ = _ at advanced
    rw [bind_eq_ok] at advanced
    obtain ⟨_, _, advanced⟩ := advanced
    obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ opened
    cases Result.ok_injective advanced
    exact vec_set_ranges valid (fact_lookup_ranges ranges fetched)

private theorem resize_any_ranges {table : alloc.vec.Vec witness.ValFact} {width : Usize}
    (run : alloc.vec.Vec.resize witness.ValFact.Insts.CoreCloneClone (alloc.vec.Vec.new _)
      width .Any = ok table) : ∀ fact ∈ table.val, FactWellFormed fact := by
  have spec := alloc.vec.Vec.resize_spec witness.ValFact.Insts.CoreCloneClone
    (alloc.vec.Vec.new _) width .Any rfl
  rw [run, WP.spec_ok] at spec
  intro fact member
  rw [spec] at member
  change fact ∈ List.resize [] width.val witness.ValFact.Any at member
  have any : fact = .Any := (List.mem_replicate.mp (by simpa [List.resize] using member)).2
  cases any
  trivial

private theorem local_range_invariant {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base)
    {lits : alloc.vec.Vec ssa.LitNode} {installed : opt.facts.Facts}
    (literal : EncodableSmallLiterals f) (returns : FactRowsWellFormed installed.rets) :
    LocalSolverInvariant f lits installed (fun table _ => ∀ fact ∈ table, FactWellFormed fact) FactWellFormed := by
  refine ⟨fun prior fit run => local_upd_ranges prior fit run, ?_, ?_, fun prior run => local_repair_rows_ranges prior run⟩
  · intro row column block opcode table known out slot result prior atBlock atInstruction transfer stored
    apply rederive_transfer_ranges (code := code) atBlock atInstruction _ prior returns transfer stored
    intro dst number shape
    obtain ⟨_, encoded⟩ := literal (List.mem_of_getElem? atBlock) (List.mem_of_getElem? (shape ▸ atInstruction))
    exact small_literal_fits encoded
  · intro table current known marks defs term arm edge arg value prior refined currentRanges read
    have safe := arm_refinement_ranges (fun fact found => prior fact (by simpa only [FactsCheckProofs.deref_val] using found))
      refined
    exact edge_argument_fact_range
      (fun fact found => currentRanges fact (by simpa only [FactsCheckProofs.deref_val] using found)) safe read

/-- The exact local solver result retains well-formed intervals through
seeding, all iterations, repair and the final meet or rejection. -/
theorem production_local_fixpoint_ranges {core : ssa.SsaProgram} {fi : Usize}
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) (located : core.functions.val[fi.val]? = some f)
    (literal : EncodableSmallLiterals f)
    {before after : opt.facts.Facts} {adopted : Bool}
    (ranges : FactsWellFormed before)
    (run : opt.fold.local_fixpoint core fi before = ok (adopted, after)) : FactsWellFormed after := by
  unfold opt.fold.local_fixpoint at run
  rw [vector_index.mpr located, bind_ok] at run
  change (if f.blocks.len = 0#usize then _ else _) = _ at run
  split at run
  · cases Result.ok_injective run
    exact ranges
  · simp only [bind_eq_ok] at run
    obtain ⟨cfg, _, defs, _, initial, resized, known, _, counts, _, bits, _, ⟨added, marked⟩, _, run⟩ := run
    change Std.bind (opt.fold.local_fixpoint_loop0 fi before f.blocks initial known 0#usize) _ = _ at run
    simp only [bind_eq_ok] at run
    obtain ⟨⟨seeded, alreadyKnown⟩, seededTable, run⟩ := run
    change Std.bind (opt.fold.local_thresholds f) _ = _ at run
    simp only [bind_eq_ok] at run
    obtain ⟨_, _, ⟨candidateInput, candidate, finalKnown⟩, solved, run⟩ := run
    change Std.bind (opt.fold.local_fixpoint_loop2 f.val_types.len candidate finalKnown 0#usize) _ = _ at run
    simp only [bind_eq_ok] at run
    obtain ⟨_, finalized, _, _, run⟩ := run
    have entry : f.blocks.val[0]? = some code.entry := by
      simpa only [List.head?_eq_getElem?] using code.entryRead
    have seededRanges := local_entry_seed_ranges entry ranges.1 (resize_any_ranges resized) seededTable
    obtain ⟨inputSame, candidateRanges⟩ := local_solver_invariant (f := f)
      (local_range_invariant code literal ranges.2) seededRanges solved
    subst candidateInput
    split at run
    · rw [bind_eq_ok] at run
      obtain ⟨_, merged, run⟩ := run
      cases Result.ok_injective run
      refine ⟨local_fixpoint_meet_slots (holds := fun _ _ => FactWellFormed) ranges.1 ?_
        meet_well_formed merged, ranges.2⟩
      intro slot fact stored
      exact local_finalize_ranges candidateRanges finalized fact (List.mem_of_getElem? stored)
    · cases Result.ok_injective run
      exact ranges

end BeamcProofs.Opt.FullPassSound.Fold
