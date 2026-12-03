import BeamcProofs.Opt.FullPassSound.Fold.LocalInductive
import BeamcProofs.Opt.FullPassSound.Fold.LocalExecutable
import BeamcProofs.Opt.FullPassSound.Fold.FactUpdates

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open Spec (FullVal)

theorem local_inductive_checks_reached_blocks {f : ssa.SsaFunction}
    {lits : Slice ssa.LitNode} {defs : Slice opt.cfg.DefSite} {values : Slice witness.ValFact}
    {returns : Slice (alloc.vec.Vec witness.ValFact)}
    (checked : opt.fold.local_inductive f lits defs values returns = ok true) :
    ∀ {row : Nat} {block : ssa.SsaBlock}, f.blocks.val[row]? = some block →
      Relation.ReflTransGen (ExecutableEdge f defs values) 0 row →
      LocalBlockFacts f lits defs values returns block := by
  unfold opt.fold.local_inductive at checked
  rw [bind_eq_ok] at checked
  obtain ⟨bits, made, checked⟩ := checked
  rw [bind_eq_ok] at checked
  obtain ⟨stack, empty, checked⟩ := checked
  rw [bind_eq_ok] at checked
  obtain ⟨⟨added, marked⟩, inserted, checked⟩ := checked
  change Std.bind (opt.util.Stack.push core.marker.CopyU32 stack 0#u32) _ = _ at checked
  simp only [bind_eq_ok] at checked
  obtain ⟨work, started, executable, closed, checked⟩ := checked
  exact fun atRow reached => local_inductive_rows checked atRow
    (local_inductive_marks_paths made empty inserted started closed reached)

/-- The production solver installs a candidate only after the actual
checker accepts that candidate's executable rows. -/
theorem local_fixpoint_checked_candidate {core : ssa.SsaProgram} {fi : Usize}
    {input output : opt.facts.Facts}
    (ran : opt.fold.local_fixpoint core fi input = ok (true, output)) :
    ∃ (f : ssa.SsaFunction) (defs : alloc.vec.Vec opt.cfg.DefSite)
      (candidate : alloc.vec.Vec witness.ValFact) (beforeMeet : opt.facts.Facts),
      core.functions.val[fi.val]? = some f ∧
      opt.cfg.def_sites f = ok defs ∧
      opt.fold.local_inductive f core.literals.deref defs.deref candidate.deref beforeMeet.rets.deref = ok true ∧
      opt.fold.local_fixpoint_loop3 fi beforeMeet.vals f.val_types.len candidate 0#usize = ok output.vals ∧
      output.rets = beforeMeet.rets ∧ output.exec = beforeMeet.exec ∧ output.accepted = beforeMeet.accepted := by
  unfold opt.fold.local_fixpoint at ran
  rw [bind_eq_ok] at ran
  obtain ⟨f, atFunction, ran⟩ := ran
  change (if f.blocks.len = 0#usize then _ else _) = _ at ran
  split at ran
  · cases Result.ok_injective ran
  · simp only [bind_eq_ok] at ran
    obtain ⟨cfg, _, defs, defined, seeds, _, known, _, count, _, bits, _, ⟨added, marked⟩, _, ran⟩ := ran
    change Std.bind (opt.fold.local_fixpoint_loop0 fi input f.blocks seeds known 0#usize) _ = _ at ran
    simp only [bind_eq_ok] at ran
    obtain ⟨⟨seeded, alreadyKnown⟩, _, ran⟩ := ran
    change Std.bind (opt.fold.local_thresholds f) _ = _ at ran
    simp only [bind_eq_ok] at ran
    obtain ⟨thresholds, _, ⟨beforeMeet, solved, knownSolved⟩, _, ran⟩ := ran
    change Std.bind (opt.fold.local_fixpoint_loop2 f.val_types.len solved knownSolved 0#usize) _ = _ at ran
    simp only [bind_eq_ok] at ran
    obtain ⟨candidate, _, checked, validated, ran⟩ := ran
    split at ran
    · rename_i accepted
      simp only [bind_eq_ok] at ran
      obtain ⟨_, merged, ran⟩ := ran
      cases Result.ok_injective ran
      exact ⟨f, defs, candidate, beforeMeet, vector_index.mp atFunction, defined,
        by rwa [accepted] at validated, merged, rfl, rfl, rfl⟩
    · cases Result.ok_injective ran

/-- The production local meet updates exactly the occupied candidate slot. -/
theorem local_fixpoint_meet_slots {holds : Nat → Nat → witness.ValFact → Prop}
    {fi width : Usize} {input output : FactRows} {candidate : alloc.vec.Vec witness.ValFact}
    (prior : SlotFacts holds input)
    (known : ∀ {index : Nat} {fact : witness.ValFact},
      candidate.val[index]? = some fact → holds fi.val index fact)
    (preserve : ∀ {index a b out}, holds fi.val index a → holds fi.val index b →
      opt.fold.meet a b = ok out → holds fi.val index out)
    (merged : opt.fold.local_fixpoint_loop3 fi input width candidate 0#usize = ok output) :
    SlotFacts holds output := by
  unfold opt.fold.local_fixpoint_loop3 at merged
  refine Extracted.loop_partial _
    (fun state => SlotFacts holds state.1) (SlotFacts holds) ?_ _ prior _ merged
  rintro ⟨current, index⟩ checked
  constructor
  · intro result stopped
    simp only [opt.fold.local_fixpoint_loop3.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact checked
  · rintro ⟨updated, next⟩ advanced
    simp only [opt.fold.local_fixpoint_loop3.body] at advanced
    split at advanced
    swap
    · cases Result.ok_injective advanced
    simp only [bind_eq_ok] at advanced
    obtain ⟨row, rowAt, old, currentAt, learned, learnedAt, result, merge,
      ⟨actualRow, putRow⟩, mutRow, advanced⟩ := advanced
    change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      witness.ValFact) actualRow index) _ = _ at advanced
    simp only [bind_eq_ok] at advanced
    obtain ⟨⟨_, putValue⟩, mutValue, advanced⟩ := advanced
    change Std.bind (index + 1#usize) _ = _ at advanced
    rw [bind_eq_ok] at advanced
    obtain ⟨newIndex, increment, doneAt⟩ := advanced
    obtain ⟨atIndex, equality, rfl⟩ := vidx_mut_ok _ _ _ _ mutRow
    obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ mutValue
    have stored := vector_index.mp rowAt
    have same : current.val[fi.val] = row := (List.getElem?_eq_some_iff.mp stored).2
    have actual : actualRow = row := equality.trans same
    subst actualRow
    cases Result.ok_injective doneAt
    rw [same]
    exact fun {_ _ _ _} => set_slot_facts checked stored (vector_index.mp currentAt)
      (preserve (checked stored (vector_index.mp currentAt)) (known (vector_index.mp learnedAt)) merge)

/-- Meeting a sound local candidate into an existing sound table preserves
the facts of each actual source value. -/
theorem local_fixpoint_meet_preserves {realized : Nat → Nat → FullVal → Prop}
    {fi width : Usize} {input output : FactRows} {candidate : alloc.vec.Vec witness.ValFact}
    (prior : ValueFacts realized input)
    (known : ∀ {index : Nat} {fact : witness.ValFact} {value : FullVal},
      candidate.val[index]? = some fact → realized fi.val index value → FactsProofs.gamma fact (factValue value))
    (merged : opt.fold.local_fixpoint_loop3 fi input width candidate 0#usize = ok output) :
    ValueFacts realized output := by
  let holds (function index : Nat) (fact : witness.ValFact) :=
    ∀ value, realized function index value → FactsProofs.gamma fact (factValue value)
  have valid : SlotFacts holds output := fun {_ _ _ _} =>
    local_fixpoint_meet_slots (holds := holds)
      (fun row slot _ observed => prior row slot observed)
      (fun slot _ observed => known slot observed)
      (fun left right merge value observed => by
        obtain ⟨_, computed, valid⟩ := FactsProofs.meet_sound _ _ (factValue value)
          (left value observed) (right value observed)
        change opt.facts.meet _ _ = _ at merge
        rw [computed] at merge
        cases Result.ok_injective merge
        exact valid) merged
  intro function index row fact value atRow atSlot observed
  exact valid atRow atSlot value observed

end BeamcProofs.Opt.FullPassSound.Fold
