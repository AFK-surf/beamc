import BeamcProofs.Opt.FullPassSound.Fold.PeepholeBlocks

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std

/-- Before a recorded instruction, isolate the exact initial and subsequent
production visits. Both halves retain their facts and substitutions. -/
theorem PeepholeRow.split_at {literals fi original start initial cursor final}
    (sweep : PeepholeRow literals fi original start initial cursor final)
    {atIndex : Usize} (lower : start.val ≤ atIndex.val) (upper : atIndex.val ≤ cursor) :
    ∃ middle,
      PeepholeRow literals fi original start initial atIndex.val middle ∧
      PeepholeRow literals fi original atIndex middle cursor final := by
  induction sweep with
  | start =>
    have same : atIndex = start := UScalar.eq_of_val_eq (Nat.le_antisymm upper lower)
    subst atIndex
    exact ⟨initial, .start, .start⟩
  | @next position before after instruction visited atCode executed ih =>
    by_cases inside : atIndex.val ≤ position.val
    · obtain ⟨middle, earlier, later⟩ := ih inside
      exact ⟨middle, earlier, .next later atCode executed⟩
    · have finish : atIndex.val = position.val + 1 := by omega
      rw [← finish]
      exact ⟨after, finish.symm ▸ .next visited atCode executed, .start⟩

/-- Split the exact reverse-postorder sweep at an observed index without
changing any compiler state between the two traversals. -/
theorem PeepholeBlocks.split_at {literals fi cfg start initial cursor final}
    (sweep : PeepholeBlocks literals fi cfg start initial cursor final)
    {atIndex : Usize} (lower : start.val ≤ atIndex.val) (upper : atIndex.val ≤ cursor) :
    ∃ middle,
      PeepholeBlocks literals fi cfg start initial atIndex.val middle ∧
      PeepholeBlocks literals fi cfg atIndex middle cursor final := by
  induction sweep with
  | start =>
    have same : atIndex = start := UScalar.eq_of_val_eq (Nat.le_antisymm upper lower)
    subst atIndex
    exact ⟨initial, .start, .start⟩
  | @next position row before after visited atRow changed ih =>
    by_cases inside : atIndex.val ≤ position.val
    · obtain ⟨middle, earlier, later⟩ := ih inside
      exact ⟨middle, earlier, .next later atRow changed⟩
    · have finish : atIndex.val = position.val + 1 := by omega
      rw [← finish]
      exact ⟨after, finish.symm ▸ .next visited atRow changed, .start⟩

/-- The actual visit to a reverse-postorder position has the immediately
preceding scan and a suffix starting at the next cursor. -/
theorem PeepholeBlocks.visit_at {literals fi cfg start initial cursor final}
    (sweep : PeepholeBlocks literals fi cfg start initial cursor final)
    {index : Usize} (lower : start.val ≤ index.val) (upper : index.val < cursor) :
    ∃ (row : U32) (before after : PeepholeBlockState) (next : Usize),
      cfg.rpo.val[index.val]? = some row ∧ next.val = index.val + 1 ∧
      PeepholeBlocks literals fi cfg start initial index.val before ∧
      PeepholeBlockChange literals fi (UScalar.cast .Usize row) before after ∧
      PeepholeBlocks literals fi cfg next after cursor final := by
  induction sweep with
  | start => omega
  | @next position row before after visited atRow changed ih =>
    by_cases earlier : index.val < position.val
    · obtain ⟨selected, entry, exit, next, stored, follows, earlierVisits, visit, suffix⟩ := ih earlier
      exact ⟨selected, entry, exit, next, stored, follows, earlierVisits, visit, .next suffix atRow changed⟩
    · have same : index = position := UScalar.eq_of_val_eq (by omega)
      subst index
      have inside := (List.getElem?_eq_some_iff.mp atRow).1
      have width : cfg.rpo.val.length ≤ Usize.max := cfg.rpo.slice.property
      let next : Usize := UScalar.ofNatCore (position.val + 1) (by scalar_tac)
      have nextIs : next.val = position.val + 1 := UScalar.ofNatCore_val_eq ..
      exact ⟨row, before, after, next, atRow, nextIs, visited, changed, nextIs ▸ .start⟩

/-- A row-boundary state belongs to the actual production scan. Its
remaining visits end at the raw substitution recorded by the invocation. -/
def PeepholeBlockStage {input output fi initial final}
    (run : PeepholeExecution input output fi initial final) (stage : PeepholeBlockState) : Prop :=
  ∃ (cursor : Usize) (origins : alloc.vec.Vec BeamcCore.Opt.opt.fold.Origin),
    PeepholeBlocks input.literals fi run.cfg 0#usize ⟨initial, run.original, run.initialState⟩ cursor.val stage ∧
    PeepholeBlocks input.literals fi run.cfg cursor stage run.cfg.rpo.val.length
      ⟨final, run.scanned, ⟨run.rawSubstitution, origins⟩⟩

end BeamcProofs.Opt.FullPassSound.Fold
