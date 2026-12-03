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

end BeamcProofs.Opt.FullPassSound.Fold
