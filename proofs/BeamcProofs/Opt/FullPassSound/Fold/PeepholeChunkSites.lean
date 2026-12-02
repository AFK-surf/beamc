import BeamcProofs.Opt.FullPassSound.Fold.PeepholeChunks

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt

/-- The actual output prefix and suffix at one production instruction call. -/
structure PeepholeChunkAt (literals : Slice ssa.LitNode) (fi : Usize)
    (original : alloc.vec.Vec ssa.SsaInstr) (start : Usize) (initial : PeepholeRowState)
    (column : Nat) (leading chunk : List ssa.SsaInstr) : Prop where
  origin : ∃ (instruction : ssa.SsaInstr) (before after : PeepholeRowState),
    original.val[column]? = some instruction ∧
    PeepholeRow literals fi original start initial column before ∧
    opt.fold.peephole_instr before.fn before.facts fi literals instruction before.origins before.output =
      ok (after.fn, after.facts, after.origins, after.output) ∧
    before.output.val = leading ∧ after.output.val = leading ++ chunk

/-- Index the chunks by source slot and relate their concatenated prefixes
to the actual pre-instruction output vector of the production traversal. -/
theorem PeepholeRow.emitted_sites {literals fi original start initial cursor final}
    (sweep : PeepholeRow literals fi original start initial cursor final)
    (append :
      ∀ {index : Usize} {before after : PeepholeRowState} {instruction : ssa.SsaInstr},
        PeepholeRow literals fi original start initial index.val before →
        original.val[index.val]? = some instruction →
        opt.fold.peephole_instr before.fn before.facts fi literals instruction before.origins before.output =
          ok (after.fn, after.facts, after.origins, after.output) →
        ∃ code, after.output.val = before.output.val ++ code ∧ code.length ≤ 4) :
    ∃ chunks : List (List ssa.SsaInstr),
      start.val + chunks.length = cursor ∧
      final.output.val = initial.output.val ++ chunks.flatten ∧
      ∀ {index chunk}, chunks[index]? = some chunk →
        chunk.length ≤ 4 ∧ PeepholeChunkAt literals fi original start initial (start.val + index)
          (initial.output.val ++ (chunks.take index).flatten) chunk := by
  induction sweep with
  | start =>
    refine ⟨[], by simp, by simp, ?_⟩
    intro index chunk impossible
    simp at impossible
  | @next index before after instruction reached atSource processed ih =>
    obtain ⟨parts, exactly, contents, indexed⟩ := ih
    obtain ⟨suffix, emitted, bound⟩ := append reached atSource processed
    refine ⟨parts ++ [suffix], ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
      omega
    · rw [List.flatten_append]
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [emitted, contents, List.append_assoc]
    · intro slot piece read
      by_cases earlier : slot < parts.length
      · have entry := indexed ((List.getElem?_append_left earlier).symm.trans read)
        simpa only [List.take_append_of_le_length earlier.le] using entry
      · have atLast : slot = parts.length := by
          have inside := (List.getElem?_eq_some_iff.mp read).1
          simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at inside
          omega
        subst slot
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at read
        cases Option.some.inj read
        rw [exactly, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        exact ⟨bound, ⟨instruction, before, after, atSource, reached, processed, contents,
          emitted.trans (congrArg (fun leading => leading ++ suffix) contents)⟩⟩

end BeamcProofs.Opt.FullPassSound.Fold
