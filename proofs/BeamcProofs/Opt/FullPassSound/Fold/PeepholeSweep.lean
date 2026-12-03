import BeamcProofs.Opt.FullPassSound.Fold.Instructions
import BeamcProofs.Opt.Extracted.Dce

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok add1_ok)

structure PeepholeRowState where
  facts : opt.facts.Facts
  fn : ssa.SsaFunction
  origins : opt.fold.PeepholeState
  output : alloc.vec.Vec ssa.SsaInstr

/-- Record the production peephole rules on the original instruction
positions, with the exact facts, origins, substitutions and output vector. -/
inductive PeepholeRow (literals : Slice ssa.LitNode) (fi : Usize)
    (original : alloc.vec.Vec ssa.SsaInstr) (start : Usize) (initial : PeepholeRowState) :
    Nat → PeepholeRowState → Prop where
  | start : PeepholeRow literals fi original start initial start.val initial
  | next {index : Usize} {before after : PeepholeRowState} {instruction : ssa.SsaInstr} :
      PeepholeRow literals fi original start initial index.val before →
      original.val[index.val]? = some instruction →
      opt.fold.peephole_instr before.fn before.facts fi literals instruction before.origins before.output =
        ok (after.fn, after.facts, after.origins, after.output) →
      PeepholeRow literals fi original start initial (index.val + 1) after

theorem peephole_row {literals : alloc.vec.Vec ssa.LitNode} {fi start : Usize}
    {original : alloc.vec.Vec ssa.SsaInstr} {initial final : PeepholeRowState}
    (startWithin : start.val ≤ original.val.length)
    (run : opt.fold.peephole_loop0_loop0 literals fi initial.facts initial.fn initial.origins
      original initial.output start = ok (final.facts, final.fn, final.origins, final.output)) :
    PeepholeRow literals.deref fi original start initial original.val.length final := by
  let make := fun (state : opt.facts.Facts × ssa.SsaFunction × opt.fold.PeepholeState ×
      alloc.vec.Vec ssa.SsaInstr) => PeepholeRowState.mk state.1 state.2.1 state.2.2.1 state.2.2.2
  unfold opt.fold.peephole_loop0_loop0 at run
  refine Extracted.loop_partial _
    (fun state => state.2.2.2.2.val ≤ original.val.length ∧
      PeepholeRow literals.deref fi original start initial state.2.2.2.2.val
        (make (state.1, state.2.1, state.2.2.1, state.2.2.2.1)))
    (fun output => PeepholeRow literals.deref fi original start initial original.val.length (make output))
    ?_ _ ⟨startWithin, ?_⟩ _ run
  swap
  · cases initial
    exact .start
  rintro ⟨facts, f, state, acc, index⟩ ⟨within, sweep⟩
  constructor
  · rintro ⟨finalFacts, finalFn, finalOrigins, finalOut⟩ done
    change opt.fold.peephole_loop0_loop0.body literals fi original facts f state acc index =
      ok (.done (finalFacts, finalFn, finalOrigins, finalOut)) at done
    simp only [opt.fold.peephole_loop0_loop0.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i outside
      have endIndex : index.val = original.val.length := by
        change ¬ index.val < original.val.length at outside
        exact Nat.le_antisymm within (Nat.le_of_not_gt outside)
      cases Result.ok_injective done
      exact endIndex ▸ sweep
  · rintro ⟨newFacts, newFn, newState, output, next⟩ step
    change opt.fold.peephole_loop0_loop0.body literals fi original facts f state acc index =
      ok (.cont (newFacts, newFn, newState, output, next)) at step
    simp only [opt.fold.peephole_loop0_loop0.body] at step
    split at step
    swap
    · cases Result.ok_injective step
    rename_i active
    rw [bind_eq_ok] at step
    obtain ⟨instruction, read, step⟩ := step
    rw [clone_instruction, bind_ok, bind_eq_ok] at step
    obtain ⟨⟨changed, learned, origins, updated⟩, rewritten, step⟩ := step
    change Std.bind (index + 1#usize) _ = _ at step
    rw [bind_eq_ok] at step
    obtain ⟨nextIndex, advanced, step⟩ := step
    cases Result.ok_injective step
    have advance := add1_ok _ _ advanced
    change index.val < original.val.length at active
    exact ⟨advance.symm ▸ Nat.succ_le_of_lt active,
      advance.symm ▸ .next sweep (vector_index.mp read) rewritten⟩

end BeamcProofs.Opt.FullPassSound.Fold
