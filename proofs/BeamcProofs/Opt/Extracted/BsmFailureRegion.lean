import BeamcProofs.Opt.Extracted.BsmFailureQueue

namespace BeamcProofs.Opt.Extracted.Bsm

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open Specret (read_row open_row written_row)

def FinishedBlock (f : ssa.SsaFunction) (stop : Usize) (vals : Slice ssa.ValId)
    (marks : Contexts) (b : Usize) : Prop :=
  opt.bsm.reads_any f b vals = ok false ∧
    ∃ succ : Successors, opt.cfg.block_succs f b = ok succ ∧
      ∀ dst ∈ succ.val, UScalar.cast .Usize dst ≠ stop → Seen marks (UScalar.cast .Usize dst)

private structure Worklist (f : ssa.SsaFunction) (start stop : Usize) (vals : Slice ssa.ValId)
    (marks : Contexts) (stack : FailureStack) (top : Usize) : Prop where
  bounded : top.val ≤ stack.val.length
  entry : Seen marks start
  scanned : ∀ b, Seen marks b → Pending stack top b ∨ FinishedBlock f stop vals marks b

private theorem pop_size {top below : Usize} (positive : top > 0#usize)
    (run : top - 1#usize = ok below) : below.val + 1 = top.val := by
  have small : 0 < top.val := positive
  have spec := UScalar.sub_spec (x := top) (y := 1#usize) (by
    change 1 ≤ top.val
    omega)
  rw [run] at spec
  have value := ((WP.spec_ok below).mp spec).1
  change below.val = top.val - 1 at value
  omega

private theorem worklist_step {f : ssa.SsaFunction} {start stop : Usize} {vals : Slice ssa.ValId}
    {marks after : Contexts} {stack out : FailureStack} {top finish : Usize} {clean : Bool}
    (run : opt.bsm.fail_region_clean_loop0.body f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types
      f.ret_types f.blocks f.val_types stop vals marks stack clean top = ok (.cont (after, out, true, finish)))
    (invariant : clean = true → Worklist f start stop vals marks stack top) :
    Worklist f start stop vals after out finish := by
  simp only [opt.bsm.fail_region_clean_loop0.body] at run
  split at run
  · rename_i positive
    split at run
    · rename_i prior
      have inv := invariant prior
      obtain ⟨below, popped, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨b, atBlock, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨hit, reads, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨flag, flagRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨succ, successors, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, _, _⟩, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      have size := pop_size positive popped
      have work := enqueue (by have := inv.bounded; omega) pushed
      cases hit <;> simp only [Bool.false_eq_true, ↓reduceIte] at flagRun
      · refine ⟨work.sizeBound, work.keepsSeen _ inv.entry, ?_⟩
        intro k marked
        have remain (node : Usize) (done : FinishedBlock f stop vals marks node) :
            FinishedBlock f stop vals after node := by
          obtain ⟨readNode, nexts, edges, all⟩ := done
          exact ⟨readNode, nexts, edges, fun dst used different => work.keepsSeen _ (all dst used different)⟩
        rcases work.addedPending k marked with old | new
        · rcases inv.scanned k old with ⟨i, inside, read⟩ | scanned
          · by_cases earlier : i < below.val
            · exact .inl (work.keepsPending _ ⟨i, earlier, read⟩)
            · have same : i = below.val := by omega
              subst i
              cases Option.some.inj (read.symm.trans (read_row atBlock))
              refine .inr ⟨reads, succ, successors, fun dst member different => ?_⟩
              obtain ⟨j, atDst⟩ := List.mem_iff_getElem?.mp member
              exact work.covers j dst (List.getElem?_eq_some_iff.mp atDst).1 atDst different
          · exact .inr (remain _ scanned)
        · exact .inl new
      · cases Result.ok_injective flagRun
    · cases Result.ok_injective run
  · cases Result.ok_injective run

structure CleanRegion (f : ssa.SsaFunction) (start stop : Usize) (vals : Slice ssa.ValId) where
  visited : Contexts
  entry : Seen visited start
  scanned : ∀ b, Seen visited b → FinishedBlock f stop vals visited b

private theorem scan_region {f : ssa.SsaFunction} {start stop : Usize} {vals : Slice ssa.ValId}
    {marks : Contexts} {stack : FailureStack}
    (init : Worklist f start stop vals marks stack 1#usize)
    (run : opt.bsm.fail_region_clean_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types
      f.blocks f.val_types stop vals marks stack true 1#usize = ok true) :
    Nonempty (CleanRegion f start stop vals) := by
  unfold opt.bsm.fail_region_clean_loop0 at run
  refine loop_partial _ (fun (seen, pending, okay, top) => okay = true → Worklist f start stop vals seen pending top)
    (fun good => good = true → Nonempty (CleanRegion f start stop vals)) ?_ _ (fun _ => init) _ run rfl
  rintro ⟨seen, pending, flag, top⟩ inv
  constructor
  · intro out stopRun successful
    subst out
    simp only [opt.bsm.fail_region_clean_loop0.body] at stopRun
    split at stopRun
    · split at stopRun
      · simp [bind_eq_ok] at stopRun
      · rename_i notClean
        exact (notClean (ControlFlow.done.inj (Result.ok_injective stopRun))).elim
    · rename_i empty
      have inv := inv (ControlFlow.done.inj (Result.ok_injective stopRun))
      have length : ¬ 0 < top.val := empty
      refine ⟨⟨seen, inv.entry, fun b visited => ?_⟩⟩
      rcases inv.scanned b visited with ⟨i, below, _⟩ | done
      · omega
      · exact done
  · rintro ⟨after, newStack, clean, finish⟩ step preserved
    subst clean
    exact worklist_step step inv

/-- The successful production worklist has processed every discovered
block. Traversal follows the compiler's full successor list up to the
excluded header. Every visited block passed the operand-use check. -/
theorem clean_failure_region {f : ssa.SsaFunction} {start stop : Usize} {vals : Slice ssa.ValId}
    (run : opt.bsm.fail_region_clean f start stop vals = ok true) :
    Nonempty (CleanRegion f start stop vals) := by
  unfold opt.bsm.fail_region_clean at run
  obtain ⟨seen, resized, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨stack, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, put⟩, marked, run⟩ := (bind_eq_ok _ _ _).mp run
  have bounds : stack.val = [start] := push_ok _ _ _ pushed
  have zeros := alloc.vec.Vec.resize_spec core.clone.CloneBool (alloc.vec.Vec.new Bool) f.blocks.len false rfl
  rw [resized] at zeros
  have values := (WP.spec_ok seen).mp zeros
  refine scan_region ⟨by simp [bounds], written_row marked, ?_⟩ run
  intro b current
  left
  refine ⟨0, by decide, ?_⟩
  rw [bounds]
  by_cases same : b.val = start.val
  · cases UScalar.eq_of_val_eq same
    rfl
  · obtain ⟨_, rfl⟩ := open_row marked
    change (seen.set start true).val[b.val]? = some true at current
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm same)] at current
    have member := List.mem_of_getElem? current
    simp [values, List.resize] at member

inductive FailureReachable (f : ssa.SsaFunction) (stop start : Usize) : Usize → Prop where
  | start : FailureReachable f stop start start
  | next {b dst} {succ : Successors} : FailureReachable f stop start b →
      opt.cfg.block_succs f b = ok succ → dst ∈ succ.val → UScalar.cast .Usize dst ≠ stop →
      FailureReachable f stop start (UScalar.cast .Usize dst)

theorem CleanRegion.clean {f : ssa.SsaFunction} {start stop b : Usize} {vals : Slice ssa.ValId}
    (region : CleanRegion f start stop vals) (reached : FailureReachable f stop start b) :
    opt.bsm.reads_any f b vals = ok false := by
  apply fun visited => (region.scanned b visited).1
  induction reached with
  | start => exact region.entry
  | next _ adjacent member distinct seen =>
    obtain ⟨_, succ, run, all⟩ := region.scanned _ seen
    cases Result.ok_injective (run.symm.trans adjacent)
    exact all _ member distinct

end BeamcProofs.Opt.Extracted.Bsm
