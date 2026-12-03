import BeamcProofs.Opt.FullPassSound.Fold.Instructions
import BeamcProofs.Opt.Extracted.Dce

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok add1_ok)

private abbrev Arms := alloc.vec.Vec (U32 × ssa.BlockId)

/-- The production feasibility vector records the result of refining each
input arm, in arm order. The count is the number of marked arms. -/
structure ArmScan (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite)
    (facts : Slice witness.ValFact) (term : ssa.SsaTerm) (arms : Arms)
    (flags : alloc.vec.Vec Bool) (count : Usize) : Prop where
  width : flags.val.length ≤ arms.val.length
  refined : ∀ {index : Nat} {flag : Bool}, flags.val[index]? = some flag →
    ∃ arm destination refinement, arms.val[index]? = some (arm, destination) ∧
      opt.facts.refine_arm f defs facts term arm = ok refinement ∧ refinement.feasible = flag
  count_matches : count.val = (flags.val.filter id).length

private theorem ArmScan.append {f defs facts term arms oldFlags count}
    (scan : ArmScan f defs facts term arms oldFlags count)
    {arm : U32} {dest : ssa.BlockId} {refinement : opt.facts.EdgeRefine}
    {flags : alloc.vec.Vec Bool} {newCount : Usize}
    (atArm : arms.val[oldFlags.val.length]? = some (arm, dest))
    (check : opt.facts.refine_arm f defs facts term arm = ok refinement)
    (write : alloc.vec.Vec.push oldFlags refinement.feasible = ok flags)
    (add : (if refinement.feasible then count + 1#usize else ok count) = ok newCount) :
    ArmScan f defs facts term arms flags newCount := by
  have appended := push_ok _ _ _ write
  have inside := (List.getElem?_eq_some_iff.mp atArm).1
  constructor
  · rw [appended, List.length_append, List.length_singleton]
    exact Nat.succ_le_of_lt inside
  · intro index flag found
    by_cases earlier : index < oldFlags.val.length
    · rw [appended, List.getElem?_append_left earlier] at found
      exact scan.refined found
    · have atEnd : index = oldFlags.val.length := by
        have inNew := (List.getElem?_eq_some_iff.mp found).1
        rw [appended, List.length_append, List.length_singleton] at inNew
        omega
      subst index
      have expected : refinement.feasible = flag := by
        rw [appended, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at found
        exact Option.some.inj found
      exact ⟨arm, dest, refinement, atArm, check, expected⟩
  · rw [appended, List.filter_append, List.length_append]
    cases feasible : refinement.feasible with
    | false =>
      rw [feasible, ite_eq_right Bool.false_ne_true] at add
      cases Result.ok_injective add
      simp [scan.count_matches]
    | true =>
      rw [feasible, ite_eq_left (show true = true from rfl)] at add
      simp [add1_ok _ _ add, scan.count_matches]

theorem prune_arm_scan {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {facts : Slice witness.ValFact} {term : ssa.SsaTerm} {arms : Arms}
    {flags : alloc.vec.Vec Bool} {count : Usize}
    (run : opt.fold.prune_term_loop0 f defs facts term arms
      (alloc.vec.Vec.with_capacity Bool arms.len) 0#usize 0#usize = ok (flags, count)) :
    ArmScan f defs facts term arms flags count ∧ flags.val.length = arms.val.length := by
  unfold opt.fold.prune_term_loop0 at run
  refine Extracted.loop_partial _
    (fun state => ArmScan f defs facts term arms state.1 state.2.1 ∧ state.2.2.val = state.1.val.length)
    (fun output => ArmScan f defs facts term arms output.1 output.2 ∧
      output.1.val.length = arms.val.length) ?_ _
    ⟨⟨by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity],
      by simp [alloc.vec.Vec.with_capacity]⟩, by simp [alloc.vec.Vec.with_capacity]⟩ _ run
  rintro ⟨current, nfeas, k⟩ ⟨earlier, atIndex⟩
  constructor
  · rintro ⟨finalFlags, finalCount⟩ done
    change opt.fold.prune_term_loop0.body f defs facts term arms current nfeas k =
      ok (.done (finalFlags, finalCount)) at done
    simp only [opt.fold.prune_term_loop0.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i exhausted
      cases Result.ok_injective done
      have finish : arms.val.length ≤ k.val := by
        change ¬ k.val < arms.len.val at exhausted
        have size : arms.len.val = arms.val.length := rfl
        omega
      exact ⟨earlier, Nat.le_antisymm earlier.width (atIndex ▸ finish)⟩
  · rintro ⟨new, newCount, next⟩ advance
    change opt.fold.prune_term_loop0.body f defs facts term arms current nfeas k =
      ok (.cont (new, newCount, next)) at advance
    simp only [opt.fold.prune_term_loop0.body] at advance
    split at advance
    swap
    · cases Result.ok_injective advance
    rw [bind_eq_ok] at advance
    obtain ⟨⟨arm, dest⟩, armRead, advance⟩ := advance
    change Std.bind (opt.facts.refine_arm f defs facts term arm) _ = _ at advance
    rw [bind_eq_ok] at advance
    obtain ⟨refinement, check, advance⟩ := advance
    rw [bind_eq_ok] at advance
    obtain ⟨flags', added, advance⟩ := advance
    rw [bind_eq_ok] at advance
    obtain ⟨n', counted, advance⟩ := advance
    rw [bind_eq_ok] at advance
    obtain ⟨k', incremented, advance⟩ := advance
    cases Result.ok_injective advance
    have currentIndex : k.val = current.val.length := atIndex
    have found := vector_index.mp armRead
    rw [currentIndex] at found
    refine ⟨earlier.append found check added counted, ?_⟩
    rw [add1_ok _ _ incremented, push_ok _ _ _ added, List.length_append,
      List.length_singleton, currentIndex]

end BeamcProofs.Opt.FullPassSound.Fold
