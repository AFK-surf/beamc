import BeamcProofs.Opt.Extracted.LocalInductiveChecks
import BeamcProofs.Opt.Extracted.Dce

namespace BeamcProofs.Opt.Extracted.LocalInductive

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem contains_eq insert_spec new_spec)
open BeamcProofs.Ssa (bind_eq_ok cast_usize)

abbrev Marks := opt.util.BitSet
abbrev Stack := opt.util.Stack U32

/-- A successor scan only adds marks. Newly marked blocks remain on the
stack until the outer traversal visits them. -/
structure Growth (before after : Marks) (prior next : Stack) : Prop where
  bounded : next.len.val ≤ next.items.val.length
  marked : ∀ i, bmem before i = true → bmem after i = true
  retained : ∀ target ∈ pending prior, target ∈ pending next
  queued : ∀ i, bmem before i = false → bmem after i = true → ∃ target ∈ pending next, target.val = i
  queueMarked : (∀ t ∈ pending prior, bmem before t.val = true) → ∀ t ∈ pending next, bmem after t.val = true

theorem Growth.refl {marks : Marks} {stack : Stack}
    (bounded : stack.len.val ≤ stack.items.val.length) : Growth marks marks stack stack :=
  ⟨bounded, fun _ h => h, fun _ h => h, fun _ clear marked => by simp [clear] at marked, fun h => h⟩

theorem Growth.trans {a b c : Marks} {s t u : Stack}
    (first : Growth a b s t) (second : Growth b c t u) : Growth a c s u := by
  refine ⟨second.bounded, fun i h => second.marked i (first.marked i h),
    fun target h => second.retained target (first.retained target h), ?_,
    fun h => second.queueMarked (first.queueMarked h)⟩
  intro i before after
  cases intermediate : bmem b i with
  | false => exact second.queued i intermediate after
  | true =>
    obtain ⟨target, retained, eq⟩ := first.queued i before intermediate
    exact ⟨target, second.retained target retained, eq⟩

theorem enqueue {marks result : Marks} {stack next : Stack} {target : U32}
    (bounded : stack.len.val ≤ stack.items.val.length)
    (run : (do
      let i ← lift (UScalar.cast .Usize target)
      let (added, updated) ← opt.util.BitSet.insert marks i
      let pushed ← if added then opt.util.Stack.push core.marker.CopyU32 stack target else ok stack
      ok (updated, pushed)) = ok (result, next)) :
    Growth marks result stack next ∧ bmem result target.val = true := by
  obtain ⟨updated, update, effects⟩ := insert_spec marks (UScalar.cast .Usize target)
  simp only [lift, bind_ok, update] at run
  obtain ⟨pushed, pushedBy, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  have marked (i : Nat) : bmem result i = (bmem marks i || decide (i = target.val)) := by
    simpa only [cast_usize] using effects i
  have persists (i : Nat) (was : bmem marks i = true) : bmem result i = true := by simp [marked, was]
  have new : bmem result target.val = true := by simp [marked]
  have atTarget (i : Nat) (missing : bmem marks i = false) (found : bmem result i = true) : i = target.val := by
    simpa [marked i, missing] using found
  refine ⟨?_, new⟩
  split at pushedBy
  · obtain ⟨bounded, pushedEq⟩ := stack_push_pending bounded pushedBy
    refine ⟨bounded, persists, ?_, ?_, ?_⟩
    · intro t old
      simp [pushedEq, old]
    · intro i was found
      exact ⟨target, by simp [pushedEq], (atTarget i was found).symm⟩
    · intro prior t found
      rw [pushedEq, List.mem_append] at found
      rcases found with old | added
      · exact persists t.val (prior t old)
      · obtain rfl := List.mem_singleton.mp added
        exact new
  · rename_i unchanged
    cases Result.ok_injective pushedBy
    refine ⟨bounded, persists, fun _ h => h, ?_, fun prior t h => persists t.val (prior t h)⟩
    intro i was found
    have eq := atTarget i was found
    subst i
    have impossible : !bmem marks (UScalar.cast .Usize target).val = true := by simp [was]
    exact False.elim (unchanged impossible)

end BeamcProofs.Opt.Extracted.LocalInductive
