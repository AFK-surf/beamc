import BeamcProofs.Opt.Extracted.SroaProjection

namespace BeamcProofs.Opt.Extracted.SroaPhis

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok deref_val push_ok sidx_ok)
open Specret (Values)

private theorem slice_at {s : Slice ssa.ValId} {i : Usize} {value : ssa.ValId}
    (read : Slice.index_usize s i = ok value) : s.val[i.val]? = some value := by
  obtain ⟨inside, rfl⟩ := sidx_ok _ _ _ read
  exact List.getElem?_eq_getElem inside

/-- Replace one position by an ordered vector of scalar arguments. -/
def spliceList (l : List α) (k : Nat) (values : List α) : List α :=
  l.take k ++ values ++ l.drop (k + 1)

private theorem append_elements {el : Slice ssa.ValId} {before after : Values}
    (run : opt.sroa.splice_loop0_loop0 el before 0#usize = ok after) :
    after.val = before.val ++ el.val := by
  unfold opt.sroa.splice_loop0_loop0 at run
  refine loop_partial _ (fun (out, i) => i.val ≤ el.val.length ∧ out.val = before.val ++ el.val.take i.val)
    (fun out => out.val = before.val ++ el.val) ?_ _ ⟨Nat.zero_le _, by simp⟩ _ run
  rintro ⟨out, i⟩ ⟨bounded, prefixEq⟩
  constructor
  · intro result stop
    simp only [opt.sroa.splice_loop0_loop0.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i finish
      cases Result.ok_injective stop
      have complete : i.val = el.val.length := le_antisymm bounded (by simpa using finish)
      simpa [complete] using prefixEq
  · rintro ⟨result, j⟩ step
    simp only [opt.sroa.splice_loop0_loop0.body] at step
    split at step
    · obtain ⟨value, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp (slice_at read)
      have succ := add1_ok _ _ advanced
      refine ⟨by omega, ?_⟩
      rw [push_ok _ _ _ pushed, prefixEq, succ, List.take_succ_eq_append_getElem inside, eq, List.append_assoc]
    · cases Result.ok_injective step

private def remaining (args : List α) (k : Nat) (el : List α) (cursor : Nat) : List α :=
  if cursor ≤ k then spliceList (args.drop cursor) (k - cursor) el else args.drop cursor

private theorem remaining_selected {args : List α} {k : Nat} {el : List α} :
    remaining args k el k = el ++ remaining args k el (k + 1) := by
  simp only [remaining, Nat.le_refl, ite_true, Nat.sub_self, spliceList, List.take_zero, List.nil_append,
    Nat.not_succ_le_self, ite_false, List.drop_drop]

private theorem remaining_retained {args : List α} {k i : Nat} {el : List α}
    (inside : i < args.length) (other : i ≠ k) :
    remaining args k el i = args[i] :: remaining args k el (i + 1) := by
  by_cases before : i < k
  · have before' : i + 1 ≤ k := by omega
    have atMost : i ≤ k := by omega
    have offset : k - i = (k - (i + 1)) + 1 := by omega
    simp only [remaining, atMost, before', ite_true, spliceList]
    rw [offset, List.drop_eq_getElem_cons inside]
    rfl
  · have past : ¬ i ≤ k := by omega
    have past' : ¬ i + 1 ≤ k := by omega
    simp only [remaining, past, past', ite_false]
    exact List.drop_eq_getElem_cons inside

theorem splice_arguments {args el : Slice ssa.ValId} {k : Usize} {result : Values}
    (inside : k.val < args.val.length) (run : opt.sroa.splice args k el = ok result) :
    result.val = spliceList args.val k.val el.val := by
  unfold opt.sroa.splice at run
  obtain ⟨capacity, _, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold opt.sroa.splice_loop0 at run
  refine loop_partial _ (fun (out, i) => out.val ++ remaining args.val k.val el.val i.val =
    spliceList args.val k.val el.val)
    (fun out => out.val = spliceList args.val k.val el.val) ?_ _ ?_ _ run
  · rintro ⟨out, i⟩ prefixEq
    constructor
    · intro final stop
      simp only [opt.sroa.splice_loop0.body] at stop
      split at stop
      · split at stop <;> simp [bind_eq_ok] at stop
      · rename_i finish
        cases Result.ok_injective stop
        have beyond : args.val.length ≤ i.val := by simpa using finish
        have past : ¬ i.val ≤ k.val := by omega
        simpa [remaining, past, List.drop_eq_nil_of_le beyond] using prefixEq
    · rintro ⟨after, j⟩ step
      simp only [opt.sroa.splice_loop0.body] at step
      split at step
      · rename_i within
        have valid : i.val < args.val.length := by simpa using within
        split at step
        · rename_i selected
          subst i
          obtain ⟨_, appended, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
          change after.val ++ remaining args.val k.val el.val j.val = _
          rw [append_elements appended, add1_ok _ _ advanced, List.append_assoc, ← remaining_selected]
          exact prefixEq
        · rename_i other
          obtain ⟨value, read, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
          have unequal : i.val ≠ k.val := fun eq => other (UScalar.eq_of_val_eq eq)
          have eq := (List.getElem?_eq_some_iff.mp (slice_at read)).2
          change after.val ++ remaining args.val k.val el.val j.val = _
          rw [push_ok _ _ _ pushed, add1_ok _ _ advanced, List.append_assoc]
          change out.val ++ (value :: remaining args.val k.val el.val (i.val + 1)) = _
          rw [← eq, ← remaining_retained valid unequal]
          exact prefixEq
      · cases Result.ok_injective step
  · have empty : (alloc.vec.Vec.with_capacity ssa.ValId capacity).val = [] := rfl
    simp [remaining, empty]

theorem splice_parameters {old fresh out : Values} {capacity k : Usize}
    (checked : old.len + fresh.len = ok capacity) (inside : k.val < old.val.length)
    (run : opt.sroa.sroa_phis_loop0_loop2 k fresh old
      (alloc.vec.Vec.with_capacity ssa.ValId capacity) 0#usize = ok out) :
    out.val = spliceList old.val k.val fresh.val := by
  have valid : k.val < old.deref.val.length := by simpa only [deref_val] using inside
  have spliced : opt.sroa.splice old.deref k fresh.deref = ok out := by
    have slice (v : Values) : v.deref = v.slice := (Slice.eq_iff _ _).mpr (deref_val v)
    rw [slice old, slice fresh]
    unfold opt.sroa.splice
    change (do
      let c ← old.len + fresh.len
      opt.sroa.sroa_phis_loop0_loop2 k fresh old (alloc.vec.Vec.with_capacity ssa.ValId c) 0#usize) = _
    exact (congrArg (fun size => Std.bind size fun c =>
      opt.sroa.sroa_phis_loop0_loop2 k fresh old (alloc.vec.Vec.with_capacity ssa.ValId c) 0#usize)
      checked).trans ((bind_ok _ _).trans run)
  simpa only [deref_val] using splice_arguments valid spliced

end BeamcProofs.Opt.Extracted.SroaPhis
