import BeamcProofs.Opt.EscapeCommon

namespace BeamcProofs.Opt.Extracted.LiftCompaction

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Ssa (add1_ok bind_eq_ok loop_ind push_ok)

private abbrev Instructions := alloc.vec.Vec ssa.SsaInstr

private theorem carry_step (instrs : List ssa.SsaInstr) (next : ssa.SsaInstr)
    (i : Nat) (inside : i < instrs.length) :
    (instrs.set i next).take (i + 1) ++ [instrs[i]] ++ (instrs.set i next).drop (i + 1) =
      instrs.take i ++ [next] ++ instrs.drop i := by
  have newInside : i < (instrs.set i next).length := by simpa using inside
  rw [List.take_succ_eq_append_getElem newInside, List.take_set_of_le (Nat.le_refl i),
    List.getElem_set_self, List.drop_set_of_lt (Nat.lt_succ_self i),
    List.drop_eq_getElem_cons inside]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem prepend_loop {original remaining : Instructions} {tail : ssa.SsaInstr}
    (run : ssa.verify.prepend_reduction_check_loop original (.RedsCheck 1#u32) 0#usize =
      ok (remaining, tail)) :
    remaining.val ++ [tail] = .RedsCheck 1#u32 :: original.val := by
  unfold ssa.verify.prepend_reduction_check_loop at run
  refine loop_ind _ (fun (state : Instructions × ssa.SsaInstr × Usize) =>
      original.val.length - state.2.2.val)
    (fun (items, next, i) => items.val.length = original.val.length ∧
      i.val ≤ original.val.length ∧
      items.val.take i.val ++ [next] ++ items.val.drop i.val = .RedsCheck 1#u32 :: original.val)
    (fun result => result.1.val ++ [result.2] = .RedsCheck 1#u32 :: original.val)
    ?_ _ _ (by simp) run
  rintro ⟨items, next, i⟩ ⟨size, bounded, carried⟩
  constructor
  · intro result step
    simp only [ssa.verify.prepend_reduction_check_loop.body] at step
    split at step
    · simp [bind_eq_ok] at step
    · rename_i atEnd
      have done : items.val.length ≤ i.val := by simpa using atEnd
      have pos : i.val = items.val.length := by omega
      have same : (items, next) = result := by simpa using step
      subst result
      simpa only [pos, List.take_length, List.drop_length, List.append_nil] using carried
  · intro result step
    simp only [ssa.verify.prepend_reduction_check_loop.body] at step
    split at step
    · obtain ⟨⟨old, put⟩, indexed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, rfl, rfl⟩ := vidx_mut_ok _ _ _ _ indexed
      change Std.bind (i + 1#usize)
        (fun i' => ok (cont (items.set i next, items.val[i.val], i'))) = _ at step
      obtain ⟨i', advanced, step⟩ := (bind_eq_ok _ _ _).mp step
      have same : (items.set i next, items.val[i.val], i') = result := by simpa using step
      subst result
      have successor := add1_ok _ _ advanced
      have within : i.val < original.val.length := size ▸ inside
      constructor
      · refine ⟨by rwa [alloc.vec.Vec.set_val_eq, List.length_set], by omega, ?_⟩
        rw [alloc.vec.Vec.set_val_eq, successor, carry_step _ _ _ inside]
        exact carried
      · change original.val.length - i'.val < original.val.length - i.val
        rw [successor]
        omega
    · simp at step

/-- Inserting the missing loop-header check preserves every original
instruction in order, following exactly one new reduction check. -/
theorem prepend_reduction_check_spec {instrs out : Instructions}
    (run : ssa.verify.prepend_reduction_check instrs = ok out) :
    out.val = .RedsCheck 1#u32 :: instrs.val := by
  unfold ssa.verify.prepend_reduction_check at run
  obtain ⟨⟨remaining, tail⟩, rotated, pushed⟩ := (bind_eq_ok _ _ _).mp run
  exact (push_ok remaining tail out pushed).trans (prepend_loop rotated)

/-- A block marked by the production DFS pass retains its existing leading
check, or gains a cost-one check ahead of all its original instructions. -/
theorem mark_loop_header_spec {instrs out : Instructions}
    (run : ssa.verify.mark_loop_header instrs true = ok out) :
    out.val = match instrs.val with
      | .RedsCheck cost :: rest => .RedsCheck cost :: rest
      | original => .RedsCheck 1#u32 :: original := by
  unfold ssa.verify.mark_loop_header at run
  cases contents : instrs.val with
  | nil =>
    have empty : alloc.vec.Vec.is_empty instrs = ok true := by
      simp [alloc.vec.Vec.is_empty, contents]
    simp only [empty, bind_ok, ite_true, Bool.false_eq_true, ite_false] at run
    simpa only [contents] using prepend_reduction_check_spec run
  | cons first rest =>
    have nonempty : alloc.vec.Vec.is_empty instrs = ok false := by
      simp [alloc.vec.Vec.is_empty, contents]
    have indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr)
        instrs 0#usize = ok first := by
      rw [alloc.vec.Vec.index_slice_index]
      simp [alloc.vec.Vec.index_usize, contents]
    simp only [nonempty, bind_ok, Bool.false_eq_true, ite_false, indexed, ite_true] at run
    cases first
    case RedsCheck cost =>
      have same : instrs = out := by simpa using run
      exact same ▸ contents
    all_goals
      have prepended : out.val = .RedsCheck 1#u32 :: instrs.val :=
        prepend_reduction_check_spec (by simpa using run)
      simpa only [contents] using prepended

/-- The production core rejects missing entries before visiting any edge. -/
theorem compact_empty :
    ssa.verify.compact_and_mark_loops_core (alloc.vec.Vec.new ssa.SsaBlock) =
      ok (.Err .EmptyFunction) := by
  simp [ssa.verify.compact_and_mark_loops_core]

end BeamcProofs.Opt.Extracted.LiftCompaction
