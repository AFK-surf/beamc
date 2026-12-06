import BeamcProofs.Mach.SelectCfg

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok)

private theorem cloneAlu (op : mach.AluOp) : mach.AluOp.Insts.CoreCloneClone.clone op = ok op := by
  cases op <;> rfl

private theorem cloneShift (op : mach.ShiftOp) : mach.ShiftOp.Insts.CoreCloneClone.clone op = ok op := by
  cases op <;> rfl

private theorem cloneCond (op : mach.Cond) : mach.Cond.Insts.CoreCloneClone.clone op = ok op := by
  cases op <;> rfl

private theorem cloneSymbol (op : mach.RtSym) : mach.RtSym.Insts.CoreCloneClone.clone op = ok op := by
  cases op <;> rfl

private theorem cloneReference (op : mach.SymRef) : mach.SymRef.Insts.CoreCloneClone.clone op = ok op := by
  cases op <;> rfl

private theorem cloneFloatBin (op : mach.FloatBin) : mach.FloatBin.Insts.CoreCloneClone.clone op = ok op := by
  cases op <;> rfl

private theorem cloneOp (op : mach.MachOp) : mach.MachOp.Insts.CoreCloneClone.clone op = ok op := by
  cases op <;> simp [mach.MachOp.Insts.CoreCloneClone.clone, cloneAlu, cloneShift, cloneCond,
    cloneSymbol, cloneReference, cloneFloatBin, bind_ok, lift]

private theorem mergeIndexNext {i next : Usize} (advance : i + 1#usize = ok next) :
    next.val = i.val + 1 := by
  have arithmetic := UScalar.add_equiv i 1#usize
  rw [advance] at arithmetic
  simpa using arithmetic.2.1

private theorem merge_copy_loop
    {input initial out : alloc.vec.Vec mach.MachOp} {start stop : Usize}
    (hstart : start.val ≤ stop.val) (hstop : stop.val ≤ input.val.length)
    (run : mach.merge_function_ops_loop0 stop input initial start = ok out) :
    out.val = initial.val ++ (input.val.take stop.val).drop start.val := by
  let body := fun st : alloc.vec.Vec mach.MachOp × Usize =>
    mach.merge_function_ops_loop0.body stop input st.1 st.2
  let I := fun st : alloc.vec.Vec mach.MachOp × Usize =>
    start.val ≤ st.2.val ∧ st.2.val ≤ stop.val ∧
      st.1.val = initial.val ++ (input.val.take st.2.val).drop start.val
  let Q := fun v : alloc.vec.Vec mach.MachOp =>
    v.val = initial.val ++ (input.val.take stop.val).drop start.val
  have initialI : I (initial, start) := by
    refine ⟨Nat.le_refl _, hstart, ?_⟩
    simp
  refine loop_success body I Q ?_ ?_ (initial, start) out initialI run
  · rintro ⟨v, i⟩ ⟨next, j⟩ ⟨lower, upper, rows⟩ step
    dsimp only at lower upper rows ⊢
    simp only [body, mach.merge_function_ops_loop0.body] at step
    split at step
    · rename_i inside
      obtain ⟨op, read, step⟩ := (bind_eq_ok _ _ _).mp step
      rw [cloneOp, bind_ok] at step
      obtain ⟨appended, push, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨idx, advance, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      obtain ⟨bound, opAt⟩ := vidx_ok _ _ _ read
      have inc := mergeIndexNext advance
      refine ⟨by change start.val ≤ j.val; omega, by scalar_tac, ?_⟩
      have drop : start.val ≤ (input.val.take i.val).length := by
        rw [List.length_take]
        exact Nat.le_min.mpr ⟨lower, hstart.trans hstop⟩
      simp only [List.take_succ_eq_append_getElem bound, List.drop_append_of_le_length drop,
        inc, List.append_assoc, ← opAt, push_ok _ _ _ push, rows]
    · cases Result.ok_injective step
  · rintro ⟨v, i⟩ next ⟨_, upper, rows⟩ step
    simp only [body, mach.merge_function_ops_loop0.body] at step
    split at step
    · obtain ⟨op, _, step⟩ := (bind_eq_ok _ _ _).mp step
      rw [cloneOp, bind_ok] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i atEnd
      cases Result.ok_injective step
      have idx : i.val = stop.val := by scalar_tac
      exact rows.trans (by rw [idx])

private theorem merge_cold_loop
    {input initial out : alloc.vec.Vec mach.MachOp}
    (run : mach.merge_function_ops_loop3 input initial 0#usize = ok out) :
    out.val = initial.val ++ input.val := by
  let body := fun st : alloc.vec.Vec mach.MachOp × alloc.vec.Vec mach.MachOp × Usize =>
    mach.merge_function_ops_loop3.body st.1 st.2.1 st.2.2
  let I := fun st : alloc.vec.Vec mach.MachOp × alloc.vec.Vec mach.MachOp × Usize =>
    st.1.val.length = input.val.length ∧
      (∀ j : Nat, st.2.2.val ≤ j → st.1.val[j]? = input.val[j]?) ∧
      st.2.1.val = initial.val ++ input.val.take st.2.2.val
  let Q := fun v : alloc.vec.Vec mach.MachOp => v.val = initial.val ++ input.val
  have initialI : I (input, initial, 0#usize) := ⟨rfl, fun _ _ => rfl, by simp⟩
  refine loop_success body I Q ?_ ?_ (input, initial, 0#usize) out initialI run
  · rintro ⟨cold, v, i⟩ ⟨cold', v', i'⟩ ⟨size, unchanged, rows⟩ step
    dsimp only at size unchanged rows ⊢
    simp only [body, mach.merge_function_ops_loop3.body] at step
    split at step
    · rename_i inside
      have valid : i.val < cold.val.length := inside
      obtain ⟨⟨op, set⟩, get, step⟩ := (bind_eq_ok _ _ _).mp step
      rw [alloc.vec.Vec.index_mut_slice_index] at get
      have spec := alloc.vec.Vec.index_mut_usize_spec cold i valid
      rw [get] at spec
      obtain ⟨opAt, setAt⟩ := (WP.spec_ok _).mp spec
      simp only [core.mem.replace] at step
      obtain ⟨next, push, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨idx, advance, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      subst set
      have advance := mergeIndexNext advance
      have original : i.val < input.val.length := by omega
      have same := unchanged i.val (Nat.le_refl _)
      rw [List.getElem?_eq_getElem valid, List.getElem?_eq_getElem original, ← opAt] at same
      refine ⟨by simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using size, ?_, ?_⟩
      · intro j after
        change i'.val ≤ j at after
        simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : i.val ≠ j)]
        exact unchanged j (by omega)
      · rw [advance, List.take_succ_eq_append_getElem original, ← Option.some.inj same,
          push_ok _ _ _ push, rows, List.append_assoc]
    · cases Result.ok_injective step
  · rintro ⟨cold, v, i⟩ next ⟨size, _, rows⟩ step
    simp only [body, mach.merge_function_ops_loop3.body] at step
    split at step
    · obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [core.mem.replace] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i atEnd
      cases Result.ok_injective step
      have bound : input.val.length ≤ i.val := by scalar_tac
      simpa only [List.take_of_length_le bound] using rows

/-- The selector drops the stack-growth check only for a small frame whose
    hot and cold streams have no non-tail BEAM calls. -/
def omitStackGrowth (frame : U32) (hot cold : alloc.vec.Vec mach.MachOp) : Result Bool := do
  if frame ≤ abi_names.native_thunk.LEAF_MAX_FRAME_NO_GROW then
    let hasCall ← mach.has_nontail_beam_call hot.deref
    if hasCall then ok false
    else
      let coldCall ← mach.has_nontail_beam_call cold.deref
      ok (!coldCall)
  else ok false

/-- The actual merge either appends the cold stream or removes exactly the
    five hot and three cold stack-growth instructions. -/
theorem merge_function_ops_rows
    {frame : U32} {start : Usize} {hot cold out : alloc.vec.Vec mach.MachOp}
    (hotSize : start.val + 5 ≤ hot.val.length) (coldSize : 3 ≤ cold.val.length)
    (run : mach.merge_function_ops frame start hot cold = ok out) :
    ∃ trim, omitStackGrowth frame hot cold = ok trim ∧
      out.val = if trim then hot.val.take start.val ++ hot.val.drop (start.val + 5) ++ cold.val.drop 3
        else hot.val ++ cold.val := by
  unfold mach.merge_function_ops at run
  obtain ⟨trim, test, run⟩ := (bind_eq_ok _ _ _).mp run
  refine ⟨trim, test, ?_⟩
  cases trim
  · simp only [Bool.false_eq_true, ite_false] at run ⊢
    exact merge_cold_loop run
  · simp only [ite_true] at run ⊢
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨prefixOps, p, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨next, advance, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨hotOps, h, c⟩ := (bind_eq_ok _ _ _).mp run
    have inc := UScalar.add_equiv start 5#usize
    rw [advance] at inc
    have nextVal : next.val = start.val + 5 := by simpa using inc.2.1
    have preRows := merge_copy_loop (start := 0#usize) (by scalar_tac) (by omega) p
    change mach.merge_function_ops_loop0 hot.len hot prefixOps next = ok hotOps at h
    have hotRows := merge_copy_loop (by rw [nextVal]; exact hotSize) (by rfl) h
    change mach.merge_function_ops_loop0 cold.len cold hotOps 3#usize = ok out at c
    have coldRows := merge_copy_loop (by simpa using coldSize) (by rfl) c
    rw [coldRows, hotRows, preRows, nextVal]
    simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]

end BeamcProofs.Mach.SelectRefinement
