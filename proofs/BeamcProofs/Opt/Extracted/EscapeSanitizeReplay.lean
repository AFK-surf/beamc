import BeamcProofs.Opt.Extracted.EscapeSanitizeRows

namespace BeamcProofs.Opt.Extracted.EscapeFlags

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open Specret (Functions)
open BeamcProofs.Ssa (spec_iff_ok)

private theorem read_at {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (read : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  change (match v.val[i.val]? with | none => fail .arrayOutOfBounds | some a => ok a) = ok x
  rw [read]

private theorem next_index {α : Type} {v : alloc.vec.Vec α} {i : Usize} (inside : i < v.len) :
    ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  have below : i.val < v.val.length := by simpa using inside
  simpa using (spec_iff_ok _ _).1
    (Usize.add_spec (x := i) (y := 1#usize) (by have := v.property; simp; omega))

private theorem replay_block {f : ssa.SsaFunction} {fi : Usize} {fx : opt.facts.Facts}
    {index : ClaimIndex} {live : Slice Bool} {defs : Definitions} {b : Usize} {row : ssa.SsaBlock}
    (checked : CheckedBlock f fi fx index live defs b) (read : f.blocks.val[b.val]? = some row) (i : Usize) :
    opt.escape.sanitize_function_flags_loop0_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types
      f.ret_types f.blocks f.val_types fi fx index live 0#u32 defs b i = ok (f.blocks, 0#u32) := by
  let step := opt.escape.sanitize_function_flags_loop0_loop0.body f.id f.mod_atom f.fun_atom
    f.arity f.conv f.param_types f.ret_types f.val_types fi fx index live defs b f.blocks 0#u32 i
  by_cases inside : i < row.instrs.len
  · have below : i.val < row.instrs.val.length := by simpa using inside
    have atInstr := List.getElem?_eq_getElem below
    obtain ⟨j, increment, h⟩ := next_index inside
    have next : step = ok (.cont (f.blocks, 0#u32, j)) := by
      simp only [step, opt.escape.sanitize_function_flags_loop0_loop0.body, read_at read, bind_ok,
        ite_eq_left inside, read_at atInstr, checked i.val row _ read atInstr, Bool.false_eq_true,
        ↓reduceIte]
      simp only [increment, bind_ok]
      rfl
    unfold opt.escape.sanitize_function_flags_loop0_loop0
    rw [loop.eq_1]
    change Std.bind step _ = _
    rw [next, bind_ok]
    exact replay_block checked read j
  · have stop : step = ok (.done (f.blocks, 0#u32)) := by
      simp only [step, opt.escape.sanitize_function_flags_loop0_loop0.body, read_at read, bind_ok,
        ite_eq_right inside]
    unfold opt.escape.sanitize_function_flags_loop0_loop0
    rw [loop.eq_1]
    change Std.bind step _ = _
    rw [stop, bind_ok]
termination_by row.instrs.val.length - i.val
decreasing_by omega

private theorem replay_function_rows {f : ssa.SsaFunction} {fi : Usize} {fx : opt.facts.Facts}
    {index : ClaimIndex} {live : Slice Bool} {defs : Definitions} (checked : CheckedFunction f fi fx index live defs)
    (b : Usize) :
    opt.escape.sanitize_function_flags_loop0 f fi fx index live 0#u32 defs b =
      ok (f.id, f.mod_atom, f.fun_atom, f.arity, f.conv, f.param_types, f.ret_types, f.blocks, f.val_types, 0#u32) := by
  let step := opt.escape.sanitize_function_flags_loop0.body fi fx index live defs f 0#u32 b
  by_cases inside : b < f.blocks.len
  · have below : b.val < f.blocks.val.length := by simpa using inside
    have row := List.getElem?_eq_getElem below
    obtain ⟨j, increment, h⟩ := next_index inside
    have next : step = ok (.cont (f, 0#u32, j)) := by
      simp only [step, opt.escape.sanitize_function_flags_loop0.body, ite_eq_left inside,
        replay_block (checked b) row, bind_ok]
      simp only [increment, bind_ok]
      rfl
    unfold opt.escape.sanitize_function_flags_loop0
    rw [loop.eq_1]
    change Std.bind step _ = _
    rw [next, bind_ok]
    exact replay_function_rows checked j
  · have stop : step = ok (.done (f.id, f.mod_atom, f.fun_atom, f.arity, f.conv, f.param_types,
        f.ret_types, f.blocks, f.val_types, 0#u32)) := by
      simp only [step, opt.escape.sanitize_function_flags_loop0.body, ite_eq_right inside]
    unfold opt.escape.sanitize_function_flags_loop0
    rw [loop.eq_1]
    change Std.bind step _ = _
    rw [stop, bind_ok]
termination_by f.blocks.val.length - b.val
decreasing_by omega

theorem sanitize_function_replays {f : ssa.SsaFunction} {fi : Usize} {fx : opt.facts.Facts}
    {index : ClaimIndex} {live : Slice Bool} {defs : Definitions}
    (defined : opt.cfg.def_sites f = ok defs) (checked : CheckedFunction f fi fx index live defs) :
    opt.escape.sanitize_function_flags f fi fx index live = ok (0#u32, f) := by
  unfold opt.escape.sanitize_function_flags
  rw [defined, bind_ok, replay_function_rows checked, bind_ok]
  rfl

theorem sanitize_table_replays {fx : opt.facts.Facts} {live : alloc.vec.Vec Bool} {index : ClaimIndex}
    {functions : Functions}
    (checked : ∀ fi f, functions.val[fi.val]? = some f →
      ∃ defs, opt.cfg.def_sites f = ok defs ∧ CheckedFunction f fi fx index live.deref defs) (fi : Usize) :
    opt.escape.sanitize_flags_loop functions fx live index 0#u32 fi = ok (functions, 0#u32) := by
  let step := opt.escape.sanitize_flags_loop.body fx live index functions 0#u32 fi
  by_cases inside : fi < functions.len
  · have below : fi.val < functions.val.length := by simpa using inside
    have row := List.getElem?_eq_getElem below
    have accessed :
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) functions fi =
          ok (functions.val[fi.val], functions.set fi) := by
      rw [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize,
        ← alloc.vec.Vec.index_slice_index]
      change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) functions fi)
        _ = _
      rw [read_at row, bind_ok]
    obtain ⟨defs, known, good⟩ := checked fi _ row
    have same : functions.set fi functions.val[fi.val] = functions := by
      apply alloc.vec.Vec.ext
      rw [alloc.vec.Vec.set_val_eq, List.set_getElem_self below]
    obtain ⟨j, increment, h⟩ := next_index inside
    obtain ⟨total, counted, zero⟩ := (spec_iff_ok _ _).1
      (U32.add_spec (x := 0#u32) (y := 0#u32) (by simp))
    have zero' : total = 0#u32 := UScalar.eq_of_val_eq (by simpa using zero)
    rw [zero'] at counted
    have next : step = ok (.cont (functions, 0#u32, j)) := by
      simp only [step, opt.escape.sanitize_flags_loop.body, ite_eq_left inside, accessed, bind_ok]
      change (Std.bind
        (opt.escape.sanitize_function_flags functions.val[fi.val] fi fx index live.deref)
        fun produced => Std.bind (0#u32 + produced.1) fun total =>
          Std.bind (fi + 1#usize) fun next =>
            ok (cont (functions.set fi produced.2, total, next))) = _
      rw [sanitize_function_replays known good, bind_ok]
      change (Std.bind (0#u32 + 0#u32) fun total =>
        Std.bind (fi + 1#usize) fun next =>
          ok (cont (functions.set fi functions.val[fi.val], total, next))) = _
      rw [counted, bind_ok, increment, bind_ok, same]
    unfold opt.escape.sanitize_flags_loop
    rw [loop.eq_1]
    change Std.bind step _ = _
    rw [next, bind_ok]
    exact sanitize_table_replays checked j
  · have stop : step = ok (.done (functions, 0#u32)) := by
      simp only [step, opt.escape.sanitize_flags_loop.body, ite_eq_right inside]
    unfold opt.escape.sanitize_flags_loop
    rw [loop.eq_1]
    change Std.bind step _ = _
    rw [stop, bind_ok]
termination_by functions.val.length - fi.val
decreasing_by omega

end BeamcProofs.Opt.Extracted.EscapeFlags
