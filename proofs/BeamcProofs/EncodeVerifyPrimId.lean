/-
The encode validator's primitive descriptor ids (Front B, E3-In / `X86EnvOk`): when `check_prim`
accepts the id field of a `PrimDesc` site of function `fi` for its local descriptor `local`, the id
is the global row `PrimTable::patch` writes for that descriptor, `ids[starts[fi] + local]` of the
witness table (so every site of one `(fi, local)` has the same id, a per-function constant).
-/
import BeamcCore.Verify.Funs
import BeamcProofs.Ssa.VerifyCommon

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.EncodeVerify.PrimId

open BeamcCore.Verify BeamcCore.Mach
open BeamcProofs.Ssa (bind_eq_ok)

/-- `PrimTable::local_id`: the row at `starts[fi] + local`, inside function `fi`'s rows. -/
theorem local_id_spec {prims : encode.prim_table.PrimTable} {fi : Std.Usize} {l : Std.U32}
    {x : Std.U32} (h : prims.local_id fi l = ok (some x)) :
    ∃ s0 : Std.Usize, prims.starts.val[fi.val]? = some s0 ∧
      prims.ids.val[s0.val + l.val]? = some x := by
  unfold encode.prim_table.PrimTable.local_id at h
  simp only [lift, bind_ok] at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · exact absurd h (by simp)
  rename_i hlt
  obtain ⟨s0, hs0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨k, hk, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨s1, hs1, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · exact absurd h (by simp)
  split at h
  · exact absurd h (by simp)
  obtain ⟨i6, hi6, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective h
  have vk : k.val = s0.val + l.val := by
    have := UScalar.add_equiv s0 (UScalar.cast .Usize l)
    rw [hk] at this; simp at this; omega
  obtain ⟨h0, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hs0
  obtain ⟨h6, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi6
  refine ⟨_, List.getElem?_eq_getElem h0, ?_⟩
  rw [← vk]
  exact List.getElem?_eq_getElem h6

/-- **`check_prim` pins the id**: an accepted site id is the table's id of its local descriptor. -/
theorem check_prim_id {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {l id : Std.U32}
    (h : encode.verify.check_prim prog out prims w fi l id = ok (.Ok (), w')) :
    ∃ s0 : Std.Usize, prims.starts.val[fi.val]? = some s0 ∧
      prims.ids.val[s0.val + l.val]? = some id := by
  unfold encode.verify.check_prim at h
  simp only [lift, bind_ok] at h
  obtain ⟨f, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none => obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  | some want =>
    simp only at h
    split at h
    · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
    rename_i hne
    have hid : id = want := UScalar.eq_of_val_eq (by simpa using hne)
    subst hid
    exact local_id_spec ho

/-- **`check_prim` bounds the local index**: accepting, `l` indexes function `fi`'s descriptors. -/
theorem check_prim_range {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {l id : Std.U32}
    (h : encode.verify.check_prim prog out prims w fi l id = ok (.Ok (), w')) :
    ∃ hi : fi.val < prog.functions.val.length,
      l.val < (prog.functions.val[fi.val]).prims.val.length := by
  unfold encode.verify.check_prim at h
  simp only [lift, bind_ok] at h
  obtain ⟨f, hf, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hi, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hf
  refine ⟨hi, ?_⟩
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  rename_i hlt
  have hc : (UScalar.cast .Usize l).val = l.val := BeamcProofs.Ssa.cast_usize _
  have h2 : ¬ ((UScalar.cast .Usize l).val ≥
      (alloc.vec.Vec.len (prog.functions.val[fi.val]).prims).val) := hlt
  simp only [alloc.vec.Vec.len_val, ge_iff_le, not_le] at h2
  have h3 : (prog.functions.val[fi.val]).prims.length =
      (prog.functions.val[fi.val]).prims.val.length := rfl
  omega

/-! ## `.text` fits in 32 bits -/

/-- **`walk_bases` bounds `.text`**: accepting, `.text` has at most `u32::MAX` bytes. -/
theorem walk_bases_text {out : encode.CompiledProgram} {v : Std.U32 × Std.Usize × Std.U32}
    (h : encode.verify.walk_bases out = ok (.Ok v)) : out.text.val.length ≤ U32.max := by
  unfold encode.verify.walk_bases at h
  simp only [lift, bind_ok] at h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; exact absurd (Result.ok_injective h) (by simp)
  rename_i hle
  have h1 : ¬ ((alloc.vec.Vec.len out.text).val > (UScalar.cast .Usize core.num.U32.MAX).val) := hle
  have hc : (UScalar.cast .Usize core.num.U32.MAX).val = core.num.U32.MAX.val :=
    BeamcProofs.Ssa.cast_usize _
  have h5 : core.num.U32.MAX.val ≤ U32.max := by
    have := UScalar.hBounds core.num.U32.MAX
    rw [UScalarTy.U32_numBits_eq] at this; rw [U32.max_eq]; omega
  have h4 : (alloc.vec.Vec.len out.text).val = out.text.val.length := by simp
  omega

end BeamcProofs.EncodeVerify.PrimId
