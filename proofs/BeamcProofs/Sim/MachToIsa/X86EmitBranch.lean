/- Label and branch bookkeeping in the extracted x86-64 encoder. -/
import BeamcProofs.Sim.MachToIsa.X86EmitOp
import BeamcProofs.Sim.MachToIsa.X86Forward

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86

private theorem offset_cast (p : Std.Usize) (h : p.val ≤ U32.max) :
    (UScalar.cast .U32 p).val = p.val := by
  rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt]
  rw [u32_max_eq] at h
  exact Nat.lt_succ_of_le h

theorem x86_emit_op_label (e : Em) (st : encode.x86_64.OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb l : Std.U32) (hop : ops.val[i.val]? = some (.Label l))
    (hl : l.val < st.labels.val.length) (h : e.buf.val.length ≤ U32.max) :
    ∃ p, p.val = e.buf.val.length ∧ encode.x86_64.emit_op e st ops i pb = ok (1#usize, e,
      { st with labels := st.labels.set (UScalar.cast .Usize l) p }) := by
  let li := UScalar.cast .Usize l
  have hi : li.val < st.labels.val.length := by simpa only [li, U32.cast_Usize_val_eq] using hl
  have hlt : li < st.labels.len := hi
  let old := st.labels.val[li.val]'hi
  have hidx : alloc.vec.Vec.index_usize st.labels li = ok old :=
    slice_index_ok' st.labels.slice li old (List.getElem?_eq_getElem hi)
  have hmut : alloc.vec.Vec.index_mut_usize st.labels li = ok (old, st.labels.set li) := by
    unfold alloc.vec.Vec.index_mut_usize
    exact (congrArg (fun res : Result Std.U32 => res >>= fun x => ok (x, st.labels.set li))
      hidx).trans (bind_ok old _)
  refine ⟨UScalar.cast .U32 e.buf.len, offset_cast e.buf.len h, ?_⟩
  dsimp only [li] at hlt hmut
  unfold encode.x86_64.emit_op
  simp only [slice_index_ok' ops i (.Label l) hop, bind_ok, lift,
    hlt, ite_true, alloc.vec.Vec.index_mut_slice_index, hmut]
  rfl

def x86BranchBytes (cc : Option mach.Cond) (d : BitVec 32) : List Std.U8 :=
  (x86BranchOpcode cc).map (fun v => ⟨v⟩) ++ le32 d

theorem x86_emit_op_branch (e : Em) (st : encode.x86_64.OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb l : Std.U32) (cc : Option mach.Cond)
    (hop : ops.val[i.val]? = some (localBranchOp cc l)) (h : e.buf.val.length + 6 ≤ U32.max)
    (hp : st.fix_pos.val.length + 1 ≤ U32.max) (hl : st.fix_label.val.length + 1 ≤ U32.max) :
    ∃ e' st' p, encode.x86_64.emit_op e st ops i pb = ok (1#usize, e', st') ∧
      e'.buf.val = e.buf.val ++ x86BranchBytes cc 0 ∧
      p.val = e.buf.val.length + (x86BranchOpcode cc).length ∧
      st'.fix_pos.val = st.fix_pos.val ++ [p] ∧ st'.fix_label.val = st.fix_label.val ++ [l] ∧
      st'.labels = st.labels ∧ st'.sp_pcs = st.sp_pcs ∧ st'.relocs = st.relocs ∧
      st'.func_fixups = st.func_fixups ∧ st'.sym_fixups = st.sym_fixups ∧ st'.bad = st.bad := by
  obtain ⟨p, e', he, vp, hb⟩ : ∃ p e', (match cc with
      | none => encode.x86_64.X86Emitter.jmp32 e
      | some c => encode.x86_64.X86Emitter.jcc32 e c) = ok (p, e') ∧
    p.val = e.buf.val.length + (x86BranchOpcode cc).length ∧ e'.buf.val = e.buf.val ++ x86BranchBytes cc 0 := by
    cases cc with
    | none =>
      obtain ⟨p, e', he, hp, hb, _⟩ := jmp32_spec e (by omega)
      exact ⟨p, e', he, hp, hb⟩
    | some c =>
      obtain ⟨p, e', he, hp, hb, _⟩ := jcc32_spec e c h
      exact ⟨p, e', he, hp, hb⟩
  let pos := UScalar.cast .U32 p
  have hn : (x86BranchOpcode cc).length ≤ 2 := by cases cc <;> simp [x86BranchOpcode]
  have vp' : pos.val = p.val := offset_cast p (by omega)
  let st' : encode.x86_64.OpsState :=
    { st with
      fix_pos := alloc.vec.Vec.from (st.fix_pos.val ++ [pos]) (vec_len_ok _ (by simpa using hp))
      fix_label := alloc.vec.Vec.from (st.fix_label.val ++ [l]) (vec_len_ok _ (by simpa using hl)) }
  refine ⟨e', st', pos, ?_, hb, vp'.trans vp, by simp [st'], by simp [st'],
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold encode.x86_64.emit_op
  rw [slice_index_ok' ops i _ hop, bind_ok]
  cases cc <;> simp only [localBranchOp, st'] at he ⊢ <;>
    simp only [he, bind_ok, lift, push_ok _ _ hp, push_ok _ _ hl, pos] <;> rfl

end BeamcProofs.Sim
