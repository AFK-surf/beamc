/- The first encoding pass records labels and emits branch words with zero displacement. -/
import BeamcProofs.Sim.MachToIsa.A64EmitOp

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64

theorem a64_pos (e : encode.aarch64.A64Emitter) (h : e.buf.val.length ≤ U32.max) :
    ∃ p, e.pos = ok p ∧ p.val = e.buf.val.length := by
  refine ⟨_, rfl, ?_⟩
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  rw [u32_max_eq] at h
  exact Nat.lt_succ_of_le h

theorem emit_op_label (e : encode.aarch64.A64Emitter) (st : encode.aarch64.OpsState)
    (ops : Slice mach.MachOp) (i : Std.Usize) (pb l : Std.U32)
    (hop : ops.val[i.val]? = some (.Label l)) (hl : l.val < st.labels.val.length)
    (h : e.buf.val.length ≤ U32.max) :
    ∃ st', encode.aarch64.emit_op e st ops i pb = ok (1#usize, e, st') ∧
      ∃ p : Std.U32, p.val = e.buf.val.length ∧
        st' = { st with labels := alloc.vec.Vec.set st.labels (UScalar.cast .Usize l) p } := by
  let li := UScalar.cast .Usize l
  have hi : li.val < st.labels.val.length := by simpa [li, U32.cast_Usize_val_eq] using hl
  have hlt : li < st.labels.len := hi
  obtain ⟨p, hp, vp⟩ := a64_pos e h
  let old := st.labels.val[li.val]'hi
  have hidx : alloc.vec.Vec.index_usize st.labels li = ok old := by
    exact slice_index_ok' st.labels.slice li old (List.getElem?_eq_getElem hi)
  have hmut : alloc.vec.Vec.index_mut_usize st.labels li =
      ok (old, alloc.vec.Vec.set st.labels li) := by
    unfold alloc.vec.Vec.index_mut_usize
    have hbind := congrArg
      (fun res : Result Std.U32 => res >>= fun x => ok (x, st.labels.set li)) hidx
    exact hbind.trans (bind_ok old _)
  dsimp only [li] at hlt hmut
  refine ⟨_, ?_, p, vp, rfl⟩
  unfold encode.aarch64.emit_op
  simp only [slice_index_ok' ops i (.Label l) hop, bind_ok, hp, lift,
    hlt, ite_true, alloc.vec.Vec.index_mut_slice_index, hmut]
  rfl

/-- Fixed part of a local branch, with the displacement field left zero. -/
def a64Placeholder : Option mach.Cond → BitVec 32
  | none => 0x14000000#32
  | some c => 0x54000000#32 ||| (condBits c).setWidth 32

theorem a64_b0 : ∃ w, encode.aarch64.b 0#i32 = ok w ∧ w.bv = a64Placeholder none := by
  unfold encode.aarch64.b
  simp only [lift, bind_ok]
  exact ⟨_, rfl, by decide⟩

theorem a64_bcond0 (c : mach.Cond) :
    ∃ w, encode.aarch64.b_cond c 0#i32 = ok w ∧ w.bv = a64Placeholder (some c) := by
  unfold encode.aarch64.b_cond
  simp (disch := decide) only [lift, bind_ok, ushl_lit]
  rw [cond_code_spec c, bind_ok]
  exact ⟨_, rfl, rfl⟩

def a64FixKind : Option mach.Cond → Std.U8
  | none => encode.aarch64.FIX_B26
  | some _ => encode.aarch64.FIX_B19

theorem emit_op_branch (e : encode.aarch64.A64Emitter) (st : encode.aarch64.OpsState)
    (ops : Slice mach.MachOp) (i : Std.Usize) (pb l : Std.U32) (c : Option mach.Cond)
    (hop : ops.val[i.val]? = some (localBranchOp c l))
    (he : e.buf.val.length + 4 ≤ U32.max)
    (hp : st.fix_pos.val.length + 1 ≤ U32.max)
    (hl : st.fix_label.val.length + 1 ≤ U32.max)
    (hk : st.fix_kind.val.length + 1 ≤ U32.max) :
    ∃ e' st' p, encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st') ∧
      e'.buf.val = e.buf.val ++ le32 (a64Placeholder c) ∧
      p.val = e.buf.val.length ∧ st'.fix_pos.val = st.fix_pos.val ++ [p] ∧
      st'.fix_label.val = st.fix_label.val ++ [l] ∧
      st'.fix_kind.val = st.fix_kind.val ++ [a64FixKind c] ∧
      st'.labels = st.labels ∧ st'.sp_pcs = st.sp_pcs ∧ st'.relocs = st.relocs ∧
      st'.func_fixups = st.func_fixups ∧ st'.bad = st.bad := by
  obtain ⟨p, hpos, vp⟩ := a64_pos e (by omega)
  obtain ⟨w, hw, vw⟩ : ∃ w, (match c with
      | none => encode.aarch64.b 0#i32
      | some cc => encode.aarch64.b_cond cc 0#i32) = ok w ∧ w.bv = a64Placeholder c := by
    cases c with
    | none => exact a64_b0
    | some cc => exact a64_bcond0 cc
  obtain ⟨e', he', hbytes⟩ := w_spec e w he
  let st' : encode.aarch64.OpsState :=
    { st with
      fix_pos := alloc.vec.Vec.from (st.fix_pos.val ++ [p]) (vec_len_ok _ (by simpa using hp))
      fix_label := alloc.vec.Vec.from (st.fix_label.val ++ [l]) (vec_len_ok _ (by simpa using hl))
      fix_kind := alloc.vec.Vec.from (st.fix_kind.val ++ [a64FixKind c]) (vec_len_ok _ (by simpa using hk)) }
  refine ⟨e', st', p, ?_, by simpa only [vw] using hbytes,
    vp, by simp [st'], by simp [st'], by simp [st'], rfl, rfl, rfl, rfl, rfl⟩
  unfold encode.aarch64.emit_op
  rw [slice_index_ok' ops i _ hop, bind_ok]
  cases c <;> simp only [st', localBranchOp, a64FixKind] at hw ⊢ <;>
    simp only [hpos, bind_ok, push_ok _ _ hp, push_ok _ _ hl, push_ok _ _ hk, hw, he']

end BeamcProofs.Sim
