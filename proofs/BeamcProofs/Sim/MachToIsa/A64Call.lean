/-
AArch64 call ops (V1.5): the words `encode.aarch64.emit_op` appends for `MachOp::CallFunc`,
`CallInd` and `TailJmpFunc`, with the fixup / relocation / safepoint (`sp_pcs`) entries
they record, and their runs on the ISA model for any patched branch word.

* `CallFunc`: `bl 0` + a `FuncFixup` at the `bl` (the function layout patches `imm26`, through a
  branch island when out of range); `sp_pcs[safepoint]` := the address after the `bl`.
* `TailJmpFunc`: `b 0` + a `FuncFixup`.
* `CallInd`: `blr reg`; `sp_pcs[safepoint]` := the address after the `blr` (`a64_blr_run`).
* `CallRt` is not covered through `emit_op`'s own `CallRt` arm, which production never runs:
  `encode_function` (`aarch64.rs:1397-1401`) emits it as a `CallFunc` to its native thunk
  (`native::runtime_call`), so `a64_emit_callFunc` / `a64_bl_run` are its byte facts.
-/
import BeamcProofs.Sim.MachToIsa.A64Grow
import BeamcProofs.Sim.MachToIsa.A64PatchWord

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec.Mach

/-! ## Single branch words on the ISA model -/

theorem r30_toNat : (30 : Reg).toNat = 30 := rfl

/-- `bl` to any target `t` its `imm26` reaches: LR := the next address, pc := `t`. -/
theorem a64_bl_run {code : List Std.U8} {s : A64St} {w : BitVec 32} {imm26 : BitVec 26} {t : Nat}
    (hc : CodeAt code s.pc [w]) (hd : decodeA64 w = some (.branch true imm26))
    (ht : brTarget s.pc imm26.toInt = some t) :
    Star (a64LTS code) s []
      { s with pc := t, x := Function.update s.x 30 (BitVec.ofNat 64 (s.pc + 4)) } :=
  star_eq (star_one (a64_step (codeAt_head hc) hd (ExecA64.branchLink ht))) (by
    simp only [A64St.wz, if_neg (show (30 : Reg) ≠ 31 by decide)]; rfl)

/-- `b` to any target `t` its `imm26` reaches: only the pc changes. -/
theorem a64_b_run {code : List Std.U8} {s : A64St} {w : BitVec 32} {imm26 : BitVec 26} {t : Nat}
    (hc : CodeAt code s.pc [w]) (hd : decodeA64 w = some (.branch false imm26))
    (ht : brTarget s.pc imm26.toInt = some t) :
    Star (a64LTS code) s [] { s with pc := t } :=
  star_one (a64_step (codeAt_head hc) hd (ExecA64.branch ht))

/-- `blr r` (`r < 31`): LR := the next address, pc := the old value of `x r` (read before the
link write). -/
theorem a64_blr_run {code : List Std.U8} {s : A64St} {w : BitVec 32} {r : Std.U8}
    (hr : r.val < 31) (hc : CodeAt code s.pc [w]) (dec : decodeA64 w = some (.blr (r.bv.setWidth 5))) :
    Star (a64LTS code) s []
      { s with pc := (s.x r.val).toNat,
               x := Function.update s.x 30 (BitVec.ofNat 64 (s.pc + 4)) } := by
  refine star_eq (star_one (a64_step (codeAt_head hc) dec ExecA64.blr)) ?_
  rw [show s.rz (r.bv.setWidth 5) = s.x r.val by
    unfold A64St.rz; rw [ite_eq_right (r5_ne31 r hr), r5_toNat r (by omega)]]
  simp only [A64St.wz, if_neg (show (30 : Reg) ≠ 31 by decide)]; rfl

/-! ## `sp_pcs` update -/

/-- The `sp_pcs[safepoint] = pos` store of the call arms (no-op when out of range). -/
def spPcsSet (v : alloc.vec.Vec Std.U32) (sp : Std.U32) (p : Std.U32) : List Std.U32 :=
  if sp.val < v.val.length then v.val.set sp.val p else v.val

theorem index_mut_u32 (v : alloc.vec.Vec Std.U32) (i : Std.Usize) (hi : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v i =
      ok (v.val[i.val]'hi, alloc.vec.Vec.set v i) := by
  simp only [alloc.vec.Vec.index_mut_slice_index]
  unfold alloc.vec.Vec.index_mut_usize
  have hidx : alloc.vec.Vec.index_usize v i = ok (v.val[i.val]'hi) :=
    slice_index_ok' v.slice i _ (List.getElem?_eq_getElem hi)
  exact (congrArg (fun res : Result Std.U32 => res >>= fun x => ok (x, v.set i)) hidx).trans
    (bind_ok _ _)

theorem usize_cast_u32 (x : Std.U32) : (UScalar.cast .Usize x).val = x.val :=
  U32.cast_Usize_val_eq _

/-! ## `CallFunc`, `TailJmpFunc`, `CallInd`: what `emit_op` writes -/

/-- **`CallFunc {func, safepoint}`**: one `bl 0` placeholder; a `FuncFixup {pos, func}` at the
`bl`; `sp_pcs[safepoint]` := the address after the `bl` (when in range); nothing else in the
state changes. -/
theorem a64_emit_callFunc (e : encode.aarch64.A64Emitter) (st : encode.aarch64.OpsState)
    (ops : Slice mach.MachOp) (i : Std.Usize) (pb : Std.U32) (func safepoint : Std.U32)
    (hop : ops.val[i.val]? = some (.CallFunc func safepoint))
    (h : e.buf.val.length + 4 ≤ U32.max) (hfx : st.func_fixups.val.length + 1 ≤ U32.max) :
    ∃ (e' : encode.aarch64.A64Emitter) (st' : encode.aarch64.OpsState) (w : BitVec 32)
      (pos after : Std.U32),
      encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st') ∧
      e'.buf.val = e.buf.val ++ le32 w ∧ decodeA64 w = some (.branch true 0) ∧
      pos.val = e.buf.val.length ∧ after.val = e.buf.val.length + 4 ∧
      st' = { st with func_fixups := st'.func_fixups, sp_pcs := st'.sp_pcs } ∧
      st'.func_fixups.val = st.func_fixups.val ++ [{ pos := pos, func := func }] ∧
      st'.sp_pcs.val = spPcsSet st.sp_pcs safepoint after := by
  obtain ⟨p, hp, vp⟩ := a64_pos e (by omega)
  obtain ⟨wb, hwb, hdb⟩ := bl_spec 0#i32
  obtain ⟨e1, he1, hb1⟩ := w_spec e wb h
  obtain ⟨q, hq, vq⟩ := a64_pos e1 (by rw [hb1]; simp [le32]; omega)
  have hq' : q.val = e.buf.val.length + 4 := by rw [vq, hb1]; simp [le32]
  have db : decodeA64 wb.bv = some (.branch true 0) := by rw [hdb]; decide
  let fx := alloc.vec.Vec.from (st.func_fixups.val ++ [({ pos := p, func := func } : encode.FuncFixup)])
    (vec_len_ok _ (by simpa using hfx))
  by_cases hs : safepoint.val < st.sp_pcs.val.length
  · have hs' : (UScalar.cast .Usize safepoint).val < st.sp_pcs.val.length := by
      rw [usize_cast_u32]; exact hs
    have hlt : UScalar.cast .Usize safepoint < alloc.vec.Vec.len st.sp_pcs := hs'
    let st1 : encode.aarch64.OpsState := { st with func_fixups := fx,
                                                    sp_pcs := alloc.vec.Vec.set st.sp_pcs (UScalar.cast .Usize safepoint) q }
    refine ⟨e1, st1, wb.bv, p, q, ?_, hb1, db, vp, hq', rfl, by simp [st1, fx], ?_⟩
    · unfold encode.aarch64.emit_op
      simp only [slice_index_ok' ops i _ hop, bind_ok, hp, push_ok _ _ hfx, hwb, he1, lift, hlt,
        ite_true, hq, index_mut_u32 _ _ hs']
      rfl
    · simp only [st1, spPcsSet, hs, ite_true, alloc.vec.Vec.set, usize_cast_u32,
        alloc.vec.Vec.from_val]
  · have hs' : ¬ (UScalar.cast .Usize safepoint < alloc.vec.Vec.len st.sp_pcs) := by
      intro hc; apply hs; have : (UScalar.cast .Usize safepoint).val < st.sp_pcs.val.length := hc
      rwa [usize_cast_u32] at this
    refine ⟨e1, { st with func_fixups := fx }, wb.bv, p, q, ?_, hb1, db, vp, hq', rfl,
      by simp [fx], by simp [spPcsSet, hs]⟩
    unfold encode.aarch64.emit_op
    simp only [slice_index_ok' ops i _ hop, bind_ok, hp, push_ok _ _ hfx, hwb, he1, lift, hs',
      ite_false]
    rfl

/-- **`TailJmpFunc {func}`**: one `b 0` placeholder and a `FuncFixup {pos, func}` at it. -/
theorem a64_emit_tailJmpFunc (e : encode.aarch64.A64Emitter) (st : encode.aarch64.OpsState)
    (ops : Slice mach.MachOp) (i : Std.Usize) (pb : Std.U32) (func : Std.U32)
    (hop : ops.val[i.val]? = some (.TailJmpFunc func))
    (h : e.buf.val.length + 4 ≤ U32.max) (hfx : st.func_fixups.val.length + 1 ≤ U32.max) :
    ∃ (e' : encode.aarch64.A64Emitter) (st' : encode.aarch64.OpsState) (w : BitVec 32)
      (pos : Std.U32),
      encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st') ∧
      e'.buf.val = e.buf.val ++ le32 w ∧ decodeA64 w = some (.branch false 0) ∧
      pos.val = e.buf.val.length ∧
      st' = { st with func_fixups := st'.func_fixups } ∧
      st'.func_fixups.val = st.func_fixups.val ++ [{ pos := pos, func := func }] := by
  obtain ⟨p, hp, vp⟩ := a64_pos e (by omega)
  obtain ⟨wb, hwb, hdb⟩ := b_spec 0#i32
  obtain ⟨e1, he1, hb1⟩ := w_spec e wb h
  have db : decodeA64 wb.bv = some (.branch false 0) := by rw [hdb]; decide
  refine ⟨e1, { st with func_fixups := alloc.vec.Vec.from (st.func_fixups.val ++
      [({ pos := p, func := func } : encode.FuncFixup)]) (vec_len_ok _ (by simpa using hfx)) },
    wb.bv, p, ?_, hb1, db, vp, rfl, by simp⟩
  unfold encode.aarch64.emit_op
  simp only [slice_index_ok' ops i _ hop, bind_ok, hp, push_ok _ _ hfx, hwb, he1]

/-- **`CallInd {reg, safepoint}`**: one `blr reg`; `sp_pcs[safepoint]` := the address after it
(when in range); nothing else in the state changes. -/
theorem a64_emit_callInd (e : encode.aarch64.A64Emitter) (st : encode.aarch64.OpsState)
    (ops : Slice mach.MachOp) (i : Std.Usize) (pb : Std.U32) (reg : Std.U8) (safepoint : Std.U32)
    (hop : ops.val[i.val]? = some (.CallInd reg safepoint))
    (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ (e' : encode.aarch64.A64Emitter) (st' : encode.aarch64.OpsState) (w : BitVec 32)
      (after : Std.U32),
      encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st') ∧
      e'.buf.val = e.buf.val ++ le32 w ∧ decodeA64 w = some (.blr (reg.bv.setWidth 5)) ∧
      after.val = e.buf.val.length + 4 ∧
      st' = { st with sp_pcs := st'.sp_pcs } ∧
      st'.sp_pcs.val = spPcsSet st.sp_pcs safepoint after := by
  obtain ⟨wb, hwb, hdb⟩ := blr_spec reg
  obtain ⟨e1, he1, hb1⟩ := w_spec e wb h
  obtain ⟨q, hq, vq⟩ := a64_pos e1 (by rw [hb1]; simp [le32]; omega)
  have hq' : q.val = e.buf.val.length + 4 := by rw [vq, hb1]; simp [le32]
  by_cases hs : safepoint.val < st.sp_pcs.val.length
  · have hs' : (UScalar.cast .Usize safepoint).val < st.sp_pcs.val.length := by
      rw [usize_cast_u32]; exact hs
    have hlt : UScalar.cast .Usize safepoint < alloc.vec.Vec.len st.sp_pcs := hs'
    let st1 : encode.aarch64.OpsState :=
      { st with sp_pcs := alloc.vec.Vec.set st.sp_pcs (UScalar.cast .Usize safepoint) q }
    refine ⟨e1, st1, wb.bv, q, ?_, hb1, hdb, hq', rfl, ?_⟩
    · unfold encode.aarch64.emit_op
      simp only [slice_index_ok' ops i _ hop, bind_ok, hwb, he1, lift, hlt, ite_true, hq,
        index_mut_u32 _ _ hs']
      rfl
    · simp only [st1, spPcsSet, hs, ite_true, alloc.vec.Vec.set, usize_cast_u32,
        alloc.vec.Vec.from_val]
  · have hs' : ¬ (UScalar.cast .Usize safepoint < alloc.vec.Vec.len st.sp_pcs) := by
      intro hc; apply hs; have : (UScalar.cast .Usize safepoint).val < st.sp_pcs.val.length := hc
      rwa [usize_cast_u32] at this
    refine ⟨e1, st, wb.bv, q, ?_, hb1, hdb, hq', rfl, by simp [spPcsSet, hs]⟩
    unfold encode.aarch64.emit_op
    simp only [slice_index_ok' ops i _ hop, bind_ok, hwb, he1, lift, hs', ite_false]

end BeamcProofs.Sim
