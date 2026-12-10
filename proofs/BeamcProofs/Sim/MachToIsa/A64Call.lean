/-
AArch64 call ops (V1.5): the words `encode.aarch64.emit_op` appends for `MachOp::CallFunc`,
`CallInd`, `TailJmpFunc` and `CallRt`, with the fixup / relocation / safepoint (`sp_pcs`) entries
they record, and their runs on the ISA model for any patched branch word.

* `CallFunc`: `bl 0` + a `FuncFixup` at the `bl` (the function layout patches `imm26`, through a
  branch island when out of range); `sp_pcs[safepoint]` := the address after the `bl`.
* `TailJmpFunc`: `b 0` + a `FuncFixup`.
* `CallInd`: `blr reg`; `sp_pcs[safepoint]` := the address after the `blr` (`a64_blr_run`).
* `CallRt`: `str x26, [x28]`, `str x27, [x28, #32]`, `mov x16, sp`, `str x16, [x28, #88]`,
  `adr x16, #20` (patched in place to the address after the `bl`), `str x16, [x28, #80]`,
  `ldr x16, [x28, #24]`, `mov sp, x16`, `bl 0` (an `RtCall` relocation), then the 4-word resume
  `ldr x16, [x28, #88]`, `mov sp, x16`, `ldr x26, [x28]`, `ldr x27, [x28, #32]`. The prefix run
  up to and including the `bl` is stated exactly (`a64_callRt_prefix_run`); its `MachEv` edge is
  the trusted `RtContract` row, so no bridge.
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

/-! ## `CallRt`: what `emit_op` writes -/

/-- Patching the word at the end of `A` (inside the buffer) replaces exactly that word. -/
theorem a64_patch_mid (e : encode.aarch64.A64Emitter) (A B : List Std.U8) (w : BitVec 32)
    (pos w' : Std.U32) (he : e.buf.val = A ++ le32 w ++ B) (hp : pos.val = A.length) :
    ∃ e', e.patch pos w' = ok e' ∧ e'.buf.val = A ++ le32 w'.bv ++ B := by
  have hl4 : (le32 w).length = 4 := by simp [le32]
  have hl4' : (le32 w'.bv).length = 4 := by simp [le32]
  obtain ⟨e', hpe, _, hget⟩ := a64_patch e pos w' (by rw [he, hp]; simp [hl4])
  refine ⟨e', hpe, List.ext_getElem? fun j => ?_⟩
  rw [hget, hp]
  split_ifs with hj
  · rw [List.getElem?_append_left (by simp [hl4']; omega), List.getElem?_append_right (by omega),
      le32_get _ _ (by omega)]
  · rw [he]
    by_cases hjA : j < A.length
    · rw [List.append_assoc, List.append_assoc, List.getElem?_append_left hjA,
        List.getElem?_append_left hjA]
    · have h4 : A.length + 4 ≤ j := by omega
      rw [List.getElem?_append_right (by simp [hl4]; omega),
        List.getElem?_append_right (by simp [hl4']; omega)]
      simp [hl4, hl4']

theorem off_heap_top : encode.CTX_OFF_HEAP_TOP.val = 0 := by rw [encode.CTX_OFF_HEAP_TOP]; rfl
theorem off_reds_left : encode.CTX_OFF_REDS_LEFT.val = 32 := by rw [encode.CTX_OFF_REDS_LEFT]; rfl
theorem off_saved_pc : encode.CTX_OFF_SAVED_PC.val = 80 := by rw [encode.CTX_OFF_SAVED_PC]; rfl
theorem scaled0 : ScaledOff encode.CTX_OFF_HEAP_TOP := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [off_heap_top] <;> decide
theorem scaled32 : ScaledOff encode.CTX_OFF_REDS_LEFT := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [off_reds_left] <;> decide
theorem scaled80 : ScaledOff encode.CTX_OFF_SAVED_PC := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [off_saved_pc] <;> decide
theorem heap_r5 : encode.aarch64.HEAP.bv.setWidth 5 = 26 := by rw [encode.aarch64.HEAP]; decide
theorem reds_r5 : encode.aarch64.REDS.bv.setWidth 5 = 27 := by rw [encode.aarch64.REDS]; decide

/-- The `CallRt` words before the `bl`: save the heap top and reductions to `ctx`, save `SP` to
`ctx.saved_sp`, the resume address (`adr x16, #20`: the address after the `bl`) to
`ctx.saved_pc`, then switch `SP` to `ctx.sched_os_sp`. -/
def a64CallRtPre : List Inst :=
  [.ldStImm false false 26 28 0,        -- str x26, [x28]           (heap_top)
   .ldStImm false false 27 28 4,        -- str x27, [x28, #32]      (reds_left)
   .addSubImm false false false 16 31 0, -- mov x16, sp
   .ldStImm false false 16 28 11,       -- str x16, [x28, #88]      (saved_sp)
   .adr false 16 0 5,                   -- adr x16, #20
   .ldStImm false false 16 28 10,       -- str x16, [x28, #80]      (saved_pc)
   .ldStImm true false 16 28 3,         -- ldr x16, [x28, #24]      (sched_os_sp)
   .addSubImm false false false 31 16 0] -- mov sp, x16

/-- The `CallRt` words after the `bl` (the resume address): `SP` back from `ctx.saved_sp`, heap
top and reductions reloaded. -/
def a64CallRtPost : List Inst :=
  [.ldStImm true false 16 28 11,        -- ldr x16, [x28, #88]
   .addSubImm false false false 31 16 0, -- mov sp, x16
   .ldStImm true false 26 28 0,         -- ldr x26, [x28]
   .ldStImm true false 27 28 4]         -- ldr x27, [x28, #32]

/-- **`CallRt {sym, safepoint}`**: the extracted `emit_op` appends `pre ++ [bl 0] ++ post` (with
the `adr` already patched to the resume address), records an `RtCall {pos, sym}` relocation at
the `bl`, and sets `sp_pcs[safepoint]` to the resume address (the address after the `bl`) when in
range; nothing else in the state changes. -/
theorem a64_emit_callRt (e : encode.aarch64.A64Emitter) (st : encode.aarch64.OpsState)
    (ops : Slice mach.MachOp) (i : Std.Usize) (pb : Std.U32) (sym : mach.RtSym)
    (safepoint : Std.U32) (hop : ops.val[i.val]? = some (.CallRt sym safepoint))
    (hbuf : e.buf.val.length + 64 ≤ U32.max) (hrel : st.relocs.val.length + 1 ≤ U32.max) :
    ∃ (e' : encode.aarch64.A64Emitter) (st' : encode.aarch64.OpsState)
      (pre post : List (BitVec 32)) (wbl : BitVec 32) (pos after : Std.U32),
      encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st') ∧
      e'.buf.val = e.buf.val ++ (pre.map le32).flatten ++ le32 wbl ++ (post.map le32).flatten ∧
      pre.map decodeA64 = a64CallRtPre.map some ∧ decodeA64 wbl = some (.branch true 0) ∧
      post.map decodeA64 = a64CallRtPost.map some ∧
      pos.val = e.buf.val.length + 32 ∧ after.val = e.buf.val.length + 36 ∧
      st' = { st with relocs := st'.relocs, sp_pcs := st'.sp_pcs } ∧
      st'.relocs.val = st.relocs.val ++ [.RtCall pos sym] ∧
      st'.sp_pcs.val = spPcsSet st.sp_pcs safepoint after := by
  have hip0 : encode.aarch64.IP0.val < 32 := by rw [encode.aarch64.IP0]; decide
  have hheap : encode.aarch64.HEAP.val < 32 := by rw [encode.aarch64.HEAP]; decide
  have hreds : encode.aarch64.REDS.val < 32 := by rw [encode.aarch64.REDS]; decide
  obtain ⟨e1, w1, he1, hb1, hd1⟩ := store_scaled_spec e encode.aarch64.HEAP encode.aarch64.CTX
    encode.CTX_OFF_HEAP_TOP hheap scaled0 (by omega)
  have l1 := buf_len4 hb1
  obtain ⟨e2, w2, he2, hb2, hd2⟩ := store_scaled_spec e1 encode.aarch64.REDS encode.aarch64.CTX
    encode.CTX_OFF_REDS_LEFT hreds scaled32 (by omega)
  have l2 := buf_len4 hb2
  obtain ⟨w3, hw3, hd3⟩ := addsub_imm_spec false false encode.aarch64.IP0 encode.aarch64.SP 0#u32 false
  obtain ⟨e3, he3, hb3⟩ := w_spec e2 w3 (by omega)
  have l3 := buf_len4 hb3
  obtain ⟨e4, w4, he4, hb4, hd4⟩ := store_scaled_spec e3 encode.aarch64.IP0 encode.aarch64.CTX
    encode.CTX_OFF_SAVED_SP hip0 scaled88 (by omega)
  have l4 := buf_len4 hb4
  obtain ⟨ap, hap, vap⟩ := a64_pos e4 (by omega)
  obtain ⟨w5, hw5, _⟩ := adr_spec encode.aarch64.IP0 0#i32
  obtain ⟨e5, he5, hb5⟩ := w_spec e4 w5 (by omega)
  have l5 := buf_len4 hb5
  obtain ⟨e6, w6, he6, hb6, hd6⟩ := store_scaled_spec e5 encode.aarch64.IP0 encode.aarch64.CTX
    encode.CTX_OFF_SAVED_PC hip0 scaled80 (by omega)
  have l6 := buf_len4 hb6
  obtain ⟨e7, w7, he7, hb7, hd7⟩ := load_scaled_spec e6 encode.aarch64.IP0 encode.aarch64.CTX
    encode.CTX_OFF_SCHED_OS_SP hip0 scaled24 (by omega)
  have l7 := buf_len4 hb7
  obtain ⟨w8, hw8, hd8⟩ := addsub_imm_spec false false encode.aarch64.SP encode.aarch64.IP0 0#u32 false
  obtain ⟨e8, he8, hb8⟩ := w_spec e7 w8 (by omega)
  have l8 := buf_len4 hb8
  obtain ⟨cp, hcp, vcp⟩ := a64_pos e8 (by omega)
  obtain ⟨wb, hwb, hdb⟩ := bl_spec 0#i32
  obtain ⟨e9, he9, hb9⟩ := w_spec e8 wb (by omega)
  have l9 := buf_len4 hb9
  obtain ⟨af, haf, vaf⟩ := a64_pos e9 (by omega)
  obtain ⟨d, hd, vd⟩ := usub_ok af ap (by omega)
  have hd20 : d = 20#u32 := UScalar.eq_of_val_eq (by rw [vd, vaf, vap]; simp; omega)
  subst hd20
  obtain ⟨w5', hw5', hd5'⟩ := adr_spec encode.aarch64.IP0 (UScalar.hcast .I32 20#u32)
  -- the patched buffer
  have hb9' : e9.buf.val = (e.buf.val ++ le32 w1 ++ le32 w2 ++ le32 w3.bv ++ le32 w4) ++ le32 w5.bv ++
      (le32 w6 ++ le32 w7 ++ le32 w8.bv ++ le32 wb.bv) := by
    rw [hb9, hb8, hb7, hb6, hb5, hb4, hb3, hb2, hb1]; simp
  obtain ⟨e10, he10, hb10⟩ := a64_patch_mid e9 _ _ _ ap w5' hb9' (by rw [vap, l4, l3, l2, l1]; simp [le32])
  have l10 : e10.buf.val.length = e.buf.val.length + 36 := by rw [hb10]; simp [le32]
  obtain ⟨e11, w11, he11, hb11, hd11⟩ := load_scaled_spec e10 encode.aarch64.IP0 encode.aarch64.CTX
    encode.CTX_OFF_SAVED_SP hip0 scaled88 (by omega)
  have l11 := buf_len4 hb11
  obtain ⟨e12, he12, hb12⟩ := w_spec e11 w8 (by omega)
  have l12 := buf_len4 hb12
  obtain ⟨e13, w13, he13, hb13, hd13⟩ := load_scaled_spec e12 encode.aarch64.HEAP encode.aarch64.CTX
    encode.CTX_OFF_HEAP_TOP hheap scaled0 (by omega)
  have l13 := buf_len4 hb13
  obtain ⟨e14, w14, he14, hb14, hd14⟩ := load_scaled_spec e13 encode.aarch64.REDS encode.aarch64.CTX
    encode.CTX_OFF_REDS_LEFT hreds scaled32 (by omega)
  -- normalised decodings
  have hdecs : [w1, w2, w3.bv, w4, w5'.bv, w6, w7, w8.bv].map decodeA64 = a64CallRtPre.map some := by
    simp only [List.map_cons, List.map_nil, a64CallRtPre, hd1, hd2, hd3, hd4, hd5', hd6, hd7, hd8,
      heap_r5, reds_r5, ip0_5, sp_r5, ctx_r5, off_heap_top, off_reds_left, off_saved_sp,
      off_saved_pc, off_os_sp]
    decide
  have hdecs2 : [w11, w8.bv, w13, w14].map decodeA64 = a64CallRtPost.map some := by
    simp only [List.map_cons, List.map_nil, a64CallRtPost, hd11, hd8, hd13, hd14,
      heap_r5, reds_r5, ip0_5, sp_r5, ctx_r5, off_heap_top, off_reds_left, off_saved_sp]
    decide
  have db : decodeA64 wb.bv = some (.branch true 0) := by rw [hdb]; decide
  have hcast : (UScalar.cast .Usize safepoint).val = safepoint.val := usize_cast_u32 _
  let rv := alloc.vec.Vec.from (st.relocs.val ++ [encode.aarch64.RelocReq.RtCall cp sym])
    (vec_len_ok _ (by simpa using hrel))
  have hbuf' : e14.buf.val = e.buf.val ++
      ([w1, w2, w3.bv, w4, w5'.bv, w6, w7, w8.bv].map le32).flatten ++ le32 wb.bv ++
      ([w11, w8.bv, w13, w14].map le32).flatten := by
    rw [hb14, hb13, hb12, hb11, hb10]; simp
  have vcp' : cp.val = e.buf.val.length + 32 := by rw [vcp, l8, l7, l6, l5, l4, l3, l2, l1]
  have vaf' : af.val = e.buf.val.length + 36 := by rw [vaf, l9, l8, l7, l6, l5, l4, l3, l2, l1]
  by_cases hs : safepoint.val < st.sp_pcs.val.length
  · have hs' : (UScalar.cast .Usize safepoint).val < st.sp_pcs.val.length := by rw [hcast]; exact hs
    have hlt : UScalar.cast .Usize safepoint < alloc.vec.Vec.len st.sp_pcs := hs'
    let st1 : encode.aarch64.OpsState :=
      { st with relocs := rv, sp_pcs := alloc.vec.Vec.set st.sp_pcs (UScalar.cast .Usize safepoint) af }
    refine ⟨e14, st1, _, _, wb.bv, cp, af, ?_, hbuf', hdecs, db, hdecs2, vcp', vaf', rfl,
      by simp [st1, rv], ?_⟩
    · have hm : (do
          let (_, index_mut_back) ← alloc.vec.Vec.index_mut
            (core.slice.index.SliceIndexUsizeSlice Std.U32) st.sp_pcs (UScalar.cast .Usize safepoint)
          ok (index_mut_back af) : Result (alloc.vec.Vec Std.U32)) =
          ok (alloc.vec.Vec.set st.sp_pcs (UScalar.cast .Usize safepoint) af) := by
        rw [index_mut_u32 _ _ hs', bind_ok]; rfl
      unfold encode.aarch64.emit_op
      simp only [slice_index_ok' ops i _ hop, bind_ok, he1, he2, hw3, he3, he4, hap, hw5, he5,
        he6, he7, hw8, he8, hcp, hwb, he9, push_ok _ _ hrel, haf, hd, lift, hw5', he10,
        hlt, ite_true, hm, he11, he12, he13, he14]
      rfl
    · simp only [st1, spPcsSet, hs, ite_true, alloc.vec.Vec.set, hcast, alloc.vec.Vec.from_val]
  · have hs' : ¬ (UScalar.cast .Usize safepoint < alloc.vec.Vec.len st.sp_pcs) := by
      intro hc; apply hs; have : (UScalar.cast .Usize safepoint).val < st.sp_pcs.val.length := hc
      rwa [hcast] at this
    refine ⟨e14, { st with relocs := rv }, _, _, wb.bv, cp, af, ?_, hbuf', hdecs, db, hdecs2, vcp',
      vaf', rfl, by simp [rv], by simp [spPcsSet, hs]⟩
    unfold encode.aarch64.emit_op
    simp only [slice_index_ok' ops i _ hop, bind_ok, he1, he2, hw3, he3, he4, hap, hw5, he5,
      he6, he7, hw8, he8, hcp, hwb, he9, push_ok _ _ hrel, haf, hd, lift, hw5', he10,
      hs', ite_false, he11, he12, he13, he14]
    rfl

/-! ## `CallRt`: the prefix run up to and including the `bl` -/

/-- Memory after the `CallRt` prefix: `ctx.heap_top := x26`, `ctx.reds_left := x27`,
`ctx.saved_sp := SP`, `ctx.saved_pc := ra` (the address after the `bl`). -/
def a64CallRtMem (s : A64St) (ra : BitVec 64) : Memory :=
  (((s.mem.write64 (s.x 28) (s.x 26)).write64 (s.x 28 + 32) (s.x 27)).write64 (s.x 28 + 88)
    s.sp).write64 (s.x 28 + 80) ra

theorem ctx_read24 (m : Memory) (c ra a b sp : BitVec 64) :
    ((((m.write64 c a).write64 (c + 32) b).write64 (c + 88) sp).write64 (c + 80) ra).read64
      (c + 24) = m.read64 (c + 24) := by
  have f : ∀ (m : Memory) (j : Nat) (v : BitVec 64), (j = 0 ∨ j = 32 ∨ j = 88 ∨ j = 80) →
      (m.write64 (c + BitVec.ofNat 64 j) v).read64 (c + 24) = m.read64 (c + 24) := by
    intro m j v hj
    have := a64_read64_write64_far m c v 24 j (by omega) (by omega) (by omega)
    simpa using this
  have e0 := f m 0 a (by omega)
  rw [show c + BitVec.ofNat 64 0 = c by simp] at e0
  rw [show (80 : BitVec 64) = BitVec.ofNat 64 80 from rfl, f _ 80 ra (by omega),
    show (88 : BitVec 64) = BitVec.ofNat 64 88 from rfl, f _ 88 sp (by omega),
    show (32 : BitVec 64) = BitVec.ofNat 64 32 from rfl, f _ 32 b (by omega), e0]

theorem adr20 : ((5 : BitVec 19) ++ (0 : BitVec 2)).signExtend 64 = 20 := by decide

/-- **The `CallRt` prefix** (8 words, then the patched `bl` to any target `t` its `imm26`
reaches): stores `x26`, `x27`, `SP` and the resume address `ra = pc + 36` into `ctx`
(`a64CallRtMem`), switches `SP` to `ctx.sched_os_sp` (`[x28, #24]`), leaves that value in `x16`,
and `bl` sets `x30 := ra`. Clobbered: `x16`, `x30`, `SP`, the four `ctx` words; nothing else
(NZCV, every other register) changes. -/
theorem a64_callRt_prefix_run {code : List Std.U8} {s : A64St}
    {w1 w2 w3 w4 w5 w6 w7 w8 wbl : BitVec 32} {imm26 : BitVec 26} {t : Nat}
    (hdec : [w1, w2, w3, w4, w5, w6, w7, w8].map decodeA64 = a64CallRtPre.map some)
    (dbl : decodeA64 wbl = some (.branch true imm26))
    (htgt : brTarget (s.pc + 32) imm26.toInt = some t)
    (hc : CodeAt code s.pc [w1, w2, w3, w4, w5, w6, w7, w8, wbl]) :
    Star (a64LTS code) s []
      { s with pc := t, sp := s.mem.read64 (s.x 28 + 24),
               x := Function.update (Function.update s.x 16 (s.mem.read64 (s.x 28 + 24))) 30
                 (BitVec.ofNat 64 (s.pc + 36)),
               mem := a64CallRtMem s (BitVec.ofNat 64 (s.pc + 36)) } := by
  simp only [List.map_cons, List.map_nil, a64CallRtPre, List.cons.injEq,
    and_true] at hdec
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := hdec
  have c2 := codeAt_tail hc; have c3 := codeAt_tail c2; have c4 := codeAt_tail c3
  have c5 := codeAt_tail c4; have c6 := codeAt_tail c5; have c7 := codeAt_tail c6
  have c8 := codeAt_tail c7; have c9 := codeAt_tail c8
  set c := s.x 28 with hcx
  set ra := BitVec.ofNat 64 (s.pc + 36) with hra
  set os := s.mem.read64 (c + 24) with hos
  let M1 := s.mem.write64 c (s.x 26)
  let M2 := M1.write64 (c + 32) (s.x 27)
  let M3 := M2.write64 (c + 88) s.sp
  let M4 := M3.write64 (c + 80) ra
  have hM4 : M4 = a64CallRtMem s ra := rfl
  let s1 : A64St := { s with pc := s.pc + 4, mem := M1 }
  have r1 : Star (a64LTS code) s [] s1 := star_eq (star_one (str_base_step (by decide)
    (by decide) (codeAt_head hc) d1)) (by simp [s1, M1, c]; rfl)
  let s2 : A64St := { s with pc := s.pc + 8, mem := M2 }
  have r2 : Star (a64LTS code) s1 [] s2 := star_eq (star_one (str_base_step (s := s1) (by decide)
    (by decide) (codeAt_head c2) d2)) (by
      simp [s1, s2, M2, M1, c, Nat.add_assoc]; rfl)
  let s3 : A64St := { s with pc := s.pc + 12, mem := M2, x := Function.update s.x 16 s.sp }
  have r3 : Star (a64LTS code) s2 [] s3 := star_eq (star_one (mov_sp_step (s := s2)
    (by simpa [s2, Nat.add_assoc] using codeAt_head c3) d3)) (by
      simp [s2, s3, A64St.wsp, A64St.rsp, A64St.adv, Nat.add_assoc]; rfl)
  let s4 : A64St := { s3 with pc := s.pc + 16, mem := M3 }
  have r4 : Star (a64LTS code) s3 [] s4 := star_eq (star_one (str_base_step (s := s3) (by decide)
    (by decide) (by simpa [s3, Nat.add_assoc] using codeAt_head c4) d4)) (by
      simp [s3, s4, M3, c, Nat.add_assoc, Function.update]; rfl)
  let s5 : A64St := { s4 with pc := s.pc + 20, x := Function.update s.x 16 ra }
  have r5 : Star (a64LTS code) s4 [] s5 := by
    have he := ExecA64.adr (s := s4) (page := false) (rd := 16) (lo := 0) (hi := 5)
    refine star_eq (star_one (a64_step (by simpa [s4, s3, Nat.add_assoc] using codeAt_head c5)
      d5 he)) ?_
    simp only [A64St.wz, A64St.adv, adr20, ite_false, Bool.false_eq_true,
      show (16 : Reg) ≠ 31 by decide]
    simp [s4, s3, s5, hra, BitVec.ofNat_add, Nat.add_assoc]
    rw [add_assoc]; rfl
  let s6 : A64St := { s5 with pc := s.pc + 24, mem := M4 }
  have r6 : Star (a64LTS code) s5 [] s6 := star_eq (star_one (str_base_step (s := s5) (by decide)
    (by decide) (by simpa [s5, s4, s3, Nat.add_assoc] using codeAt_head c6) d6)) (by
      simp [s5, s4, s6, M4, c, Nat.add_assoc, Function.update] <;> rfl)
  have hrd : M4.read64 (c + 24) = os := ctx_read24 _ _ _ _ _ _
  let s7 : A64St := { s6 with pc := s.pc + 28, x := Function.update s.x 16 os }
  have r7 : Star (a64LTS code) s6 [] s7 := star_eq (star_one (ldr_base_step (s := s6) (by decide)
    (by decide) (by simpa [s6, s5, s4, s3, Nat.add_assoc] using codeAt_head c7) d7)) (by
      have h28 : s6.x (28 : Reg).toNat = c := by
        show Function.update s.x 16 ra 28 = s.x 28
        exact Function.update_of_ne (by decide) _ _
      have h3 : (3 : BitVec 12).setWidth 64 * 8 = 24 := by decide
      have hm : s6.mem = M4 := rfl
      rw [h28, h3, hm, hrd]
      show ({ s6 with pc := s6.pc + 4, x := Function.update s6.x 16 os } : A64St) = s7
      simp only [s7, s6, s5, s4, s3, Nat.add_assoc, Function.update_idem])
  let s8 : A64St := { s7 with pc := s.pc + 32, sp := os }
  have r8 : Star (a64LTS code) s7 [] s8 := star_eq (star_one (mov_sp_step (s := s7)
    (by simpa [s7, s6, s5, s4, s3, Nat.add_assoc] using codeAt_head c8) d8)) (by
      simp [s7, s8, A64St.wsp, A64St.rsp, A64St.adv, Nat.add_assoc]; rfl)
  have r9 : Star (a64LTS code) s8 []
      { s8 with pc := t, x := Function.update s8.x 30 (BitVec.ofNat 64 (s8.pc + 4)) } :=
    a64_bl_run (by simpa [s8, s7, s6, s5, s4, s3, Nat.add_assoc] using c9) dbl htgt
  refine star_eq (star_trans0 r1 (star_trans0 r2 (star_trans0 r3 (star_trans0 r4 (star_trans0 r5
    (star_trans0 r6 (star_trans0 r7 (star_trans0 r8 r9)))))))) ?_
  simp [s8, s7, s6, s5, s4, s3, hM4, hra, Nat.add_assoc] <;> rfl

/-- `a64_callRt_prefix_run` for the `pre` list of `a64_emit_callRt`. -/
theorem a64_callRt_prefix_run' {code : List Std.U8} {s : A64St} {pre : List (BitVec 32)}
    {wbl : BitVec 32} {imm26 : BitVec 26} {t : Nat}
    (hdec : pre.map decodeA64 = a64CallRtPre.map some)
    (dbl : decodeA64 wbl = some (.branch true imm26))
    (htgt : brTarget (s.pc + 4 * pre.length) imm26.toInt = some t)
    (hc : CodeAt code s.pc (pre ++ [wbl])) :
    Star (a64LTS code) s []
      { s with pc := t, sp := s.mem.read64 (s.x 28 + 24),
               x := Function.update (Function.update s.x 16 (s.mem.read64 (s.x 28 + 24))) 30
                 (BitVec.ofNat 64 (s.pc + 4 * pre.length + 4)),
               mem := a64CallRtMem s (BitVec.ofNat 64 (s.pc + 4 * pre.length + 4)) } := by
  have hl := congrArg List.length hdec
  simp only [List.length_map, a64CallRtPre, List.length_cons, List.length_nil] at hl
  rcases pre with _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | ⟨w8, _ | ⟨w9, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hl
  simp only [List.length_cons, List.length_nil] at htgt ⊢
  exact a64_callRt_prefix_run hdec dbl htgt hc

end BeamcProofs.Sim
