/-
AArch64 `MachOp::GrowStack {frame}`: the words `encode.aarch64.emit_op` appends, and their runs
on the ISA model up to and including the `bl` to `beamrt_grow_stack` (for any patched target),
and from the return address to the end of the op (for any state the thunk returns in).
-/
import BeamcProofs.Sim.MachToIsa.A64Frame

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec.Mach

/-! ## Single steps relative to a base register -/

theorem str_base_step {code : List Std.U8} {s : A64St} {w : BitVec 32} {r nb : Reg}
    {imm : BitVec 12} (hr : r ≠ 31) (hnb : nb ≠ 31) (hc : fetch32 code s.pc = some w)
    (hd : decodeA64 w = some (.ldStImm false false r nb imm)) :
    (a64LTS code).step s none
      { s with pc := s.pc + 4,
               mem := s.mem.write64 (s.x nb.toNat + imm.setWidth 64 * 8) (s.x r.toNat) } := by
  have he := ExecA64.ldStImm (s := s) (load := false) (rt := r) (rn := nb) (off := imm)
  have hr' : ¬ r = 31#5 := hr
  have hnb' : ¬ nb = 31#5 := hnb
  convert a64_step hc hd he using 1
  simp [A64St.transfer64, A64St.rsp, A64St.rz, A64St.adv, hr', hnb']

theorem ldr_base_step {code : List Std.U8} {s : A64St} {w : BitVec 32} {r nb : Reg}
    {imm : BitVec 12} (hr : r ≠ 31) (hnb : nb ≠ 31) (hc : fetch32 code s.pc = some w)
    (hd : decodeA64 w = some (.ldStImm true false r nb imm)) :
    (a64LTS code).step s none
      { s with pc := s.pc + 4,
               x := Function.update s.x r.toNat (s.mem.read64 (s.x nb.toNat + imm.setWidth 64 * 8)) } := by
  have he := ExecA64.ldStImm (s := s) (load := true) (rt := r) (rn := nb) (off := imm)
  have hr' : ¬ r = 31#5 := hr
  have hnb' : ¬ nb = 31#5 := hnb
  convert a64_step hc hd he using 1
  simp [A64St.transfer64, A64St.rsp, A64St.wz, A64St.adv, hr', hnb']

/-- `stp Xt1, Xt2, [sp, #-80]!`. -/
theorem stp_pre80_step {code : List Std.U8} {s : A64St} {w : BitVec 32} {r1 r2 : Reg}
    (h1 : r1 ≠ 31) (h2 : r2 ≠ 31) (hc : fetch32 code s.pc = some w)
    (hd : decodeA64 w = some (.pair false 3 r1 r2 31 118)) :
    (a64LTS code).step s none
      { s with pc := s.pc + 4, sp := s.sp - 80,
               mem := (s.mem.write64 (s.sp - 80) (s.x r1.toNat)).write64 (s.sp - 80 + 8)
                 (s.x r2.toNat) } := by
  have he := ExecA64.pair (s := s) (load := false) (mode := 3) (rt1 := r1) (rt2 := r2) (rn := 31)
    (imm7 := 118) (by decide) (by simp) (fun _ => rfl)
  have hoff : (118 : BitVec 7).signExtend 64 <<< 3 = -80 := by decide
  have h1' : ¬ r1 = 31#5 := h1
  have h2' : ¬ r2 = 31#5 := h2
  convert a64_step hc hd he using 1
  simp only [A64St.pairExec, A64St.rsp, A64St.rz, A64St.adv, A64St.wsp, hoff, h1', h2', h1, h2,
    Bool.false_eq_true, ite_false, ite_true, show (3 : BitVec 2) ≠ 1 by decide,
    show (3 : BitVec 2) ≠ 2 by decide, sub_eq_add_neg]

/-- `ldp Xt1, Xt2, [sp], #80`. -/
theorem ldp_post80_step {code : List Std.U8} {s : A64St} {w : BitVec 32} {r1 r2 : Reg}
    (h1 : r1 ≠ 31) (h2 : r2 ≠ 31) (h12 : r1 ≠ r2) (hc : fetch32 code s.pc = some w)
    (hd : decodeA64 w = some (.pair true 1 r1 r2 31 10)) :
    (a64LTS code).step s none
      { s with pc := s.pc + 4, sp := s.sp + 80,
               x := Function.update (Function.update s.x r1.toNat (s.mem.read64 s.sp)) r2.toNat
                 (s.mem.read64 (s.sp + 8)) } := by
  have he := ExecA64.pair (s := s) (load := true) (mode := 1) (rt1 := r1) (rt2 := r2) (rn := 31)
    (imm7 := 10) (by decide) (fun _ => h12) (fun _ => rfl)
  have hoff : (10 : BitVec 7).signExtend 64 <<< 3 = 80 := by decide
  have h1' : ¬ r1 = 31#5 := h1
  have h2' : ¬ r2 = 31#5 := h2
  convert a64_step hc hd he using 1
  simp only [A64St.pairExec, A64St.rsp, A64St.wz, A64St.adv, A64St.wsp, hoff, h1', h2', h1, h2,
    ite_false, ite_true, show (1 : BitVec 2) ≠ 2 by decide]

/-- `add Xd|SP, Xn|SP, #0` (`mov` to/from `sp`). -/
theorem mov_sp_step {code : List Std.U8} {s : A64St} {w : BitVec 32} {d n : Reg}
    (hc : fetch32 code s.pc = some w)
    (hd : decodeA64 w = some (.addSubImm false false false d n 0)) :
    (a64LTS code).step s none (s.wsp d (s.rsp n)).adv := by
  have he := ExecA64.addSubImm (s := s) (sub := false) (flags := false) (lsl := false) (rd := d)
    (rn := n) (imm12 := 0)
  convert a64_step hc hd he using 2
  simp


theorem ctx_far (m : Memory) (c v : BitVec 64) :
    (m.write64 (c + 88) v).read64 (c + 24) = m.read64 (c + 24) := by
  have := a64_read64_write64_far m c v 24 88 (by omega) (by omega) (by omega)
  simpa using this

/-- The **`GrowStack` prefix** up to and including the `bl` (to any patched target `tgt`): the
entry `SP` is saved in `ctx.saved_sp` (`[x28, #88]`), `SP` switches to `ctx.sched_os_sp`
(`[x28, #24]`) minus 80, `x0..x7` and LR are stored at `[sp' + 8k]` (LR at `+64`), `x0 = ctx`,
`x1 = frame`, `x16` holds the OS stack pointer, and LR the return address after the `bl`. -/
theorem a64_grow_prefix_run {code : List Std.U8} {s : A64St}
    {a1 a2 a3 a4 a5 a10 wbl : BitVec 32} {ws69 movws : List (BitVec 32)} {insts : List Inst}
    {frame : Nat} {imm26 : BitVec 26} {tgt : Nat}
    (d1 : decodeA64 a1 = some (.addSubImm false false false 16 31 0))
    (d2 : decodeA64 a2 = some (.ldStImm false false 16 28 11))
    (d3 : decodeA64 a3 = some (.ldStImm true false 16 28 3))
    (d4 : decodeA64 a4 = some (.addSubImm false false false 31 16 0))
    (d5 : decodeA64 a5 = some (.pair false 3 0 1 31 118))
    (h69 : StoresRun ws69 16 [2, 3, 4, 5, 6, 7, 30])
    (d10 : decodeA64 a10 = some (.logicReg 1 0 0 31 28 0))
    (hmov : movws.map decodeA64 = insts.map some) (hrd : ∀ i ∈ insts, instRd i = some 1)
    (hmrun : ∀ x0, MovRun x0 insts (BitVec.ofNat 64 frame))
    (dbl : decodeA64 wbl = some (.branch true imm26))
    (htgt : brTarget (s.pc + 4 * (6 + ws69.length + movws.length)) imm26.toInt = some tgt)
    (hc : CodeAt code s.pc ([a1, a2, a3, a4, a5] ++ ws69 ++ [a10] ++ movws ++ [wbl])) :
    Star (a64LTS code) s []
      { s with pc := tgt, sp := s.mem.read64 (s.x 28 + 24) - 80,
               x := Function.update (Function.update (Function.update (Function.update s.x 16 (s.mem.read64 (s.x 28 + 24))) 0 (s.x 28)) 1 (BitVec.ofNat 64 frame)) 30 (BitVec.ofNat 64 (s.pc + 4 * (6 + ws69.length + movws.length) + 4)),
               mem := storeSeq (s.mem.write64 (s.x 28 + 88) s.sp) (s.mem.read64 (s.x 28 + 24) - 80) 0 (([0, 1, 2, 3, 4, 5, 6, 7, 30] : List Nat).map s.x) } := by
  obtain ⟨hcA, hcB⟩ := codeAt_append hc
  obtain ⟨hcA, hcM⟩ := codeAt_append hcA
  obtain ⟨hcA, hc10⟩ := codeAt_append hcA
  obtain ⟨hc15, hc69⟩ := codeAt_append hcA
  set os := s.mem.read64 (s.x 28 + 24) with hos
  set M2 := s.mem.write64 (s.x 28 + 88) s.sp with hM2
  -- 1: x16 := sp
  let t1 : A64St := { s with pc := s.pc + 4, x := Function.update s.x 16 s.sp }
  have r1 : Star (a64LTS code) s [] t1 := star_eq (star_one (mov_sp_step (codeAt_head hc15) d1))
    (by simp [t1, A64St.wsp, A64St.rsp, A64St.adv]; congr)
  -- 2: [x28 + 88] := x16
  let t2 : A64St := { t1 with pc := s.pc + 8, mem := M2 }
  have r2 : Star (a64LTS code) t1 [] t2 := star_eq (star_one (str_base_step (by decide)
    (by decide) (codeAt_head (codeAt_tail hc15)) d2)) (by
      simp [t1, t2, hM2, Nat.add_assoc]; congr)
  -- 3: x16 := [x28 + 24]
  let t3 : A64St := { t2 with pc := s.pc + 12, x := Function.update s.x 16 os }
  have r3 : Star (a64LTS code) t2 [] t3 := by
    have hp : t2.pc = s.pc + 4 * 2 := by simp [t2]
    have hc3 := codeAt_tail (codeAt_tail hc15)
    rw [show s.pc + 4 + 4 = t2.pc by simp [t2, Nat.add_assoc]] at hc3
    refine star_eq (star_one (ldr_base_step (by decide) (by decide) (codeAt_head hc3) d3)) ?_
    have hr : M2.read64 (s.x 28 + 24#64) = os := by rw [hM2]; exact ctx_far _ _ _
    simp [t2, t3, t1, Nat.add_assoc, hr]; congr
  -- 4: sp := x16
  let t4 : A64St := { t3 with pc := s.pc + 16, sp := os }
  have r4 : Star (a64LTS code) t3 [] t4 := by
    have hc4 := codeAt_tail (codeAt_tail (codeAt_tail hc15))
    rw [show s.pc + 4 + 4 + 4 = t3.pc by simp [t3, t2, Nat.add_assoc]] at hc4
    refine star_eq (star_one (mov_sp_step (codeAt_head hc4) d4)) ?_
    simp [t3, t4, t2, t1, A64St.wsp, A64St.rsp, A64St.adv, Nat.add_assoc]; congr
  -- 5: stp x0, x1, [sp, #-80]!
  let t5 : A64St := { t4 with pc := s.pc + 20, sp := os - 80, mem := (M2.write64 (os - 80) (s.x 0)).write64 (os - 80 + 8) (s.x 1) }
  have r5 : Star (a64LTS code) t4 [] t5 := by
    have hc5 := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hc15)))
    rw [show s.pc + 4 + 4 + 4 + 4 = t4.pc by simp [t4, t3, t2, Nat.add_assoc]] at hc5
    refine star_eq (star_one (stp_pre80_step (by decide) (by decide) (codeAt_head hc5) d5)) ?_
    simp [t5, t4, t3, t2, t1, Nat.add_assoc]; congr
  -- 6..9: stp x2..x7, str x30
  let t9 : A64St := { t5 with pc := t5.pc + 4 * ws69.length, mem := storeSeq t5.mem t5.sp 16 (([2, 3, 4, 5, 6, 7, 30] : List Nat).map t5.x) }
  have r9 : Star (a64LTS code) t5 [] t9 := by
    apply h69
    convert hc69 using 1
  -- 10: mov x0, x28
  let t10 : A64St := { t9 with pc := t9.pc + 4, x := Function.update t9.x 0 (s.x 28) }
  have r10 : Star (a64LTS code) t9 [] t10 := by
    have hc10' : CodeAt code t9.pc [a10] := by convert hc10 using 1; simp [t9, t5]; ring
    have he := ExecA64.logicReg (s := t9) (opc := 1) (sh := 0) (rd := 0) (rn := 31) (rm := 28)
      (amt := 0)
    refine star_eq (star_one (a64_step (codeAt_head hc10') d10 he)) ?_
    simp [t10, t9, t5, t4, t3, t2, t1, A64St.wz, A64St.rz, A64St.adv, logicOp, shiftReg]; congr
  -- mov_imm x1, frame
  have r11 := movrun_exec code 1#5 (by decide) movws insts t10 (BitVec.ofNat 64 frame)
    (by convert hcM using 1; simp [t10, t9, t5]; ring) hmov hrd (hmrun _)
  -- bl
  set t11 : A64St := { t10 with pc := t10.pc + 4 * movws.length, x := Function.update t10.x (1#5 : Reg).toNat (BitVec.ofNat 64 frame) } with ht11
  have hpc11 : t11.pc = s.pc + 4 * (6 + ws69.length + movws.length) := by
    simp [t11, t10, t9, t5]; ring
  have r12 : Star (a64LTS code) t11 [] { t11.wz 30 (BitVec.ofNat 64 (t11.pc + 4)) with pc := tgt } := by
    have hcb : CodeAt code t11.pc [wbl] := by convert hcB using 1; rw [hpc11]; simp; ring
    exact star_one (a64_step (codeAt_head hcb) dbl (ExecA64.branchLink (by rw [hpc11]; exact htgt)))
  refine star_eq (star_trans0 r1 (star_trans0 r2 (star_trans0 r3 (star_trans0 r4 (star_trans0 r5
    (star_trans0 r9 (star_trans0 r10 (star_trans0 r11 r12)))))))) ?_
  rw [hpc11]
  simp [t11, t10, t9, t5, t4, t3, t2, t1, A64St.wz, storeSeq, hM2]
  congr


theorem codeAt_head1 {code : List Std.U8} {p : Nat} {w : BitVec 32} {ws : List (BitVec 32)}
    (h : CodeAt code p (w :: ws)) : CodeAt code p [w] :=
  (codeAt_append (ws1 := [w]) (ws2 := ws) h).1

/-- Registers after the `GrowStack` suffix: `x0..x7` and LR reloaded from `[sp + 8k]` (LR from
`[sp + 64]`), `x16` the saved stack pointer, everything else unchanged. -/
def growRestore (x : Nat → BitVec 64) (M : Memory) (sp saved : BitVec 64) : Nat → BitVec 64 :=
  Function.update (Function.update (Function.update (loadSeq (loadSeq (loadSeq (loadSeq x M sp 64 [30]) M sp 48 [6, 7]) M sp 32 [4, 5]) M sp 16 [2, 3]) 0 (M.read64 sp)) 1 (M.read64 (sp + 8))) 16 saved

/-- The **`GrowStack` suffix** from the return address, in whatever state `beamrt_grow_stack`
returns (the thunk contract fixes `sp`, `x28` and the save area): `x0..x7` and LR are reloaded
from `[sp + 8k]` / `[sp + 64]`, then `SP` (and `x16`) are restored from `ctx.saved_sp`
(`[x28, #88]`). Memory and NZCV are unchanged. -/
theorem a64_grow_suffix_run {code : List Std.U8} {u : A64St} {b1 b2 b3 b4 b5 b6 b7 : BitVec 32}
    (h1 : LoadsRun [b1] 64 [30]) (h2 : LoadsRun [b2] 48 [6, 7]) (h3 : LoadsRun [b3] 32 [4, 5])
    (h4 : LoadsRun [b4] 16 [2, 3])
    (d5 : decodeA64 b5 = some (.pair true 1 0 1 31 10))
    (d6 : decodeA64 b6 = some (.ldStImm true false 16 28 11))
    (d7 : decodeA64 b7 = some (.addSubImm false false false 31 16 0))
    (hc : CodeAt code u.pc [b1, b2, b3, b4, b5, b6, b7]) :
    Star (a64LTS code) u []
      { u with pc := u.pc + 28, sp := u.mem.read64 (u.x 28 + 88),
               x := growRestore u.x u.mem u.sp (u.mem.read64 (u.x 28 + 88)) } := by
  have c1 := hc
  have c2 := codeAt_tail c1; have c3 := codeAt_tail c2; have c4 := codeAt_tail c3
  have c5 := codeAt_tail c4; have c6 := codeAt_tail c5; have c7 := codeAt_tail c6
  let M := u.mem
  let sp := u.sp
  let x1 := loadSeq u.x M sp 64 [30]
  let x2 := loadSeq x1 M sp 48 [6, 7]
  let x3 := loadSeq x2 M sp 32 [4, 5]
  let x4 := loadSeq x3 M sp 16 [2, 3]
  have hx4_28 : x4 28 = u.x 28 := by simp [x4, x3, x2, x1, loadSeq, Function.update]
  let s1 : A64St := { u with pc := u.pc + 4, x := x1 }
  have r1 : Star (a64LTS code) u [] s1 := h1 code u (codeAt_head1 c1)
  let s2 : A64St := { u with pc := u.pc + 8, x := x2 }
  have r2 : Star (a64LTS code) s1 [] s2 := star_eq (h2 code s1 (by simpa [s1, Nat.add_assoc] using codeAt_head1 c2))
    rfl
  let s3 : A64St := { u with pc := u.pc + 12, x := x3 }
  have r3 : Star (a64LTS code) s2 [] s3 := star_eq (h3 code s2 (by simpa [s2, Nat.add_assoc] using codeAt_head1 c3))
    rfl
  let s4 : A64St := { u with pc := u.pc + 16, x := x4 }
  have r4 : Star (a64LTS code) s3 [] s4 := star_eq (h4 code s3 (by simpa [s3, Nat.add_assoc] using codeAt_head1 c4))
    rfl
  let s5 : A64St := { u with pc := u.pc + 20, sp := sp + 80, x := Function.update (Function.update x4 0 (M.read64 sp)) 1 (M.read64 (sp + 8)) }
  have r5 : Star (a64LTS code) s4 [] s5 := by
    have c5' : CodeAt code s4.pc [b5, b6, b7] := by simpa [s4, Nat.add_assoc] using c5
    refine star_eq (star_one (ldp_post80_step (by decide) (by decide) (by decide)
      (codeAt_head c5') d5)) ?_
    simp [s4, s5, M, sp, Nat.add_assoc]; congr
  let sv := M.read64 (u.x 28 + 88)
  let s6 : A64St := { s5 with pc := u.pc + 24, x := Function.update s5.x 16 sv }
  have r6 : Star (a64LTS code) s5 [] s6 := by
    have c6' : CodeAt code s5.pc [b6, b7] := by simpa [s5, Nat.add_assoc] using c6
    refine star_eq (star_one (ldr_base_step (by decide) (by decide) (codeAt_head c6') d6)) ?_
    have h28 : s5.x 28 = u.x 28 := by simp [s5, Function.update, hx4_28]
    simp only [s6, sv]
    simp [s5, M, sp, h28, Nat.add_assoc]; congr
  let s7 : A64St := { s6 with pc := u.pc + 28, sp := sv }
  have r7 : Star (a64LTS code) s6 [] s7 := by
    have c7' : CodeAt code s6.pc [b7] := by simpa [s6, s5, Nat.add_assoc] using c7
    refine star_eq (star_one (mov_sp_step (codeAt_head c7') d7)) ?_
    simp [s6, s7, s5, A64St.wsp, A64St.rsp, A64St.adv, Nat.add_assoc]; congr
  refine star_eq (star_trans0 r1 (star_trans0 r2 (star_trans0 r3 (star_trans0 r4 (star_trans0 r5
    (star_trans0 r6 r7)))))) ?_
  simp [s7, s6, s5, growRestore, sv, M, sp, x4, x3, x2, x1]
  congr


/-! ## What the extracted `emit_op` writes for `GrowStack` -/

theorem buf_len4 {e e' : encode.aarch64.A64Emitter} {w : BitVec 32}
    (h : e'.buf.val = e.buf.val ++ le32 w) : e'.buf.val.length = e.buf.val.length + 4 := by
  rw [h]; simp [le32]

theorem off_saved_sp : encode.CTX_OFF_SAVED_SP.val = 88 := by rw [encode.CTX_OFF_SAVED_SP]; rfl
theorem off_os_sp : encode.CTX_OFF_SCHED_OS_SP.val = 24 := by rw [encode.CTX_OFF_SCHED_OS_SP]; rfl
theorem ctx_r5 : encode.aarch64.CTX.bv.setWidth 5 = 28 := by rw [encode.aarch64.CTX]; decide
theorem lr_r5 : encode.aarch64.LR.bv.setWidth 5 = 30 := by rw [encode.aarch64.LR]; decide
theorem ctx_val : encode.aarch64.CTX.val = 28 := by rw [encode.aarch64.CTX]; rfl

theorem scaled88 : ScaledOff encode.CTX_OFF_SAVED_SP := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [off_saved_sp] <;> decide
theorem scaled24 : ScaledOff encode.CTX_OFF_SCHED_OS_SP := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [off_os_sp] <;> decide

/-- **`GrowStack frame`**: the extracted `emit_op` appends `pre ++ [bl 0] ++ post` (recording a
`GrowStack` relocation at the `bl`), where `pre` (≤ 14 words) runs, for any patched `bl`
target, as `a64_grow_prefix_run` and `post` (7 words) as `a64_grow_suffix_run`. -/
theorem a64_emit_growStack (e : encode.aarch64.A64Emitter) (st : encode.aarch64.OpsState)
    (ops : Slice mach.MachOp) (i : Std.Usize) (pb : Std.U32) (frame : Std.U32)
    (hop : ops.val[i.val]? = some (.GrowStack frame)) (hbuf : e.buf.val.length + 128 ≤ U32.max)
    (hrel : st.relocs.val.length + 1 ≤ U32.max) :
    ∃ (e' : encode.aarch64.A64Emitter) (st' : encode.aarch64.OpsState) (pre : List (BitVec 32)) (wbl : BitVec 32) (post : List (BitVec 32)) (pos : Std.U32),
      encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st') ∧
      e'.buf.val = e.buf.val ++ (pre.map le32).flatten ++ le32 wbl ++ (post.map le32).flatten ∧
      decodeA64 wbl = some (.branch true 0) ∧
      st' = { st with relocs := st'.relocs } ∧
      st'.relocs.val = st.relocs.val ++ [.GrowStack pos] ∧
      pos.val = e.buf.val.length + 4 * pre.length ∧ pre.length ≤ 14 ∧ post.length = 7 ∧
      (∀ code (s : A64St) (wbl' : BitVec 32) (imm26 : BitVec 26) (tgt : Nat),
        decodeA64 wbl' = some (.branch true imm26) →
        brTarget (s.pc + 4 * pre.length) imm26.toInt = some tgt →
        CodeAt code s.pc (pre ++ [wbl']) →
        Star (a64LTS code) s []
          { s with pc := tgt, sp := s.mem.read64 (s.x 28 + 24) - 80,
                   x := Function.update (Function.update (Function.update (Function.update s.x 16 (s.mem.read64 (s.x 28 + 24))) 0 (s.x 28)) 1 (BitVec.ofNat 64 frame.val)) 30 (BitVec.ofNat 64 (s.pc + 4 * pre.length + 4)),
                   mem := storeSeq (s.mem.write64 (s.x 28 + 88) s.sp) (s.mem.read64 (s.x 28 + 24) - 80) 0 (([0, 1, 2, 3, 4, 5, 6, 7, 30] : List Nat).map s.x) }) ∧
      (∀ code (u : A64St), CodeAt code u.pc post →
        Star (a64LTS code) u []
          { u with pc := u.pc + 28, sp := u.mem.read64 (u.x 28 + 88),
                   x := growRestore u.x u.mem u.sp (u.mem.read64 (u.x 28 + 88)) }) := by
  -- prefix words
  obtain ⟨w1, hw1, hd1⟩ := addsub_imm_spec false false encode.aarch64.IP0 encode.aarch64.SP 0#u32 false
  rw [ip0_5, sp_r5] at hd1
  obtain ⟨e1, he1, hb1⟩ := w_spec e w1 (by omega)
  have l1 := buf_len4 hb1
  obtain ⟨e2, w2, he2, hb2, hd2⟩ := store_scaled_spec e1 encode.aarch64.IP0 encode.aarch64.CTX
    encode.CTX_OFF_SAVED_SP (by rw [encode.aarch64.IP0]; decide) scaled88 (by omega)
  rw [ip0_5, ctx_r5, off_saved_sp] at hd2
  have l2 := buf_len4 hb2
  obtain ⟨e3, w3, he3, hb3, hd3⟩ := load_scaled_spec e2 encode.aarch64.IP0 encode.aarch64.CTX
    encode.CTX_OFF_SCHED_OS_SP (by rw [encode.aarch64.IP0]; decide) scaled24 (by omega)
  rw [ip0_5, ctx_r5, off_os_sp] at hd3
  have l3 := buf_len4 hb3
  obtain ⟨w4, hw4, hd4⟩ := addsub_imm_spec false false encode.aarch64.SP encode.aarch64.IP0 0#u32 false
  rw [ip0_5, sp_r5] at hd4
  obtain ⟨e4, he4, hb4⟩ := w_spec e3 w4 (by omega)
  have l4 := buf_len4 hb4
  obtain ⟨w5, hw5, hd5⟩ := stp_pre_spec 0#u8 1#u8 encode.aarch64.SP (-80)#i32
  rw [sp_r5] at hd5
  obtain ⟨e5, he5, hb5⟩ := w_spec e4 w5 (by omega)
  have l5 := buf_len4 hb5
  obtain ⟨w6, hw6, hr6⟩ := stp_slot 2#u8 3#u8 16#i32 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨e6, he6, hb6⟩ := w_spec e5 w6 (by omega)
  have l6 := buf_len4 hb6
  obtain ⟨w7, hw7, hr7⟩ := stp_slot 4#u8 5#u8 32#i32 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨e7, he7, hb7⟩ := w_spec e6 w7 (by omega)
  have l7 := buf_len4 hb7
  obtain ⟨w8, hw8, hr8⟩ := stp_slot 6#u8 7#u8 48#i32 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨e8, he8, hb8⟩ := w_spec e7 w8 (by omega)
  have l8 := buf_len4 hb8
  obtain ⟨w9, hw9, hd9⟩ := str_uimm_spec encode.aarch64.LR encode.aarch64.SP 64#u32
  rw [lr_r5, sp_r5] at hd9
  obtain ⟨e9, he9, hb9⟩ := w_spec e8 w9 (by omega)
  have l9 := buf_len4 hb9
  obtain ⟨w10, hw10, hd10⟩ := mov_reg_spec 0#u8 encode.aarch64.CTX
  rw [ctx_r5] at hd10
  obtain ⟨e10, he10, hb10⟩ := w_spec e9 w10 (by omega)
  have l10 := buf_len4 hb10
  obtain ⟨e11, movws, insts, he11, hb11, hl11, hdm, hrd, hmrun⟩ :=
    mov_imm_spec e10 1#u8 (UScalar.cast .U64 frame) (by omega)
  have l11 : e11.buf.val.length = e10.buf.val.length + 4 * movws.length := by
    rw [hb11, List.length_append, flat_len]
  obtain ⟨wb, hwb, hdb⟩ := bl_spec 0#i32
  obtain ⟨e12, he12, hb12⟩ := w_spec e11 wb (by omega)
  have l12 := buf_len4 hb12
  -- suffix words
  obtain ⟨w13, hw13, hd13⟩ := ldr_uimm_spec encode.aarch64.LR encode.aarch64.SP 64#u32
  rw [lr_r5, sp_r5] at hd13
  obtain ⟨e13, he13, hb13⟩ := w_spec e12 w13 (by omega)
  have l13 := buf_len4 hb13
  obtain ⟨w14, hw14, hr14⟩ := ldp_slot 6#u8 7#u8 48#i32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨e14, he14, hb14⟩ := w_spec e13 w14 (by omega)
  have l14 := buf_len4 hb14
  obtain ⟨w15, hw15, hr15⟩ := ldp_slot 4#u8 5#u8 32#i32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨e15, he15, hb15⟩ := w_spec e14 w15 (by omega)
  have l15 := buf_len4 hb15
  obtain ⟨w16, hw16, hr16⟩ := ldp_slot 2#u8 3#u8 16#i32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨e16, he16, hb16⟩ := w_spec e15 w16 (by omega)
  have l16 := buf_len4 hb16
  obtain ⟨w17, hw17, hd17⟩ := ldp_post_spec 0#u8 1#u8 encode.aarch64.SP 80#i32
  rw [sp_r5] at hd17
  obtain ⟨e17, he17, hb17⟩ := w_spec e16 w17 (by omega)
  have l17 := buf_len4 hb17
  obtain ⟨e18, w18, he18, hb18, hd18⟩ := load_scaled_spec e17 encode.aarch64.IP0 encode.aarch64.CTX
    encode.CTX_OFF_SAVED_SP (by rw [encode.aarch64.IP0]; decide) scaled88 (by omega)
  rw [ip0_5, ctx_r5, off_saved_sp] at hd18
  have l18 := buf_len4 hb18
  obtain ⟨e19, he19, hb19⟩ := w_spec e18 w4 (by omega)
  -- normalised decodings
  have d2 : decodeA64 w2 = some (.ldStImm false false 16 28 11) := by rw [hd2]; rfl
  have d3 : decodeA64 w3 = some (.ldStImm true false 16 28 3) := by rw [hd3]; rfl
  have d5 : decodeA64 w5.bv = some (.pair false 3 0 1 31 118) := by rw [hd5]; decide
  have d9 : decodeA64 w9.bv = some (.ldStImm false false (BitVec.ofNat 5 30) 31
      (BitVec.ofNat 12 (64 / 8))) := by rw [hd9]; decide
  have d10 : decodeA64 w10.bv = some (.logicReg 1 0 0 31 28 0) := by rw [hd10]; decide
  have db : decodeA64 wb.bv = some (.branch true 0) := by rw [hdb]; decide
  have d13 : decodeA64 w13.bv = some (.ldStImm true false (BitVec.ofNat 5 30) 31
      (BitVec.ofNat 12 (64 / 8))) := by rw [hd13]; decide
  have d17 : decodeA64 w17.bv = some (.pair true 1 0 1 31 10) := by rw [hd17]; decide
  have d18 : decodeA64 w18 = some (.ldStImm true false 16 28 11) := by rw [hd18]; rfl
  have hrd' : ∀ i ∈ insts, instRd i = some 1 := fun i hi => by rw [hrd i hi]; decide
  have hfr : (UScalar.cast .U64 frame).bv = BitVec.ofNat 64 frame.val := by
    apply BitVec.eq_of_toNat_eq
    show (UScalar.cast .U64 frame).val = (BitVec.ofNat 64 frame.val).toNat
    rw [UScalar.cast_val_eq, BitVec.toNat_ofNat]; rfl
  have h69 : StoresRun [w6.bv, w7.bv, w8.bv, w9.bv] 16 [2, 3, 4, 5, 6, 7, 30] := by
    have a := storesRun_append (storesRun_append (storesRun_append
      (show StoresRun [w6.bv] 16 [2, 3] by simpa using hr6)
      (show StoresRun [w7.bv] 32 [4, 5] by simpa using hr7))
      (show StoresRun [w8.bv] 48 [6, 7] by simpa using hr8))
      (str_one (r := 30) (off := 64) (by decide) (by decide) (by decide) d9)
    simpa using a
  have hpos : (UScalar.cast .U32 (alloc.vec.Vec.len e11.buf) : Std.U32).val = e11.buf.val.length := by
    rw [UScalar.cast_val_eq]
    have hm := u32_max_eq
    simp [alloc.vec.Vec.len]
    omega
  let pre : List (BitVec 32) := [w1.bv, w2, w3, w4.bv, w5.bv, w6.bv, w7.bv, w8.bv, w9.bv, w10.bv] ++ movws
  let post : List (BitVec 32) := [w13.bv, w14.bv, w15.bv, w16.bv, w17.bv, w18, w4.bv]
  refine ⟨e19, { st with relocs := alloc.vec.Vec.from (st.relocs.val ++ [.GrowStack (UScalar.cast .U32 (alloc.vec.Vec.len e11.buf))]) (vec_len_ok _ (by simpa using hrel)) }, pre, wb.bv, post, UScalar.cast .U32 (alloc.vec.Vec.len e11.buf), ?_, ?_, db, rfl, by simp, ?_, by simp [pre]; omega, rfl, ?_, ?_⟩
  · unfold encode.aarch64.emit_op
    rw [slice_index_ok' ops i _ hop, bind_ok]
    dsimp only
    simp only [hw1, he1, he2, he3, hw4, he4, hw5, he5, hw6, he6, hw7, he7, hw8, he8, hw9, he9,
      hw10, he10, lift, he11, encode.aarch64.A64Emitter.pos, hwb, he12, push_ok _ _ hrel, hw13,
      he13, hw14, he14, hw15, he15, hw16, he16, hw17, he17, he18, he19, bind_ok]
  · rw [hb19, hb18, hb17, hb16, hb15, hb14, hb13, hb12, hb11, hb10, hb9, hb8, hb7, hb6, hb5,
      hb4, hb3, hb2, hb1]
    simp [pre, post]
  · rw [hpos, l11]; simp [pre]; omega
  · intro code s wbl' imm26 tgt hdb' htgt hc
    have hc' : CodeAt code s.pc ([w1.bv, w2, w3, w4.bv, w5.bv] ++ [w6.bv, w7.bv, w8.bv, w9.bv] ++
        [w10.bv] ++ movws ++ [wbl']) := by simpa [pre] using hc
    have := a64_grow_prefix_run (frame := frame.val) hd1 d2 d3 hd4 d5 h69 d10 hdm hrd'
      (fun x0 => by rw [← hfr]; exact (hmrun x0).1) hdb'
      (by rw [show 6 + [w6.bv, w7.bv, w8.bv, w9.bv].length + movws.length = pre.length by
            simp [pre]; omega]; exact htgt) hc'
    refine star_eq this ?_
    simp [pre]; ring_nf; congr
  · intro code u hc
    have hl13 : LoadsRun [w13.bv] 64 [30] := ldr_one (r := 30) (off := 64) (by decide) (by decide)
      (by decide) d13
    exact a64_grow_suffix_run hl13 (by simpa using hr14) (by simpa using hr15)
      (by simpa using hr16) d17 d18 hd4 hc

/-- `MachEv` (G1) ops whose production bytes have their ISA-level facts here: `a64_emit_frameEnter`, `a64_emit_frameExit`, `a64_emit_ret`, `a64_emit_growStack` + `a64_grow_prefix_run` / `a64_grow_suffix_run`, `a64_emit_trap` + `brk0_no_step` (`Trap.lean`).
Read by `top-obligations.sh`; the call ops' lemmas are in `A64Call.lean` / `A64CallEv.lean` (V1.5). -/
def EncodedEvA64 : beamc_core.mach.MachOp → Prop
  | .FrameEnter _ | .FrameExit _ | .Ret | .GrowStack _ | .Trap => True
  | .CallFunc _ _ | .CallInd _ _ | .TailJmpFunc _ | .TailJmpInd _ | .CallRt _ _ => True
  | _ => False

end BeamcProofs.Sim
