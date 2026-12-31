/- AArch64 `MachOp::LeaSym` (`adrp` + `add`), `MachOp::TailJmpInd` (`br`) and the `DivRem`
expansion (`sdiv` + `msub`/`mov`): decoded words and their execution. -/
import BeamcProofs.Sim.MachToIsa.A64BlockCore
import BeamcProofs.Sim.MachToIsa.A64Run
import BeamcProofs.EncodeAArch64.Emitter

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec.Mach

/-- The address `adrp d, (hi:lo)` followed by `add d, d, #imm12` materializes at `pc`. -/
def a64SymAddr (pc : Nat) (lo : BitVec 2) (hi : BitVec 19) (imm12 : BitVec 12) : BitVec 64 :=
  (BitVec.ofNat 64 pc &&& ~~~0xFFF#64) + ((hi ++ lo).signExtend 64 <<< 12) + imm12.setWidth 64

theorem a64_lea_sym_run {code : List Std.U8} {s : A64St} {w1 w2 : BitVec 32} {d : Reg}
    {lo : BitVec 2} {hi : BitVec 19} {imm12 : BitVec 12} (hd : d ≠ 31)
    (h1 : fetch32 code s.pc = some w1) (dec1 : decodeA64 w1 = some (.adr true d lo hi))
    (h2 : fetch32 code (s.pc + 4) = some w2)
    (dec2 : decodeA64 w2 = some (.addSubImm false false false d d imm12)) :
    ∃ t, Star (a64LTS code) s [] t ∧ t.pc = s.pc + 8 ∧
      t.x = Function.update s.x d.toNat (a64SymAddr s.pc lo hi imm12) ∧
      t.sp = s.sp ∧ t.mem = s.mem ∧ t.nzcv = s.nzcv := by
  have hd' : d ≠ 31#5 := hd
  let pg := (BitVec.ofNat 64 s.pc &&& ~~~0xFFF#64) + ((hi ++ lo).signExtend 64 <<< 12)
  let t1 : A64St := { s with pc := s.pc + 4, x := Function.update s.x d.toNat pg }
  have e1 : ExecA64 s (.adr true d lo hi) t1 := by
    have := ExecA64.adr (s := s) (page := true) (rd := d) (lo := lo) (hi := hi)
    simpa [A64St.wz, A64St.adv, hd', t1, pg] using this
  let t2 : A64St := { s with pc := s.pc + 8, x := Function.update s.x d.toNat (a64SymAddr s.pc lo hi imm12) }
  have e2 : ExecA64 t1 (.addSubImm false false false d d imm12) t2 := by
    have := ExecA64.addSubImm (s := t1) (sub := false) (flags := false) (lsl := false) (rd := d)
      (rn := d) (imm12 := imm12)
    simpa [A64St.wsp, A64St.rsp, A64St.adv, hd', t1, t2, pg, a64SymAddr, Nat.add_assoc] using this
  exact ⟨t2, (Star.single (a64_step h1 dec1 e1)).trans (Star.single (a64_step h2 dec2 e2)),
    rfl, rfl, rfl, rfl, rfl⟩

/-- `br r` transfers control to the register's value and changes nothing else. -/
theorem a64_br_run {code : List Std.U8} {s : A64St} {w : BitVec 32} {r : Reg}
    (h : fetch32 code s.pc = some w) (dec : decodeA64 w = some (.br r)) :
    Star (a64LTS code) s [] { s with pc := (s.rz r).toNat } :=
  Star.single (a64_step h dec ExecA64.br)

/-- With no `MIN / -1` overflow, the truncated quotient is `sdiv`. -/
theorem ofInt_tdiv_sdiv (a b : BitVec 64) (hov : a ≠ BitVec.intMin 64 ∨ b ≠ -1) :
    BitVec.ofInt 64 (a.toInt.tdiv b.toInt) = a.sdiv b := by
  rw [← BitVec.toInt_sdiv_of_ne_or_ne a b hov, BitVec.ofInt_toInt]

/-- The remainder is `a - (a / b) * b` (what `msub` computes). -/
theorem srem_eq_sub_sdiv (a b : BitVec 64) (hov : a ≠ BitVec.intMin 64 ∨ b ≠ -1) :
    a.srem b = a - a.sdiv b * b := by
  calc a.srem b = BitVec.ofInt 64 (a.srem b).toInt := BitVec.ofInt_toInt.symm
    _ = BitVec.ofInt 64 (a.toInt - b.toInt * a.toInt.tdiv b.toInt) := by
      rw [BitVec.toInt_srem, Int.tmod_def]
    _ = a - a.sdiv b * b := by
      rw [sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_mul, BitVec.ofInt_toInt,
        BitVec.ofInt_toInt, ofInt_tdiv_sdiv a b hov, mul_comm, ← sub_eq_add_neg]

/-- `sdiv x16, x17, x15` then `msub x17, x16, x15, x17` (remainder) or `mov x17, x16`
(quotient): `x17` gets the result, `x16` (the encoder scratch) is clobbered, nothing else
changes. -/
theorem a64_divrem_run {code : List Std.U8} {s : A64St} (rem : Bool) {w1 w2 : BitVec 32}
    (h1 : fetch32 code s.pc = some w1) (dec1 : decodeA64 w1 = some (.sdiv 16 17 15))
    (h2 : fetch32 code (s.pc + 4) = some w2)
    (dec2 : decodeA64 w2 = some (if rem then .mulAdd true 17 16 15 17 else .logicReg 1 0 17 31 16 0))
    (hov : s.x 17 ≠ BitVec.intMin 64 ∨ s.x 15 ≠ -1) :
    ∃ t, Star (a64LTS code) s [] t ∧ t.pc = s.pc + 8 ∧
      t.x = Function.update (Function.update s.x 16 (BitVec.sdiv (s.x 17) (s.x 15))) 17
        (divRemVal rem (s.x 17) (s.x 15)) ∧
      t.sp = s.sp ∧ t.mem = s.mem ∧ t.nzcv = s.nzcv := by
  let q := BitVec.ofInt 64 ((s.rz 17).toInt.tdiv (s.rz 15).toInt)
  let t1 := (s.wz 16 q).adv
  have hq : q = BitVec.sdiv (s.x 17) (s.x 15) := by
    simp only [q, A64St.rz]; exact ofInt_tdiv_sdiv _ _ hov
  have step1 : (a64LTS code).step s none t1 := a64_step h1 dec1 ExecA64.sdiv
  have hp1 : t1.pc = s.pc + 4 := rfl
  have x1 : t1.x = Function.update s.x 16 q := by simp [t1, A64St.adv, A64St.wz]
  cases rem
  · let t2 := (t1.wz 17 (logicOp 1 (t1.rz 31) (shiftReg 0 (t1.rz 16) 0))).adv
    have step2 : (a64LTS code).step t1 none t2 :=
      a64_step (hp1 ▸ h2) dec2 (ExecA64.logicReg (s := t1) (opc := 1) (sh := 0)
        (rd := 17) (rn := 31) (rm := 16) (amt := 0))
    refine ⟨t2, (Star.single step1).trans (Star.single step2), rfl, ?_, rfl, rfl, rfl⟩
    simp [t2, A64St.adv, A64St.wz, A64St.rz, x1, logicOp, shiftReg, divRemVal, hq]
  · let t2 := (t1.wz 17 (t1.rz 17 - t1.rz 16 * t1.rz 15)).adv
    have step2 : (a64LTS code).step t1 none t2 :=
      a64_step (hp1 ▸ h2) dec2 (ExecA64.mulAdd (s := t1) (sub := true) (rd := 17) (rn := 16) (rm := 15) (ra := 17))
    refine ⟨t2, (Star.single step1).trans (Star.single step2), rfl, ?_, rfl, rfl, rfl⟩
    simp [t2, A64St.adv, A64St.wz, A64St.rz, x1, divRemVal, hq, srem_eq_sub_sdiv _ _ hov]

/-! ### `PrimDesc`: `emit_primitive_id` writes `movz` (and `movk` for wide ids) -/

/-- The instructions of `emit_primitive_id dst _ wide` once the primitive table has patched the
id fields: `movz dst, lo` and, for wide ids, `movk dst, hi, lsl 16`. -/
def a64PrimInsts (d : Reg) (lo hi : BitVec 16) (wide : Bool) : List Inst :=
  .movWide 2 d lo 0 :: if wide then [.movWide 3 d hi 1] else []

/-- The id the patched words put in `dst`. -/
def a64PrimId (lo hi : BitVec 16) (wide : Bool) : BitVec 64 :=
  if wide then (hi ++ lo).setWidth 64 else lo.setWidth 64

theorem a64_prim_movrun (x : BitVec 64) (d : Reg) (lo hi : BitVec 16) (wide : Bool) :
    MovRun x (a64PrimInsts d lo hi wide) (a64PrimId lo hi wide) := by
  cases wide
  · refine ⟨lo.setWidth 64, Or.inl ⟨rfl, by simp⟩, ?_⟩
    simp [MovRun, a64PrimId]
  · refine ⟨lo.setWidth 64, Or.inl ⟨rfl, by simp⟩, ?_⟩
    refine ⟨(hi ++ lo).setWidth 64, Or.inr (Or.inr ⟨rfl, ?_⟩), by simp [MovRun, a64PrimId]⟩
    show (hi ++ lo).setWidth 64 = (lo.setWidth 64 &&& ~~~(0xFFFF#64 <<< (16 * (1 : BitVec 2).toNat))) |||
      (hi.setWidth 64 <<< (16 * (1 : BitVec 2).toNat))
    simp only [show (1 : BitVec 2).toNat = 1 from rfl]
    bitblast

theorem a64_prim_run {code : List Std.U8} {s : A64St} {d : Reg} (hd : d ≠ 31)
    {lo hi : BitVec 16} {wide : Bool} {ws : List (BitVec 32)} (hc : CodeAt code s.pc ws)
    (hdec : ws.map decodeA64 = (a64PrimInsts d lo hi wide).map some) :
    Star (a64LTS code) s []
      { s with pc := s.pc + 4 * ws.length,
               x := Function.update s.x d.toNat (a64PrimId lo hi wide) } :=
  movrun_exec code d hd ws _ s _ hc hdec
    (by cases wide <;> simp [a64PrimInsts, instRd]) (a64_prim_movrun _ d lo hi wide)

/-! ### Mach blocks -/

/-- `MachOp::DivRem` on AArch64 (scratch pair `x17`/`x15`, no stack saves). -/
theorem a64_divrem_block (rem : Bool) {w1 w2 : BitVec 32}
    (dec1 : decodeA64 w1 = some (.sdiv 16 17 15))
    (dec2 : decodeA64 w2 = some (if rem then .mulAdd true 17 16 15 17 else .logicReg 1 0 17 31 16 0)) :
    BlockA64 [w1, w2] (effOp (.DivRem rem))
      (fun m => EffPre (.DivRem rem) m ∧ m.env.div = some ⟨17, 15, false⟩) := by
  intro code p s m hc hp hr ⟨hdef, henv⟩
  have h15 : s.x 15 = m.regs 15 := hr.tracked 15 (.inl ⟨by decide, by decide, by decide⟩)
  have h17 : s.x 17 = m.regs 17 := hr.x17
  simp only [EffPre, MState.divDefined, MState.divCfg, henv, Option.getD_some, Option.isSome_some,
    true_and] at hdef
  obtain ⟨_, hov⟩ := hdef
  obtain ⟨t, run, pc, regs, sp, mem, nz⟩ := a64_divrem_run (s := s) (code := code) rem
    (hp ▸ codeAt_head hc) dec1 (hp ▸ codeAt_head (codeAt_tail hc)) dec2 (by rw [h15, h17]; exact hov)
  refine ⟨t, run, by simp [pc, hp], ?_⟩
  simp only [effOp, MState.divRem, MState.divCfg, henv, Option.getD_some, Bool.false_eq_true,
    ite_false]
  refine ⟨fun r hr' => ?_, fun a b hab => ?_, ?_, ?_, fun ov hov' => ?_, fun src hs => ?_, ?_,
    hr.flagless⟩
  · have h16 : r ≠ 16 := by rcases hr' with ⟨_, h, _⟩ | ⟨h, _⟩ <;> omega
    have h17' : r ≠ 17 := by rcases hr' with ⟨_, _, h⟩ | ⟨h, _⟩ <;> omega
    rw [regs]
    simp [MState.set, MState.setFlags, Function.update, h16, h17', hr.tracked r hr']
  · simp [MState.set, MState.setFlags] at hab
  · rw [sp, hr.sp]; simp [MState.set, MState.setFlags, Function.update]
  · rw [mem, hr.mem]
  · simp [MState.set, MState.setFlags] at hov'
  · simp [MState.set, MState.setFlags] at hs
  · rw [regs]; simp [MState.set, MState.setFlags, h15, h17]

/-- `MachOp::LeaSym` on AArch64: with the `adrp`/`add` fields giving the symbol's address
(`env.syms sym`, the relation `verify_encoded` checks), the pair implements the op at the address
it sits at. -/
theorem a64_leaSym_block {code : List Std.U8} {s : A64St} {m : MState} {d : Std.U8}
    {sym : mach.SymRef} {w1 w2 : BitVec 32} {lo : BitVec 2} {hi : BitVec 19} {imm12 : BitVec 12}
    (hd : A64Reg d.val) (hc : CodeAt code s.pc [w1, w2])
    (dec1 : decodeA64 w1 = some (.adr true (d.bv.setWidth 5) lo hi))
    (dec2 : decodeA64 w2 = some (.addSubImm false false false (d.bv.setWidth 5) (d.bv.setWidth 5) imm12))
    (hr : RegsRel m s) (htarget : a64SymAddr s.pc lo hi imm12 = m.env.syms sym) :
    ∃ s', Star (a64LTS code) s [] s' ∧ s'.pc = s.pc + 8 ∧ RegsRel (effOp (.LeaSym d sym) m) s' := by
  obtain ⟨t, run, pc, regs, sp, mem, nz⟩ := a64_lea_sym_run (r5_ne31 d hd.1) (codeAt_head hc) dec1
    (codeAt_head (codeAt_tail hc)) dec2
  refine ⟨t, run, pc, ?_⟩
  simp only [effOp]
  rw [← htarget]
  rw [r5_toNat d (by have := hd.1; omega)] at regs
  exact rel_congr (rel_write_keep hr (.inl hd) _) regs nz sp mem

/-- `MachOp::PrimDesc` on AArch64: with the id fields holding the descriptor's global id
(`env.prims l`), `movz` (and `movk` for wide ids) implement the op. -/
theorem a64_primDesc_block (d : Std.U8) (l : Std.U32) (lo hi : BitVec 16) (wide : Bool)
    (hd : A64Reg d.val) {ws : List (BitVec 32)}
    (hdec : ws.map decodeA64 = (a64PrimInsts (d.bv.setWidth 5) lo hi wide).map some) :
    BlockA64 ws (effOp (.PrimDesc d l))
      (fun m => EffPre (.PrimDesc d l) m ∧ m.env.prims l = a64PrimId lo hi wide) := by
  intro code p s m hc hp hr ⟨_, hid⟩
  have run := a64_prim_run (r5_ne31 d hd.1) (hp ▸ hc) hdec
  rw [r5_toNat d (by have := hd.1; omega)] at run
  refine ⟨_, run, by rw [hp], ?_⟩
  simp only [effOp, hid]
  exact rel_congr (rel_write_keep hr (.inl hd) _) rfl rfl

/-- `MachOp::TailJmpInd` on AArch64: `br r` moves to the register's value and changes no
register, flag or memory; its successor is a `MachEv` tail edge. -/
theorem a64_tailJmpInd_run {code : List Std.U8} {s : A64St} {w : BitVec 32} {r : Std.U8}
    (hr : r.val < 31) (h : fetch32 code s.pc = some w)
    (dec : decodeA64 w = some (.br (r.bv.setWidth 5))) :
    Star (a64LTS code) s [] { s with pc := (s.x r.val).toNat } := by
  have := a64_br_run h dec
  rwa [show s.rz (r.bv.setWidth 5) = s.x r.val by
    unfold A64St.rz; rw [ite_eq_right (r5_ne31 r hr), r5_toNat r (by omega)]] at this

/-! ### What the extracted `emit_op` writes -/

/-- The `DivRem` arm: `sdiv x16, x17, x15`, then `msub x17, x16, x15, x17` or `mov x17, x16`. -/
theorem a64_emit_divrem (e : encode.aarch64.A64Emitter) (st : encode.aarch64.OpsState)
    (ops : Slice mach.MachOp) (i : Std.Usize) (pb : Std.U32) (rem : Bool)
    (hop : ops.val[i.val]? = some (.DivRem rem)) (h : e.buf.val.length + 8 ≤ U32.max) :
    ∃ e' w1 w2, encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ ([w1, w2].map le32).flatten ∧
      decodeA64 w1 = some (.sdiv 16 17 15) ∧
      decodeA64 w2 = some (if rem then .mulAdd true 17 16 15 17 else .logicReg 1 0 17 31 16 0) := by
  obtain ⟨a, ha, hda⟩ := sdiv_spec 16#u8 17#u8 15#u8
  obtain ⟨e1, he1, hb1⟩ := w_spec e a (by omega)
  cases rem
  · obtain ⟨b, hb, hdb⟩ := mov_reg_spec 17#u8 16#u8
    obtain ⟨e2, he2, hb2⟩ := w_spec e1 b (by rw [hb1]; simp [le32]; omega)
    refine ⟨e2, a.bv, b.bv, ?_, by rw [hb2, hb1]; simp, hda, hdb⟩
    simp only [encode.aarch64.emit_op, slice_index_ok' ops i _ hop, bind_ok, encode.aarch64.IP0,
      encode.aarch64.S0, encode.aarch64.S1, ha, he1, hb, he2, Bool.false_eq_true, ite_false]
  · obtain ⟨b, hb, hdb⟩ := msub_spec 17#u8 16#u8 15#u8 17#u8
    obtain ⟨e2, he2, hb2⟩ := w_spec e1 b (by rw [hb1]; simp [le32]; omega)
    refine ⟨e2, a.bv, b.bv, ?_, by rw [hb2, hb1]; simp, hda, hdb⟩
    simp only [encode.aarch64.emit_op, slice_index_ok' ops i _ hop, bind_ok, encode.aarch64.IP0,
      encode.aarch64.S0, encode.aarch64.S1, ha, he1, hb, he2, ite_true]

/-- The `TailJmpInd` arm: one `br`. -/
theorem a64_emit_tailJmpInd (e : encode.aarch64.A64Emitter) (st : encode.aarch64.OpsState)
    (ops : Slice mach.MachOp) (i : Std.Usize) (pb : Std.U32) (r : Std.U8)
    (hop : ops.val[i.val]? = some (.TailJmpInd r)) (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e' w, encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ le32 w ∧ decodeA64 w = some (.br (r.bv.setWidth 5)) := by
  obtain ⟨a, ha, hda⟩ := br_spec r
  obtain ⟨e1, he1, hb1⟩ := w_spec e a h
  exact ⟨e1, a.bv, by simp only [encode.aarch64.emit_op, slice_index_ok' ops i _ hop, bind_ok, ha, he1],
    hb1, hda⟩

/-- The `LeaSym` arm: `adrp dst, 0` and `add dst, dst, #0`, both fields recorded as relocations
(`SymPage`, `SymLo12`) that the linker fills. -/
theorem a64_emit_leaSym (e : encode.aarch64.A64Emitter) (st : encode.aarch64.OpsState)
    (ops : Slice mach.MachOp) (i : Std.Usize) (pb : Std.U32) (d : Std.U8) (sym : mach.SymRef)
    (hop : ops.val[i.val]? = some (.LeaSym d sym)) (h : e.buf.val.length + 8 ≤ U32.max)
    (hr : st.relocs.val.length + 2 ≤ U32.max) :
    ∃ e' st' w1 w2, encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st') ∧
      e'.buf.val = e.buf.val ++ ([w1, w2].map le32).flatten ∧
      decodeA64 w1 = some (.adr true (d.bv.setWidth 5) 0 0) ∧
      decodeA64 w2 = some (.addSubImm false false false (d.bv.setWidth 5) (d.bv.setWidth 5) 0) := by
  obtain ⟨a, ha, hda⟩ := adrp_spec d 0#i32
  obtain ⟨b, hb, hdb⟩ := addsub_imm_spec false false d d 0#u32 false
  obtain ⟨e1, he1, hb1⟩ := w_spec e a (by omega)
  obtain ⟨e2, he2, hb2⟩ := w_spec e1 b (by rw [hb1]; simp [le32]; omega)
  obtain ⟨p4, hp4, _⟩ := uadd_ok (UScalar.cast .U32 (alloc.vec.Vec.len e.buf)) 4#u32 (by
    have := h; simp only [alloc.vec.Vec.len] at *; scalar_tac)
  refine ⟨e2, _, a.bv, b.bv, by
    simp only [encode.aarch64.emit_op, slice_index_ok' ops i _ hop, bind_ok,
      encode.aarch64.A64Emitter.pos, ha, he1, hp4, hb, he2]
    simp (disch := (simp; omega)) only [push_ok, bind_ok]
    rfl, by rw [hb2, hb1]; simp, hda, hdb⟩

end BeamcProofs.Sim
