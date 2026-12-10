/- x86-64 `MachOp::LeaSym` (`lea r64, [rip + disp32]`) and `MachOp::TailJmpInd` (`jmp r64`):
the bytes the extracted `emit_op` writes, their decoding with the displacement field as the
encoded-image validator finds it, and their execution. -/
import BeamcProofs.Sim.MachToIsa.X86Block
import BeamcProofs.EncodeX86.DivRem
import BeamcProofs.EncodeX86.DecodeWords
import BeamcProofs.EncodeX86.MovImm

open Aeneas Aeneas.Std Result

namespace BeamcProofs.X86

open beamc_core BeamcProofs

/-- ModR/M of `lea dst, [rip + disp32]`: `mod = 00`, `r/m = 101`. -/
def modrmRip (d : Std.U8) : BitVec 8 := (d.bv &&& 7#8) <<< 3 ||| 5#8

/-- The `lea_rip` bytes with displacement field `disp` (the emitter writes `0`; the patched
image holds the value the validator checks). -/
def leaRipBytes (d : Std.U8) (disp : BitVec 32) : List Std.U8 :=
  [⟨rexByte true d 0#u8 0#u8⟩, 141#u8, ⟨modrmRip d⟩] ++ le32 disp

theorem leaRipBytes_length (d : Std.U8) (disp : BitVec 32) : (leaRipBytes d disp).length = 7 := by
  simp [leaRipBytes, le32]

/-- `X86Emitter::lea_rip dst` appends `leaRipBytes dst 0` (the returned position is that of the
displacement field). -/
theorem lea_rip_spec (e : Em) (d : Std.U8) (h : e.buf.val.length + 7 ≤ U32.max) :
    ∃ p e', encode.x86_64.X86Emitter.lea_rip e d = ok (p, e') ∧
      e'.buf.val = e.buf.val ++ leaRipBytes d 0 := by
  unfold encode.x86_64.X86Emitter.lea_rip
  simp (disch := decide) only [ushl_lit, lift, bind_ok]
  obtain ⟨e1, he1, hb1⟩ := rex_emits e true d 0#u8 0#u8 false (by omega)
  rw [rexBytes_w] at hb1
  obtain ⟨e2, he2, hb2⟩ := b_emits e1 141#u8 (by rw [hb1]; simp; omega)
  obtain ⟨e3, he3, hb3⟩ := b_emits e2 (⟨(d &&& 7#u8).bv <<< 3⟩ ||| 5#u8)
    (by rw [hb2, hb1]; simp; omega)
  obtain ⟨v, hv, hbv⟩ := put_u32_ok e3.buf 0#u32 (by rw [hb3, hb2, hb1]; simp; omega)
  refine ⟨alloc.vec.Vec.len e3.buf, { buf := v }, by simp only [he1, he2, he3, hv, bind_ok], ?_⟩
  change v.val = _
  rw [hbv, hb3, hb2, hb1]
  simp only [leaRipBytes, List.append_assoc, List.cons_append, List.nil_append]
  rfl

/-- `REX.W 8D /r` with a RIP-relative operand. -/
theorem decode_rex_lea_rip (rx m d0 d1 d2 d3 : BitVec 8) (hR : rx &&& 0xF8#8 = 0x48#8)
    (hM : m &&& 0xC7#8 = 0x05#8) :
    decodeX86 [rx, 0x8D#8, m, d0, d1, d2, d3] = some ⟨0#8, true, [0x8D#8],
      (rx.setWidth 4).extractLsb' 2 1 ++ m.extractLsb' 3 3, some (.rip (le32val d0 d1 d2 d3)), []⟩ := by
  have hw := rex_w_bit hR
  have hk : kind true [0x8D#8] = some (.modrm 0) := by decide
  have hC : ¬ (m &&& 0xC0#8 = 0xC0#8) := by
    intro h
    have h1 := congrArg (·.getLsbD 7) h
    have h2 := congrArg (·.getLsbD 7) hM
    simp at h1 h2
    simp_all
  simp only [decodeX86]
  decode_with2 hR, hM
  simp only [hw, hk, modrm, hM]
  simp [hC]

theorem rexByte_w_high (d : Std.U8) : rexByte true d 0#u8 0#u8 &&& 0xF8#8 = 0x48#8 := by
  simp only [rexByte, ite_true]; bitblast

/-- With the displacement field holding `disp`, the bytes decode as `lea dst, [rip + disp]`. -/
theorem lea_rip_decode (d : Std.U8) (disp : BitVec 32) :
    decodeX86 ((leaRipBytes d disp).map (·.bv)) =
      some ⟨0, true, [0x8D], d.bv.setWidth 4, some (.rip disp), []⟩ := by
  have h := decode_rex_lea_rip (rexByte true d 0#u8 0#u8) (modrmRip d) (disp.setWidth 8)
    ((disp >>> 8).setWidth 8) ((disp >>> 16).setWidth 8) ((disp >>> 24).setWidth 8)
    (rexByte_w_high d) (by simp only [modrmRip]; bitblast)
  rw [le32val_le32] at h
  refine (show decodeX86 ((leaRipBytes d disp).map (·.bv)) = _ from h).trans ?_
  simp only [modrmRip]
  x86_fields

/-! ### `PrimDesc`: `emit_primitive_id` writes `mov r32, imm32` with a patched id -/

/-- `mov dst32, id` (`[REX.B] B8+r id32`), the image of `emit_primitive_id dst _` once the
primitive table has patched the id field (the emitter writes `0`). -/
def primIdBytes (d : Std.U8) (id : BitVec 32) : List Std.U8 :=
  rexBytes false 0#u8 0#u8 d false ++ [⟨0xB8#8 ||| (d.bv &&& 7#8)⟩] ++ le32 id

/-- `X86Emitter::mov_ri dst 0`, the call `emit_primitive_id` makes, appends `primIdBytes dst 0`. -/
theorem mov_ri_zero_emits (e : Em) (d : Std.U8) (h : e.buf.val.length + 6 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.mov_ri e d 0#u64) e (primIdBytes d 0) := by
  have hl := rexBytes_length false 0#u8 0#u8 d false
  unfold encode.x86_64.X86Emitter.mov_ri
  have hle : (0#u64 : Std.U64) ≤ 4294967295#u64 := by decide
  simp (disch := decide) only [lift, bind_ok, add_b8, hle, ite_true]
  have hc : U32.bv (UScalar.cast .U32 (0#u64 : Std.U64)) = 0#32 := by decide
  refine emits_congr (emits_bind (rex_emits e false 0#u8 0#u8 d false (by omega)) (fun e1 he1 =>
    emits_bind (b_emits e1 _ (by rw [he1]; simp; omega)) (fun e2 he2 =>
      put_u32_emits e2 _ (by rw [he2, he1]; simp; omega)))) ?_
  rw [hc]; simp [primIdBytes, List.append_assoc]

/-- With the id field holding `id`, the bytes decode as a 32-bit immediate move, which
zero-extends `id` into `dst`. -/
theorem prim_id_decode (d : Std.U8) (id : BitVec 32) :
    ∃ i, decodeX86 ((primIdBytes d id).map (·.bv)) = some i ∧ i.pfx = 0 ∧
      movImm i = some (d.bv.setWidth 4, id.setWidth 64) := by
  have hB : (0xB8#8 ||| (d.bv &&& 7#8)) &&& 0xF8#8 = 0xB8#8 := by bitblast
  refine ⟨⟨0, false, [0xB8#8], d.bv.setWidth 4, none, (le32 id).map (·.bv)⟩, ?_, rfl, ?_⟩
  · unfold primIdBytes rexBytes
    by_cases hr : rexByte false 0#u8 0#u8 d ≠ 0x40#8 ∨ false = true
    · simp only [hr, ite_true, List.map_append, List.map_cons, List.map_nil,
        List.singleton_append, List.cons_append, List.nil_append]
      rw [show ∀ (a b : BitVec 8) (l : List (BitVec 8)), a :: b :: l = [a, b] ++ l
        from fun _ _ _ => rfl]
      rw [decode_rex_plusR _ _ _ (by simp only [rexByte]; bitblast) hB
        (by simp [le32, rexByte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_setWidth])]
      simp only [Option.some.injEq, Inst.mk.injEq, true_and, and_true, List.map_cons,
        List.map_nil, le32]
      repeat' constructor
      all_goals first
        | rfl
        | (simp [rexByte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
            BitVec.getLsbD_setWidth]; done)
        | (simp only [rexByte, ite_false, Bool.false_eq_true, U8.ofNat_bv,
            UScalarTy.U8_numBits_eq]; bitblast)
    · simp only [hr, ite_false, List.map_append, List.map_cons, List.map_nil,
        List.singleton_append, List.cons_append, List.nil_append]
      simp only [ne_eq, Bool.false_eq_true, or_false, Decidable.not_not] at hr
      have b3 := congrArg (·.getLsbD 0) hr
      simp [rexByte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight] at b3
      rw [decode_plusR _ _ hB (by simp [le32])]
      simp only [Option.some.injEq, Inst.mk.injEq, true_and, and_true, List.map_cons,
        List.map_nil, le32]
      exact ⟨rfl, by bitblast⟩
  · simp only [movImm, le32, List.map_cons, List.map_nil, true_and, ite_true]
    exact congrArg (fun v => some (d.bv.setWidth 4, v)) (congrArg (BitVec.setWidth 64) (le32val_le32 id))

end BeamcProofs.X86

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach

/-- `lea dst, [rip + disp]` writes the address of the next instruction plus `disp`. -/
theorem x86_lea_rip_run {code : List Std.U8} {s : X86St} {d : Std.U8} {disp : BitVec 32}
    (hb : X86BytesAt code s.pc (leaRipBytes d disp)) :
    Star (x86LTS code) s []
      ((s.write (d.bv.setWidth 4)
        (BitVec.ofNat 64 (s.pc + 7) + disp.signExtend 64)).adv 7) := by
  exact x86_run_one hb (lea_rip_decode d disp) (ExecX86.leaRip (n := 7))

/-- `jmp r64` transfers control to the register's value and changes nothing else. -/
theorem x86_jmp_reg_run {code : List Std.U8} {s : X86St} {bs : List Std.U8} {r : Std.U8}
    (hb : X86BytesAt code s.pc bs)
    (hd : decodeX86 (bs.map (·.bv)) = some ⟨0, false, [0xFF], 4, some (.reg (r.bv.setWidth 4)), []⟩) :
    Star (x86LTS code) s [] { s with pc := (s.r (r.bv.setWidth 4).toNat).toNat } :=
  x86_run_one hb hd ExecX86.jmpReg

/-- `MachOp::LeaSym` on x86-64: with the displacement field pointing at the symbol's address
(`env.syms sym`, the relation `verify_encoded` checks), `lea dst, [rip + disp]` implements the
op at the address it sits at. -/
theorem x86_leaSym_block {code : List Std.U8} {s : X86St} {m : MState} {d : Std.U8}
    {sym : mach.SymRef} {disp : BitVec 32} (hd : d.val < 16)
    (hb : X86BytesAt code s.pc (leaRipBytes d disp)) (hr : RegsRelX86 m s)
    (htarget : BitVec.ofNat 64 (s.pc + 7) + disp.signExtend 64 = m.env.syms sym) :
    ∃ s', Star (x86LTS code) s [] s' ∧ s'.pc = s.pc + 7 ∧ RegsRelX86 (effOp (.LeaSym d sym) m) s' := by
  refine ⟨_, x86_lea_rip_run hb, rfl, ?_⟩
  simp only [effOp]
  rw [← htarget]
  exact ⟨x86_write_regs hr d _ hd, hr.cmp, hr.mem, hr.overflow, hr.xflags⟩

/-- `MachOp::PrimDesc` on x86-64: with the id field holding the descriptor's global id
(`env.prims l`, the value `verify_encoded` checks against the primitive table),
`mov dst32, id` implements the op. -/
theorem x86_primDesc_block (d : Std.U8) (l : Std.U32) (id : BitVec 32) (hd : d.val < 16) :
    BlockX86 (primIdBytes d id) (effOp (.PrimDesc d l))
      (fun m => EffPre (.PrimDesc d l) m ∧ m.env.prims l = id.setWidth 64) := by
  intro code s m hb hr ⟨_, hid⟩
  obtain ⟨i, hdec, hpfx, himm⟩ := prim_id_decode d id
  refine ⟨_, x86_run_one hb hdec (ExecX86.movRI hpfx himm), rfl, ?_⟩
  simp only [effOp, hid]
  exact ⟨x86_write_regs hr d _ hd, hr.cmp, hr.mem, hr.overflow, hr.xflags⟩

/-- `MachOp::TailJmpInd` on x86-64: `jmp r64` moves to the register's value and changes no
register, flag or memory; its successor is a `MachEv` tail edge. -/
theorem x86_tailJmpInd_run {code : List Std.U8} {s : X86St} {r : Std.U8} (hr16 : r.val < 16)
    {bs : List Std.U8} (hb : X86BytesAt code s.pc bs)
    (hd : decodeX86 (bs.map (·.bv)) = some ⟨0, false, [0xFF], 4, some (.reg (r.bv.setWidth 4)), []⟩) :
    Star (x86LTS code) s [] { s with pc := (s.r r.val).toNat } := by
  have := x86_jmp_reg_run hb hd
  rwa [x86_reg4 r hr16] at this

/-- The `TailJmpInd` arm of the extracted `emit_op`: `jmp r64` (`[REX.B] FF /4`). -/
theorem x86_emit_tailJmpInd (e : Em) (st : encode.x86_64.OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb : Std.U32) (r : Std.U8) (hop : ops.val[i.val]? = some (.TailJmpInd r))
    (h : e.buf.val.length + 3 ≤ U32.max) :
    ∃ e' bs, encode.x86_64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ bs ∧ bs.length ≤ 3 ∧
      decodeX86 (bs.map (·.bv)) = some ⟨0, false, [0xFF], 4, some (.reg (r.bv.setWidth 4)), []⟩ := by
  obtain ⟨bs, ⟨e', he, hb⟩, hn, hd⟩ := jmp_reg_spec e r h
  refine ⟨e', bs, ?_, hb, hn, hd⟩
  simp only [encode.x86_64.emit_op, slice_index_ok' ops i _ hop, bind_ok, lift, he]

/-- The `LeaSym` arm of the extracted `emit_op`: `lea dst, [rip + 0]`, the displacement field
recorded for the symbol fixup (XEntry / XRet) or relocation (literals). -/
theorem x86_emit_leaSym (e : Em) (st : encode.x86_64.OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb : Std.U32) (d : Std.U8) (sym : mach.SymRef)
    (hop : ops.val[i.val]? = some (.LeaSym d sym)) (h : e.buf.val.length + 7 ≤ U32.max)
    (hr : st.relocs.val.length + 1 ≤ U32.max) (hs : st.sym_fixups.val.length + 1 ≤ U32.max) :
    ∃ e' st', encode.x86_64.emit_op e st ops i pb = ok (1#usize, e', st') ∧
      e'.buf.val = e.buf.val ++ leaRipBytes d 0 := by
  obtain ⟨p, e', he, hb⟩ := lea_rip_spec e d h
  refine ⟨e', ?_⟩
  unfold encode.x86_64.emit_op
  rw [slice_index_ok' ops i _ hop, bind_ok]
  simp only [he, bind_ok]
  cases sym <;> simp only [lift, bind_ok, push_ok _ _ hr, push_ok _ _ hs] <;> exact ⟨_, rfl, hb⟩

end BeamcProofs.Sim
