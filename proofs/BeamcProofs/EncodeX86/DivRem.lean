/- The x86-64 encodings of `MachOp::DivRem` (stack saves, `cqo`, `idiv`) and of the
register-indirect jump of `MachOp::TailJmpInd`. -/
import BeamcProofs.EncodeX86.Emitter

open Aeneas Aeneas.Std Result

namespace BeamcProofs.X86

open beamc_core BeamcProofs

/-- `PUSH r64` of a low register (`50+r`, no REX). -/
theorem push_reg_emits (e : Em) (r c : Std.U8) (hr : rexBytes false 0#u8 0#u8 r false = [])
    (hc : (80#u8 + (r &&& 7#u8) : Result Std.U8) = ok c) (h : e.buf.val.length + 1 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.push_reg e r) e [c] := by
  unfold encode.x86_64.X86Emitter.push_reg
  obtain ⟨e1, he1, hb1⟩ := rex_emits e false 0#u8 0#u8 r false (by omega)
  rw [hr, List.append_nil] at hb1
  rw [he1, bind_ok]
  simp only [lift, bind_ok, hc]
  obtain ⟨e2, he2, hb2⟩ := b_emits e1 c (by rw [hb1]; omega)
  exact ⟨e2, he2, by rw [hb2, hb1]⟩

/-- `POP r64` of a low register (`58+r`, no REX). -/
theorem pop_reg_emits (e : Em) (r c : Std.U8) (hr : rexBytes false 0#u8 0#u8 r false = [])
    (hc : (88#u8 + (r &&& 7#u8) : Result Std.U8) = ok c) (h : e.buf.val.length + 1 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.pop_reg e r) e [c] := by
  unfold encode.x86_64.X86Emitter.pop_reg
  obtain ⟨e1, he1, hb1⟩ := rex_emits e false 0#u8 0#u8 r false (by omega)
  rw [hr, List.append_nil] at hb1
  rw [he1, bind_ok]
  simp only [lift, bind_ok, hc]
  obtain ⟨e2, he2, hb2⟩ := b_emits e1 c (by rw [hb1]; omega)
  exact ⟨e2, he2, by rw [hb2, hb1]⟩

/-- `CQO` (`REX.W 99`). -/
theorem cqo_emits (e : Em) (h : e.buf.val.length + 2 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.cqo e) e [72#u8, 153#u8] := by
  unfold encode.x86_64.X86Emitter.cqo
  exact emits_bind (bs1 := [72#u8]) (bs2 := [153#u8]) (b_emits e _ (by omega))
    (fun e1 he1 => b_emits e1 _ (by rw [he1]; simp; omega))

/-- `IDIV r/m64` (`REX.W F7 /7`). -/
theorem idiv_emits (e : Em) (r : Std.U8) (h : e.buf.val.length + 3 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.idiv e r) e
      (rexBytes true 7#u8 0#u8 r false ++ ([247#u8] ++ [⟨modrmRR 7#u8 r⟩])) := by
  unfold encode.x86_64.X86Emitter.idiv
  simp only [lift, bind_ok]
  exact op_rr1_emits e true 247#u8 7#u8 r false h

/-- `MOV r/m64, r64` (`REX.W 89 /r`) as raw bytes. -/
theorem mov_rr_emits (e : Em) (d s : Std.U8) (h : e.buf.val.length + 3 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.mov_rr e d s) e
      (rexBytes true s 0#u8 d false ++ ([137#u8] ++ [⟨modrmRR s d⟩])) := by
  unfold encode.x86_64.X86Emitter.mov_rr
  simp only [lift, bind_ok]
  exact op_rr1_emits e true 137#u8 s d false h

/-- The bytes of the x86-64 `DivRem` expansion:
`push rax; push rdx; mov rax, r10; cqo; idiv r11; mov r10, rdx|rax; pop rdx; pop rax`. -/
def divRemBytes (rem : Bool) : List Std.U8 :=
  [80#u8, 82#u8, 76#u8, 137#u8, 208#u8, 72#u8, 153#u8, 73#u8, 247#u8, 251#u8,
    73#u8, 137#u8, if rem then 210#u8 else 194#u8, 90#u8, 88#u8]

theorem divRemBytes_length (rem : Bool) : (divRemBytes rem).length = 15 := by
  cases rem <;> rfl

theorem decode_push_rax : decodeX86 [80#8] = some ⟨0, false, [0x50], 0, none, []⟩ := by decide
theorem decode_push_rdx : decodeX86 [82#8] = some ⟨0, false, [0x50], 2, none, []⟩ := by decide
theorem decode_mov_rax_r10 :
    decodeX86 [76#8, 137#8, 208#8] = some ⟨0, true, [0x89], 10, some (.reg 0), []⟩ := by decide
theorem decode_cqo : decodeX86 [72#8, 153#8] = some ⟨0, true, [0x99], 0, none, []⟩ := by decide
theorem decode_idiv_r11 :
    decodeX86 [73#8, 247#8, 251#8] = some ⟨0, true, [0xF7], 7, some (.reg 11), []⟩ := by decide
theorem decode_mov_r10_rdx :
    decodeX86 [73#8, 137#8, 210#8] = some ⟨0, true, [0x89], 2, some (.reg 10), []⟩ := by decide
theorem decode_mov_r10_rax :
    decodeX86 [73#8, 137#8, 194#8] = some ⟨0, true, [0x89], 0, some (.reg 10), []⟩ := by decide
theorem decode_pop_rdx : decodeX86 [90#8] = some ⟨0, false, [0x58], 2, none, []⟩ := by decide
theorem decode_pop_rax : decodeX86 [88#8] = some ⟨0, false, [0x58], 0, none, []⟩ := by decide

/-- The eight `emit` calls of the `DivRem` arm append exactly `divRemBytes`, whatever follows
them (`k`). The register copied back into `r10` is `rdx` (remainder) or `rax` (quotient). -/
theorem divrem_run {α : Type} (e : Em) (rem : Bool) (h : e.buf.val.length + 15 ≤ U32.max)
    (k : Em → Result α) :
    ∃ e8 : Em, e8.buf.val = e.buf.val ++ divRemBytes rem ∧ (do
      let e1 ← encode.x86_64.X86Emitter.push_reg e encode.x86_64.RAX
      let e2 ← encode.x86_64.X86Emitter.push_reg e1 encode.x86_64.RDX
      let e3 ← encode.x86_64.X86Emitter.mov_rr e2 encode.x86_64.RAX encode.x86_64.R10
      let e4 ← encode.x86_64.X86Emitter.cqo e3
      let e5 ← encode.x86_64.X86Emitter.idiv e4 encode.x86_64.R11
      let e6 ← encode.x86_64.X86Emitter.mov_rr e5 encode.x86_64.R10
        (if rem then encode.x86_64.RDX else encode.x86_64.RAX)
      let e7 ← encode.x86_64.X86Emitter.pop_reg e6 encode.x86_64.RDX
      let e8 ← encode.x86_64.X86Emitter.pop_reg e7 encode.x86_64.RAX
      k e8) = k e8 := by
  simp only [encode.x86_64.RAX, encode.x86_64.RDX, encode.x86_64.R10, encode.x86_64.R11]
  obtain ⟨e1, h1, b1⟩ := push_reg_emits e 0#u8 80#u8 (by decide) rfl (by omega)
  obtain ⟨e2, h2, b2⟩ := push_reg_emits e1 2#u8 82#u8 (by decide) rfl (by rw [b1]; simp; omega)
  have l3 := rexBytes_length true 10#u8 0#u8 0#u8 false
  obtain ⟨e3, h3, b3⟩ := mov_rr_emits e2 0#u8 10#u8 (by rw [b2, b1]; simp; omega)
  obtain ⟨e4, h4, b4⟩ := cqo_emits e3 (by rw [b3, b2, b1]; simp; omega)
  have l5 := rexBytes_length true 7#u8 0#u8 11#u8 false
  obtain ⟨e5, h5, b5⟩ := idiv_emits e4 11#u8 (by rw [b4, b3, b2, b1]; simp; omega)
  have l6 := rexBytes_length true (if rem then 2#u8 else 0#u8) 0#u8 10#u8 false
  obtain ⟨e6, h6, b6⟩ := mov_rr_emits e5 10#u8 (if rem then 2#u8 else 0#u8)
    (by rw [b5, b4, b3, b2, b1]; simp; omega)
  obtain ⟨e7, h7, b7⟩ := pop_reg_emits e6 2#u8 90#u8 (by decide) rfl
    (by rw [b6, b5, b4, b3, b2, b1]; simp; omega)
  obtain ⟨e8, h8, b8⟩ := pop_reg_emits e7 0#u8 88#u8 (by decide) rfl
    (by rw [b7, b6, b5, b4, b3, b2, b1]; simp; omega)
  refine ⟨e8, ?_, by simp only [h1, h2, h3, h4, h5, h6, h7, h8, bind_ok]⟩
  rw [b8, b7, b6, b5, b4, b3, b2, b1]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_cancel_left_eq]
  cases rem <;> decide

/-! ### `jmp r64` (`FF /4`) -/

private theorem ff_kind (w : Bool) : kind w [0xFF#8] = some (.modrm 0) := by
  cases w <;> decide

private theorem decode_ff_rex (rx m : BitVec 8)
    (hR : rx &&& 0xF0#8 = 0x40#8) (hM : m &&& 0xC0#8 = 0xC0#8) :
    decodeX86 [rx, 0xFF#8, m] = some ⟨0, (rx.setWidth 4).getLsbD 3, [0xFF#8],
      (rx.setWidth 4).extractLsb' 2 1 ++ m.extractLsb' 3 3,
      some (.reg ((rx.setWidth 4).extractLsb' 0 1 ++ m.extractLsb' 0 3)), []⟩ := by
  have hp : ¬ (rx &&& 0xFF#8 = 0x66#8 ∨ rx &&& 0xFF#8 = 0xF2#8 ∨ rx &&& 0xFF#8 = 0xF3#8) := by
    intro hbad
    simp only [show (0xFF#8 : BitVec 8) = BitVec.allOnes 8 from rfl, BitVec.and_allOnes] at hbad
    rcases hbad with rfl | rfl | rfl <;> exact absurd hR (by decide)
  simp (config := {decide := true}) only [decodeX86, hp, ite_true, ite_false, hR, ff_kind,
    modrm, hM]
  simp

private theorem decode_ff_norex (m : BitVec 8) (hM : m &&& 0xC0#8 = 0xC0#8) :
    decodeX86 [0xFF#8, m] = some ⟨0, false, [0xFF#8], 0#1 ++ m.extractLsb' 3 3,
      some (.reg (0#1 ++ m.extractLsb' 0 3)), []⟩ := by
  simp (config := {decide := true}) only [decodeX86, ite_true, ite_false, ff_kind, modrm, hM]
  simp

/-- `TailJmpInd`: `op_rr(false, [FF], 4, reg)` is `JMP r/m64` (`[REX.B] FF /4`). -/
theorem jmp_reg_spec (e : Em) (r : Std.U8) (h : e.buf.val.length + 3 ≤ U32.max) :
    ∃ bs, Emits (encode.x86_64.X86Emitter.op_rr e false (Array.to_slice (Array.make 1#usize [255#u8]))
        4#u8 r false) e bs ∧ bs.length ≤ 3 ∧
      decodeX86 (bs.map (·.bv)) = some ⟨0, false, [0xFF], 4, some (.reg (r.bv.setWidth 4)), []⟩ := by
  have hl := rexBytes_length false 4#u8 0#u8 r false
  refine ⟨_, op_rr1_emits e false 255#u8 4#u8 r false h, by simp; omega, ?_⟩
  unfold rexBytes
  split
  · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, U8.ofNat_bv,
      UScalarTy.U8_numBits_eq]
    rw [decode_ff_rex _ _ (by simp only [rexByte, Bool.false_eq_true, ite_false]; bitblast)
      (by simp only [modrmRR]; bitblast)]
    x86_fields
  · rename_i hr
    have hn := not_or.mp hr
    have heq := Decidable.not_not.mp hn.1
    have b0 := congrArg (·.getLsbD 0) heq
    simp only [rexByte] at b0
    simp at b0
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, U8.ofNat_bv,
      UScalarTy.U8_numBits_eq]
    rw [decode_ff_norex _ (by simp only [modrmRR]; bitblast)]
    x86_fields

end BeamcProofs.X86
