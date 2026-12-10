/- Byte-level emission facts for the x86-64 call ops of the extracted per-op emitter
`encode.x86_64.emit_op`: `CallFunc`, `CallInd`, `TailJmpFunc` and `CallRt`
(`crates/beamc-core/src/encode/x86_64.rs`, `emit_op`). The rel32 fields of `call32` / `jmp32`
are written as `0` and recorded as a `FuncFixup` (`CallFunc`, `TailJmpFunc`) or a
`RelocReq::RtCall` (`CallRt`); the `lea r11, [rip + disp]` of `CallRt` is patched in place to
the return address. -/
import BeamcProofs.Sim.MachToIsa.X86FrameEmit
import BeamcProofs.Sim.MachToIsa.X86BlockSym
import BeamcProofs.EncodePatch

open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false

namespace BeamcProofs.X86

open beamc_core BeamcProofs

/-! ## Bytes -/

/-- `call rel32` (`E8 d`). -/
def call32Bytes (d : BitVec 32) : List Std.U8 := [232#u8] ++ le32 d

/-- `jmp rel32` (`E9 d`). -/
def jmp32Bytes (d : BitVec 32) : List Std.U8 := [233#u8] ++ le32 d

theorem call32Bytes_length (d : BitVec 32) : (call32Bytes d).length = 5 := by
  simp [call32Bytes, le32]

theorem jmp32Bytes_length (d : BitVec 32) : (jmp32Bytes d).length = 5 := by
  simp [jmp32Bytes, le32]

theorem decode_call32 (d : BitVec 32) :
    decodeX86 ((call32Bytes d).map (·.bv)) =
      some ⟨0, false, [0xE8], 0, none, (le32 d).map (·.bv)⟩ := by
  simp [call32Bytes, le32, decodeX86, kind]

theorem decode_jmp32 (d : BitVec 32) :
    decodeX86 ((jmp32Bytes d).map (·.bv)) =
      some ⟨0, false, [0xE9], 0, none, (le32 d).map (·.bv)⟩ := by
  simp [jmp32Bytes, le32, decodeX86, kind]

/-- `CallRt` up to (not including) the call: `mov [r15+0], r13; mov [r15+32], r14;
mov [r15+88], rsp; lea r11, [rip+13]; mov [r15+80], r11; mov rsp, [r15+24]`
(`CTX_OFF_HEAP_TOP` 0, `CTX_OFF_REDS_LEFT` 32, `CTX_OFF_SAVED_SP` 88, `CTX_OFF_SAVED_PC` 80,
`CTX_OFF_SCHED_OS_SP` 24). The `lea` displacement is the one the emitter patches in: the
distance from the end of the `lea` to the end of the `call` (13 bytes), so `r11` is the
return address of the call. -/
def callRtPrefixBytes : List Std.U8 :=
  [77#u8, 137#u8, 47#u8] ++ [77#u8, 137#u8, 119#u8, 32#u8] ++ [73#u8, 137#u8, 103#u8, 88#u8] ++
    leaRipBytes 11#u8 13 ++ [77#u8, 137#u8, 95#u8, 80#u8] ++ [73#u8, 139#u8, 103#u8, 24#u8]

/-- After the call: `mov rsp, [r15+88]; mov r13, [r15+0]; mov r14, [r15+32]`. -/
def callRtSuffixBytes : List Std.U8 :=
  [73#u8, 139#u8, 103#u8, 88#u8] ++ [77#u8, 139#u8, 47#u8] ++ [77#u8, 139#u8, 119#u8, 32#u8]

/-- The whole `CallRt` expansion with the call's rel32 field holding `d`. -/
def callRtBytes (d : BitVec 32) : List Std.U8 :=
  callRtPrefixBytes ++ call32Bytes d ++ callRtSuffixBytes

theorem callRtPrefixBytes_length : callRtPrefixBytes.length = 26 := by decide

/-! ## `FF /2` (`call r/m64`) decoding -/

private theorem ff_kind' (w : Bool) : kind w [0xFF#8] = some (.modrm 0) := by
  cases w <;> decide

private theorem decode_ff_rex' (rx m : BitVec 8)
    (hR : rx &&& 0xF0#8 = 0x40#8) (hM : m &&& 0xC0#8 = 0xC0#8) :
    decodeX86 [rx, 0xFF#8, m] = some ⟨0, (rx.setWidth 4).getLsbD 3, [0xFF#8],
      (rx.setWidth 4).extractLsb' 2 1 ++ m.extractLsb' 3 3,
      some (.reg ((rx.setWidth 4).extractLsb' 0 1 ++ m.extractLsb' 0 3)), []⟩ := by
  have hp : ¬ (rx &&& 0xFF#8 = 0x66#8 ∨ rx &&& 0xFF#8 = 0xF2#8 ∨ rx &&& 0xFF#8 = 0xF3#8) := by
    intro hbad
    simp only [show (0xFF#8 : BitVec 8) = BitVec.allOnes 8 from rfl, BitVec.and_allOnes] at hbad
    rcases hbad with rfl | rfl | rfl <;> exact absurd hR (by decide)
  simp (config := {decide := true}) only [decodeX86, hp, ite_true, ite_false, hR, ff_kind',
    modrm, hM]
  simp

private theorem decode_ff_norex' (m : BitVec 8) (hM : m &&& 0xC0#8 = 0xC0#8) :
    decodeX86 [0xFF#8, m] = some ⟨0, false, [0xFF#8], 0#1 ++ m.extractLsb' 3 3,
      some (.reg (0#1 ++ m.extractLsb' 0 3)), []⟩ := by
  simp (config := {decide := true}) only [decodeX86, ite_true, ite_false, ff_kind', modrm, hM]
  simp

/-- `CallInd`: `op_rr(false, [FF], 2, reg)` is `CALL r/m64` (`[REX.B] FF /2`). -/
theorem call_reg_spec (e : Em) (r : Std.U8) (h : e.buf.val.length + 3 ≤ U32.max) :
    ∃ bs, Emits (encode.x86_64.X86Emitter.op_rr e false (Array.to_slice (Array.make 1#usize [255#u8]))
        2#u8 r false) e bs ∧ bs.length ≤ 3 ∧
      decodeX86 (bs.map (·.bv)) = some ⟨0, false, [0xFF], 2, some (.reg (r.bv.setWidth 4)), []⟩ := by
  have hl := rexBytes_length false 2#u8 0#u8 r false
  refine ⟨_, op_rr1_emits e false 255#u8 2#u8 r false h, by simp; omega, ?_⟩
  unfold rexBytes
  split
  · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, U8.ofNat_bv,
      UScalarTy.U8_numBits_eq]
    rw [decode_ff_rex' _ _ (by simp only [rexByte, Bool.false_eq_true, ite_false]; bitblast)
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
    rw [decode_ff_norex' _ (by simp only [modrmRR]; bitblast)]
    x86_fields

/-! ## `ctx` field stores and loads of `CallRt` -/

theorem store_r13_heap_emits (e : Em) (h : e.buf.val.length + 3 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.store e encode.x86_64.R13 encode.x86_64.R15
      encode.CTX_OFF_HEAP_TOP) e [77#u8, 137#u8, 47#u8] := by
  unfold encode.x86_64.X86Emitter.store encode.x86_64.X86Emitter.op_mem
  simp (config := {decide := true}) (disch := decide) only [ushl_lit, lift, bind_ok,
    encode.x86_64.R13, encode.x86_64.R15, encode.CTX_OFF_HEAP_TOP, fits_i8_spec,
    ite_true, ite_false]
  have hl : rexBytes true 13#u8 0#u8 15#u8 false = [77#u8] := by decide
  refine emits_congr (emits_bind (rex_emits e true 13#u8 0#u8 15#u8 false (by omega)) (fun e1 he1 =>
    emits_bind (opcode1_emits e1 137#u8 (by rw [he1, hl]; simp; omega)) (fun e2 he2 =>
    emits_bind (b_emits e2 _ (by rw [he2, he1, hl]; simp; omega)) (fun e3 _ => emits_ok e3)))) ?_
  rw [hl]
  decide

theorem store_r14_reds_emits (e : Em) (h : e.buf.val.length + 4 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.store e encode.x86_64.R14 encode.x86_64.R15
      encode.CTX_OFF_REDS_LEFT) e [77#u8, 137#u8, 119#u8, 32#u8] := by
  unfold encode.x86_64.X86Emitter.store encode.x86_64.X86Emitter.op_mem
  simp (config := {decide := true}) (disch := decide) only [ushl_lit, lift, bind_ok,
    encode.x86_64.R14, encode.x86_64.R15, encode.CTX_OFF_REDS_LEFT, fits_i8_spec,
    ite_true, ite_false]
  have hl : rexBytes true 14#u8 0#u8 15#u8 false = [77#u8] := by decide
  refine emits_congr (emits_bind (rex_emits e true 14#u8 0#u8 15#u8 false (by omega)) (fun e1 he1 =>
    emits_bind (opcode1_emits e1 137#u8 (by rw [he1, hl]; simp; omega)) (fun e2 he2 =>
    emits_bind (b_emits e2 _ (by rw [he2, he1, hl]; simp; omega)) (fun e3 he3 =>
    b_emits e3 _ (by rw [he3, he2, he1, hl]; simp; omega))))) ?_
  rw [hl]
  decide

theorem store_r11_saved_pc_emits (e : Em) (h : e.buf.val.length + 4 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.store e encode.x86_64.R11 encode.x86_64.R15
      encode.CTX_OFF_SAVED_PC) e [77#u8, 137#u8, 95#u8, 80#u8] := by
  unfold encode.x86_64.X86Emitter.store encode.x86_64.X86Emitter.op_mem
  simp (config := {decide := true}) (disch := decide) only [ushl_lit, lift, bind_ok,
    encode.x86_64.R11, encode.x86_64.R15, encode.CTX_OFF_SAVED_PC, fits_i8_spec,
    ite_true, ite_false]
  have hl : rexBytes true 11#u8 0#u8 15#u8 false = [77#u8] := by decide
  refine emits_congr (emits_bind (rex_emits e true 11#u8 0#u8 15#u8 false (by omega)) (fun e1 he1 =>
    emits_bind (opcode1_emits e1 137#u8 (by rw [he1, hl]; simp; omega)) (fun e2 he2 =>
    emits_bind (b_emits e2 _ (by rw [he2, he1, hl]; simp; omega)) (fun e3 he3 =>
    b_emits e3 _ (by rw [he3, he2, he1, hl]; simp; omega))))) ?_
  rw [hl]
  decide

theorem load_r13_heap_emits (e : Em) (h : e.buf.val.length + 3 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.load e encode.x86_64.R13 encode.x86_64.R15
      encode.CTX_OFF_HEAP_TOP) e [77#u8, 139#u8, 47#u8] := by
  unfold encode.x86_64.X86Emitter.load encode.x86_64.X86Emitter.op_mem
  simp (config := {decide := true}) (disch := decide) only [ushl_lit, lift, bind_ok,
    encode.x86_64.R13, encode.x86_64.R15, encode.CTX_OFF_HEAP_TOP, fits_i8_spec,
    ite_true, ite_false]
  have hl : rexBytes true 13#u8 0#u8 15#u8 false = [77#u8] := by decide
  refine emits_congr (emits_bind (rex_emits e true 13#u8 0#u8 15#u8 false (by omega)) (fun e1 he1 =>
    emits_bind (opcode1_emits e1 139#u8 (by rw [he1, hl]; simp; omega)) (fun e2 he2 =>
    emits_bind (b_emits e2 _ (by rw [he2, he1, hl]; simp; omega)) (fun e3 _ => emits_ok e3)))) ?_
  rw [hl]
  decide

theorem load_r14_reds_emits (e : Em) (h : e.buf.val.length + 4 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.load e encode.x86_64.R14 encode.x86_64.R15
      encode.CTX_OFF_REDS_LEFT) e [77#u8, 139#u8, 119#u8, 32#u8] := by
  unfold encode.x86_64.X86Emitter.load encode.x86_64.X86Emitter.op_mem
  simp (config := {decide := true}) (disch := decide) only [ushl_lit, lift, bind_ok,
    encode.x86_64.R14, encode.x86_64.R15, encode.CTX_OFF_REDS_LEFT, fits_i8_spec,
    ite_true, ite_false]
  have hl : rexBytes true 14#u8 0#u8 15#u8 false = [77#u8] := by decide
  refine emits_congr (emits_bind (rex_emits e true 14#u8 0#u8 15#u8 false (by omega)) (fun e1 he1 =>
    emits_bind (opcode1_emits e1 139#u8 (by rw [he1, hl]; simp; omega)) (fun e2 he2 =>
    emits_bind (b_emits e2 _ (by rw [he2, he1, hl]; simp; omega)) (fun e3 he3 =>
    b_emits e3 _ (by rw [he3, he2, he1, hl]; simp; omega))))) ?_
  rw [hl]
  decide

end BeamcProofs.X86

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86

/-- The `sp_pcs` update of a call arm: when the safepoint index is in range, its entry becomes
`after`; otherwise the vector is unchanged. -/
def spPcsAfter (v : List Std.U32) (sp : Std.U32) (after : Std.U32) : List Std.U32 :=
  if sp.val < v.length then v.set sp.val after else v

theorem usize_cast_u32_val (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have := x.hBounds
  have hm := usize_max_ge
  rw [UScalar.max_USize_eq] at hm
  simp only [UScalarTy.Usize_numBits_eq]
  apply Nat.mod_eq_of_lt
  have : x.val < 2 ^ 32 := by simpa using this
  have h2 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits :=
    Nat.pow_le_pow_right (by norm_num) (by rcases System.Platform.numBits_eq with h | h <;> omega)
  omega

theorem u32_cast_len (n : Std.Usize) (k : Nat) (hn : n.val = k) (h : k ≤ U32.max) :
    (UScalar.cast .U32 n).val = k := by
  rw [UScalar.cast_val_eq]
  simp only [UScalarTy.U32_numBits_eq, hn]
  rw [u32_max_eq] at h
  exact Nat.mod_eq_of_lt (by omega)

theorem vec_index_mut_ok {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize) (hi : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i =
      ok (v.val[i.val], alloc.vec.Vec.set v i) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  have spec := alloc.vec.Vec.index_mut_usize_spec v i hi
  obtain ⟨⟨x, back⟩, hx, hx1, hx2⟩ := result_spec_ok spec
  rw [hx, hx1, hx2]

/-- `CallFunc func safepoint` appends `call32Bytes 0` (`E8` and a zero rel32), records
`FuncFixup { pos, func }` at the rel32 offset, and sets `sp_pcs[safepoint]` to the offset after
the call when the safepoint index is in range. -/
theorem x86_emit_callFunc (e : Em) (st : encode.x86_64.OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb func sp : Std.U32) (hop : ops.val[i.val]? = some (.CallFunc func sp))
    (h : e.buf.val.length + 5 ≤ U32.max) (hf : st.func_fixups.val.length + 1 ≤ U32.max) :
    ∃ (e' : Em) (pos after : Std.U32) (ff : alloc.vec.Vec encode.FuncFixup)
      (sps : alloc.vec.Vec Std.U32),
      encode.x86_64.emit_op e st ops i pb =
        ok (1#usize, e', { st with sp_pcs := sps, func_fixups := ff }) ∧
      e'.buf.val = e.buf.val ++ call32Bytes 0 ∧
      pos.val = e.buf.val.length + 1 ∧ ff.val = st.func_fixups.val ++ [⟨pos, func⟩] ∧
      after.val = e.buf.val.length + 5 ∧ sps.val = spPcsAfter st.sp_pcs.val sp after := by
  unfold encode.x86_64.emit_op
  rw [slice_index_ok' ops i _ hop, bind_ok]
  obtain ⟨p, e1, h1, hp, b1, -⟩ := call32_spec e h
  simp only [h1, bind_ok, lift, push_ok _ _ hf]
  have hl1 : e1.buf.val.length = e.buf.val.length + 5 := by rw [b1]; simp [le32]
  have hpos := u32_cast_len p _ hp (by omega)
  have haft := u32_cast_len (alloc.vec.Vec.len e1.buf) _ (by simp [hl1]) h
  split
  · rename_i hlt
    have hlt' : (UScalar.cast .Usize sp).val < st.sp_pcs.val.length := hlt
    simp only [vec_index_mut_ok _ _ hlt', bind_ok]
    refine ⟨e1, _, _, _, _, rfl, b1, hpos, by simp [alloc.vec.Vec.from_val], haft, ?_⟩
    rw [usize_cast_u32_val] at hlt'
    simp [spPcsAfter, hlt', alloc.vec.Vec.set_val_eq, usize_cast_u32_val]
  · rename_i hge
    have hge' : ¬ sp.val < st.sp_pcs.val.length := by
      intro hc; apply hge; show (UScalar.cast .Usize sp).val < _; rw [usize_cast_u32_val]; exact hc
    refine ⟨e1, _, _, _, st.sp_pcs, rfl, b1, hpos, by simp [alloc.vec.Vec.from_val], haft, ?_⟩
    simp [spPcsAfter, hge']

/-- `TailJmpFunc func` appends `jmp32Bytes 0` (`E9` and a zero rel32) and records
`FuncFixup { pos, func }` at the rel32 offset. -/
theorem x86_emit_tailJmpFunc (e : Em) (st : encode.x86_64.OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb func : Std.U32) (hop : ops.val[i.val]? = some (.TailJmpFunc func))
    (h : e.buf.val.length + 5 ≤ U32.max) (hf : st.func_fixups.val.length + 1 ≤ U32.max) :
    ∃ (e' : Em) (pos : Std.U32) (ff : alloc.vec.Vec encode.FuncFixup),
      encode.x86_64.emit_op e st ops i pb = ok (1#usize, e', { st with func_fixups := ff }) ∧
      e'.buf.val = e.buf.val ++ jmp32Bytes 0 ∧
      pos.val = e.buf.val.length + 1 ∧ ff.val = st.func_fixups.val ++ [⟨pos, func⟩] := by
  unfold encode.x86_64.emit_op
  rw [slice_index_ok' ops i _ hop, bind_ok]
  obtain ⟨p, e1, h1, hp, b1, -⟩ := jmp32_spec e h
  simp only [h1, bind_ok, lift, push_ok _ _ hf]
  exact ⟨e1, _, _, rfl, b1, u32_cast_len p _ hp (by omega), by simp [alloc.vec.Vec.from_val]⟩

/-- `CallInd reg safepoint` appends `call r64` (`[REX.B] FF /2`, at most 3 bytes) and sets
`sp_pcs[safepoint]` to the offset after it when the safepoint index is in range. -/
theorem x86_emit_callInd (e : Em) (st : encode.x86_64.OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb : Std.U32) (r : Std.U8) (sp : Std.U32)
    (hop : ops.val[i.val]? = some (.CallInd r sp)) (h : e.buf.val.length + 3 ≤ U32.max) :
    ∃ (e' : Em) (bs : List Std.U8) (after : Std.U32) (sps : alloc.vec.Vec Std.U32),
      encode.x86_64.emit_op e st ops i pb = ok (1#usize, e', { st with sp_pcs := sps }) ∧
      e'.buf.val = e.buf.val ++ bs ∧ bs.length ≤ 3 ∧
      decodeX86 (bs.map (·.bv)) = some ⟨0, false, [0xFF], 2, some (.reg (r.bv.setWidth 4)), []⟩ ∧
      after.val = e.buf.val.length + bs.length ∧ sps.val = spPcsAfter st.sp_pcs.val sp after := by
  obtain ⟨bs, ⟨e1, h1, b1⟩, hn, hd⟩ := call_reg_spec e r h
  unfold encode.x86_64.emit_op
  rw [slice_index_ok' ops i _ hop, bind_ok]
  simp only [h1, bind_ok, lift]
  have haft := u32_cast_len (alloc.vec.Vec.len e1.buf) (e.buf.val.length + bs.length)
    (by simp [b1]) (by omega)
  split
  · rename_i hlt
    have hlt' : (UScalar.cast .Usize sp).val < st.sp_pcs.val.length := hlt
    simp only [vec_index_mut_ok _ _ hlt', bind_ok]
    refine ⟨e1, bs, _, _, rfl, b1, hn, hd, haft, ?_⟩
    rw [usize_cast_u32_val] at hlt'
    simp [spPcsAfter, hlt', alloc.vec.Vec.set_val_eq, usize_cast_u32_val]
  · rename_i hge
    have hge' : ¬ sp.val < st.sp_pcs.val.length := by
      intro hc; apply hge; show (UScalar.cast .Usize sp).val < _; rw [usize_cast_u32_val]; exact hc
    refine ⟨e1, bs, _, st.sp_pcs, rfl, b1, hn, hd, haft, ?_⟩
    simp [spPcsAfter, hge']

/-- `lea_rip` with the position of its displacement field. -/
theorem lea_rip_pos_spec (e : Em) (d : Std.U8) (h : e.buf.val.length + 7 ≤ U32.max) :
    ∃ p e', encode.x86_64.X86Emitter.lea_rip e d = ok (p, e') ∧ p.val = e.buf.val.length + 3 ∧
      e'.buf.val = e.buf.val ++ leaRipBytes d 0 := by
  unfold encode.x86_64.X86Emitter.lea_rip
  simp (disch := decide) only [ushl_lit, lift, bind_ok]
  obtain ⟨e1, he1, hb1⟩ := rex_emits e true d 0#u8 0#u8 false (by omega)
  rw [rexBytes_w] at hb1
  obtain ⟨e2, he2, hb2⟩ := b_emits e1 141#u8 (by rw [hb1]; simp; omega)
  obtain ⟨e3, he3, hb3⟩ := b_emits e2 (⟨(d &&& 7#u8).bv <<< 3⟩ ||| 5#u8)
    (by rw [hb2, hb1]; simp; omega)
  obtain ⟨v, hv, hbv⟩ := put_u32_ok e3.buf 0#u32 (by rw [hb3, hb2, hb1]; simp; omega)
  refine ⟨alloc.vec.Vec.len e3.buf, { buf := v }, by simp only [he1, he2, he3, hv, bind_ok],
    by simp [hb3, hb2, hb1], ?_⟩
  change v.val = _
  rw [hbv, hb3, hb2, hb1]
  simp only [leaRipBytes, List.append_assoc, List.cons_append, List.nil_append]
  rfl

private theorem if_pos' {c : Prop} [Decidable c] {α : Type} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem if_neg' {c : Prop} [Decidable c] {α : Type} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-- Overwriting the four bytes after `A` in `A ++ X ++ B` (`|X| = 4`) with the little-endian
bytes of `v` gives `A ++ le32 v ++ B`. -/
theorem patch_window (A X B b' : List Std.U8) (v : BitVec 32) (hX : X.length = 4)
    (h : ∀ j, b'[j]? = if A.length ≤ j ∧ j < A.length + 4 then some (Patch.byteOf v (j - A.length))
      else (A ++ X ++ B)[j]?) :
    b' = A ++ le32 v ++ B := by
  apply List.ext_getElem?
  intro j
  rw [h j]
  by_cases hA : j < A.length
  · rw [if_neg' (by omega), List.append_assoc, List.append_assoc, List.getElem?_append_left hA,
      List.getElem?_append_left hA]
  · by_cases hW : j < A.length + 4
    · rw [if_pos' (by omega), List.append_assoc, List.getElem?_append_right (by omega),
        List.getElem?_append_left (by simp [le32]; omega)]
      obtain ⟨k, rfl⟩ : ∃ k, j = A.length + k := ⟨j - A.length, by omega⟩
      have hk : k < 4 := by omega
      rw [show A.length + k - A.length = k by omega]
      interval_cases k <;> simp [le32, Patch.byteOf]
    · rw [if_neg' (by omega), List.append_assoc, List.append_assoc,
        List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega)]
      have hl : (le32 v).length = 4 := by simp [le32]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hX, hl]

/-- `CallRt sym safepoint` appends exactly `callRtBytes 0`: the `ctx` saves, `lea r11, [rip+13]`
(the emitter's patch of the `lea` displacement to the offset after the call), the stack switch,
`call32` with a zero rel32 recorded as `RelocReq::RtCall pos sym`, and the reloads. It sets
`sp_pcs[safepoint]` to the offset after the call when the safepoint index is in range. -/
theorem x86_emit_callRt (e : Em) (st : encode.x86_64.OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb : Std.U32) (sym : mach.RtSym) (sp : Std.U32)
    (hop : ops.val[i.val]? = some (.CallRt sym sp))
    (h : e.buf.val.length + 42 ≤ U32.max) (hr : st.relocs.val.length + 1 ≤ U32.max) :
    ∃ (e' : Em) (pos after : Std.U32) (relocs : alloc.vec.Vec encode.x86_64.RelocReq)
      (sps : alloc.vec.Vec Std.U32),
      encode.x86_64.emit_op e st ops i pb =
        ok (1#usize, e', { st with sp_pcs := sps, relocs := relocs }) ∧
      e'.buf.val = e.buf.val ++ callRtBytes 0 ∧
      pos.val = e.buf.val.length + 27 ∧ relocs.val = st.relocs.val ++ [.RtCall pos sym] ∧
      after.val = e.buf.val.length + 31 ∧ sps.val = spPcsAfter st.sp_pcs.val sp after := by
  unfold encode.x86_64.emit_op
  rw [slice_index_ok' ops i _ hop, bind_ok]
  have hm := u32_max_eq
  obtain ⟨e1, h1, b1⟩ := store_r13_heap_emits e (by omega)
  obtain ⟨e2, h2, b2⟩ := store_r14_reds_emits e1 (by rw [b1]; simp; omega)
  obtain ⟨e3, h3, b3⟩ := store_rsp_r15_emits e2 (by rw [b2, b1]; simp; omega)
  obtain ⟨lp, e4, h4, hlp, b4⟩ := lea_rip_pos_spec e3 11#u8 (by rw [b3, b2, b1]; simp; omega)
  obtain ⟨e5, h5, b5⟩ := store_r11_saved_pc_emits e4 (by rw [b4, b3, b2, b1]; simp [leaRipBytes, le32]; omega)
  obtain ⟨e6, h6, b6⟩ := load_rsp_r15_emits e5 encode.CTX_OFF_SCHED_OS_SP 24#u8
    (.inl ⟨by simp [encode.CTX_OFF_SCHED_OS_SP], rfl⟩)
    (by rw [b5, b4, b3, b2, b1]; simp [leaRipBytes, le32]; omega)
  obtain ⟨p, e7, h7, hp, b7, -⟩ := call32_spec e6
    (by rw [b6, b5, b4, b3, b2, b1]; simp [leaRipBytes, le32]; omega)
  have hR11 : encode.x86_64.R11 = 11#u8 := by simp [encode.x86_64.R11]
  have l3 : e3.buf.val.length = e.buf.val.length + 11 := by rw [b3, b2, b1]; simp
  have l7 : e7.buf.val.length = e.buf.val.length + 31 := by
    rw [b7, b6, b5, b4, b3, b2, b1]; simp [leaRipBytes, le32]
  have l6 : e6.buf.val.length = e.buf.val.length + 26 := by
    rw [b6, b5, b4, b3, b2, b1]; simp [leaRipBytes, le32]
  have hpos := u32_cast_len p (e.buf.val.length + 27) (by rw [hp, l6]) (by omega)
  have haft := u32_cast_len (alloc.vec.Vec.len e7.buf) (e.buf.val.length + 31) (by simp [l7]) (by omega)
  have hlp3 := u32_cast_len lp (e.buf.val.length + 14) (by rw [hlp, l3]) (by omega)
  obtain ⟨i4, hi4, vi4⟩ := uadd_ok (UScalar.cast .U32 lp) 4#u32 (by
    rw [hlp3]; simp [UScalar.max, hm] at h ⊢; omega)
  rw [← hR11] at h4
  simp only []
  generalize (1#usize : Std.Usize) = one
  rw [h1, bind_ok, h2, bind_ok, h3, bind_ok]
  rw [h4, bind_ok]
  simp only [uncurry_apply_pair, lift, bind_ok, h5, h6, h7, push_ok _ _ hr, hi4,
    alloc.vec.Vec.deref_mut]
  have hwv : (core.num.U32.wrapping_sub (UScalar.cast .U32 (alloc.vec.Vec.len e7.buf)) i4).bv = 13 := by
    apply BitVec.eq_of_toNat_eq
    have := core.num.U32.wrapping_sub_val_eq (UScalar.cast .U32 (alloc.vec.Vec.len e7.buf)) i4
    change (core.num.U32.wrapping_sub _ i4).val = _
    rw [this, haft, vi4, hlp3]
    simp only [UScalar.size, UScalarTy.U32_numBits_eq]
    have : (4#u32 : Std.U32).val = 4 := rfl
    rw [this]
    simp at h ⊢
    rw [hm] at h
    omega
  obtain ⟨b', hb', hlen', hget'⟩ := Patch.patch_u32_spec e7.buf.slice lp
    (core.num.U32.wrapping_sub (UScalar.cast .U32 (alloc.vec.Vec.len e7.buf)) i4)
    (by show lp.val + 4 ≤ e7.buf.val.length; rw [hlp, l3, l7]; omega)
  have hb'v : b'.val = e.buf.val ++ callRtPrefixBytes ++ call32Bytes 0 := by
    have hA : (e.buf.val ++ [77#u8, 137#u8, 47#u8, 77#u8, 137#u8, 119#u8, 32#u8, 73#u8, 137#u8,
        103#u8, 88#u8, 76#u8, 141#u8, 29#u8]).length = lp.val := by rw [hlp, l3]; simp
    have hw := patch_window (e.buf.val ++ [77#u8, 137#u8, 47#u8, 77#u8, 137#u8, 119#u8, 32#u8,
        73#u8, 137#u8, 103#u8, 88#u8, 76#u8, 141#u8, 29#u8]) (le32 0)
      ([77#u8, 137#u8, 95#u8, 80#u8, 73#u8, 139#u8, 103#u8, 24#u8] ++ call32Bytes 0) b'.val 13
      (by simp [le32]) (by
        intro j
        rw [hget' j, hA, hwv]
        congr 1
        change e7.buf.val[j]? = _
        rw [b7, b6, b5, b4, b3, b2, b1]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        rfl)
    rw [hw]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl
  simp only [hb', bind_ok]
  have hm8 : ({ buf := { slice := b' } } : Em).buf.val = e.buf.val ++ callRtPrefixBytes ++ call32Bytes 0 :=
    hb'v
  have lb : (e.buf.val ++ callRtPrefixBytes ++ call32Bytes 0).length = e.buf.val.length + 31 := by
    simp [callRtPrefixBytes_length, call32Bytes_length]
  obtain ⟨e8, h8, b8⟩ := load_rsp_r15_emits { buf := { slice := b' } } encode.CTX_OFF_SAVED_SP 88#u8
    (.inr ⟨by simp [encode.CTX_OFF_SAVED_SP], rfl⟩) (by rw [hm8, lb]; omega)
  obtain ⟨e9, h9, b9⟩ := load_r13_heap_emits e8 (by rw [b8, hm8]; simp only [List.length_append, lb]; simp; omega)
  obtain ⟨e10, h10, b10⟩ := load_r14_reds_emits e9
    (by rw [b9, b8, hm8]; simp only [List.length_append, lb]; simp; omega)
  have hbuf : e10.buf.val = e.buf.val ++ callRtBytes 0 := by
    rw [b10, b9, b8, hm8]
    simp only [callRtBytes, callRtSuffixBytes, List.append_assoc, List.cons_append, List.nil_append]
  have hrel : (alloc.vec.Vec.from (st.relocs.val ++ [encode.x86_64.RelocReq.RtCall (UScalar.cast .U32 p) sym])
      (vec_len_ok _ (by simpa using hr))).val = st.relocs.val ++ [.RtCall (UScalar.cast .U32 p) sym] := by
    simp [alloc.vec.Vec.from_val]
  by_cases hlt : (UScalar.cast .Usize sp).val < st.sp_pcs.val.length
  · have hlt' : UScalar.cast .Usize sp < alloc.vec.Vec.len st.sp_pcs := hlt
    simp only [hlt', ite_true, vec_index_mut_ok _ _ hlt, bind_ok, uncurry_apply_pair, h8, h9, h10]
    refine ⟨e10, _, _, _, _, rfl, hbuf, hpos, hrel, haft, ?_⟩
    rw [usize_cast_u32_val] at hlt
    simp [spPcsAfter, hlt, alloc.vec.Vec.set_val_eq, usize_cast_u32_val]
  · have hlt' : ¬ (UScalar.cast .Usize sp < alloc.vec.Vec.len st.sp_pcs) := hlt
    simp only [hlt', ite_false, bind_ok, uncurry_apply_pair, h8, h9, h10]
    refine ⟨e10, _, _, _, st.sp_pcs, rfl, hbuf, hpos, hrel, haft, ?_⟩
    rw [usize_cast_u32_val] at hlt
    simp [spPcsAfter, hlt]

end BeamcProofs.Sim
