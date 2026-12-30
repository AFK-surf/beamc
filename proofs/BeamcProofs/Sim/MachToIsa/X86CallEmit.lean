/- Byte-level emission facts for the x86-64 call ops of the extracted per-op emitter
`encode.x86_64.emit_op`: `CallFunc`, `CallInd` and `TailJmpFunc`
(`crates/beamc-core/src/encode/x86_64.rs`, `emit_op`). The rel32 fields of `call32` / `jmp32`
are written as `0` and recorded as a `FuncFixup`. `CallRt` reaches the ISA as a `CallFunc` to its
native thunk (`encode_function`, `x86_64.rs:1081-1085`); `emit_op`'s own `CallRt` arm is never run
in production and has no lemma. -/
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

end BeamcProofs.Sim
