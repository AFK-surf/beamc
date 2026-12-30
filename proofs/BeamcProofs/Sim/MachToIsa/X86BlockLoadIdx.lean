/- x86-64 `LoadIdx`: one `movzx`/`mov` with a SIB `[base + index]` operand. -/
import BeamcProofs.Sim.MachToIsa.X86BlockMemory
import BeamcProofs.EncodeX86.LoadIdx

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach

private theorem u8_lit {x : Std.U8} {k : Nat} (h : x.val = k) (hk : k < 256) :
    x = ⟨BitVec.ofNat 8 k⟩ := by
  apply UScalar.eq_of_val_eq
  rw [h]; show k = (BitVec.ofNat 8 k).toNat; rw [BitVec.toNat_ofNat]; omega

/-- The decoded `load_idx` instruction runs the zero-extended `size`-byte load of `LoadIdx`. -/
theorem x86_loadIdx_block {bs : List Std.U8} {d b i size : Std.U8} (hd : d.val < 16)
    (hb : b.val < 16) (hi : i.val < 16)
    (dec : decodeX86 (bs.map (·.bv)) = some (loadIdxInst d b i size)) :
    BlockX86 bs (effOp (.LoadIdx d b i size)) (EffPre (.LoadIdx d b i size)) := by
  intro code s m hf h hpre
  have haddr : s.addrIdx (b.bv.setWidth 4) (i.bv.setWidth 4) 0 = m.regs b.val + m.regs i.val := by
    rw [X86St.addrIdx, x86_reg4 b hb, x86_reg4 i hi, h.regs _ hb, h.regs _ hi]
    simp
  have keep := x86_write_keep h d (m.mem.readSized (m.regs b.val + m.regs i.val) size.val) hd
  change LoadIdxSize size at hpre
  rcases hpre with h1 | h2 | h4 | h8
  · have hs := u8_lit h1 (by decide); subst hs
    refine ⟨_, x86_run_one hf (dec.trans rfl) ExecX86.movzxIdx8, rfl, ?_⟩
    rw [haddr, h.mem]; exact keep
  · have hs := u8_lit h2 (by decide); subst hs
    refine ⟨_, x86_run_one hf (dec.trans rfl) ExecX86.movzxIdx16, rfl, ?_⟩
    rw [haddr, h.mem]; exact keep
  · have hs := u8_lit h4 (by decide); subst hs
    refine ⟨_, x86_run_one hf (dec.trans rfl) ExecX86.loadIdx32, rfl, ?_⟩
    rw [haddr, h.mem]; exact keep
  · have hs := u8_lit h8 (by decide); subst hs
    refine ⟨_, x86_run_one hf (dec.trans rfl) ExecX86.loadIdx64, rfl, ?_⟩
    rw [haddr, h.mem]; exact keep

/-- The production per-op emitter's `LoadIdx` bytes run the indexed load on x86-64. The index
register must not be `rsp` (it cannot be encoded as a SIB index). -/
theorem x86_emit_loadIdx (e : Em) (st : encode.x86_64.OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb : Std.U32) (d b x size : Std.U8)
    (hop : ops.val[i.val]? = some (.LoadIdx d b x size))
    (hd : d.val < 16) (hb : b.val < 16) (hx : x.val < 16) (hx4 : x.val ≠ 4)
    (h : e.buf.val.length + 6 ≤ U32.max) :
    ∃ e' bs, encode.x86_64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ bs ∧ bs.length ≤ 6 ∧
      BlockX86 bs (effOp (.LoadIdx d b x size)) (EffPre (.LoadIdx d b x size)) := by
  unfold encode.x86_64.emit_op
  rw [slice_index_ok' ops i _ hop, bind_ok]
  obtain ⟨bs, ⟨e', he', hb'⟩, hlen, hdec⟩ := load_idx_spec e d b x size hx hx4 h
  exact ⟨e', bs, by simp only [he', bind_ok], hb', hlen, x86_loadIdx_block hd hb hx hdec⟩

end BeamcProofs.Sim
