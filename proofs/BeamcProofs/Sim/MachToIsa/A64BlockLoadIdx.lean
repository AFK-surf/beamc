/- AArch64 `LoadIdx`: one `LDRB`/`LDRH`/`LDR Wt`/`LDR Xt` with a register offset. -/
import BeamcProofs.Sim.MachToIsa.A64BlockMemory
import BeamcProofs.EncodeAArch64.LoadIdx

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec.Mach

private theorem u8_lit {x : Std.U8} {k : Nat} (h : x.val = k) (hk : k < 256) :
    x = ⟨BitVec.ofNat 8 k⟩ := by
  apply UScalar.eq_of_val_eq
  rw [h]; show k = (BitVec.ofNat 8 k).toNat; rw [BitVec.toNat_ofNat]; omega

/-- The decoded `ldr_reg_sized` word runs the zero-extended `size`-byte load of `LoadIdx`. The
destination and index are fragment GPRs (index `31` would read `xzr`); the base may be SP. -/
theorem a64_loadIdx_block {w : BitVec 32} {d b i size : Std.U8} (hd : A64Reg d.val)
    (hb : A64Base b.val) (hi : A64Reg i.val)
    (dec : decodeA64 w = some (ldrIdxInst d b i size)) :
    BlockA64 [w] (effOp (.LoadIdx d b i size)) (EffPre (.LoadIdx d b i size)) := by
  have hv : ∀ (s : A64St) m, RegsRel m s →
      s.rsp (b.bv.setWidth 5) + s.rz (i.bv.setWidth 5) = m.regs b.val + m.regs i.val := by
    intro s m hr; rw [rsp_rel hr b hb, rel_reg hr hi]
  have keep : ∀ (s : A64St) m, RegsRel m s → ∀ v,
      RegsRel (m.set d.val v) (s.wz (d.bv.setWidth 5) v).adv := by
    intro s m hr v; rw [wz_r5 s d hd.1]; exact rel_write_keep hr (.inl hd) v
  have hsz : LoadIdxSize size → size = 1#u8 ∨ size = 2#u8 ∨ size = 4#u8 ∨ size = 8#u8 := by
    rintro (h | h | h | h)
    · exact .inl (u8_lit h (by decide))
    · exact .inr (.inl (u8_lit h (by decide)))
    · exact .inr (.inr (.inl (u8_lit h (by decide))))
    · exact .inr (.inr (.inr (u8_lit h (by decide))))
  have hpc : ∀ (s : A64St) v, (s.wz (d.bv.setWidth 5) v).adv.pc = s.pc + 4 := by
    intro s v; rw [wz_r5 s d hd.1]; rfl
  intro code p s m hc hp hr hpre
  rcases hsz hpre with rfl | rfl | rfl | rfl
  · refine block_one (dec.trans rfl) (fun s m hr => ⟨_, ExecA64.ldrRegNarrow (by decide), hpc s _, ?_⟩)
      code p s m hc hp hr trivial
    rw [hv s m hr, hr.mem]; exact keep s m hr _
  · refine block_one (dec.trans rfl) (fun s m hr => ⟨_, ExecA64.ldrRegNarrow (by decide), hpc s _, ?_⟩)
      code p s m hc hp hr trivial
    rw [hv s m hr, hr.mem]; exact keep s m hr _
  · refine block_one (dec.trans rfl) (fun s m hr => ⟨_, ExecA64.ldrRegNarrow (by decide), hpc s _, ?_⟩)
      code p s m hc hp hr trivial
    rw [hv s m hr, hr.mem]; exact keep s m hr _
  · refine block_one (dec.trans rfl) (fun s m hr => ⟨_, ExecA64.ldStReg, hpc s _, ?_⟩)
      code p s m hc hp hr trivial
    simp only [A64St.transfer64, ite_true]
    rw [hv s m hr, hr.mem]; exact keep s m hr _

/-- The production per-op emitter's `LoadIdx` word runs the indexed load on AArch64. -/
theorem a64_emit_loadIdx (e : encode.aarch64.A64Emitter) (st : encode.aarch64.OpsState)
    (ops : Slice mach.MachOp) (i : Std.Usize) (pb : Std.U32) (d b x size : Std.U8)
    (hop : ops.val[i.val]? = some (.LoadIdx d b x size))
    (hd : A64Reg d.val) (hb : A64Base b.val) (hx : A64Reg x.val)
    (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e' w, encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ le32 w ∧
      BlockA64 [w] (effOp (.LoadIdx d b x size)) (EffPre (.LoadIdx d b x size)) := by
  unfold encode.aarch64.emit_op
  rw [slice_index_ok' ops i _ hop, bind_ok]
  obtain ⟨w, hw, hdw⟩ := ldr_reg_sized_spec d b x size
  obtain ⟨e', he, hbuf⟩ := w_spec e w h
  exact ⟨e', w.bv, by simp only [hw, he, bind_ok], hbuf, a64_loadIdx_block hd hb hx hdw⟩

end BeamcProofs.Sim
