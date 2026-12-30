/- Loads, stores and LEA through the decoded base and sign-extended displacement. -/
import BeamcProofs.Sim.MachToIsa.X86Block

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs.X86

theorem x86_write_keep {m s} (h : RegsRelX86 m s) (d : Std.U8) (v : BitVec 64)
    (hd : d.val < 16) : RegsRelX86 (m.set d.val v) (s.write (d.bv.setWidth 4) v) :=
  ⟨x86_write_regs h d v hd, h.cmp, h.mem, h.overflow, h.xflags⟩

private theorem x86_addr_rel {m s} (h : RegsRelX86 m s) (b : Std.U8) (off : Std.I32)
    (hb : b.val < 16) : s.addr (b.bv.setWidth 4) off.bv = m.addr b.val off := by
  rw [X86St.addr, MState.addr, x86_reg4 b hb, h.regs _ hb]

theorem x86_load_block {bs d b off} (hd : d.val < 16) (hb : b.val < 16)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0, true, [0x8B], d.bv.setWidth 4, some (.mem (b.bv.setWidth 4) off.bv), []⟩) :
    BlockX86 bs (effOp (.Load d b off)) := by
  intro code s m hf h _
  refine ⟨_, x86_run_one hf dec ExecX86.load64, rfl, ?_⟩
  change RegsRelX86 (m.load64 d.val b.val off)
    (s.write (d.bv.setWidth 4) (s.mem.read64 (s.addr (b.bv.setWidth 4) off.bv)))
  rw [x86_addr_rel h b off hb, h.mem]
  exact x86_write_keep h d _ hd

theorem x86_store_block {bs r b off} (hr : r.val < 16) (hb : b.val < 16)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0, true, [0x89], r.bv.setWidth 4, some (.mem (b.bv.setWidth 4) off.bv), []⟩) :
    BlockX86 bs (effOp (.Store r b off)) := by
  intro code s m hf h _
  refine ⟨_, x86_run_one hf dec ExecX86.store64, rfl, h.tracked, h.cmp, ?_, h.overflow, h.xflags⟩
  simp only [effOp, MState.store64, X86St.adv, x86_addr_rel h b off hb, x86_reg4 r hr, h.regs _ hr, h.mem]

theorem xmm_reg4 (r : Std.U8) (hr : X86Fpr r.val) :
    32 + (r.bv.setWidth 4).toNat = r.val := by
  rw [BitVec.toNat_setWidth]
  change 32 + r.val % 16 = r.val
  unfold X86Fpr at hr
  omega

theorem xmm_rel {m s} (h : RegsRelX86 m s) {r : Std.U8} (hr : X86Fpr r.val) :
    s.xmm (r.bv.setWidth 4) = m.regs r.val := by
  rw [X86St.xmm, xmm_reg4 r hr]
  exact h.tracked _ (.inr hr)

theorem xmm_write_keep {m s} (h : RegsRelX86 m s) (d : Std.U8) (v : BitVec 64)
    (hd : X86Fpr d.val) : RegsRelX86 (m.set d.val v) (s.writeXmm (d.bv.setWidth 4) v) := by
  refine ⟨?_, h.cmp, h.mem, h.overflow, h.xflags⟩
  intro r hr
  simp only [X86St.writeXmm, MState.set, xmm_reg4 d hd]
  by_cases hrd : r = d.val <;> simp [Function.update, hrd, h.tracked r hr]

theorem x86_load_sd_block {bs d b off} (hd : X86Fpr d.val) (hb : b.val < 16)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0xF2, false, [0x0F, 0x10], d.bv.setWidth 4, some (.mem (b.bv.setWidth 4) off.bv), []⟩) :
    BlockX86 bs (effOp (.Load d b off)) := by
  intro code s m hf h _
  refine ⟨_, x86_run_one hf dec ExecX86.loadSD, rfl, ?_⟩
  change RegsRelX86 (m.load64 d.val b.val off)
    (s.writeXmm (d.bv.setWidth 4) (s.mem.read64 (s.addr (b.bv.setWidth 4) off.bv)))
  rw [x86_addr_rel h b off hb, h.mem]
  exact xmm_write_keep h d _ hd

theorem x86_store_sd_block {bs r b off} (hr : X86Fpr r.val) (hb : b.val < 16)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0xF2, false, [0x0F, 0x11], r.bv.setWidth 4, some (.mem (b.bv.setWidth 4) off.bv), []⟩) :
    BlockX86 bs (effOp (.Store r b off)) := by
  intro code s m hf h _
  refine ⟨_, x86_run_one hf dec ExecX86.storeSD, rfl, h.tracked, h.cmp, ?_, h.overflow, h.xflags⟩
  simp only [effOp, MState.store64, X86St.adv, x86_addr_rel h b off hb, xmm_rel h hr, h.mem]

theorem x86_lea_block {bs d b off} (hd : d.val < 16) (hb : b.val < 16)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0, true, [0x8D], d.bv.setWidth 4, some (.mem (b.bv.setWidth 4) off.bv), []⟩) :
    BlockX86 bs (effOp (.Lea d b off)) := by
  intro code s m hf h _
  refine ⟨_, x86_run_one hf dec ExecX86.lea64, rfl, ?_⟩
  change RegsRelX86 (m.set d.val (m.addr b.val off))
    (s.write (d.bv.setWidth 4) (s.addr (b.bv.setWidth 4) off.bv))
  rw [x86_addr_rel h b off hb]
  exact x86_write_keep h d _ hd

end BeamcProofs.Sim
