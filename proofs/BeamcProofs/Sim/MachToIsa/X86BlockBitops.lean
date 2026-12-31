/- x86-64 byte swaps and rotates implement `MachOp::Bswap` and `MachOp::RorRI`. -/
import BeamcProofs.Sim.MachToIsa.X86Block

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86

theorem x86_bswap_block {bs d wide} (hd : d.val < 16)
    (dec : decodeX86 (bs.map (·.bv)) = some ⟨0, wide, [0x0F, 0xC8], d.bv.setWidth 4, none, []⟩) :
    BlockX86 bs (effOp (.Bswap d wide)) := by
  intro code s m hf hm _
  refine ⟨_, x86_run_one hf dec ExecX86.bswap, rfl, ?_, ?_, hm.mem, hm.overflow, hm.xflags⟩
  · intro k hk
    simpa only [X86St.adv, effOp, x86_reg4 d hd, hm.regs d.val hd] using
      x86_write_regs hm d (bswapVal wide (m.regs d.val)) hd k hk
  · exact hm.cmp

theorem x86_ror_block {bs d amt} (hd : d.val < 16)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0, true, [0xC1], 1, some (.reg (d.bv.setWidth 4)), [(amt &&& 63#u8).bv]⟩) :
    BlockX86 bs (effOp (.RorRI d amt)) := by
  intro code s m hf h _
  have hm : (amt &&& 63#u8).bv.toNat = amt.val % 64 := by
    change (amt &&& 63#u8).val = _
    rw [UScalar.val_and, show (63#u8 : Std.U8).val = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hn : (amt &&& 63#u8).bv.toNat % 64 = amt.val % 64 := by rw [hm, Nat.mod_mod]
  have hp : (s.ror (d.bv.setWidth 4) (amt &&& 63#u8).bv).pc = s.pc := by
    simp only [X86St.ror]
    split <;> rfl
  refine ⟨_, x86_run_one hf dec ExecX86.ror, congrArg (· + bs.length) hp, ?_⟩
  simp only [effOp, rorVal, X86St.ror, hn, x86_reg4 d hd, h.regs _ hd]
  split
  · rename_i hzero
    refine ⟨?_, by simp [MState.setFlags], h.mem, by simp [MState.setFlags], by simp [MState.setFlags]⟩
    intro r hr
    have heq : (m.regs d.val).rotateRight (amt.val % 64) = m.regs d.val := by
      rw [hzero]; simp [BitVec.rotateRight, BitVec.rotateRightAux]
    simpa [heq, X86St.adv, MState.set, MState.setFlags, Function.update] using h.tracked r hr
  · exact ⟨x86_write_regs h d _ hd, by simp [MState.setFlags], h.mem, by simp [MState.setFlags], by simp [MState.setFlags]⟩

end BeamcProofs.Sim
