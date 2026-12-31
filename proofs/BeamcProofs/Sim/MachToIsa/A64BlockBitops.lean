/- AArch64 byte reversal and rotates implement `MachOp::Bswap` and `MachOp::RorRI`. -/
import BeamcProofs.Sim.MachToIsa.A64BlockCore

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64

theorem a64_bswap_block {w : BitVec 32} {d : Std.U8} {wide : Bool} (hd : A64Reg d.val)
    (dec : decodeA64 w = some (.rev wide (d.bv.setWidth 5) (d.bv.setWidth 5))) :
    BlockA64 [w] (effOp (.Bswap d wide)) :=
  block_one dec fun s m hr => ⟨_, ExecA64.rev, by simp [A64St.adv, wz_r5 s d hd.1], by
    simp only [A64St.adv, wz_r5 s d hd.1, rel_reg hr hd, effOp]
    exact rel_congr (rel_write_keep hr (.inl hd) _) rfl rfl⟩

theorem a64_ror_block {w : BitVec 32} {d amt : Std.U8} (hd : A64Reg d.val)
    (dec : decodeA64 w = some (.extr (d.bv.setWidth 5) (d.bv.setWidth 5) (d.bv.setWidth 5)
      (amt.bv.setWidth 6))) :
    BlockA64 [w] (effOp (.RorRI d amt)) := by
  have amount : (amt.bv.setWidth 6).toNat = amt.val % 64 := BitVec.toNat_setWidth _ _
  exact block_one dec fun s m hr => ⟨_, ExecA64.extrRor, by simp [A64St.adv, wz_r5 s d hd.1], by
    simp only [A64St.adv, wz_r5 s d hd.1, rel_reg hr hd, amount, effOp, rorVal]
    exact rel_congr (rel_write hr hd _ none s.nzcv (by simp)) rfl rfl⟩

end BeamcProofs.Sim
