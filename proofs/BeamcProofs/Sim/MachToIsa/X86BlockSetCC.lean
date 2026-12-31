import BeamcProofs.Sim.MachToIsa.X86Cond
import BeamcProofs.Sim.MachToIsa.X86BlockMemory
import BeamcProofs.EncodeX86.SetCC

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach

private theorem low_byte (old : BitVec 64) (byte : BitVec 8) :
    ((old &&& ~~~(255#64)) ||| byte.setWidth 64).setWidth 8 = byte := by
  bitblast

/-- SETcc writes only a low byte. The following MOVZX produces the full 64-bit
Mach boolean and preserves the flags of the comparison that it tested. -/
theorem x86_setcc_block (c : mach.Cond) (d : Std.U8) (hd : d.val < 16) :
    BlockX86 (setCCBytes c d ++ movzxBytes d) (effOp (.SetCC c d)) (EffPre (.SetCC c d)) := by
  intro code s m hbytes hrel hen
  have hex : ∃ r, m.condition c = some r := by
    cases hcond : m.condition c with
    | none => simp [EffPre, hcond] at hen
    | some r => exact ⟨r, rfl⟩
  obtain ⟨r, hc⟩ := hex
  let b1 := setCCBytes c d
  let b2 := movzxBytes d
  let reg := d.bv.setWidth 4
  let byte : BitVec 8 := if r then 1 else 0
  let mid := (s.writeLow8 reg byte).adv b1.length
  let fin := (mid.write reg (boolWord r)).adv b2.length
  obtain ⟨pre, post, hcode, hp⟩ := hbytes
  have h1 : X86BytesAt code s.pc b1 := ⟨pre, b2 ++ post, by simpa [List.append_assoc] using hcode, hp⟩
  have h2 : X86BytesAt code mid.pc b2 := ⟨pre ++ b1, post, by simpa [List.append_assoc] using hcode,
    by simp [mid, X86St.adv, X86St.writeLow8, X86St.write, hp]⟩
  have hcc : (condX86 c).toNat < 16 := by cases c <;> decide
  have hlow : reg.toNat < 4 ∨ 8 ≤ reg.toNat ∨ b1.length = 4 := by
    simpa only [reg, x86_reg4 d hd] using setCC_low_encoding c d hd
  have hstep1 := x86_run_one h1 (setCC_bytes_decode c d) (ExecX86.setCC hcc hlow (x86_condition hrel hc))
  have hbyte : (mid.r reg.toNat).setWidth 8 = byte := by
    simp only [mid, X86St.adv, X86St.writeLow8, X86St.write, Function.update_self, low_byte]
  have hw : byte.setWidth 64 = boolWord r := by cases r <;> rfl
  have hstep2 : Star (x86LTS code) mid [] fin := by
    have run := x86_run_one h2 (movzx_bytes_decode d) (ExecX86.movzx8 (d := reg) (r := reg))
    simpa only [hbyte, hw, fin] using run
  refine ⟨fin, by simpa using Star.trans hstep1 hstep2, ?_, ?_⟩
  · simp [fin, mid, b1, b2, X86St.adv, X86St.writeLow8, X86St.write, Nat.add_assoc]
  · simp only [effOp, hc, Option.elim, fin, mid, X86St.adv, X86St.writeLow8, X86St.write,
      reg, x86_reg4 d hd, update_update]
    simpa only [RegsRelX86, X86St.write, x86_reg4 d hd] using
      x86_write_keep hrel d (boolWord r) hd

end BeamcProofs.Sim
