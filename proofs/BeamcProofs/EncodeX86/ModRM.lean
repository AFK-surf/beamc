/- Bit fields shared by the x86-64 ModR/M memory encodings. -/
import BeamcProofs.EncodeX86.Emitter

open Aeneas Aeneas.Std

namespace BeamcProofs.X86

open beamc_core BeamcProofs

/-- The ModR/M byte `mod | reg | base` computed by `op_mem`, as a bit-vector. -/
def modrmMem (md : BitVec 8) (reg base : Std.U8) : BitVec 8 :=
  md ||| (reg.bv &&& 7#8) <<< 3 ||| (base.bv &&& 7#8)

theorem modrmMem_low (md : BitVec 8) (reg base : Std.U8) (hmd : md &&& 0x3F#8 = 0#8) :
    modrmMem md reg base &&& 0x07#8 = base.bv &&& 7#8 := by
  have : ∀ i : Nat, (hi : i < 6) → md[i] = false := by
    intro i hi
    have := congrArg (·[i]) hmd
    simp only [BitVec.getElem_and] at this
    interval_cases i <;> simp_all
  unfold modrmMem; bitblast

theorem modrmMem_mod (md : BitVec 8) (reg base : Std.U8) :
    modrmMem md reg base &&& 0xC0#8 = md &&& 0xC0#8 := by
  unfold modrmMem; bitblast

theorem modrmMem_base (reg base : Std.U8) (md : BitVec 8) (hmd : md &&& 0x3F#8 = 0#8) :
      ((rexByte true reg 0#u8 base).setWidth 4).extractLsb' 0 1 ++
      (modrmMem md reg base).extractLsb' 0 3 = base.bv.setWidth 4 := by
  have hb : ∀ i : Nat, (hi : i < 6) → md[i] = false := by
    intro i hi
    have := congrArg (·[i]) hmd
    simp only [BitVec.getElem_and] at this
    interval_cases i <;> simp_all
  simp only [rexByte, modrmMem, ite_true]; bitblast

theorem modrmMem_reg (reg base : Std.U8) (md : BitVec 8) (hmd : md &&& 0x3F#8 = 0#8) :
      ((rexByte true reg 0#u8 base).setWidth 4).extractLsb' 2 1 ++
      (modrmMem md reg base).extractLsb' 3 3 = reg.bv.setWidth 4 := by
  have hb : ∀ i : Nat, (hi : i < 6) → md[i] = false := by
    intro i hi
    have := congrArg (·[i]) hmd
    simp only [BitVec.getElem_and] at this
    interval_cases i <;> simp_all
  simp only [rexByte, modrmMem, ite_true]; bitblast

end BeamcProofs.X86
