/- The patched branch which consumes the selector's nonfinite self-comparison. -/
import BeamcProofs.Sim.MachToIsa.A64BlockFloat
import BeamcProofs.Sim.MachToIsa.A64PatchWord
import BeamcProofs.Sim.MachToIsa.X86BlockFloat
import BeamcProofs.Sim.MachToIsa.X86FinalBytes

namespace BeamcProofs.Sim

open Aeneas.Std
open beamc_core
open BeamcProofs.X86 (decodeX86 condX86 le32val le32val_le32)
open BeamcProofs.A64 (decodeA64 condBits)

/-- The emitted UCOMISD/JP pair transfers to the slow block exactly when the
original value was nonfinite. The input is the preceding scalar SUBSD result. -/
theorem x86_finiteness_branch {code bytes : List U8} {s : X86St}
    {input : BitVec 64} {target : Nat} (scratch : BitVec 4) (disp : BitVec 32)
    (diff : F64.SelfDifference input (s.xmm scratch))
    (atCmp : X86BytesAt code s.pc bytes)
    (dec : decodeX86 (bytes.map (·.bv)) =
      some ⟨0x66, false, [0x0F, 0x2E], scratch, some (.reg scratch), []⟩)
    (atBranch : X86BytesAt code (s.pc + bytes.length) (x86BranchBytes (some .Unord) disp))
    (dest : x86Target (s.pc + bytes.length) 6 disp = some target) :
    let mid := X86St.adv
      { s with flags := x86FloatFlags (F64.compareWords (s.xmm scratch) (s.xmm scratch)) } bytes.length
    (F64.finite input → BeamcProofs.Spec.Mach.Star (x86LTS code) s [] (mid.adv 6)) ∧
    (¬ F64.finite input → BeamcProofs.Spec.Mach.Star (x86LTS code) s [] { mid with pc := target }) := by
  let order := F64.compareWords (s.xmm scratch) (s.xmm scratch)
  let mid := ({ s with flags := x86FloatFlags order }).adv bytes.length
  have cmpStep : (x86LTS code).step s none mid := x86_step atCmp dec ExecX86.ucomisd
  have branchDec := x86_decode_branch (some .Unord) disp
  have condition := x86_float_condition (F64.self_difference_finiteness diff)
  have width : (x86BranchBytes (some .Unord) disp).length = 6 := rfl
  have imm := le32val_le32 disp
  have td := imm.symm ▸ dest
  have cc : (condX86 .Unord).toNat < 16 := by decide
  refine ⟨fun finite => ?_, fun finite => ?_⟩
  · have hf : x86CondHolds mid.flags (condX86 .Unord) = some false := by
      simpa [mid, order, X86St.adv, finite] using condition
    have step := x86_step atBranch branchDec (ExecX86.jccNot cc hf)
    have tail : BeamcProofs.Spec.Mach.Star (x86LTS code) mid [] (mid.adv 6) := by
      simpa only [width] using star_one step
    exact .step cmpStep tail
  · have ht : x86CondHolds mid.flags (condX86 .Unord) = some true := by
      simpa [mid, order, X86St.adv, finite] using condition
    exact .step cmpStep (star_one (x86_step atBranch branchDec (ExecX86.jccTaken cc ht td)))

/-- The emitted FCMP/B.VS pair makes the same selection from the V flag,
independently of the NaN payload in the scratch register. -/
theorem a64_finiteness_branch {code : List U8} {s : A64St}
    {cmp : BitVec 32} {input : BitVec 64} {target : Nat} (scratch : BitVec 5) (disp : BitVec 32)
    (diff : F64.SelfDifference input (s.d scratch))
    (atCmp : CodeAt code s.pc [cmp]) (dec : decodeA64 cmp = some (.fcmp scratch scratch))
    (atBranch : CodeAt code (s.pc + 4) [a64PatchedWord (some .Unord) disp])
    (dest : brTarget (s.pc + 4) (disp.setWidth 19).toInt = some target) :
    let mid := (s.setF (a64FloatFlags (F64.compareWords (s.d scratch) (s.d scratch)))).adv
    (F64.finite input → BeamcProofs.Spec.Mach.Star (a64LTS code) s [] mid.adv) ∧
    (¬ F64.finite input → BeamcProofs.Spec.Mach.Star (a64LTS code) s [] { mid with pc := target }) := by
  let order := F64.compareWords (s.d scratch) (s.d scratch)
  let mid := (s.setF (a64FloatFlags order)).adv
  have cmpStep : (a64LTS code).step s none mid := a64_step (codeAt_head atCmp) dec ExecA64.fcmp
  have branchDec := decode_patched_bcond .Unord disp
  have condition := a64_float_condition (F64.self_difference_finiteness diff)
  refine ⟨fun finite => ?_, fun finite => ?_⟩
  · have hf : condHolds mid.nzcv (condBits .Unord) = false := by
      simpa [mid, order, A64St.setF, A64St.adv, finite] using condition
    exact .step cmpStep (star_one (a64_step (codeAt_head atBranch) branchDec (ExecA64.bcondNot hf)))
  · have ht : condHolds mid.nzcv (condBits .Unord) = true := by
      simpa [mid, order, A64St.setF, A64St.adv, finite] using condition
    exact .step cmpStep (star_one (a64_step (codeAt_head atBranch) branchDec (ExecA64.bcondTaken ht dest)))

end BeamcProofs.Sim
