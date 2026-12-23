/-
Formal Lean 4 regression theorems for ISA specification bugs discovered and fixed
through differential fuzzing against real x86-64 hardware and QEMU AArch64.

Every theorem here is proved with zero `sorry`, zero `bv_decide`, and only the
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/
import BeamcProofs.DiffFuzz.X86Step
import BeamcProofs.DiffFuzz.A64Step

open Aeneas Aeneas.Std
open BeamcProofs BeamcProofs.X86 BeamcProofs.Sim BeamcProofs.DiffFuzz

namespace BeamcProofs.DiffFuzz.Regressions

/-! ## Regression 1: `REX.X = 1` with SIB index = `100` (`%r12`)

Intel SDM Vol. 2A Table 2-3: SIB index = `100` means "no index" only when `REX.X = 0`.
With `REX.X = 1` (`0x4A`), `4a 8b 04 23` encodes `mov (%rbx, %r12), %rax`, NOT `mov (%rbx), %rax`.
-/

theorem rex_x_sib_counterexample_indexed :
    decodeX86 [0x4A#8, 0x8B#8, 0x04#8, 0x23#8] =
      some ⟨0, true, [0x8B], 0, some (.memIdx 3 12 0), []⟩ := by
  decide

/-- With `REX.X = 1` a SIB byte never decodes as the no-index form. -/
theorem rex_x_sib_modrm_indexed (s : BitVec 8) (reg b : BitVec 4) (d : BitVec 32)
    (rest : List (BitVec 8)) : modrm 0xA#4 [0x04#8, s] ≠ some (reg, .mem b d, rest) := by
  by_cases hs : s &&& 0xC0#8 = 0#8
  · simp (config := {decide := true}) [modrm, hs] <;> split <;> simp
  · by_cases hs4 : s &&& 0xC0#8 = 0x80#8
    · simp (config := {decide := true}) [modrm, hs4] <;> split <;> simp
    · simp (config := {decide := true}) [modrm, hs, hs4]

/-! ## Regression 2: `mod = 00`, `r/m = 100` (SIB), `SIB.base = 5` (`[disp32]`, no base)

Intel SDM Vol. 2A Table 2-3: when `mod = 00` and `SIB.base = 5`, there is no base register
and a 4-byte `disp32` follows (regardless of `REX.B`). `48 8b 04 25` is truncated, NOT `mov (%rbp), %rax`.
-/

theorem sib_mod00_base5_counterexample_rejected :
    decodeX86 [0x48#8, 0x8B#8, 0x04#8, 0x25#8] = none := by
  decide

theorem sib_mod00_base5_rexb_counterexample_rejected :
    decodeX86 [0x49#8, 0x8B#8, 0x04#8, 0x25#8] = none := by
  decide

/-! ## Regression 3: `imul r64, r/m64, imm32` (`0x69`) must not match `aluRI` or `cmpRI`

Previously `x86Imm 0x69 bytes` returned `some v`, allowing `48 69 c0 03 00 00 00` (`imul $3, %rax, %rax`)
to also fire `ExecX86.aluRI .Add`, and `48 69 f8 03 00 00 00` (`imul $3, %rax, %rdi`) to also fire `ExecX86.cmpRI`.
-/

theorem x86Imm_rejects_0x69 (bytes : List (BitVec 8)) :
    x86Imm 0x69#8 bytes = none := by
  cases bytes with
  | nil => rfl
  | cons a r =>
    cases r with
    | nil => simp [x86Imm]
    | cons b r2 =>
      cases r2 with
      | nil => rfl
      | cons c r3 =>
        cases r3 with
        | nil => rfl
        | cons d r4 =>
          cases r4 with
          | nil => simp [x86Imm]
          | cons e r5 => rfl

theorem imulRI_reg0_deterministic (n : Nat) (s s' : X86St) :
    ExecX86 n s ⟨0#8, true, [0x69#8], 0#4, some (.reg 0#4), [0x03#8, 0#8, 0#8, 0#8]⟩ s' →
    s' = ({ s.write 0 (s.r 0 * 3) with flags := x86AluFlags .Mul (s.r 0) 3 }).adv n := by
  intro h
  generalize hi : (⟨0#8, true, [0x69#8], 0#4, some (.reg 0#4), [0x03#8, 0#8, 0#8, 0#8]⟩ : Inst) = inst at h
  cases h with
  | movRI _ hmov => subst hi; simp [movImm] at hmov
  | aluRI _ himm =>
    have hop := congrArg Inst.op hi
    simp only [List.cons.injEq, and_true] at hop
    rw [← hop, x86Imm_rejects_0x69] at himm; cases himm
  | cmpRI himm =>
    have hop := congrArg Inst.op hi
    simp only [List.cons.injEq, and_true] at hop
    rw [← hop, x86Imm_rejects_0x69] at himm; cases himm
  | imulRI himm =>
    cases hi
    simp [x86ImulImm, le32val] at himm
    subst himm
    rfl
  | aluRR =>
    rename_i aop _ _
    cases aop <;> simp [x86RegAlu, aluOpcode] at hi
  | _ => cases hi

theorem imulRI_reg7_deterministic (n : Nat) (s s' : X86St) :
    ExecX86 n s ⟨0#8, true, [0x69#8], 7#4, some (.reg 0#4), [0x03#8, 0#8, 0#8, 0#8]⟩ s' →
    s' = ({ s.write 7 (s.r 0 * 3) with flags := x86AluFlags .Mul (s.r 0) 3 }).adv n := by
  intro h
  generalize hi : (⟨0#8, true, [0x69#8], 7#4, some (.reg 0#4), [0x03#8, 0#8, 0#8, 0#8]⟩ : Inst) = inst at h
  cases h with
  | movRI _ hmov => subst hi; simp [movImm] at hmov
  | aluRI _ himm =>
    have hop := congrArg Inst.op hi
    simp only [List.cons.injEq, and_true] at hop
    rw [← hop, x86Imm_rejects_0x69] at himm; cases himm
  | cmpRI himm =>
    have hop := congrArg Inst.op hi
    simp only [List.cons.injEq, and_true] at hop
    rw [← hop, x86Imm_rejects_0x69] at himm; cases himm
  | imulRI himm =>
    cases hi
    simp [x86ImulImm, le32val] at himm
    subst himm
    rfl
  | aluRR =>
    rename_i aop _ _
    cases aop <;> simp [x86RegAlu, aluOpcode] at hi
  | _ => cases hi

/-! ## Regression 4: Undefined x86-64 flags after multi-bit shifts and `imul`

Intel SDM Vol. 2B:
- `SHL`/`SHR`/`SAR` with count > 1 leaves `OF` undefined (`none`), so `seto`/`jo` must be stuck.
- `IMUL` leaves `SF` and `ZF` undefined (`none`), so `setz`/`setl`/`jz`/`jl` must be stuck.
-/

theorem shift_gt1_overflow_undefined (s : X86St) (op : beamc_core.mach.ShiftOp) (d : BitVec 4) :
    (s.shift op d 7#8).flags.overflow = none ∧
    x86CondHolds (s.shift op d 7#8).flags 0#8 = none := by
  simp [X86St.shift, x86CondHolds]

theorem imul_sf_zf_undefined (a b : BitVec 64) :
    (x86AluFlags .Mul a b).sf = none ∧
    (x86AluFlags .Mul a b).zf = none ∧
    x86CondHolds (x86AluFlags .Mul a b) 4#8 = none ∧
    x86CondHolds (x86AluFlags .Mul a b) 12#8 = none := by
  simp [x86AluFlags, x86CondHolds]

/-! ## Soundness sanity checks -/

theorem diff_fuzz_x86_soundness {code : List Std.U8} {s s' : X86St}
    (h : x86StepExec code s = some s') : (x86LTS code).step s none s' :=
  x86StepExec_sound h

theorem diff_fuzz_a64_soundness {code : List Std.U8} {s s' : A64St}
    (h : a64StepExec code s = some s') : (a64LTS code).step s none s' :=
  a64StepExec_sound h

theorem diff_fuzz_a64_native_soundness {fetch : Nat → Option (BitVec 32)} {s s' : A64St}
    (h : a64NativeStepExec fetch s = some s') : (a64NativeLTS fetch).step s none s' :=
  a64NativeStepExec_sound h

end BeamcProofs.DiffFuzz.Regressions
