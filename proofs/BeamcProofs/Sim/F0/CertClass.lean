/-
# The mirror of `check_func_cert`'s checks 65 (CSR mask) and 66 (x86-64 register classes)

* 65: the saved-CSR mask names only the target's CSRs (`mask >> |csrs| = 0`), and none without a
  frame;
* 66: on x86-64 (`lr` none) every op's registers are in the classes the per-op emitter encodes:
  `EncodedX86` (`Sim/MachToIsa/X86EmitOp.lean`) on the data ops, a GPR for `LeaSym` and
  `PrimDesc` (`EncodedPatchedX86`) and for `CallInd` / `TailJmpInd`'s register (`F.regLt`);
  on AArch64 `EncodedA64` and `A64Reg` for `LeaSym` and `PrimDesc` (`EncodedPatchedA64`).
-/
import BeamcProofs.Sim.F0.CertLocal
import BeamcProofs.Sim.MachToIsa.X86EmitOp
import BeamcProofs.Sim.MachToIsa.A64EmitOp
import BeamcProofs.Top.Obligations

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.CertCheck

open beamc_core
open BeamcProofs.Sim BeamcProofs.Sim.F0 MachEv
open BeamcProofs.Top (EffectOp)
open BeamcProofs.X86 (floatCommutes)

/-! ## 65 -/

/-- 65: `mask >> |csrs| = 0`, and `frame = 0 → mask = 0`. -/
def csrMaskB (ncsrs mask frame : Nat) : Bool :=
  decide (mask / 2 ^ ncsrs = 0) && (decide (frame ≠ 0) || decide (mask = 0))

theorem mask_lt_of_csrMaskB {ncsrs mask frame : Nat} (h : csrMaskB ncsrs mask frame = true) :
    mask < 2 ^ ncsrs := by
  simp only [csrMaskB, Bool.and_eq_true, decide_eq_true_eq] at h
  have := h.1
  rcases Nat.lt_or_ge mask (2 ^ ncsrs) with c | c
  · exact c
  · exfalso
    have : 1 ≤ mask / 2 ^ ncsrs := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega)
    omega

theorem mask_zero_of_csrMaskB {ncsrs mask frame : Nat} (h : csrMaskB ncsrs mask frame = true)
    (hf : frame = 0) : mask = 0 := by
  simp only [csrMaskB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h.2 with c | c
  · exact absurd hf c
  · exact c

/-! ## 66 -/

def gpr16B (r : Nat) : Bool := decide (r < 16)
def xmmB (r : Nat) : Bool := decide (32 ≤ r ∧ r < 48)
def trackedB (r : Nat) : Bool := gpr16B r || xmmB r

/-- `int_cond`: not a `FloatCmp` parity condition. -/
def intCondB : mach.Cond → Bool
  | .Unord | .Ord => false
  | _ => true

/-- `float_commutes`. -/
def floatCommutesB : mach.FloatBin → Bool
  | .Add | .Mul => true
  | _ => false

/-- `op_class_ok`. -/
def opClassB : mach.MachOp → Bool
  | .MovRR d s => trackedB d.val && trackedB s.val
  | .AluRR _ d s => gpr16B d.val && gpr16B s.val
  | .CmpRR a b => gpr16B a.val && gpr16B b.val
  | .MulOvf d s => gpr16B d.val && gpr16B s.val
  | .MovRI d _ => gpr16B d.val
  | .AluRI _ d _ => gpr16B d.val
  | .CmpRI a _ => gpr16B a.val
  | .Shift _ d _ => gpr16B d.val
  | .Bswap d _ => gpr16B d.val
  | .RorRI d _ => gpr16B d.val
  | .Load d b _ => trackedB d.val && gpr16B b.val
  | .Store s b _ => trackedB s.val && gpr16B b.val
  | .Lea d b _ => gpr16B d.val && gpr16B b.val
  | .FloatBin op d a b => xmmB d.val && xmmB a.val && xmmB b.val &&
      (decide (d = a) || decide (d ≠ b) || floatCommutesB op)
  | .FloatSqrt d s => xmmB d.val && xmmB s.val
  | .IntToFloat d s => xmmB d.val && gpr16B s.val
  | .FloatToInt d s => gpr16B d.val && xmmB s.val
  | .SetCC c d => gpr16B d.val && intCondB c
  | .LoadIdx d b i _ => gpr16B d.val && gpr16B b.val && gpr16B i.val && decide (i.val ≠ 4)
  | .FloatCmp a b => xmmB a.val && xmmB b.val
  | .LeaSym d _ => gpr16B d.val
  | .PrimDesc d _ => gpr16B d.val
  | .CallInd r _ => gpr16B r.val
  | .TailJmpInd r => gpr16B r.val
  | _ => true

/-! ### AArch64 (`EncodedA64`) -/

def a64RegB (r : Nat) : Bool := decide (r < 31 ∧ r ≠ 16 ∧ r ≠ 17)
def a64BaseB (r : Nat) : Bool := a64RegB r || decide (r = 31)
def a64FprB (r : Nat) : Bool := decide (32 ≤ r ∧ r < 64)
def a64TrackedB (r : Nat) : Bool := a64RegB r || a64FprB r

/-- `op_class_ok_a64`. -/
def opClassA64B : mach.MachOp → Bool
  | .MovRR d s => a64TrackedB d.val && a64TrackedB s.val
  | .MovRI d _ => a64RegB d.val
  | .Load d b _ => a64TrackedB d.val && a64BaseB b.val
  | .Store s b _ => a64TrackedB s.val && a64BaseB b.val
  | .Lea d b _ => a64BaseB d.val && a64BaseB b.val
  | .AluRR _ d s => a64RegB d.val && a64RegB s.val
  | .MulOvf d s => a64RegB d.val && a64RegB s.val
  | .AluRI _ d _ => a64RegB d.val
  | .Shift _ d _ => a64RegB d.val
  | .Bswap d _ => a64RegB d.val
  | .RorRI d _ => a64RegB d.val
  | .CmpRR a b => a64RegB a.val && a64RegB b.val
  | .CmpRI a _ => a64RegB a.val
  | .FloatBin _ d a b => a64FprB d.val && a64FprB a.val && a64FprB b.val
  | .FloatSqrt d s => a64FprB d.val && a64FprB s.val
  | .IntToFloat d s => a64FprB d.val && a64RegB s.val
  | .FloatToInt d s => a64RegB d.val && a64FprB s.val
  | .SetCC c d => a64RegB d.val && intCondB c
  | .LoadIdx d b i _ => a64RegB d.val && a64BaseB b.val && a64RegB i.val
  | .FloatCmp a b => a64FprB a.val && a64FprB b.val
  | .LeaSym d _ => a64RegB d.val
  | .PrimDesc d _ => a64RegB d.val
  | _ => true

/-- `register_class_ok`: AArch64's classes when the target has a link register, else x86-64's. -/
def registerClassB (fx : Fx) : Bool :=
  (List.range fx.ops.length).all (fun k => match fx.ops[k]? with
    | some op => if fx.arch.lr.isSome then opClassA64B op else opClassB op
    | none => true)

theorem intCond_of {c : mach.Cond} (h : intCondB c = true) : MachIntCond c := by
  cases c <;> simp_all [intCondB, MachIntCond, cmpCond]

theorem floatCommutes_eq (op : mach.FloatBin) : floatCommutesB op = floatCommutes op := by
  cases op <;> rfl

/-- **`hreg`**: an op passing 66 is in `EncodedX86` when it is a data op. -/
theorem encodedX86_of_opClass {op : mach.MachOp} (h : opClassB op = true) (he : EffectOp op) :
    EncodedX86 op := by
  cases op <;> simp_all [opClassB, EncodedX86, EffectOp, gpr16B, xmmB, trackedB, X86Tracked,
    X86Fpr, X86FloatBinLegal, floatCommutes_eq]
  all_goals first
    | exact or_assoc.mp h.2.2.2.2.2.2
    | exact intCond_of (by simp_all)
    | (rename_i h1; rcases h1 with h1 | h1 <;> [skip; skip] <;> simp_all)
    | omega
    | tauto

/-- **`hpreg`**. -/
theorem primDesc_of_opClass {d : Std.U8} {l : Std.U32} (h : opClassB (.PrimDesc d l) = true) :
    d.val < 16 := by
  simpa [opClassB, gpr16B] using h

/-- `LeaSym`'s destination on x86-64 (`EncodedPatchedX86`). -/
theorem leaSym_of_opClass {d : Std.U8} {sym : mach.SymRef} (h : opClassB (.LeaSym d sym) = true) :
    d.val < 16 := by
  simpa [opClassB, gpr16B] using h

/-- `CallInd`'s and `TailJmpInd`'s register on x86-64 (`F.regLt`): a GPR the 4-bit encoding
reaches. -/
theorem indReg_of_opClass {op : mach.MachOp} {r : Std.U8} (h : opClassB op = true)
    (hop : (∃ n, op = .CallInd r n) ∨ op = .TailJmpInd r) : r.val < 16 := by
  rcases hop with ⟨n, rfl⟩ | rfl <;> simpa [opClassB, gpr16B] using h

theorem registerClassB_at {fx : Fx} (h : registerClassB fx = true) (hx : fx.arch.lr = none)
    {k : Nat} {op : mach.MachOp} (hk : fx.ops[k]? = some op) : opClassB op = true := by
  have hl : k < fx.ops.length := (List.getElem?_eq_some_iff.mp hk).1
  simp only [registerClassB, List.all_eq_true, List.mem_range] at h
  have := h k hl
  rw [hk, hx] at this
  simpa using this

theorem registerClassB_at_a64 {fx : Fx} (h : registerClassB fx = true) (hx : fx.arch.lr.isSome)
    {k : Nat} {op : mach.MachOp} (hk : fx.ops[k]? = some op) : opClassA64B op = true := by
  have hl : k < fx.ops.length := (List.getElem?_eq_some_iff.mp hk).1
  simp only [registerClassB, List.all_eq_true, List.mem_range] at h
  have := h k hl
  rw [hk] at this
  simpa [hx] using this

/-- **`hregA64`**: an op passing 66 on AArch64 is in `EncodedA64` when it is a data op. -/
theorem encodedA64_of_opClass {op : mach.MachOp} (h : opClassA64B op = true) (he : EffectOp op) :
    EncodedA64 op := by
  cases op <;> simp_all [opClassA64B, EncodedA64, EffectOp, a64RegB, a64BaseB, a64FprB,
    a64TrackedB, A64Tracked, A64Reg, A64RegS, A64Base, A64LeaReg, A64Fpr]
  all_goals first
    | exact intCond_of (by simp_all)
    | omega
    | tauto

/-- **`hpregA64`**: `PrimDesc`'s destination on AArch64 (`EncodedPatchedA64`). -/
theorem primDescA64_of_opClass {d : Std.U8} {l : Std.U32}
    (h : opClassA64B (.PrimDesc d l) = true) : A64Reg d.val := by
  simpa [opClassA64B, a64RegB, A64Reg] using h

/-- `LeaSym`'s destination on AArch64 (`EncodedPatchedA64`). -/
theorem leaSymA64_of_opClass {d : Std.U8} {sym : mach.SymRef}
    (h : opClassA64B (.LeaSym d sym) = true) : A64Reg d.val := by
  simpa [opClassA64B, a64RegB, A64Reg] using h

end BeamcProofs.Sim.F0.CertCheck
