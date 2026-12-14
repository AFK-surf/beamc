/-
# The Bridge, assembled: frame fits and register classes (checks 57, 65, 66)

From `check_program_strict` accepting the Mach program, for every Mach function `f`
(`prog.functions.val[i]? = some f`), in the shapes the native engine's premises take them
(`hmask` / `hfr` of `NativeEncodedInX86`, `maskLt` of `x86OpFacts_of_encIn`, and REGCLASS's
`hreg` / `hfreg` / `hpreg`):

* `frameFits_of_strict`: the saved-CSR mask names only the target's CSRs (x86-64: `< 8`), none
  without a frame, and every `FrameEnter fr` / `FrameExit fr` has `fr < 2^31`;
* `hreg_of_strict`: on x86-64 every data op is in the classes `emit_op` encodes (`EncodedX86`);
* `hfreg_of_strict`: no function has a `FloatNeg` (62), so its register premise holds vacuously;
* `hpreg_of_strict`: on x86-64 a `PrimDesc` destination is a GPR.
* `hleaSym_of_strict`, `hpregA64_of_strict`, `hleaSymA64_of_strict`: `LeaSym` / `PrimDesc`
  destinations (`EncodedPatchedX86` / `EncodedPatchedA64`).
-/
import BeamcProofs.Sim.F0.CertBridgeAssemble
import BeamcProofs.Sim.F0.CertBridgeClass

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.CertBridge

open beamc_core BeamcProofs.Spec
open BeamcCore.Opt
open BeamcProofs.Sim BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck
open MachEv MachRel
open BeamcCore.MachVerify
open BeamcProofs.Top (EffectOp)

section

variable {low : BeamcCore.Mach.lower_rt.LowProgram} {target : Target}
  {mach : BeamcCore.Mach.mach.PhysMachProgram} {ctx : Slice U64}

theorem csrs_length_of {a : RArch} (ar : ArchRel a (archOfTarget target)) :
    a.csrs.val.length = (archOfTarget target).csrs.length := by
  have := congrArg List.length ar.csrs
  rwa [List.length_map] at this

/-- Check 65 on function `i`: the mask names only the CSRs, and none without a frame. -/
theorem csrMask_of_strict
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ()))
    {i : Nat} {f : BeamcCore.Mach.mach.PhysMachFunction} (hf : mach.functions.val[i]? = some f) :
    f.saved_csr_mask.val < 2 ^ (archOfTarget target).csrs.length ∧
      (f.frame_size.val = 0 → f.saved_csr_mask.val = 0) := by
  obtain ⟨hi, hfe⟩ := List.getElem?_eq_some_iff.mp hf
  subst hfe
  obtain ⟨-, -, -, acc⟩ := check_program_strict_ok h
  obtain ⟨u, hu⟩ := usize_of_lt hi
  subst hu
  obtain ⟨_, c, -, hc⟩ := acc u hi
  obtain ⟨lf, x, -, -, hmf, -, ar, hframe, -, -, -, -, -, -, -, -, -, -, -, ⟨hdiv, hz⟩, -, -⟩ :=
    check_func_cert_ok hc
  rw [csrs_length_of ar] at hdiv
  refine ⟨?_, fun h0 => hz (by rw [hframe]; exact h0)⟩
  rcases Nat.lt_or_ge (mach.functions.val[u.val]).saved_csr_mask.val
      (2 ^ (archOfTarget target).csrs.length) with c | c
  · exact c
  · exfalso
    have : 1 ≤ (mach.functions.val[u.val]).saved_csr_mask.val / 2 ^ (archOfTarget target).csrs.length :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega)
    omega

/-- **`frameFits_of_strict`**. -/
theorem frameFits_of_strict
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ())) :
    (∀ (i : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction), mach.functions.val[i]? = some f →
      f.saved_csr_mask.val < 2 ^ (archOfTarget target).csrs.length) ∧
    (∀ (i : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction), mach.functions.val[i]? = some f →
      f.frame_size.val = 0 → f.saved_csr_mask.val = 0) ∧
    (∀ (i : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction) (k : Nat) (fr : Std.U32),
      mach.functions.val[i]? = some f →
      (f.ops.val[k]? = some (.FrameEnter fr) ∨ f.ops.val[k]? = some (.FrameExit fr)) →
      fr.val < 2 ^ 31) := by
  refine ⟨fun i f hf => (csrMask_of_strict h hf).1, fun i f hf => (csrMask_of_strict h hf).2,
    fun i f k fr hf hop => ?_⟩
  obtain ⟨hi, hfe⟩ := List.getElem?_eq_some_iff.mp hf
  subst hfe
  obtain ⟨x, hmf, -, -, -, -, -, -, ⟨q, kc, hfd, -⟩, -, -, hcheck⟩ := checked_fx h hi
  have hop' : (absFx x (archOfTarget target)).ops[k]? = some (.FrameEnter fr) ∨
      (absFx x (archOfTarget target)).ops[k]? = some (.FrameExit fr) := by
    rw [absFx_ops, hmf]; exact hop
  exact (frameOk_of hcheck (by rw [absFx_arch]; exact archOfTarget_real target) hfd hop').2.1

/-- `hmask` (`NativeEncodedInX86`) / `maskLt` (`x86OpFacts_of_encIn`): on x86-64 the mask is
below 8. -/
theorem hmask_of_strict
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ()))
    (hx : archOfTarget target = Arch.x86) :
    ∀ (i : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction), mach.functions.val[i]? = some f →
      f.saved_csr_mask.val < 8 := by
  intro i f hf
  have := (csrMask_of_strict h hf).1
  rw [hx] at this
  simpa [Arch.x86] using this

/-- `hfr` (`NativeEncodedInX86`). -/
theorem hfr_of_strict
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ())) :
    ∀ (i : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction) (k : Nat) (fr : Std.U32),
      mach.functions.val[i]? = some f →
      (f.ops.val[k]? = some (.FrameEnter fr) ∨ f.ops.val[k]? = some (.FrameExit fr)) →
      fr.val < 2 ^ 31 :=
  (frameFits_of_strict h).2.2

/-- Check 66 on function `i` (x86-64): every op passes `opClassB`. -/
theorem opClass_of_strict
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ()))
    (hx : archOfTarget target = Arch.x86)
    {i : Nat} {f : BeamcCore.Mach.mach.PhysMachFunction} (hf : mach.functions.val[i]? = some f)
    {k : Nat} {op : beamc_core.mach.MachOp} (hk : f.ops.val[k]? = some op) : opClassB op = true := by
  obtain ⟨hi, hfe⟩ := List.getElem?_eq_some_iff.mp hf
  subst hfe
  obtain ⟨-, -, -, acc⟩ := check_program_strict_ok h
  obtain ⟨u, hu⟩ := usize_of_lt hi
  subst hu
  obtain ⟨_, c, -, hc⟩ := acc u hi
  obtain ⟨lf, x, -, -, hmf, -, ar, -, -, -, -, -, -, -, -, -, -, -, -, -, hrc, -⟩ :=
    check_func_cert_ok hc
  have hreg := register_class_ok_absFx ar hrc
  refine registerClassB_at hreg (by rw [absFx_arch, hx]; rfl) (k := k) ?_
  rw [absFx_ops, hmf]; exact hk

/-- **REGCLASS `hreg`**. -/
theorem hreg_of_strict
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ()))
    (hx : archOfTarget target = Arch.x86) :
    ∀ (i : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction) (k : Nat) (op : beamc_core.mach.MachOp),
      mach.functions.val[i]? = some f → f.ops.val[k]? = some op → EffectOp op → EncodedX86 op :=
  fun _ _ _ _ hf hk he => encodedX86_of_opClass (opClass_of_strict h hx hf hk) he

/-- **REGCLASS `hpreg`**. -/
theorem hpreg_of_strict
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ()))
    (hx : archOfTarget target = Arch.x86) :
    ∀ (i : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction) (k : Nat) (d : Std.U8) (l : Std.U32),
      mach.functions.val[i]? = some f → f.ops.val[k]? = some (.PrimDesc d l) → d.val < 16 :=
  fun _ _ _ _ _ hf hk => primDesc_of_opClass (opClass_of_strict h hx hf hk)

/-- Check 66 on function `i` (AArch64): every op passes `opClassA64B`. -/
theorem opClassA64_of_strict
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ()))
    (hx : archOfTarget target = Arch.a64)
    {i : Nat} {f : BeamcCore.Mach.mach.PhysMachFunction} (hf : mach.functions.val[i]? = some f)
    {k : Nat} {op : beamc_core.mach.MachOp} (hk : f.ops.val[k]? = some op) :
    opClassA64B op = true := by
  obtain ⟨hi, hfe⟩ := List.getElem?_eq_some_iff.mp hf
  subst hfe
  obtain ⟨-, -, -, acc⟩ := check_program_strict_ok h
  obtain ⟨u, hu⟩ := usize_of_lt hi
  subst hu
  obtain ⟨_, c, -, hc⟩ := acc u hi
  obtain ⟨lf, x, -, -, hmf, -, ar, -, -, -, -, -, -, -, -, -, -, -, -, -, hrc, -⟩ :=
    check_func_cert_ok hc
  have hreg := register_class_ok_absFx ar hrc
  refine registerClassB_at_a64 hreg (by rw [absFx_arch, hx]; rfl) (k := k) ?_
  rw [absFx_ops, hmf]; exact hk

/-- **REGCLASS `hregA64`**: on AArch64 every data op of an accepted program is in `EncodedA64`. -/
theorem hregA64_of_strict
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ()))
    (hx : archOfTarget target = Arch.a64) :
    ∀ (i : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction) (k : Nat) (op : beamc_core.mach.MachOp),
      mach.functions.val[i]? = some f → f.ops.val[k]? = some op → EffectOp op → EncodedA64 op :=
  fun _ _ _ _ hf hk he => encodedA64_of_opClass (opClassA64_of_strict h hx hf hk) he

/-- `hregA64` in `VerifyA64Kind0`'s form (`∀ op ∈ f.ops`). -/
theorem hregA64_mem_of_strict
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ()))
    (hx : archOfTarget target = Arch.a64) {i : Nat} {f : BeamcCore.Mach.mach.PhysMachFunction}
    (hf : mach.functions.val[i]? = some f) :
    ∀ op ∈ f.ops.val, EffectOp op → EncodedA64 op := by
  intro op hop he
  obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hop
  exact hregA64_of_strict h hx i f k op hf (by rw [List.getElem?_eq_getElem hk, hke]) he

/-- On x86-64 a `LeaSym` destination is a GPR (`EncodedPatchedX86`). -/
theorem hleaSym_of_strict
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ()))
    (hx : archOfTarget target = Arch.x86) :
    ∀ (i : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction) (k : Nat) (d : Std.U8) (sym : beamc_core.mach.SymRef),
      mach.functions.val[i]? = some f → f.ops.val[k]? = some (.LeaSym d sym) → d.val < 16 :=
  fun _ _ _ _ _ hf hk => leaSym_of_opClass (opClass_of_strict h hx hf hk)

/-- **`hpregA64`**: on AArch64 a `PrimDesc` destination is an `A64Reg` (`EncodedPatchedA64`). -/
theorem hpregA64_of_strict
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ()))
    (hx : archOfTarget target = Arch.a64) :
    ∀ (i : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction) (k : Nat) (d : Std.U8) (l : Std.U32),
      mach.functions.val[i]? = some f → f.ops.val[k]? = some (.PrimDesc d l) → A64Reg d.val :=
  fun _ _ _ _ _ hf hk => primDescA64_of_opClass (opClassA64_of_strict h hx hf hk)

/-- On AArch64 a `LeaSym` destination is an `A64Reg` (`EncodedPatchedA64`). -/
theorem hleaSymA64_of_strict
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ()))
    (hx : archOfTarget target = Arch.a64) :
    ∀ (i : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction) (k : Nat) (d : Std.U8) (sym : beamc_core.mach.SymRef),
      mach.functions.val[i]? = some f → f.ops.val[k]? = some (.LeaSym d sym) → A64Reg d.val :=
  fun _ _ _ _ _ hf hk => leaSymA64_of_opClass (opClassA64_of_strict h hx hf hk)

/-- **REGCLASS `hfreg`**: 62 refuses every `FloatNeg`, so the premise is never met. -/
theorem hfreg_of_strict
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ())) :
    ∀ (i : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction) (k : Nat) (d s : Std.U8),
      mach.functions.val[i]? = some f → f.ops.val[k]? = some (.FloatNeg d s) →
      X86Fpr d.val ∧ X86Fpr s.val := by
  intro i f k d s hf hk
  exfalso
  obtain ⟨hi, hfe⟩ := List.getElem?_eq_some_iff.mp hf
  subst hfe
  obtain ⟨x, hmf, -, -, -, -, -, -, -, hps, -⟩ := checked_fx h hi
  have hk' : (absFx x (archOfTarget target)).ops[k]? = some (.FloatNeg d s) := by
    rw [absFx_ops, hmf]; exact hk
  have := (pinnedSafe_at hps hk').1
  simp [writesConfig] at this

end

end BeamcProofs.Sim.F0.CertBridge
