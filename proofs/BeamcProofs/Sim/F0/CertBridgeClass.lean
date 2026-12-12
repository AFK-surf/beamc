/-
# The Bridge for `check_func_cert`'s checks 65 (CSR mask) and 66 (register classes)

The extracted `register_class_ok` returning `ok true` implies the mirror's `registerClassB`
(`CertClass.lean`) on `absFx`; the extracted 65 test passing implies `csrMaskB`.
-/
import BeamcProofs.Sim.F0.CertBridgeLocal
import BeamcProofs.Sim.F0.CertClass

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.CertBridge

open beamc_core BeamcProofs.Spec
open BeamcCore.Opt
open BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck
open MachEv MachRel
open BeamcCore.MachVerify

variable {x : RFx} {arch : Arch}

/-! ## 66: register classes -/

theorem gpr16_eq (r : U8) : mach_verify.cert.gpr16 r = .ok (gpr16B r.val) := by
  simp [mach_verify.cert.gpr16, gpr16B, UScalar.lt_equiv]

theorem xmm_eq (r : U8) : mach_verify.cert.xmm r = .ok (xmmB r.val) := by
  unfold mach_verify.cert.xmm xmmB
  by_cases h : r >= 32#u8
  · rw [if_pos h]
    have : 32 ≤ r.val := by scalar_tac
    simp [UScalar.lt_equiv, this]
  · rw [if_neg h]
    have : ¬ 32 ≤ r.val := by scalar_tac
    simp [this]

theorem tracked_eq (r : U8) : mach_verify.cert.tracked r = .ok (trackedB r.val) := by
  unfold mach_verify.cert.tracked trackedB
  rw [gpr16_eq]
  simp only [bind_ok]
  cases gpr16B r.val
  · simp [xmm_eq]
  · simp

theorem int_cond_eq (c : mach.Cond) : mach_verify.cert.int_cond c = .ok (intCondB c) := by
  cases c <;> simp [mach_verify.cert.int_cond, intCondB]

theorem float_commutes_eq (op : mach.FloatBin) :
    mach_verify.cert.float_commutes op = .ok (floatCommutesB op) := by
  cases op <;> rfl

theorem bne4 (i : U8) : (i != 4#u8) = !decide (i.val = 4) := by
  have e : (i == 4#u8) = decide (i.val = 4) := by
    by_cases h : i.val = 4
    · have : i = 4#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
      subst this; simp
    · have : i ≠ 4#u8 := fun e => h (by rw [e]; rfl)
      simp [h, this]
  simp [bne, e]

theorem op_class_ok_eq (op : mach.MachOp) :
    mach_verify.cert.op_class_ok op = .ok (opClassB op) := by
  cases op <;>
    simp only [mach_verify.cert.op_class_ok, opClassB, gpr16_eq, xmm_eq, tracked_eq, int_cond_eq,
      float_commutes_eq, bind_ok] <;>
    (repeat' split) <;> simp_all [bne4]

theorem bneU8 (i j : U8) : (i != j) = !decide (i.val = j.val) := by
  by_cases h : i.val = j.val
  · have : i = j := UScalar.eq_of_val_eq h
    subst this; simp
  · have : i ≠ j := fun e => h (by rw [e])
    simp [h, this]

theorem decEqU8 (i j : U8) : decide (i = j) = decide (i.val = j.val) := by
  by_cases h : i.val = j.val
  · have : i = j := UScalar.eq_of_val_eq h
    subst this; simp
  · have : i ≠ j := fun e => h (by rw [e])
    simp [h, this]

theorem a64_reg_eq (r : U8) : mach_verify.cert.a64_reg r = .ok (a64RegB r.val) := by
  unfold mach_verify.cert.a64_reg a64RegB
  by_cases h : r < 31#u8
  · rw [if_pos h]
    have h' : r.val < 31 := by scalar_tac
    by_cases h16 : r != 16#u8
    · rw [if_pos h16]
      simp only [bneU8] at h16 ⊢
      simp_all
    · rw [if_neg h16]
      simp only [bneU8] at h16
      simp_all
  · rw [if_neg h]
    have : ¬ r.val < 31 := by scalar_tac
    simp [this]

theorem a64_fpr_eq (r : U8) : mach_verify.cert.a64_fpr r = .ok (a64FprB r.val) := by
  unfold mach_verify.cert.a64_fpr a64FprB
  by_cases h : r >= 32#u8
  · rw [if_pos h]
    have : 32 ≤ r.val := by scalar_tac
    simp [UScalar.lt_equiv, this]
  · rw [if_neg h]
    have : ¬ 32 ≤ r.val := by scalar_tac
    simp [this]

theorem a64_tracked_eq (r : U8) : mach_verify.cert.a64_tracked r = .ok (a64TrackedB r.val) := by
  unfold mach_verify.cert.a64_tracked a64TrackedB
  rw [a64_reg_eq]
  simp only [bind_ok]
  cases a64RegB r.val
  · simp [a64_fpr_eq]
  · simp

theorem a64_base_eq (r : U8) : mach_verify.cert.a64_base r = .ok (a64BaseB r.val) := by
  unfold mach_verify.cert.a64_base a64BaseB
  rw [a64_reg_eq]
  simp only [bind_ok]
  cases a64RegB r.val
  · simp [decEqU8]
  · simp

theorem op_class_ok_a64_eq (op : mach.MachOp) :
    mach_verify.cert.op_class_ok_a64 op = .ok (opClassA64B op) := by
  cases op <;>
    simp only [mach_verify.cert.op_class_ok_a64, opClassA64B, a64_reg_eq, a64_fpr_eq,
      a64_tracked_eq, a64_base_eq, int_cond_eq, bind_ok] <;>
    (repeat' split) <;> simp_all

/-- The op class the loop checks at `x`'s target. -/
def opClassAt (lr : Bool) (op : mach.MachOp) : Bool :=
  if lr then opClassA64B op else opClassB op

theorem register_class_loop :
    ∀ j ok1, mach_verify.cert.register_class_ok_loop x j ok1 = .ok true →
      ok1 = true ∧ ∀ p, j.val ≤ p → (hp : p < x.mf.ops.val.length) →
        opClassAt x.a.lr x.mf.ops.val[p] = true := by
  have H := loop_all_of x.mf.ops.val.length
    (fun p => ∀ hp : p < x.mf.ops.val.length, opClassAt x.a.lr x.mf.ops.val[p] = true)
    (fun j ok1 => mach_verify.cert.register_class_ok_loop x j ok1)
    (by
      intro j ok1 r hge h
      unfold mach_verify.cert.register_class_ok_loop at h
      simp only [alloc.vec.Vec.len] at h
      rw [if_neg (by scalar_tac)] at h
      simpa using h.symm)
    (by
      intro k ok1 hlt h
      unfold mach_verify.cert.register_class_ok_loop at h
      simp only [alloc.vec.Vec.len] at h
      rw [if_pos (by scalar_tac)] at h
      obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
      have hb' : ∀ hp : k.val < x.mf.ops.val.length, opClassAt x.a.lr x.mf.ops.val[k.val] = b := by
        intro hp
        unfold opClassAt
        cases hl : x.a.lr
        · simp only [hl, Bool.false_eq_true, if_false] at hb ⊢
          obtain ⟨mo, hmo, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨_, hmv⟩ := vec_index_ok hmo
          subst hmv
          rw [op_class_ok_eq] at hb
          exact Result.ok_injective hb
        · simp only [hl, if_true] at hb ⊢
          obtain ⟨mo, hmo, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨_, hmv⟩ := vec_index_ok hmo
          subst hmv
          rw [op_class_ok_a64_eq] at hb
          exact Result.ok_injective hb
      obtain ⟨ok2, hok2, h⟩ := bind_ok_iff.mp h
      obtain ⟨k1, hk1, h⟩ := bind_ok_iff.mp h
      have hk1v := add_one_ok hk1
      refine ⟨k1, ok2, hk1v, h, fun e => ?_⟩
      subst e
      cases b
      · simp at hok2
      · simp only [if_true, Result.ok.injEq] at hok2
        refine ⟨hok2, fun hp => ?_⟩
        exact hb' hp)
  intro j ok1 h
  obtain ⟨h1, h2⟩ := H j ok1 h
  exact ⟨h1, fun p hp hp' => h2 p hp hp' hp'⟩

theorem register_class_ok_absFx (ar : ArchRel x.a arch)
    (h : mach_verify.cert.register_class_ok x = .ok true) :
    registerClassB (absFx x arch) = true := by
  unfold mach_verify.cert.register_class_ok at h
  unfold registerClassB
  simp only [absFx_arch, absFx_ops, List.all_eq_true, List.mem_range]
  intro p hp
  rw [List.getElem?_eq_getElem hp]
  have := (register_class_loop 0#usize true h).2 p (Nat.zero_le _) hp
  simpa [opClassAt, ← ar.lr] using this

end BeamcProofs.Sim.F0.CertBridge
