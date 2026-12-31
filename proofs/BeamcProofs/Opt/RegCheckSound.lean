/-
`beamc_core::opt::regcheck`: soundness of the register-allocation witness table check
(`check_assignments`, the first stage of `validate_function`), proved directly on the Aeneas
extraction in `BeamcCore/Opt/Funs.lean`.
-/
import BeamcCore.Opt.Funs

open Aeneas Aeneas.Std Result

set_option linter.unusedSimpArgs false

namespace BeamcCore.Opt.RegProofs
open BeamcCore.Opt

/-- Allocatable registers per target and class (`r < 32` GPR number, `32 + n` FP/SIMD `n`). -/
def allowed : Target → Bool → List Nat
  | .LinuxX86_64, false => [0, 1, 2, 3, 5, 6, 7, 8, 9, 12]
  | .LinuxX86_64, true => [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45]
  | _, false => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21, 22, 23, 24, 25]
  | _, true => [32, 33, 34, 35, 36, 37, 38, 39, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61]

theorem allocatable_eq (t : Target) (fp : Bool) :
    ∃ s, opt.regcheck.allocatable t fp = ok s ∧ s.val.map (·.val) = allowed t fp := by
  cases t <;> cases fp <;> simp [opt.regcheck.allocatable, allowed] <;>
    first
    | (unfold opt.regcheck.X86_64_GPR mach.X86_ALLOC; simp [Array.make])
    | (unfold opt.regcheck.X86_64_FPR mach.X86_FALLOC; simp [Array.make])
    | (unfold opt.regcheck.AARCH64_GPR mach.A64_ALLOC; simp [Array.make])
    | (unfold opt.regcheck.AARCH64_FPR mach.A64_FALLOC; simp [Array.make])


theorem in_set_spec (s : Slice Std.U8) (r : Std.U8) :
    opt.regcheck.in_set s r ⦃ b => b = true ↔ r.val ∈ s.val.map (·.val) ⦄ := by
  unfold opt.regcheck.in_set opt.regcheck.in_set_loop
  apply loop.spec_decr_nat (fun (x : Std.Usize × Bool) => s.val.length - x.1.val)
    (fun x => x.1.val ≤ s.val.length ∧ (x.2 = true ↔ r.val ∈ (s.val.take x.1.val).map (·.val)))
  · rintro ⟨k, f⟩ ⟨hk, hf⟩
    simp only at hk hf
    simp only [opt.regcheck.in_set_loop.body]
    split
    · rename_i hk3
      have hk' : k.val < s.val.length := by scalar_tac
      step*
      have ht : s.val.take (k.val+1) = s.val.take k.val ++ [s.val[k.val]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk']; rfl
      have e : (if i1 = r then ok true else ok f : Result Bool) = ok (decide (i1 = r) || f) := by
        split <;> simp_all
      rw [e]
      step*
      simp only [k1_post, ht, List.map_append, List.mem_append, List.map_cons, List.map_nil,
        List.mem_singleton, i1_post]
      refine ⟨by omega, ?_, by omega⟩
      rw [Bool.or_eq_true, hf, decide_eq_true_iff]
      constructor
      · rintro (h | h)
        · right; rw [h]
        · left; exact h
      · rintro (h | h)
        · right; exact h
        · left; exact UScalar.eq_of_val_eq h.symm
    · rename_i hk3
      have : k.val = s.val.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [this, List.take_length] at hf
      exact hf
  · simp

/-- `F64` values go to FP registers (`value_in_fpr`). -/
def isF64 : ssa.ValType → Bool
  | .F64 => true
  | _ => false

theorem value_in_fpr_eq (t : ssa.ValType) : opt.regcheck.value_in_fpr t = ok (isF64 t) := by
  cases t <;> rfl

/-- What `check_assignment` accepts for entry `k` of the table. -/
def AssignOK (vt : List ssa.ValType) (w : witness.FuncRegAllocWitness) (t : Target) (k : Nat) : Prop :=
  ∃ h : k < w.assignments.val.length,
    (0 < k → (w.assignments.val[k - 1]).1.val < (w.assignments.val[k]).1.val) ∧
    ∃ hv : (w.assignments.val[k]).1.val < vt.length,
      match (w.assignments.val[k]).2 with
      | .Reg r => r.val ∈ allowed t (isF64 vt[(w.assignments.val[k]).1.val])
      | .SpillSlot off => 0 ≤ off.val ∧ off.val % 8 = 0 ∧ off.val + 8 ≤ w.frame_size.val


theorem ok_val : opt.regcheck.ASSIGN_OK = 0#u8 := by unfold opt.regcheck.ASSIGN_OK; rfl
theorem unsorted_val : opt.regcheck.ASSIGN_UNSORTED = 1#u8 := by unfold opt.regcheck.ASSIGN_UNSORTED; rfl
theorem unknown_val : opt.regcheck.ASSIGN_UNKNOWN = 2#u8 := by unfold opt.regcheck.ASSIGN_UNKNOWN; rfl
theorem badreg_val : opt.regcheck.ASSIGN_BAD_REG = 3#u8 := by unfold opt.regcheck.ASSIGN_BAD_REG; rfl
theorem badslot_val : opt.regcheck.ASSIGN_BAD_SLOT = 4#u8 := by unfold opt.regcheck.ASSIGN_BAD_SLOT; rfl

theorem spec_iff_ok {α} (m : Result α) (p : α → Prop) : WP.spec m p ↔ ∃ v, m = ok v ∧ p v := by
  constructor
  · intro h
    cases m with
    | ret v => exact ⟨v, rfl, by simpa using h⟩
    | vis e k => simp at h
    | div => simp at h
  · rintro ⟨v, rfl, hv⟩; simpa using hv

theorem iteT {α} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by simp [h]
theorem iteF {α} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b := by simp [h]

theorem hcast_nonneg (off : Std.I32) (hoff : 0 ≤ off.val) : ((IScalar.hcast .U64 off).val : Int) = off.val := by
  obtain ⟨y, hy, hyv⟩ := (spec_iff_ok _ _).1 (IScalar.hcast_inBounds_spec .U64 off ⟨hoff, by scalar_tac⟩)
  simp [lift] at hy; rw [hy]; exact hyv

/-- What `check_assignment` requires of one location. -/
def LocOK (t : Target) (fp : Bool) (fs : Std.U32) : witness.PhysLoc → Prop
  | .Reg r => r.val ∈ allowed t fp
  | .SpillSlot off => 0 ≤ off.val ∧ off.val % 8 = 0 ∧ off.val + 8 ≤ fs.val

theorem loc_tail_spec (vt : ssa.ValType) (l : witness.PhysLoc) (t : Target) (fs : Std.U32) :
    (do
      let fp ← opt.regcheck.value_in_fpr vt
      match l with
        | witness.PhysLoc.Reg r => do
          let s ← opt.regcheck.allocatable t fp
          let b ← opt.regcheck.in_set s r
          if b = true then ok 0#u8 else ok 3#u8
        | witness.PhysLoc.SpillSlot off =>
          if off < 0#i32 then ok 4#u8
          else do
            let i4 ← off % 8#i32
            if (i4 != 0#i32) = true then ok 4#u8
              else do
                let i5 ← lift (IScalar.hcast UScalarTy.U64 off)
                let i6 ← i5 + 8#u64
                let i7 ← lift (UScalar.cast UScalarTy.U64 fs)
                if i6 > i7 then ok 4#u8 else ok 0#u8 : Result Std.U8) ⦃ c => c = 0#u8 → LocOK t (isF64 vt) fs l ⦄ := by
  rw [value_in_fpr_eq]
  simp only [bind_tc_eq, bind_ok]
  cases l with
  | Reg r =>
    obtain ⟨sl, hsl, hslv⟩ := allocatable_eq t (isF64 vt)
    simp only [hsl, bind_ok]
    apply WP.spec_bind (in_set_spec sl r)
    intro b hb
    split
    · simp only [WP.spec_ok]; intro _; simp only [LocOK]; rw [← hslv]; exact hb.1 (by assumption)
    · simp only [WP.spec_ok]; intro h; exact absurd h (by decide)
  | SpillSlot off =>
    dsimp only
    by_cases hneg : off < 0#i32
    · rw [iteT hneg]; simp only [WP.spec_ok]; intro h; exact absurd h (by decide)
    · rw [iteF hneg]
      have hoff : 0 ≤ off.val := by scalar_tac
      step*
      case hmax =>
        have := hcast_nonneg off hoff
        rw [i5_post]; scalar_tac
      rename_i hne hgt
      intro _
      have h5 : (i5.val : Int) = off.val := by rw [i5_post]; exact hcast_nonneg off hoff
      have h7 : i7.val = fs.val := by rw [i7_post]; simp
      simp only [LocOK]
      refine ⟨hoff, ?_, ?_⟩
      · have : i4.val = 0 := by simp at hgt; scalar_tac
        rw [i4_post, Int.tmod_eq_emod_of_nonneg hoff] at this; exact this
      · have : ¬ i6.val > i7.val := by scalar_tac
        rw [i6_post, h7] at this; omega


theorem check_assignment_spec (vts : Slice ssa.ValType) (w : witness.FuncRegAllocWitness) (t : Target)
    (k : Std.Usize) (hk : k.val < w.assignments.val.length) :
    opt.regcheck.check_assignment vts w t k ⦃ c => c = opt.regcheck.ASSIGN_OK → AssignOK vts.val w t k.val ⦄ := by
  unfold opt.regcheck.check_assignment
  simp only [ok_val, unsorted_val, unknown_val, badreg_val, badslot_val]
  step*
  · apply WP.spec_mono (loc_tail_spec _ l t w.frame_size)
    intro c hc h0
    have hl := hc h0
    have hv : v.val < vts.val.length := by scalar_tac
    have e := v_post; have e' := vi_post
    refine ⟨hk, fun _ => ?_, ?_, ?_⟩
    · simp only [i_post] at e'
      rw [← e, ← e']; simp only
      have : ¬ vi.val ≥ v.val := by scalar_tac
      omega
    · rw [← e]; exact hv
    · simp only [← e]
      subst vt_post; subst i3_post
      cases l <;> simpa [LocOK] using hl
  · apply WP.spec_mono (loc_tail_spec _ l t w.frame_size)
    intro c hc h0
    have hl := hc h0
    have hv : v.val < vts.val.length := by scalar_tac
    have e := v_post
    refine ⟨hk, fun h => ?_, ?_, ?_⟩
    · exfalso; scalar_tac
    · rw [← e]; exact hv
    · simp only [← e]
      subst vt_post; subst i3_post
      cases l <;> simpa [LocOK] using hl

/-- **Table check soundness.** `check_assignments` always terminates without panicking, and
when it returns `ASSIGN_OK` every assignment of the witness is accepted (`AssignOK`). -/
theorem check_assignments_spec (vt : Slice ssa.ValType) (w : witness.FuncRegAllocWitness) (t : Target) :
    opt.regcheck.check_assignments vt w t ⦃ c => c = opt.regcheck.ASSIGN_OK →
      ∀ k < w.assignments.val.length, AssignOK vt.val w t k ⦄ := by
  unfold opt.regcheck.check_assignments opt.regcheck.check_assignments_loop
  apply loop.spec_decr_nat (fun (x : Std.U8 × Std.Usize) => w.assignments.val.length - x.2.val)
    (fun x => x.2.val ≤ w.assignments.val.length ∧
      (x.1 = opt.regcheck.ASSIGN_OK → ∀ j < x.2.val, AssignOK vt.val w t j))
  · rintro ⟨res, k⟩ ⟨hk, hres⟩
    simp only at hk hres
    simp only [opt.regcheck.check_assignments_loop.body]
    split
    · rename_i hlt
      have hk' : k.val < w.assignments.val.length := by scalar_tac
      by_cases h0 : res = opt.regcheck.ASSIGN_OK
      · rw [iteT h0]
        apply WP.spec_bind (check_assignment_spec vt w t k hk')
        intro c hc
        step*
        refine ⟨by omega, fun hc0 j hj => ?_, by omega⟩
        by_cases e : j = k.val
        · subst e; exact hc hc0
        · exact hres h0 j (by omega)
      · rw [iteF h0]
        step*
    · rename_i hge
      simp only [WP.spec_ok]
      intro h0 j hj
      exact hres h0 j (by scalar_tac)
  · simp

/-- Register-class corollary: an accepted register assignment is in the target's allocatable
set for the value's class: `F64` values in FP/SIMD registers (`32 ≤ r < 64`), every other value
in a GPR (`r < 32`). -/
theorem accepted_reg_class (vt : List ssa.ValType) (w : witness.FuncRegAllocWitness) (t : Target)
    (k : Nat) (h : AssignOK vt w t k) (r : Std.U8)
    (hr : ∃ hk : k < w.assignments.val.length, (w.assignments.val[k]).2 = .Reg r) :
    ∃ hk : k < w.assignments.val.length, ∃ hv : (w.assignments.val[k]).1.val < vt.length,
      r.val ∈ allowed t (isF64 vt[(w.assignments.val[k]).1.val]) ∧
      (isF64 vt[(w.assignments.val[k]).1.val] = true → 32 ≤ r.val ∧ r.val < 64) ∧
      (isF64 vt[(w.assignments.val[k]).1.val] = false → r.val < 32) := by
  obtain ⟨hk, -, hv, hl⟩ := h
  obtain ⟨hk', he⟩ := hr
  rw [he] at hl
  refine ⟨hk, hv, hl, fun hf => ?_, fun hf => ?_⟩ <;> rw [hf] at hl <;>
    cases t <;> simp [allowed] at hl <;> omega

/-- Pinned (`r13/r14/r15`, `x26/x27/x28`), scratch (`r10/r11`, `x15/x16/x17`, `xmm14/xmm15`,
`v30/v31`), reserved (`rsp = 4`, `x18/x29/x30`, `sp = 31`) and AAPCS64 callee-saved FP
(`d8..d15`) registers are never in an allowed set. -/
theorem allowed_excludes (t : Target) (fp : Bool) (r : Nat) (h : r ∈ allowed t fp) :
    (t = .LinuxX86_64 → r ∉ [4, 10, 11, 13, 14, 15, 46, 47]) ∧
    (t ≠ .LinuxX86_64 → r ∉ [15, 16, 17, 18, 26, 27, 28, 29, 30, 31, 40, 41, 42, 43, 44, 45, 46, 47, 62, 63]) := by
  cases t <;> cases fp <;> simp [allowed] at h <;> simp <;> omega

/-- Spill-slot corollary: accepted spill offsets are 8-aligned and inside the frame. -/
theorem accepted_spill (vt : List ssa.ValType) (w : witness.FuncRegAllocWitness) (t : Target)
    (k : Nat) (h : AssignOK vt w t k) (off : Std.I32)
    (ho : ∃ hk : k < w.assignments.val.length, (w.assignments.val[k]).2 = .SpillSlot off) :
    0 ≤ off.val ∧ off.val % 8 = 0 ∧ off.val + 8 ≤ w.frame_size.val := by
  obtain ⟨hk, -, hv, hl⟩ := h
  obtain ⟨hk', he⟩ := ho
  rw [he] at hl
  exact hl

/-- Sortedness corollary: accepted tables are strictly sorted by `ValId`, so no value has two
locations. -/
theorem accepted_sorted (vt : List ssa.ValType) (w : witness.FuncRegAllocWitness) (t : Target)
    (hall : ∀ k < w.assignments.val.length, AssignOK vt w t k) :
    ∀ i j (hi : i < w.assignments.val.length) (hj : j < w.assignments.val.length), i < j →
      (w.assignments.val[i]).1.val < (w.assignments.val[j]).1.val := by
  intro i j hi hj hij
  induction j with
  | zero => omega
  | succ j ih =>
    obtain ⟨hj', hs, hrest⟩ := hall (j + 1) hj
    have := hs (by omega)
    simp only [Nat.add_sub_cancel] at this
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with h | h
    · exact lt_trans (ih (by omega) h) this
    · subst h; exact this

end BeamcCore.Opt.RegProofs
