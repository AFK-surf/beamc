/-
Condition flags shared by both ISA models: the Arm `AddWithCarry` NZCV flags and
`ConditionHolds`, and their agreement with the machine-level comparison semantics of
`mach::Cond` after a compare (`a - b`).
-/
import BeamcCore.Encode.Funs
import Mathlib.Tactic.IntervalCases

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core

/-- Machine-level meaning of the integer conditions after comparing `a` with `b`
(`CmpRR`/`CmpRI`, or `AluRR`/`AluRI` `Sub`). -/
def cmpCond : mach.Cond → BitVec 64 → BitVec 64 → Option Bool
  | .Eq, a, b => some (decide (a = b))
  | .Ne, a, b => some (decide (a ≠ b))
  | .Lt, a, b => some (a.slt b)
  | .Le, a, b => some (a.sle b)
  | .Gt, a, b => some (b.slt a)
  | .Ge, a, b => some (b.sle a)
  | .Ult, a, b => some (a.ult b)
  | .Ule, a, b => some (a.ule b)
  | .Ugt, a, b => some (b.ult a)
  | .Uge, a, b => some (b.ule a)
  | .Ovf, a, b => some (decide ((a - b).toInt ≠ a.toInt - b.toInt))
  | .NoOvf, a, b => some (decide ((a - b).toInt = a.toInt - b.toInt))
  | _, _, _ => none

/-- NZCV condition flags. -/
structure NZCV where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving DecidableEq

/-- Arm `AddWithCarry(x, y, carry)` flags (the result is `x + y + carry`). -/
def awcFlags (x y : BitVec 64) (carry : Bool) : NZCV :=
  let cin := if carry then 1 else 0
  let r := x + y + BitVec.ofNat 64 cin
  { n := r.msb
    z := decide (r = 0)
    c := decide (2 ^ 64 ≤ x.toNat + y.toNat + cin)
    v := decide (r.toInt ≠ x.toInt + y.toInt + cin) }

/-- Flags of `subs _, a, b` (`cmp a, b`). -/
def subFlags (a b : BitVec 64) : NZCV := awcFlags a (~~~b) true

/-- Flags of `adds _, a, b` (`cmn a, b`). -/
def addFlags (a b : BitVec 64) : NZCV := awcFlags a b false

/-- Arm `ConditionHolds(cond)`. -/
def condHolds (f : NZCV) (cond : BitVec 4) : Bool :=
  let base :=
    match cond.toNat / 2 with
    | 0 => f.z
    | 1 => f.c
    | 2 => f.n
    | 3 => f.v
    | 4 => f.c && !f.z
    | 5 => f.n == f.v
    | 6 => !f.z && f.n == f.v
    | _ => true
  if cond.toNat % 2 = 1 ∧ cond.toNat ≠ 15 then !base else base

/-- A64 condition code of `mach::Cond` (`encode::aarch64::cond_code`, integer conditions). -/
def a64Cond : mach.Cond → BitVec 4
  | .Eq => 0
  | .Ne => 1
  | .Uge => 2
  | .Ult => 3
  | .Ugt => 8
  | .Ule => 9
  | .Ge => 10
  | .Lt => 11
  | .Gt => 12
  | .Le => 13
  | .Ovf => 6
  | .NoOvf => 7
  | _ => 14

theorem toInt_cond (x : BitVec 64) :
    x.toInt = if 2 * x.toNat < 2 ^ 64 then (x.toNat : Int) else (x.toNat : Int) - 2 ^ 64 := by
  rw [BitVec.toInt_eq_toNat_cond]; norm_num

theorem msb_iff (x : BitVec 64) : x.msb = decide (2 ^ 63 ≤ x.toNat) := by
  rw [BitVec.msb_eq_decide]

theorem sub_res (a b : BitVec 64) : a + ~~~b + BitVec.ofNat 64 1 = a - b := by
  rw [BitVec.add_assoc, ← BitVec.neg_eq_not_add, BitVec.sub_eq_add_neg]

theorem subFlags_z (a b : BitVec 64) : (subFlags a b).z = decide (a = b) := by
  simp only [subFlags, awcFlags, ↓reduceIte, sub_res]
  by_cases h : a = b
  · subst h; simp
  · have : a - b ≠ 0#64 := fun h' => h (by
      have := congrArg (· + b) h'; simpa using this)
    simp [h, this]

theorem subFlags_v (a b : BitVec 64) :
    (subFlags a b).v = decide ((a - b).toInt ≠ a.toInt - b.toInt) := by
  have hb : (~~~b).toInt = -b.toInt - 1 := by
    rw [toInt_cond (~~~b), toInt_cond b, BitVec.toNat_not]
    have := b.isLt
    split_ifs <;> omega
  simp only [subFlags, awcFlags, ↓reduceIte, sub_res, hb]
  congr 1
  apply propext
  omega

theorem addFlags_z (a b : BitVec 64) : (addFlags a b).z = decide (a + b = 0) := by
  simp [addFlags, awcFlags]

theorem addFlags_v (a b : BitVec 64) :
    (addFlags a b).v = decide ((a + b).toInt ≠ a.toInt + b.toInt) := by
  simp [addFlags, awcFlags]

theorem subFlags_zero_n (r : BitVec 64) : (subFlags r 0).n = r.msb := by
  simp only [subFlags, awcFlags, ↓reduceIte, sub_res]
  congr 1
  exact BitVec.sub_zero r

theorem subFlags_c (a b : BitVec 64) : (subFlags a b).c = decide (b.toNat ≤ a.toNat) := by
  simp only [subFlags, awcFlags, ↓reduceIte, BitVec.toNat_not]
  have := b.isLt
  congr 1; apply propext; omega

theorem subFlags_nv (a b : BitVec 64) :
    ((subFlags a b).n = (subFlags a b).v) ↔ b.toInt ≤ a.toInt := by
  simp only [subFlags, awcFlags, ↓reduceIte, sub_res, msb_iff]
  have ha := a.isLt
  have hb := b.isLt
  have hnb : (~~~b).toNat = 2 ^ 64 - 1 - b.toNat := by rw [BitVec.toNat_not]
  have hs : (a - b).toNat = (a.toNat + (2 ^ 64 - b.toNat)) % 2 ^ 64 := by
    rw [BitVec.toNat_sub]; omega
  rw [toInt_cond a, toInt_cond b, toInt_cond (~~~b), toInt_cond (a - b), hnb, hs]
  generalize a.toNat = A at *
  generalize b.toNat = B at *
  rw [decide_eq_decide]
  split_ifs <;> omega

/-- **Compare and branch agree**: after `subs _, a, b`, the A64 condition code of every integer
`mach::Cond` holds exactly when the machine-level comparison does. -/
theorem condHolds_sub (c : mach.Cond) (a b : BitVec 64) (r : Bool) (h : cmpCond c a b = some r) :
    condHolds (subFlags a b) (a64Cond c) = r := by
  cases c with
  | Ovf =>
    change (subFlags a b).v = r
    exact (subFlags_v a b).trans (Option.some.inj h)
  | NoOvf =>
    change (!(subFlags a b).v) = r
    have hn : (!(subFlags a b).v) = decide ((a - b).toInt = a.toInt - b.toInt) := by
      by_cases hz : (a - b).toInt = a.toInt - b.toInt <;> simp [subFlags_v, hz]
    exact hn.trans (Option.some.inj h)
  | _ =>
    have nv := subFlags_nv a b
    have nv' := subFlags_nv b a
    simp only [cmpCond, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
      simp only [condHolds, a64Cond] <;> norm_num <;>
      simp only [subFlags_z, subFlags_c, Bool.beq_eq_decide_eq, BitVec.slt, BitVec.sle, BitVec.ult,
        BitVec.ule, nv]
    all_goals
      by_cases hab : a = b
      · subst hab; simp
      · have h1 : a.toInt ≠ b.toInt := fun h => hab (BitVec.toInt_inj.mp h)
        have h2 : a.toNat ≠ b.toNat := fun h => hab (BitVec.eq_of_toNat_eq h)
        try simp only [hab, decide_false, Bool.false_or, Bool.not_false, Bool.true_and]
        rw [Bool.eq_iff_iff]
        simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.or_false,
          Bool.and_true]
        omega

/-- `cmn a, #k` / `adds _, a, #k` sets the same flags as `cmp a, #-k` for `0 < k < 2^63`. -/
theorem addFlags_eq_subFlags_neg (a k : BitVec 64) (hk0 : 0 < k.toNat) (hk : k.toNat < 2 ^ 63) :
    addFlags a k = subFlags a (-k) := by
  have hnk : ~~~(-k) = k - 1 := by
    apply BitVec.eq_of_toNat_eq
    have := k.isLt
    rw [BitVec.toNat_not, BitVec.toNat_neg, BitVec.toNat_sub]
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [h1]
    omega
  have hk1 : (k - 1).toNat = k.toNat - 1 := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    have := k.isLt
    rw [BitVec.toNat_sub, h1]; omega
  have hres : a + (k - 1) + BitVec.ofNat 64 1 = a + k + BitVec.ofNat 64 0 := by
    simp [BitVec.add_assoc]
  simp only [addFlags, subFlags, awcFlags, ↓reduceIte, Bool.false_eq_true, hnk, hres, hk1]
  have ha := a.isLt
  congr 1
  · congr 1; apply propext; omega
  · rw [toInt_cond k, toInt_cond (k - 1), hk1]
    congr 1; apply propext
    split_ifs <;> omega

end BeamcProofs.Sim
