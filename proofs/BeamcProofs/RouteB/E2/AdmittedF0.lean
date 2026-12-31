import BeamcProofs.Sim.F0.CertBridgeRows
import BeamcProofs.CertCheck.CutTrace
import BeamcProofs.RouteB.E2.Apply
import BeamcProofs.ScalarEval

/-!
# The CUT checker's builtin list is `f0Builtins`, and its key decoding is the resolver's (MACRO-FACTS; LV)

`f0_builtin_ok` (`Sim/F0/CertBridgeRows.lean`) says of the linear checker's extraction that `f0_builtin` answers by
`f0Builtins`. The CUT checker is extracted apart (`BeamcCore.CertCheck`), its loop in another form: here is the half the
CUT route reads, that a name it admits is an `F0Builtin` (`f0Builtin_of_admitted`), and the words `MfaDecode` reads out of
a packed key (`mfaDecode_vals`).
-/

namespace BeamcProofs.RouteB.E2.AdmittedF0

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Spec
open BeamcProofs.Lift.AtomTable (bind_ok_iff add_one_val)

/-- The extraction's byte comparison answers `0` on equal byte strings only. -/
theorem str_cmp_zero {s t : String} {a b : Slice U8} (ha : a.val = beamc_core.utf8Bytes s)
    (hb : b.val = beamc_core.utf8Bytes t) (h : beam.keys.cmp_bytes a b = ok 0#i32) : s = t := by
  have e : @beam.keys.cmp_bytes = @BeamcCore.Lift.ssa.atoms.cmp_bytes := rfl
  rw [e] at h
  have := BeamcProofs.Lift.AtomTable.cmp_bytes_zero h
  rw [ha, hb] at this
  exact BeamcProofs.Lift.AtomTable.utf8Bytes_inj this

/-- A row of the extracted table names the entry `t` of `f0Builtins`. -/
def Row (e : BeamcCore.MachVerify.mach_verify.linear.table.Admitted) (t : String × String × Nat) : Prop :=
  e.module.val = beamc_core.utf8Bytes t.1 ∧ e.function.val = beamc_core.utf8Bytes t.2.1 ∧ e.arity.val = t.2.2

private theorem f0Builtins_length : f0Builtins.length = 199 := by decide +kernel

private theorem admitted_count_val :
    mach_verify.linear.table.ADMITTED_COUNT.val = f0Builtins.length := by
  rw [mach_verify.linear.table.ADMITTED_COUNT, f0Builtins_length]
  rfl

private def checkRow :
    List BeamcCore.MachVerify.mach_verify.linear.table.Admitted → List (String × String × Nat) → Bool
  | [], [] => true
  | e :: es, t :: ts =>
    decide (e.module.val = beamc_core.utf8Bytes t.1) &&
    decide (e.function.val = beamc_core.utf8Bytes t.2.1) &&
    decide (e.arity.val = t.2.2) &&
    checkRow es ts
  | _, _ => false

private theorem checkRow_forall2 :
    ∀ {es ts}, checkRow es ts = true → List.Forall₂ Row es ts
  | [], [], _ => .nil
  | e :: es, t :: ts, h => by
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .cons ⟨h.1.1.1, h.1.1.2, h.1.2⟩ (checkRow_forall2 h.2)
  | [], _ :: _, h => by simp [checkRow] at h
  | _ :: _, [], h => by simp [checkRow] at h

private theorem admitted_forall2 :
    List.Forall₂ Row mach_verify.linear.table.ADMITTED.val f0Builtins :=
  checkRow_forall2 (by rw [mach_verify.linear.table.ADMITTED]; decide +kernel)

private theorem forall₂_getElem? {α β} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (k : Nat) (hk : k < l₂.length) :
    ∃ a b, l₁[k]? = some a ∧ l₂[k]? = some b ∧ R a b := by
  induction h generalizing k with
  | nil => simp at hk
  | cons hab htl ih =>
    cases k with
    | zero => exact ⟨_, _, rfl, rfl, hab⟩
    | succ k' => exact ih k' (by simpa using hk)

/-- **The extracted `ADMITTED` is `f0Builtins`, row for row.** -/
theorem admitted_index {i : Usize} (hi : i.val < f0Builtins.length) :
    ∃ e, Array.index_usize mach_verify.linear.table.ADMITTED i = ok e ∧
      ∃ t, f0Builtins[i.val]? = some t ∧ Row e t := by
  obtain ⟨e, t, he, ht, hrow⟩ := forall₂_getElem? admitted_forall2 i.val hi
  refine ⟨e, ?_, t, ht, hrow⟩
  simp [Array.index_usize, Array.getElem?_Usize_eq, he]

/-- A row that answers `true` is the name asked. -/
theorem admitted_row_true {e : BeamcCore.MachVerify.mach_verify.linear.table.Admitted} {t : String × String × Nat}
    {sm sf : String} {s1 s3 : Str} {n : Usize} (row : Row e t) (v1 : s1.val = beamc_core.utf8Bytes sm)
    (v3 : s3.val = beamc_core.utf8Bytes sf) (h : mach_verify.linear.table.admitted_row e s1 s3 n = ok true) :
    t = (sm, sf, n.val) := by
  obtain ⟨rm, rf, ra⟩ := row
  unfold mach_verify.linear.table.admitted_row at h
  split at h
  · rename_i ha
    obtain ⟨a1, h1, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain rfl : e.module = a1 := Result.ok_injective h1
    obtain ⟨a2, h2, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain rfl : s1 = a2 := Result.ok_injective h2
    obtain ⟨c1, hc1, h⟩ := (bind_ok_iff _ _ _).mp h
    split at h
    · rename_i z1
      subst z1
      obtain ⟨a3, h3, h⟩ := (bind_ok_iff _ _ _).mp h
      obtain rfl : e.function = a3 := Result.ok_injective h3
      obtain ⟨a4, h4, h⟩ := (bind_ok_iff _ _ _).mp h
      obtain rfl : s3 = a4 := Result.ok_injective h4
      obtain ⟨c2, hc2, h⟩ := (bind_ok_iff _ _ _).mp h
      have z2 : c2 = 0#i32 := by simpa using h
      subst z2
      have x1 := str_cmp_zero rm v1 hc1
      have x2 := str_cmp_zero rf v3 hc2
      obtain ⟨t1, t2, t3⟩ := t
      simp only at x1 x2 ra
      rw [x1, x2, ← ra, ha]
    · simp at h
  · simp at h

/-- The scan answers `true` at a row that does. -/
theorem f0_builtin_row {s1 s3 : Str} {n : Usize} (h : mach_verify.linear.table.f0_builtin s1 s3 n = ok true) :
    ∃ i : Usize, i.val < f0Builtins.length ∧ mach_verify.linear.table.admitted_at i s1 s3 n = ok true := by
  unfold mach_verify.linear.table.f0_builtin mach_verify.linear.table.f0_builtin_loop at h
  obtain ⟨i, -, hb⟩ := BeamcProofs.CertCheck.CutWalk.loop_trace _ _ _ h
  unfold mach_verify.linear.table.f0_builtin_loop.body at hb
  split at hb
  · simp at hb
  · rename_i hi
    have hc : mach_verify.linear.table.ADMITTED_COUNT.val = f0Builtins.length :=
      admitted_count_val
    have lt : i.val < f0Builtins.length := by
      rw [← hc]
      exact Nat.lt_of_not_le fun c => hi (by
        show mach_verify.linear.table.ADMITTED_COUNT ≤ i
        rw [UScalar.le_equiv]
        exact c)
    obtain ⟨b, hb0, hb⟩ := (bind_ok_iff _ _ _).mp hb
    split at hb
    · rename_i t
      subst t
      exact ⟨i, lt, hb0⟩
    · obtain ⟨i1, -, hb⟩ := (bind_ok_iff _ _ _).mp hb
      simp at hb

/-- **A name the CUT checker's `f0_builtin` admits is an `F0Builtin`.** -/
theorem f0Builtin_of_admitted {sm sf : String} {dm df : Str} {n : Usize}
    (hm : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sm = ok dm)
    (hf : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sf = ok df)
    (h : mach_verify.linear.table.f0_builtin dm df n = ok true) : F0Builtin sm sf n.val := by
  obtain ⟨i, hi, h⟩ := f0_builtin_row h
  unfold mach_verify.linear.table.admitted_at at h
  obtain ⟨e, he, h⟩ := (bind_ok_iff _ _ _).mp h
  obtain ⟨e', he', t, ht, row⟩ := admitted_index hi
  rw [he'] at he
  obtain rfl := Result.ok_injective he
  have := admitted_row_true row (BeamcProofs.Sim.F0.CertBridge.deref_val hm)
    (BeamcProofs.Sim.F0.CertBridge.deref_val hf) h
  subst this
  exact List.mem_of_getElem? ht

theorem low16 (k : U64) : (UScalar.cast .U32 (k &&& 65535#u64)).val = k.val % 65536 := by
  rw [UScalar.cast_val_eq, UScalar.val_and, show (65535#u64 : U64).val = 2 ^ 16 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  simp [Nat.mod_mod_of_dvd]
  omega

/-- **An admitted target is an `F0Builtin` by the names of its atoms.** -/
theorem f0Builtin_of_check {atoms : Slice String} {nm : Nat → String}
    (names : ∀ i s, atoms.val[i]? = some s → nm i = s) {m f n : U32}
    (h : ∃ sm sf dm df,
      Slice.index_usize atoms (UScalar.cast .Usize m) = ok sm ∧
      Slice.index_usize atoms (UScalar.cast .Usize f) = ok sf ∧
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sm = ok dm ∧
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sf = ok df ∧
      mach_verify.linear.table.f0_builtin dm df (UScalar.cast .Usize n) = ok true) :
    F0Builtin (nm m.val) (nm f.val) n.val := by
  obtain ⟨sm, sf, dm, df, h1, h2, h3, h4, h5⟩ := h
  have at' : ∀ {x : U32} {s}, Slice.index_usize atoms (UScalar.cast .Usize x) = ok s → nm x.val = s := by
    intro x s hx
    obtain ⟨lt, rfl⟩ := BeamcProofs.Lift.AtomTable.slice_index_ok hx
    have e := BeamcProofs.Lift.AtomTable.cast_u32_usize x
    exact names _ _ (by rw [← e]; exact List.getElem?_eq_getElem lt)
  rw [at' h1, at' h2, ← BeamcProofs.Lift.AtomTable.cast_u32_usize n]
  exact f0Builtin_of_admitted h3 h4 h5

/-- **What `MfaDecode` reads**: the three 16-bit fields of the key, as `unpackMfa` (`Top/MachEvInst.lean`). -/
theorem mfaDecode_vals {k : U64} {m f n : U32} (h : MfaDecode k m f n) :
    (k.bv.toNat % 65536, k.bv.toNat / 65536 % 65536, k.bv.toNat / 4294967296 % 65536) = (m.val, f.val, n.val) := by
  obtain ⟨i4, i6, h4, h6, rfl, rfl, rfl⟩ := h
  rw [BeamcProofs.ushr_lit k 16 (by decide) (by decide) (by decide)] at h4
  rw [BeamcProofs.ushr_lit k 32 (by decide) (by decide) (by decide)] at h6
  obtain rfl := Result.ok_injective h4
  obtain rfl := Result.ok_injective h6
  have e4 : (⟨k.bv >>> 16⟩ : U64).val = k.val / 65536 := by
    show (k.bv >>> 16).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have e6 : (⟨k.bv >>> 32⟩ : U64).val = k.val / 4294967296 := by
    show (k.bv >>> 32).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  rw [low16, low16, low16, e4, e6]
  rfl

end BeamcProofs.RouteB.E2.AdmittedF0
