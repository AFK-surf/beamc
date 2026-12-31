/-
# The Bridge: `check_program_strict` unfolded

`mach_verify::linear::check_program_strict` (`crates/beamc-core/src/mach_verify/linear/mod.rs`)
accepting a program means: the Mach program has as many functions as the lowered one, the match
contexts are one per function, and for every function `i` the linear check produced a
certificate that `check_func_cert` accepts (`FuncAccepted`).

The strict loop only records the first rejected index; the rejection is reproduced after the
loop (the same pure call), so an `Ok` result rules out a recorded rejection.
-/
import BeamcProofs.Sim.F0.CertBridgeRows

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.CertBridge

open BeamcCore.MachVerify

/-- The strict checker accepted function `i` (Mach function `mf`): the linear check returned
`Accepted` with a certificate `c`, and `check_func_cert` accepts `c`. -/
def FuncAccepted (low : BeamcCore.Mach.lower_rt.LowProgram) (target : BeamcCore.Opt.Target)
    (ctx : Slice U64) (i : Usize) (mf : BeamcCore.Mach.mach.PhysMachFunction) : Prop :=
  ∃ a c, mach_verify.linear.linear_check_cert low i target mf ctx none =
      .ok (mach_verify.linear.LinearVerdict.Accepted a, some c) ∧
    mach_verify.cert.check_func_cert low i target mf c = .ok (.Ok ())

theorem certified_accepts_ok {low : BeamcCore.Mach.lower_rt.LowProgram}
    {target : BeamcCore.Opt.Target} {i : Usize} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ctx : Slice U64}
    (h : mach_verify.linear.certified_accepts low i target mf ctx = .ok true) :
    FuncAccepted low target ctx i mf := by
  unfold mach_verify.linear.certified_accepts at h
  obtain ⟨lv, hlv, h⟩ := bind_ok_iff.mp h
  unfold mach_verify.linear.linear_check_certified at hlv
  obtain ⟨⟨v, cert⟩, hvc, hlv⟩ := bind_ok_iff.mp hlv
  try simp only at hlv
  unfold mach_verify.linear.certify at hlv
  dsimp only at hlv
  split at hlv
  · have elv := Result.ok_injective hlv
    subst elv
    simp [mach_verify.linear.LinearVerdict.accepted] at h
  cases v with
  | Accepted a =>
    cases cert with
    | none =>
      have elv := Result.ok_injective hlv
      subst elv
      simp [mach_verify.linear.LinearVerdict.accepted] at h
    | some c =>
      try simp only at hlv
      obtain ⟨r, hr, hlv⟩ := bind_ok_iff.mp hlv
      cases r with
      | Ok u => cases u; exact ⟨a, c, hvc, hr⟩
      | Err e =>
        simp only at hlv
        obtain ⟨s, hs, hlv⟩ := bind_ok_iff.mp hlv
        have elv := Result.ok_injective hlv
        subst elv
        simp [mach_verify.linear.LinearVerdict.accepted] at h
  | Uncovered w =>
    have elv := Result.ok_injective hlv
    subst elv
    simp [mach_verify.linear.LinearVerdict.accepted] at h
  | Mismatch w p b k =>
    have elv := Result.ok_injective hlv
    subst elv
    simp [mach_verify.linear.LinearVerdict.accepted] at h

/-- `certify` refuses a function with jump tables (MACHEV-JUMP-TABLE), so an accepted function
has none. -/
theorem certified_accepts_noTables {low : BeamcCore.Mach.lower_rt.LowProgram}
    {target : BeamcCore.Opt.Target} {i : Usize} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ctx : Slice U64}
    (h : mach_verify.linear.certified_accepts low i target mf ctx = .ok true) :
    mf.jump_tables.val = [] := by
  unfold mach_verify.linear.certified_accepts at h
  obtain ⟨lv, hlv, h⟩ := bind_ok_iff.mp h
  unfold mach_verify.linear.linear_check_certified at hlv
  obtain ⟨⟨v, cert⟩, -, hlv⟩ := bind_ok_iff.mp hlv
  try simp only at hlv
  unfold mach_verify.linear.certify at hlv
  dsimp only at hlv
  by_contra hne
  split at hlv
  · have elv := Result.ok_injective hlv
    subst elv
    simp [mach_verify.linear.LinearVerdict.accepted] at h
  · rename_i hc
    apply hc
    rw [bne_iff_ne]
    intro e
    have e' := congrArg UScalar.val e
    apply hne
    first
      | simpa using e'
      | exact List.eq_nil_of_length_eq_zero (by simpa using e')

theorem strict_result_ok {i : Usize} {lv : mach_verify.linear.LinearVerdict}
    (h : mach_verify.linear.strict_result i lv = .ok (.Ok ())) :
    ∃ a, lv = mach_verify.linear.LinearVerdict.Accepted a := by
  unfold mach_verify.linear.strict_result at h
  cases lv with
  | Accepted a => exact ⟨a, rfl⟩
  | Uncovered w =>
    simp only at h
    iterate 7 (obtain ⟨_, _, h⟩ := bind_ok_iff.mp h)
    simp at h
  | Mismatch w p b k =>
    simp only at h
    iterate 16 (obtain ⟨_, _, h⟩ := bind_ok_iff.mp h)
    simp at h

section loop

variable {low : BeamcCore.Mach.lower_rt.LowProgram} {target : BeamcCore.Opt.Target}
  {fns : alloc.vec.Vec BeamcCore.Mach.mach.PhysMachFunction} {ctx : Slice U64} {n : Usize}

/-- Function `j` was rejected by the strict loop's accept test. -/
def StrictBad (low : BeamcCore.Mach.lower_rt.LowProgram) (target : BeamcCore.Opt.Target)
    (fns : alloc.vec.Vec BeamcCore.Mach.mach.PhysMachFunction) (ctx : Slice U64) (j : Usize) :
    Prop :=
  ∃ pmf, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) fns j = .ok pmf ∧
    mach_verify.linear.certified_accepts low j target pmf ctx = .ok false

/-- Function `j` passed the strict loop's accept test. -/
def StrictGood (low : BeamcCore.Mach.lower_rt.LowProgram) (target : BeamcCore.Opt.Target)
    (fns : alloc.vec.Vec BeamcCore.Mach.mach.PhysMachFunction) (ctx : Slice U64) (j : Usize) :
    Prop :=
  ∃ pmf, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) fns j = .ok pmf ∧
    mach_verify.linear.certified_accepts low j target pmf ctx = .ok true

theorem strict_loop :
    ∀ k (bad i r : Usize), n.val - i.val = k →
      mach_verify.linear.check_program_strict_loop low.atom_table low.functions low.exports
        low.literals low.on_load low.records target fns ctx n bad i = .ok r →
      (bad = n ∨ StrictBad low target fns ctx bad) →
      (r = n ∨ StrictBad low target fns ctx r) ∧ (bad ≠ n → r = bad) ∧
      (r = n → ∀ j : Usize, i.val ≤ j.val → j.val < n.val → StrictGood low target fns ctx j) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro bad i r hk h hinv
  unfold mach_verify.linear.check_program_strict_loop at h
  by_cases hin : i < n
  · rw [if_pos hin] at h
    have hin' : i.val < n.val := hin
    by_cases hb : bad = n
    · rw [if_pos hb] at h
      obtain ⟨pmf, hpmf, h⟩ := bind_ok_iff.mp h
      obtain ⟨b, hbv, h⟩ := bind_ok_iff.mp h
      obtain ⟨bad1, hbad1, h⟩ := bind_ok_iff.mp h
      obtain ⟨i1, hi1, h⟩ := bind_ok_iff.mp h
      have hi1' := add_one_ok hi1
      have hca : mach_verify.linear.certified_accepts low i target pmf ctx = .ok b := hbv
      cases b with
      | true =>
        simp only [if_true, Result.ok.injEq] at hbad1
        subst hbad1
        obtain ⟨c1, c2, c3⟩ := ih _ (by omega) bad i1 r rfl h hinv
        refine ⟨c1, fun c => absurd hb c, fun hr j hj hjn => ?_⟩
        rcases Nat.eq_or_lt_of_le hj with e | e
        · have : j = i := UScalar.eq_of_val_eq e.symm
          subst this
          exact ⟨pmf, hpmf, hca⟩
        · exact c3 hr j (by omega) hjn
      | false =>
        simp only [Bool.false_eq_true, if_false, Result.ok.injEq] at hbad1
        subst hbad1
        have hne : i ≠ n := fun c => by rw [c] at hin'; omega
        obtain ⟨c1, c2, -⟩ := ih _ (by omega) i i1 r rfl h (Or.inr ⟨pmf, hpmf, hca⟩)
        have hri := c2 hne
        subst hri
        exact ⟨c1, fun c => absurd hb c, fun hr => absurd hr hne⟩
    · rw [if_neg hb] at h
      have : r = bad := by simpa using h.symm
      subst this
      exact ⟨hinv, fun _ => rfl, fun hr => absurd hr hb⟩
  · rw [if_neg hin] at h
    have : r = bad := by simpa using h.symm
    subst this
    have hin' : ¬ i.val < n.val := hin
    exact ⟨hinv, fun _ => rfl, fun _ j hj hjn => absurd (by omega : i.val < n.val) hin'⟩

end loop

/-- `NativeThunk::FIRST_FUNC_ID`: the function ids below the 25 reserved thunk ids. -/
theorem first_func_id_ok :
    BeamcCore.MachVerify.abi_names.native_thunk.NativeThunk.FIRST_FUNC_ID = .ok 4294967271#u32 := by
  have c25 : ∀ p, (UScalar.cast .U32 (Usize.ofNatCore 25 p) : U32) = 25#u32 := fun p => by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp [Usize.ofNatCore] <;> decide)]
    first | rfl | simp [Usize.ofNatCore]
  have s1 : (25#u32 - 1#u32 : Result U32) = .ok 24#u32 := rfl
  have s2 : (core.num.U32.MAX - 24#u32 : Result U32) = .ok 4294967271#u32 := by
    first | rfl | (unfold core.num.U32.MAX; rfl) | decide
  unfold BeamcCore.MachVerify.abi_names.native_thunk.NativeThunk.FIRST_FUNC_ID
    BeamcCore.MachVerify.abi_names.native_thunk.NativeThunk.ALL
  simp [lift, Array.to_slice, Slice.len]
  simp only [c25, s1, bind_ok, s2]

/-- **`check_program_strict` unfolded**, to the loop's accept test of every function. -/
theorem check_program_strict_all {low : BeamcCore.Mach.lower_rt.LowProgram}
    {target : BeamcCore.Opt.Target} {mach : BeamcCore.Mach.mach.PhysMachProgram}
    {ctx : Slice U64}
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ())) :
    low.functions.val.length ≤ 4294967271 ∧
    mach.functions.val.length = low.functions.val.length ∧
    ctx.val.length = low.functions.val.length ∧
    ∀ (i : Usize) (hi : i.val < mach.functions.val.length),
      mach_verify.linear.certified_accepts low i target mach.functions.val[i.val] ctx = .ok true := by
  unfold mach_verify.linear.check_program_strict at h
  obtain ⟨i1, hi1, h⟩ := bind_ok_iff.mp h
  rw [first_func_id_ok] at hi1
  have e1 := Result.ok_injective hi1
  subst e1
  try simp only [lift, bind_ok] at h
  have hcast : (UScalar.cast .Usize 4294967271#u32 : Usize).val = 4294967271 := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]; rfl
  by_cases c0 : alloc.vec.Vec.len low.functions > (UScalar.cast .Usize 4294967271#u32 : Usize)
  · rw [if_pos c0] at h
    iterate 2 (obtain ⟨_, _, h⟩ := bind_ok_iff.mp h)
    simp at h
  rw [if_neg c0] at h
  have l0 : low.functions.val.length ≤ 4294967271 := by
    have : ¬ (UScalar.cast .Usize 4294967271#u32 : Usize).val < (alloc.vec.Vec.len low.functions).val := c0
    rw [hcast] at this
    simp at this
    omega
  refine ⟨l0, ?_⟩
  by_cases c1 : (alloc.vec.Vec.len mach.functions != alloc.vec.Vec.len low.functions) = true
  · rw [if_pos c1] at h
    iterate 2 (obtain ⟨_, _, h⟩ := bind_ok_iff.mp h)
    simp at h
  rw [if_neg c1] at h
  have l1 : mach.functions.val.length = low.functions.val.length := by simpa using c1
  by_cases c2 : (Slice.len ctx != alloc.vec.Vec.len low.functions) = true
  · rw [if_pos c2] at h
    iterate 2 (obtain ⟨_, _, h⟩ := bind_ok_iff.mp h)
    simp at h
  rw [if_neg c2] at h
  have l2 : ctx.val.length = low.functions.val.length := by simpa using c2
  refine ⟨l1, l2, ?_⟩
  obtain ⟨bad, hbad, h⟩ := bind_ok_iff.mp h
  have L := strict_loop (low := low) (target := target) (fns := mach.functions) (ctx := ctx)
    (n := alloc.vec.Vec.len mach.functions) _ _ 0#usize bad rfl hbad (Or.inl rfl)
  obtain ⟨c1', -, c3⟩ := L
  have hlen : (alloc.vec.Vec.len mach.functions).val = mach.functions.val.length := by simp
  by_cases hb : bad = alloc.vec.Vec.len mach.functions
  · intro i hi
    obtain ⟨pmf, hpmf, hca⟩ := c3 hb i (Nat.zero_le _) (by omega)
    obtain ⟨_, hpv⟩ := vec_index_ok hpmf
    subst hpv
    exact hca
  · exfalso
    rw [if_neg hb] at h
    obtain ⟨pmf, hpmf, h⟩ := bind_ok_iff.mp h
    obtain ⟨lv, hlv, h⟩ := bind_ok_iff.mp h
    obtain ⟨a, rfl⟩ := strict_result_ok h
    rcases c1' with e | ⟨pmf', hpmf', hca⟩
    · exact hb e
    rw [hpmf] at hpmf'
    have := Result.ok_injective hpmf'
    subst this
    unfold mach_verify.linear.certified_accepts at hca
    have hlv' : mach_verify.linear.linear_check_certified low bad target pmf ctx =
        .ok (mach_verify.linear.LinearVerdict.Accepted a) := hlv
    rw [hlv'] at hca
    simp [mach_verify.linear.LinearVerdict.accepted] at hca

/-- **`check_program_strict` unfolded.** -/
theorem check_program_strict_ok {low : BeamcCore.Mach.lower_rt.LowProgram}
    {target : BeamcCore.Opt.Target} {mach : BeamcCore.Mach.mach.PhysMachProgram}
    {ctx : Slice U64}
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ())) :
    low.functions.val.length ≤ 4294967271 ∧
    mach.functions.val.length = low.functions.val.length ∧
    ctx.val.length = low.functions.val.length ∧
    ∀ (i : Usize) (hi : i.val < mach.functions.val.length),
      FuncAccepted low target ctx i mach.functions.val[i.val] := by
  obtain ⟨l0, l1, l2, acc⟩ := check_program_strict_all h
  exact ⟨l0, l1, l2, fun i hi => certified_accepts_ok (acc i hi)⟩

/-- **A strictly checked program has no jump tables** (MACHEV-JUMP-TABLE: `certify` refuses a
function with jump tables). -/
theorem check_program_strict_noTables {low : BeamcCore.Mach.lower_rt.LowProgram}
    {target : BeamcCore.Opt.Target} {mach : BeamcCore.Mach.mach.PhysMachProgram}
    {ctx : Slice U64}
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ())) :
    ∀ g (hg : g < mach.functions.val.length), mach.functions.val[g].jump_tables.val = [] := by
  obtain ⟨-, -, -, acc⟩ := check_program_strict_all h
  intro g hg
  obtain ⟨i, hi⟩ : ∃ i : Usize, i.val = g :=
    ⟨UScalar.ofNatCore g (by have := mach.functions.property; scalar_tac), rfl⟩
  subst hi
  exact certified_accepts_noTables (acc i hg)

end BeamcProofs.Sim.F0.CertBridge
