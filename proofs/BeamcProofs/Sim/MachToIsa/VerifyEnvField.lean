/-
Workflow E, E5b: kind-0 steps whose expectation has fields (the bytes the linker or the primitive
table patches). `check_bytes` with fields compares every byte outside a field window and checks
each field (`check_field`); this file reads those two loops back and specialises them to the
env-reading data ops `LeaSym` (x86-64) and `PrimDesc`.
-/
import BeamcProofs.Sim.MachToIsa.VerifyEnvKind0

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyEnvField

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err label_inside_one expect_loop0_len
  expect_loop1_nil expect_loop2_nil expect_loop3_nil expect_loop5_nil
  expect_loop6_nil expect_loop7_nil expect_loop8_copy)
open BeamcProofs.Sim.VerifyStepAddr (cast_usize_u32)
open BeamcProofs.Sim.VerifyEnvKind0 (label_only_env step_sps_env)

/-! ## Fields -/

/-- The position of a field inside its step. -/
def fieldPos : encode.verify.Field → Std.U32
  | .Func p _ => p
  | .Reloc p _ _ _ => p
  | .Sym p _ => p
  | .Prim p _ => p
  | .Stub p _ _ => p
  | .Table p _ _ => p

theorem field_at_loop_spec (fields : Slice encode.verify.Field) (p : Std.U32) :
    ∀ n (width : Std.U32) (k : Std.Usize) {r : Std.U32}, fields.val.length - k.val = n →
      encode.verify.field_at_loop fields p width k = ok r →
      (r = width ∧ ∀ j f, k.val ≤ j → fields.val[j]? = some f → fieldPos f ≠ p) ∨
      (r = 4#u32 ∧ ∃ j f, k.val ≤ j ∧ fields.val[j]? = some f ∧ fieldPos f = p) := by
  intro n
  induction n with
  | zero =>
    intro width k r hn h
    have hge : ¬ (k < Slice.len fields) := by
      intro hc; have : k.val < fields.val.length := hc; omega
    unfold encode.verify.field_at_loop at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.field_at_loop.body, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    cases Result.ok_injective h
    refine Or.inl ⟨rfl, fun j f hj hf => ?_⟩
    have := (List.getElem?_eq_some_iff.mp hf).1
    omega
  | succ n ih =>
    intro width k r hn h
    have hlt : k < Slice.len fields := by
      show k.val < fields.val.length; omega
    unfold encode.verify.field_at_loop at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.field_at_loop.body, hlt, ite_true] at hb
    obtain ⟨f, hf, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨pos, hpos, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have hposv : pos = fieldPos f := by
      cases f <;> simp only [fieldPos] at hpos ⊢ <;> exact (Result.ok_injective hpos).symm
    obtain ⟨w1, hw1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨k1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have vk1 := uadd_val hk1
    cases Result.ok_injective hb
    dsimp only at h
    obtain ⟨hkl, rfl⟩ := sidx_ok _ _ _ hf
    have hrest := ih w1 k1 (by simp at vk1; omega) (by
      unfold encode.verify.field_at_loop; exact h)
    by_cases hp : pos = p
    · rw [if_pos hp] at hw1
      cases Result.ok_injective hw1
      rcases hrest with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inr ⟨rfl, k.val, _, le_refl _, List.getElem?_eq_getElem hkl, hposv ▸ hp⟩
      · exact Or.inr ⟨rfl, k.val, _, le_refl _, List.getElem?_eq_getElem hkl, hposv ▸ hp⟩
    · rw [if_neg hp] at hw1
      cases Result.ok_injective hw1
      rcases hrest with ⟨rfl, hall⟩ | ⟨rfl, j, f', hj, hf', hp'⟩
      · refine Or.inl ⟨rfl, fun j f' hj hf' => ?_⟩
        rcases Nat.lt_or_ge k.val j with hkj | hkj
        · exact hall j f' (by simp at vk1; omega) hf'
        · have : j = k.val := by omega
          subst this
          rw [List.getElem?_eq_getElem hkl, Option.some.injEq] at hf'
          subst hf'
          exact hposv ▸ hp
      · exact Or.inr ⟨rfl, j, f', by simp at vk1; omega, hf', hp'⟩

/-- `field_at` is `0` off every field position and `4` at one. -/
theorem field_at_spec {fields : Slice encode.verify.Field} {p : Std.U32} {r : Std.U32}
    (h : encode.verify.field_at fields p = ok r) :
    (r = 0#u32 ∧ ∀ f ∈ fields.val, fieldPos f ≠ p) ∨ (r = 4#u32 ∧ ∃ f ∈ fields.val, fieldPos f = p) := by
  unfold encode.verify.field_at at h
  rcases field_at_loop_spec fields p _ 0#u32 0#usize rfl h with ⟨h1, h2⟩ | ⟨h1, j, f, _, hf, hp⟩
  · refine Or.inl ⟨h1, fun f hf => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
    exact h2 j _ (Nat.zero_le _) (List.getElem?_eq_getElem hj)
  · exact Or.inr ⟨h1, f, List.mem_of_getElem? hf, hp⟩

/-! ## `check_bytes` with fields -/

theorem cb_loop2_false (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (prims : encode.prim_table.PrimTable) (w : encode.verify.Walk) («at» : Std.U32)
    (bytes : alloc.vec.Vec Std.U8) (fields : alloc.vec.Vec encode.verify.Field) (n p : Std.U32)
    {w' : encode.verify.Walk} {b : Bool}
    (h : encode.verify.check_bytes_loop2 prog out.target out.atom_table out.text out.relocs out.funcs out.rodata
      out.relro out.literal_bss_size out.relro_relocs out.symbols out.stack_maps out.pcln
      out.reflection_atoms out.reds_sites out.step_addrs out.safepoint_rets prims w «at» bytes fields n false p = ok (w', b)) :
    b = false := by
  unfold encode.verify.check_bytes_loop2 at h
  rw [loop] at h
  obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [encode.verify.check_bytes_loop2.body, Bool.false_eq_true, ite_false, ite_self] at hb
  cases Result.ok_injective hb
  dsimp only at h
  have h := Result.ok_injective h
  simp only [Prod.mk.injEq] at h
  exact h.2.symm

/-- **The byte loop of `check_bytes`**: accepting, it compared every byte outside the field
windows `[pos, pos + 4)`. -/
theorem cb_loop2_bytes (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (prims : encode.prim_table.PrimTable) («at» : Std.U32)
    (bytes : alloc.vec.Vec Std.U8) (fields : alloc.vec.Vec encode.verify.Field) (n : Std.U32) :
    ∀ m (w : encode.verify.Walk) (p : Std.U32) {w' : encode.verify.Walk}, n.val - p.val = m →
      encode.verify.check_bytes_loop2 prog out.target out.atom_table out.text out.relocs out.funcs out.rodata
      out.relro out.literal_bss_size out.relro_relocs out.symbols out.stack_maps out.pcln
      out.reflection_atoms out.reds_sites out.step_addrs out.safepoint_rets prims w «at» bytes fields n true p = ok (w', true) →
      ∀ q, p.val ≤ q → q < n.val →
        (∀ f ∈ fields.val, ¬ ((fieldPos f).val ≤ q ∧ q < (fieldPos f).val + 4)) →
        out.text.val[«at».val + q]? = bytes.val[q]? := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro w p w' hm h q hpq hqn hq
  have hlt : p < n := by show p.val < n.val; omega
  unfold encode.verify.check_bytes_loop2 at h
  rw [loop] at h
  obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [encode.verify.check_bytes_loop2.body, hlt, ite_true, lift, bind_ok] at hb
  obtain ⟨fw, hfw, hb⟩ := (bind_eq_ok _ _ _).mp hb
  rcases field_at_spec hfw with ⟨rfl, hnone⟩ | ⟨rfl, f, hf, hpf⟩
  · simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at hb
    obtain ⟨i1, hi1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨i3, hi3, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨i5, hi5, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨ok2, hok2, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨⟨_, _⟩, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨p1, hp1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have vi1 := uadd_val hi1
    have vp1 := uadd_val hp1
    cases Result.ok_injective hb
    dsimp only at h
    cases ok2 with
    | false =>
      exact absurd (cb_loop2_false prog out prims _ «at» bytes fields n p1 (by
        unfold encode.verify.check_bytes_loop2; exact h)) (by simp)
    | true =>
    rcases Nat.lt_or_ge p.val q with hpq' | hpq'
    · exact ih (n.val - p1.val) (by simp at vp1; omega) _ p1 rfl (by
        unfold encode.verify.check_bytes_loop2; exact h) q (by simp at vp1; omega) hqn hq
    · have : q = p.val := by omega
      subst this
      have heq : i3 = i5 := by
        split at hok2
        · cases Result.ok_injective hok2
        · rename_i hne
          first | exact UScalar.eq_of_val_eq (by simpa using hne) | simpa using hne
      obtain ⟨hl3, rfl⟩ := vidx_ok _ _ _ hi3
      obtain ⟨hl5, rfl⟩ := vidx_ok _ _ _ hi5
      have e1 : (UScalar.cast .Usize i1).val = «at».val + p.val := by
        rw [cast_usize_u32, vi1]
      have e2 : (UScalar.cast .Usize p).val = p.val := cast_usize_u32 _
      rw [← e1, ← e2, List.getElem?_eq_getElem hl3, List.getElem?_eq_getElem hl5, heq]
  · simp only [show ((4#u32 : Std.U32) != 0#u32) = true by decide, ite_true] at hb
    obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨⟨_, _⟩, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨ok2, hok2, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨p1, hp1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have vp1 := uadd_val hp1
    cases Result.ok_injective hb
    dsimp only at h
    cases ok2 with
    | false =>
      exact absurd (cb_loop2_false prog out prims _ «at» bytes fields n p1 (by
        unfold encode.verify.check_bytes_loop2; exact h)) (by simp)
    | true =>
    rcases Nat.lt_or_ge q (p.val + 4) with hq4 | hq4
    · exact absurd ⟨by rw [hpf]; omega, by rw [hpf]; omega⟩
        (hq f (by simpa [alloc.vec.Vec.deref] using hf))
    · exact ih (n.val - p1.val) (by simp at vp1; omega) _ p1 rfl (by
        unfold encode.verify.check_bytes_loop2; exact h) q (by simp at vp1; omega) hqn hq

theorem cb_loop3_false (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (prims : encode.prim_table.PrimTable) (w : encode.verify.Walk) (fi : Std.Usize)
    («at» : Std.U32) (fields : alloc.vec.Vec encode.verify.Field) (s : Str) (s1 : String)
    (k : Std.Usize) {w' : encode.verify.Walk} {b : Bool} {s' : Str} {s1' : String}
    (h : encode.verify.check_bytes_loop3 prog out.target out.atom_table out.text out.relocs out.funcs out.rodata
      out.relro out.literal_bss_size out.relro_relocs out.symbols out.stack_maps out.pcln
      out.reflection_atoms out.reds_sites out.step_addrs out.safepoint_rets prims w fi «at» fields false s s1 k =
      ok (w', b, s', s1')) :
    b = false := by
  unfold encode.verify.check_bytes_loop3 at h
  rw [loop] at h
  obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [encode.verify.check_bytes_loop3.body, Bool.false_eq_true, ite_false, ite_self] at hb
  cases Result.ok_injective hb
  dsimp only at h
  have h := Result.ok_injective h
  simp only [Prod.mk.injEq] at h
  exact h.2.1.symm

/-- **The field loop of `check_bytes`**: accepting, it checked every field. -/
theorem cb_loop3_fields (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (prims : encode.prim_table.PrimTable) (fi : Std.Usize) («at» : Std.U32)
    (fields : alloc.vec.Vec encode.verify.Field) :
    ∀ m (w : encode.verify.Walk) (s : Str) (s1 : String) (k : Std.Usize)
      {w' : encode.verify.Walk} {s' : Str} {s1' : String}, fields.val.length - k.val = m →
      encode.verify.check_bytes_loop3 prog out.target out.atom_table out.text out.relocs out.funcs out.rodata
      out.relro out.literal_bss_size out.relro_relocs out.symbols out.stack_maps out.pcln
      out.reflection_atoms out.reds_sites out.step_addrs out.safepoint_rets prims w fi «at» fields true s s1 k = ok (w', true, s', s1') →
      ∀ j f, k.val ≤ j → fields.val[j]? = some f →
        ∃ w0 w1, encode.verify.check_field prog out prims w0 fi «at» f = ok (.Ok (), w1) := by
  intro m
  induction m with
  | zero =>
    intro w s s1 k w' s' s1' hm h j f hj hf
    have := (List.getElem?_eq_some_iff.mp hf).1
    omega
  | succ m ih =>
    intro w s s1 k w' s' s1' hm h j f hj hf
    have hlt : k < alloc.vec.Vec.len fields := by
      show k.val < fields.val.length; omega
    have hmax := usize_max_ge
    obtain ⟨k1, hk1, vk1⟩ := uadd_ok k 1#usize (by simp; scalar_tac)
    unfold encode.verify.check_bytes_loop3 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.check_bytes_loop3.body, hlt, ite_true] at hb
    obtain ⟨f0, hf0, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨⟨r, w1⟩, hr, hb⟩ := (bind_eq_ok _ _ _).mp hb
    cases r with
    | Err e =>
      have hstp : ok stp = ok (cont (w1, false, e.stage, e.message, k1)) := by
        rw [← hb]; simp [hk1]
      cases Result.ok_injective hstp
      dsimp only at h
      exact absurd (cb_loop3_false prog out prims _ fi «at» fields _ _ _ (by
        unfold encode.verify.check_bytes_loop3; exact h)) (by simp)
    | Ok u =>
      have hstp : ok stp = ok (cont (w1, true, s, s1, k1)) := by
        rw [← hb]; simp [hk1]
      cases Result.ok_injective hstp
      dsimp only at h
      rcases Nat.lt_or_ge k.val j with hkj | hkj
      · exact ih w1 s s1 k1 (by simp at vk1; omega) (by
          unfold encode.verify.check_bytes_loop3; exact h) j f (by simp at vk1; omega) hf
      · have : j = k.val := by omega
        subst this
        obtain ⟨hl, rfl⟩ := vidx_ok _ _ _ hf0
        rw [List.getElem?_eq_getElem hl, Option.some.injEq] at hf
        subst hf
        cases u
        exact ⟨w, w1, hr⟩

set_option maxHeartbeats 800000 in
/-- **`check_bytes` with fields**: accepting, the bytes outside the field windows are the
expected ones and every field was checked. -/
theorem check_bytes_fields {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {pc : Std.U32} {ex : encode.verify.Expect} {n : Std.U32}
    (hf : ex.fields.val ≠ []) (hbl : ex.bytes.val.length ≤ U32.max)
    (h : encode.verify.check_bytes prog out prims w fi pc ex = ok (.Ok n, w')) :
    pc.val + ex.bytes.val.length ≤ out.text.val.length ∧
    (∀ q, q < ex.bytes.val.length →
      (∀ f ∈ ex.fields.val, ¬ ((fieldPos f).val ≤ q ∧ q < (fieldPos f).val + 4)) →
      out.text.val[pc.val + q]? = ex.bytes.val[q]?) ∧
    ∀ f ∈ ex.fields.val, ∃ w0 w1, encode.verify.check_field prog out prims w0 fi pc f = ok (.Ok (), w1) := by
  unfold encode.verify.check_bytes at h
  simp only [lift, bind_ok] at h
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  have vi3 := uadd_val hi3
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  rename_i hle
  have hfe : alloc.vec.Vec.is_empty ex.fields = ok false := by
    simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, hf]
  simp only [hfe, bind_ok, Bool.false_eq_true, ite_false] at h
  obtain ⟨⟨w1, ok1⟩, hl2, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if ok1 = true then _ else _) = _ at h
  split at h
  swap
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  rename_i hok1
  subst hok1
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨w2, run, s, s1⟩, hl3, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if run = true then _ else _) = _ at h
  split at h
  swap
  · simp at h
  rename_i hrun
  subst hrun
  have hnv : (UScalar.cast .U32 (alloc.vec.Vec.len ex.bytes)).val = ex.bytes.val.length := by
    simp; scalar_tac
  have hle' : pc.val + ex.bytes.val.length ≤ out.text.val.length := by
    by_contra hc
    have hb := hbl; rw [u32_max_eq] at hb
    exact hle (by show (alloc.vec.Vec.len out.text).val < i3.val; simp at vi3 ⊢; omega)
  refine ⟨hle', fun q hq hqf => ?_, fun f hfm => ?_⟩
  · exact cb_loop2_bytes prog out prims pc ex.bytes ex.fields _ _ _ 0#u32 rfl hl2 q (Nat.zero_le _)
      (by rw [hnv]; exact hq) hqf
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfm
    exact cb_loop3_fields prog out prims fi pc ex.fields _ _ _ _ 0#usize rfl hl3 j _ (Nat.zero_le _)
      (List.getElem?_eq_getElem hj)

end BeamcProofs.Sim.VerifyEnvField
