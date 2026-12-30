/-
Workflow E, E3-In (x86-64): the entry stubs the walk checks (`check_entry_bytes`: the x-entry
stubs in `check_x86_entries`, `beamc_xret` in `check_xret`). Accepting, the stub's bytes are in
`.text` at its offset outside the 4-byte function fields, and each field's `rel32` reaches its
function's text offset with no relocation on it.
-/
import BeamcProofs.Sim.MachToIsa.VerifySiteFuncX86

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyLocalX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err)

/-- Byte `k` of a stub lies in one of its function fields `[pos, pos + 4)`. -/
def InFixup (fixups : List encode.FuncFixup) (k : Nat) : Prop :=
  ∃ ff ∈ fixups, ff.pos.val ≤ k ∧ k < ff.pos.val + 4

theorem in_fixup_loop_spec (fixups : Slice encode.FuncFixup) (k : Std.Usize) :
    ∀ m (masked : Bool) (fx : Std.Usize), fixups.val.length - fx.val = m →
      encode.verify.in_fixup_loop fixups k masked fx = ok false →
      masked = false ∧ ∀ j ff, fx.val ≤ j → fixups.val[j]? = some ff →
        ¬ (ff.pos.val ≤ k.val ∧ k.val < ff.pos.val + 4) := by
  intro m
  induction m with
  | zero =>
    intro masked fx hm h
    have hge : ¬ (fx < Slice.len fixups) := by
      intro hc; have : fx.val < fixups.val.length := hc; omega
    unfold encode.verify.in_fixup_loop at h
    rw [loop] at h
    simp only [encode.verify.in_fixup_loop.body, hge, ite_false, bind_ok] at h
    refine ⟨Result.ok_injective h, fun j ff hj hf => ?_⟩
    have := (List.getElem?_eq_some_iff.mp hf).1
    omega
  | succ m ih =>
    intro masked fx hm h
    have hmax := usize_max_ge
    have hlt : fx < Slice.len fixups := by show fx.val < fixups.val.length; omega
    obtain ⟨fx1, hfx1, vfx1⟩ := uadd_ok fx 1#usize (by simp; scalar_tac)
    unfold encode.verify.in_fixup_loop at h
    rw [loop] at h
    obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.in_fixup_loop.body, hlt, ite_true, lift, bind_ok] at hc
    obtain ⟨ff0, hff0, hc⟩ := (bind_eq_ok _ _ _).mp hc
    obtain ⟨hl0, rfl⟩ := sidx_ok _ _ _ hff0
    have hpv : (UScalar.cast .Usize (fixups.val[fx.val]'hl0).pos).val =
        (fixups.val[fx.val]'hl0).pos.val := VerifyStepAddr.cast_usize_u32 _
    obtain ⟨masked1, hm1, hc⟩ := (bind_eq_ok _ _ _).mp hc
    rw [hfx1, bind_ok] at hc
    cases Result.ok_injective hc
    dsimp only at h
    have hrest := ih masked1 fx1 (by simp at vfx1; omega) (by
      unfold encode.verify.in_fixup_loop; exact h)
    obtain ⟨hmf, hall⟩ := hrest
    subst hmf
    have hnot : ¬ ((fixups.val[fx.val]'hl0).pos.val ≤ k.val ∧
        k.val < (fixups.val[fx.val]'hl0).pos.val + 4) := by
      intro ⟨h1, h2⟩
      split at hm1
      · rename_i hge
        obtain ⟨i1, hi1, hm1⟩ := (bind_eq_ok _ _ _).mp hm1
        have vi1 := uadd_val hi1
        split at hm1
        · cases Result.ok_injective hm1
        · rename_i hn
          apply hn
          show k.val < i1.val
          rw [vi1, hpv]; simpa using h2
      · rename_i hn
        apply hn
        show (UScalar.cast .Usize (fixups.val[fx.val]'hl0).pos).val ≤ k.val
        rw [hpv]; exact h1
    have hmasked : masked = false := by
      split at hm1
      · obtain ⟨i1, hi1, hm1⟩ := (bind_eq_ok _ _ _).mp hm1
        split at hm1
        · cases Result.ok_injective hm1
        · exact (Result.ok_injective hm1)
      · exact (Result.ok_injective hm1)
    refine ⟨hmasked, fun j ff hj hf => ?_⟩
    rcases Nat.lt_or_ge fx.val j with hlt' | hge'
    · exact hall j ff (by simp at vfx1; omega) hf
    · have : j = fx.val := by omega
      subst this
      rw [List.getElem?_eq_getElem hl0, Option.some.injEq] at hf
      subst hf
      exact hnot

theorem in_fixup_false {fixups : Slice encode.FuncFixup} {k : Std.Usize}
    (h : encode.verify.in_fixup fixups k = ok false) : ¬ InFixup fixups.val k.val := by
  unfold encode.verify.in_fixup at h
  obtain ⟨-, hall⟩ := in_fixup_loop_spec fixups k _ false 0#usize rfl h
  intro ⟨ff, hm, h1, h2⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
  exact hall j _ (Nat.zero_le _) (List.getElem?_eq_getElem hj) ⟨h1, h2⟩

theorem in_fixup_loop_true (fixups : Slice encode.FuncFixup) (k : Std.Usize) :
    ∀ m (masked : Bool) (fx : Std.Usize), fixups.val.length - fx.val = m →
      encode.verify.in_fixup_loop fixups k masked fx = ok true →
      masked = true ∨ ∃ ff ∈ fixups.val, ff.pos.val ≤ k.val ∧ k.val < ff.pos.val + 4 := by
  intro m
  induction m with
  | zero =>
    intro masked fx hm h
    have hge : ¬ (fx < Slice.len fixups) := by
      intro hc; have : fx.val < fixups.val.length := hc; omega
    unfold encode.verify.in_fixup_loop at h
    rw [loop] at h
    simp only [encode.verify.in_fixup_loop.body, hge, ite_false, bind_ok] at h
    exact Or.inl (Result.ok_injective h)
  | succ m ih =>
    intro masked fx hm h
    have hmax := usize_max_ge
    have hlt : fx < Slice.len fixups := by show fx.val < fixups.val.length; omega
    obtain ⟨fx1, hfx1, vfx1⟩ := uadd_ok fx 1#usize (by simp; scalar_tac)
    unfold encode.verify.in_fixup_loop at h
    rw [loop] at h
    obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.in_fixup_loop.body, hlt, ite_true, lift, bind_ok] at hc
    obtain ⟨ff0, hff0, hc⟩ := (bind_eq_ok _ _ _).mp hc
    obtain ⟨hl0, rfl⟩ := sidx_ok _ _ _ hff0
    have hpv : (UScalar.cast .Usize (fixups.val[fx.val]'hl0).pos).val =
        (fixups.val[fx.val]'hl0).pos.val := VerifyStepAddr.cast_usize_u32 _
    obtain ⟨masked1, hm1, hc⟩ := (bind_eq_ok _ _ _).mp hc
    rw [hfx1, bind_ok] at hc
    cases Result.ok_injective hc
    dsimp only at h
    rcases ih masked1 fx1 (by simp at vfx1; omega) (by
      unfold encode.verify.in_fixup_loop; exact h) with hmt | hex
    · subst hmt
      split at hm1
      · rename_i hge
        obtain ⟨i1, hi1, hm1⟩ := (bind_eq_ok _ _ _).mp hm1
        have vi1 := uadd_val hi1
        split at hm1
        · rename_i hlt2
          refine Or.inr ⟨_, List.getElem_mem hl0, ?_, ?_⟩
          · have : (UScalar.cast .Usize (fixups.val[fx.val]'hl0).pos).val ≤ k.val := hge
            omega
          · have : k.val < i1.val := hlt2
            simp at vi1; omega
        · exact Or.inl (Result.ok_injective hm1)
      · exact Or.inl (Result.ok_injective hm1)
    · exact Or.inr hex

theorem in_fixup_true {fixups : Slice encode.FuncFixup} {k : Std.Usize}
    (h : encode.verify.in_fixup fixups k = ok true) : InFixup fixups.val k.val := by
  unfold encode.verify.in_fixup at h
  rcases in_fixup_loop_true fixups k _ false 0#usize rfl h with h0 | ⟨ff, hm, h1, h2⟩
  · cases h0
  · exact ⟨ff, hm, h1, h2⟩

theorem swf_loop_false (text : Slice Std.U8) («at» : Std.Usize) (want : Slice Std.U8)
    (fixups : Slice encode.FuncFixup) (k : Std.Usize) {b : Bool}
    (h : encode.verify.same_with_fixups_loop text «at» want fixups false k = ok b) : b = false := by
  have hmax := usize_max_ge
  suffices H : ∀ m (k : Std.Usize), want.val.length - k.val = m →
      encode.verify.same_with_fixups_loop text «at» want fixups false k = ok b → b = false from
    H _ k rfl h
  intro m
  induction m with
  | zero =>
    intro k hm h
    have hge : ¬ (k < Slice.len want) := by
      intro hc; have : k.val < want.val.length := hc; omega
    unfold encode.verify.same_with_fixups_loop at h
    rw [loop] at h
    simp only [encode.verify.same_with_fixups_loop.body, hge, ite_false, bind_ok] at h
    exact (Result.ok_injective h).symm
  | succ m ih =>
    intro k hm h
    have hlt : k < Slice.len want := by show k.val < want.val.length; omega
    obtain ⟨k1, hk1, vk1⟩ := uadd_ok k 1#usize (by simp; scalar_tac)
    unfold encode.verify.same_with_fixups_loop at h
    rw [loop] at h
    obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.same_with_fixups_loop.body, hlt, ite_true, bind_ok] at hc
    obtain ⟨bf, -, hc⟩ := (bind_eq_ok _ _ _).mp hc
    obtain ⟨ok2, hok2, hc⟩ := (bind_eq_ok _ _ _).mp hc
    have h2 : ok2 = false := by
      split at hok2
      · exact (Result.ok_injective hok2).symm
      · obtain ⟨_, _, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
        obtain ⟨_, _, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
        obtain ⟨_, _, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
        split at hok2 <;> exact (Result.ok_injective hok2).symm
    subst h2
    rw [hk1, bind_ok] at hc
    cases Result.ok_injective hc
    dsimp only at h
    exact ih k1 (by simp at vk1; omega) (by unfold encode.verify.same_with_fixups_loop; exact h)

/-- **`same_with_fixups`**: accepting, `text[at + k] = want[k]` at every byte outside a field. -/
theorem swf_loop_spec (text : Slice Std.U8) («at» : Std.Usize) (want : Slice Std.U8)
    (fixups : Slice encode.FuncFixup) :
    ∀ m (k : Std.Usize), want.val.length - k.val = m →
      encode.verify.same_with_fixups_loop text «at» want fixups true k = ok true →
      ∀ q, k.val ≤ q → q < want.val.length → ¬ InFixup fixups.val q →
        text.val[«at».val + q]? = want.val[q]? := by
  have hmax := usize_max_ge
  intro m
  induction m with
  | zero =>
    intro k hm h q hq hq2
    omega
  | succ m ih =>
    intro k hm h q hkq hq hnf
    have hlt : k < Slice.len want := by show k.val < want.val.length; omega
    obtain ⟨k1, hk1, vk1⟩ := uadd_ok k 1#usize (by simp; scalar_tac)
    unfold encode.verify.same_with_fixups_loop at h
    rw [loop] at h
    obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.same_with_fixups_loop.body, hlt, ite_true, bind_ok] at hc
    obtain ⟨bf, hbf, hc⟩ := (bind_eq_ok _ _ _).mp hc
    obtain ⟨ok2, hok2, hc⟩ := (bind_eq_ok _ _ _).mp hc
    rw [hk1, bind_ok] at hc
    cases Result.ok_injective hc
    dsimp only at h
    cases ok2 with
    | false =>
      exact absurd (swf_loop_false text «at» want fixups k1 (by
        unfold encode.verify.same_with_fixups_loop; exact h)) (by simp)
    | true =>
    rcases Nat.lt_or_ge k.val q with hkq' | hkq'
    · exact ih k1 (by simp at vk1; omega) (by
        unfold encode.verify.same_with_fixups_loop; exact h) q (by simp at vk1; omega) hq hnf
    · have : q = k.val := by omega
      subst this
      cases bf with
      | true =>
        exact absurd (in_fixup_true hbf) hnf
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hok2
        obtain ⟨i1, hi1, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
        obtain ⟨i2, hi2, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
        obtain ⟨i3, hi3, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
        have vi1 := uadd_val hi1
        obtain ⟨hl2, rfl⟩ := sidx_ok _ _ _ hi2
        obtain ⟨hl3, rfl⟩ := sidx_ok _ _ _ hi3
        split at hok2
        · cases Result.ok_injective hok2
        · rename_i hne
          have heq : text.val[i1.val]'hl2 = want.val[k.val]'hl3 := by
            first | exact UScalar.eq_of_val_eq (by simpa using hne) | simpa using hne
          rw [← vi1, List.getElem?_eq_getElem hl2, List.getElem?_eq_getElem hl3, heq]

/-! ## The fields of an entry stub -/

theorem ceb_loop_false (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (prims : encode.prim_table.PrimTable) («at» : Std.U32) (fixups : Slice encode.FuncFixup) :
    ∀ m (w : encode.verify.Walk) (fx : Std.Usize) {w' : encode.verify.Walk} {b : Bool},
      fixups.val.length - fx.val = m →
      encode.verify.check_entry_bytes_loop prog out.target out.atom_table out.text out.relocs
        out.funcs out.rodata out.relro out.literal_bss_size out.relro_relocs out.symbols
        out.stack_maps out.pcln out.reflection_atoms out.reds_sites out.step_addrs
        out.safepoint_rets prims w «at» fixups false fx = ok (w', b) → b = false := by
  have hmax := usize_max_ge
  intro m
  induction m with
  | zero =>
    intro w fx w' b hm h
    have hge : ¬ (fx < Slice.len fixups) := by
      intro hc; have : fx.val < fixups.val.length := hc; omega
    unfold encode.verify.check_entry_bytes_loop at h
    rw [loop] at h
    simp only [encode.verify.check_entry_bytes_loop.body, hge, ite_false, bind_ok] at h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    exact this.2.symm
  | succ m ih =>
    intro w fx w' b hm h
    have hlt : fx < Slice.len fixups := by show fx.val < fixups.val.length; omega
    obtain ⟨fx1, hfx1, vfx1⟩ := uadd_ok fx 1#usize (by simp; scalar_tac)
    unfold encode.verify.check_entry_bytes_loop at h
    rw [loop] at h
    obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.check_entry_bytes_loop.body, hlt, ite_true, lift, bind_ok] at hc
    obtain ⟨_, _, hc⟩ := (bind_eq_ok _ _ _).mp hc
    obtain ⟨_, _, hc⟩ := (bind_eq_ok _ _ _).mp hc
    obtain ⟨⟨_, w1⟩, _, hc⟩ := (bind_eq_ok _ _ _).mp hc
    obtain ⟨⟨w2, ok2⟩, hok2, hc⟩ := (bind_eq_ok _ _ _).mp hc
    have h2 : ok2 = false := by
      split at hok2
      · have := Result.ok_injective hok2; simp only [Prod.mk.injEq] at this; exact this.2.symm
      · obtain ⟨_, _, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
        obtain ⟨_, _, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
        obtain ⟨_, _, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
        split at hok2
        · have := Result.ok_injective hok2; simp only [Prod.mk.injEq] at this; exact this.2.symm
        · obtain ⟨_, _, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
          obtain ⟨b2, hb2, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
          have := Result.ok_injective hok2; simp only [Prod.mk.injEq] at this
          rw [← this.2]
          split at hb2 <;> exact (Result.ok_injective hb2).symm
    subst h2
    try dsimp only at hc
    simp only [hfx1, bind_ok] at hc
    cases Result.ok_injective hc
    dsimp only at h
    exact ih w2 fx1 (by simp at vfx1; omega) (by unfold encode.verify.check_entry_bytes_loop; exact h)

/-- **The fields of an accepted entry stub**: each fixup's `rel32` reaches its function's text
offset. -/
theorem ceb_loop_spec (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (prims : encode.prim_table.PrimTable) («at» : Std.U32) (fixups : Slice encode.FuncFixup) :
    ∀ m (w : encode.verify.Walk) (fx : Std.Usize) {w' : encode.verify.Walk},
      fixups.val.length - fx.val = m →
      encode.verify.check_entry_bytes_loop prog out.target out.atom_table out.text out.relocs
        out.funcs out.rodata out.relro out.literal_bss_size out.relro_relocs out.symbols
        out.stack_maps out.pcln out.reflection_atoms out.reds_sites out.step_addrs
        out.safepoint_rets prims w «at» fixups true fx = ok (w', true) →
      ∀ j ff, fx.val ≤ j → fixups.val[j]? = some ff → ∃ (q : Std.U32) (cf : encode.CompiledFunc),
        q.val = «at».val + ff.pos.val ∧ out.funcs.val[ff.func.val]? = some cf ∧
        encode.verify.x86_target (alloc.vec.Vec.deref out.text) q = ok (some cf.text_offset) := by
  have hmax := usize_max_ge
  intro m
  induction m with
  | zero =>
    intro w fx w' hm h j ff hj hf
    have := (List.getElem?_eq_some_iff.mp hf).1
    omega
  | succ m ih =>
    intro w fx w' hm h j ff hj hf
    have hlt : fx < Slice.len fixups := by show fx.val < fixups.val.length; omega
    obtain ⟨fx1, hfx1, vfx1⟩ := uadd_ok fx 1#usize (by simp; scalar_tac)
    unfold encode.verify.check_entry_bytes_loop at h
    rw [loop] at h
    obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.check_entry_bytes_loop.body, hlt, ite_true, lift, bind_ok] at hc
    obtain ⟨ff0, hff0, hc⟩ := (bind_eq_ok _ _ _).mp hc
    obtain ⟨hl0, rfl⟩ := sidx_ok _ _ _ hff0
    obtain ⟨q, hq, hc⟩ := (bind_eq_ok _ _ _).mp hc
    have vq := uadd_val hq
    obtain ⟨⟨_, w1⟩, _, hc⟩ := (bind_eq_ok _ _ _).mp hc
    obtain ⟨⟨w2, ok2⟩, hok2, hc⟩ := (bind_eq_ok _ _ _).mp hc
    try dsimp only at hc
    simp only [hfx1, bind_ok] at hc
    cases Result.ok_injective hc
    dsimp only at h
    cases ok2 with
    | false =>
      exact absurd (ceb_loop_false prog out prims «at» fixups _ w2 fx1 rfl (by
        unfold encode.verify.check_entry_bytes_loop; exact h)) (by simp)
    | true =>
    rcases Nat.lt_or_ge fx.val j with hlt' | hge'
    · exact ih w2 fx1 (by simp at vfx1; omega) (by
        unfold encode.verify.check_entry_bytes_loop; exact h) j ff (by simp at vfx1; omega) hf
    · have : j = fx.val := by omega
      subst this
      rw [List.getElem?_eq_getElem hl0, Option.some.injEq] at hf
      subst hf
      split at hok2
      · have := Result.ok_injective hok2; simp only [Prod.mk.injEq] at this; cases this.2
      rename_i hgl
      obtain ⟨o, ho, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
      obtain ⟨cf, hcf, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
      obtain ⟨b, hb, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
      cases b with
      | true =>
        simp only [ite_true] at hok2
        have := Result.ok_injective hok2; simp only [Prod.mk.injEq] at this; cases this.2
      | false =>
        have ho' := opt_u32_ne_false hb
        subst ho'
        obtain ⟨hl, rfl⟩ := vidx_ok _ _ _ hcf
        refine ⟨q, _, vq, ?_, ho⟩
        rw [← List.getElem?_eq_getElem hl]
        congr 1
        exact (VerifyStepAddr.cast_usize_u32 _).symm

/-- **An accepted entry stub** (`check_entry_bytes`): the stub fits in `.text` at `at`, its bytes
are there outside the function fields, and each field's `rel32` reaches its function. -/
theorem check_entry_bytes_spec {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {«at» : Std.U32}
    {bytes : Slice Std.U8} {fixups : Slice encode.FuncFixup}
    (h : encode.verify.check_entry_bytes prog out prims w «at» bytes fixups = ok (.Ok (), w')) :
    «at».val + bytes.val.length ≤ out.text.val.length ∧
      (∀ q < bytes.val.length, ¬ InFixup fixups.val q →
        out.text.val[«at».val + q]? = bytes.val[q]?) ∧
      ∀ ff ∈ fixups.val, ∃ (q : Std.U32) (cf : encode.CompiledFunc),
        q.val = «at».val + ff.pos.val ∧ out.funcs.val[ff.func.val]? = some cf ∧
        encode.verify.x86_target (alloc.vec.Vec.deref out.text) q = ok (some cf.text_offset) := by
  have hmax := usize_max_ge
  unfold encode.verify.check_entry_bytes at h
  simp only [lift, bind_ok] at h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  have vi2 := uadd_val hi2
  have hav : (UScalar.cast .Usize «at»).val = «at».val := VerifyStepAddr.cast_usize_u32 _
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  rename_i hle
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b with
  | false =>
    try simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  | true =>
  try simp only [ite_true] at h
  obtain ⟨⟨_, w1⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨w2, ok1⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  cases ok1 with
  | false =>
    try simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  | true =>
  refine ⟨?_, fun q hq hnf => ?_, fun ff hm => ?_⟩
  · have : ¬ ((alloc.vec.Vec.len out.text).val < i2.val) := hle
    simp at this; rw [vi2, hav] at this; simpa using this
  · unfold encode.verify.same_with_fixups at hb
    have := swf_loop_spec (alloc.vec.Vec.deref out.text) _ bytes fixups _ 0#usize rfl hb q
      (Nat.zero_le _) hq hnf
    rw [hav] at this
    simpa [alloc.vec.Vec.deref] using this
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    exact ceb_loop_spec prog out prims «at» fixups _ w1 0#usize rfl hl j _ (Nat.zero_le _)
      (List.getElem?_eq_getElem hj)

/-! ## `beamc_xret` -/

/-- `mov rax, [r15 + 104]` (`REX.W+B 8B /0`, disp8). -/
def xretLoad : List Std.U8 := [73#u8, 139#u8, 71#u8, 104#u8]

theorem emits_eq {m : Result Em} {e : Em} {bs bs' : List Std.U8} (h : bs = bs')
    (he : Emits m e bs) : Emits m e bs' := h ▸ he

/-- `load rax, [r15 + 104]` appends `xretLoad`. -/
theorem xret_load_emits (e : Em) (h : e.buf.val.length + 10 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.load e 0#u8 15#u8 104#i32) e xretLoad := by
  have hl := rexBytes_length true 0#u8 0#u8 15#u8 false
  have hd0 : ¬ (IScalar.cast .I64 (104#i32 : Std.I32) = 0#i64) := by decide
  have hb4 : ¬ ((15#u8 &&& 7#u8 : Std.U8) = 4#u8) := by decide
  have hf : fitsI8 (104#i32 : Std.I32) := by unfold fitsI8; decide
  unfold encode.x86_64.X86Emitter.load
  simp only [lift, bind_ok]
  unfold encode.x86_64.X86Emitter.op_mem
  simp (disch := decide) only [ushl_lit, lift, bind_ok, hd0, ite_false, hb4, fits_i8_spec, hf,
    decide_true, ite_true]
  refine emits_eq ?_ (emits_bind (rex_emits e true 0#u8 0#u8 15#u8 false (by omega)) (fun e1 he1 =>
    emits_bind (opcode1_emits e1 139#u8 (by rw [he1]; simp; omega)) (fun e2 he2 =>
    emits_bind (b_emits e2 _ (by rw [he2, he1]; simp; omega)) (fun e3 he3 =>
    b_emits e3 (IScalar.hcast .U8 (104#i32 : Std.I32)) (by rw [he3, he2, he1]; simp; omega)))))
  rw [rexBytes_w]
  first | rfl | decide

/-- **`encode_xret`'s bytes**: `mov rax, [r15 + X_REGS]; ret`, no function fixup. -/
theorem expected_xret {f : mach.PhysMachFunction} {b : alloc.vec.Vec Std.U8}
    {fx : alloc.vec.Vec encode.FuncFixup}
    (h : encode.x86_64.expected_entry 0#usize f 2#u8 = ok (b, fx)) :
    b.val = xretLoad ++ [195#u8] ∧ fx.val = [] := by
  unfold encode.x86_64.expected_entry at h
  simp only [encode.x86_64.X86Emitter.new, bind_ok] at h
  rw [if_neg (by decide), if_neg (by decide)] at h
  unfold encode.x86_64.encode_xret encode.x86_64.encode_xret_loop at h
  rw [loop] at h
  have h0 : (alloc.vec.Vec.new Std.U8).len % 16#usize = ok 0#usize := by rfl
  simp only [encode.x86_64.encode_xret_loop.body, h0, bind_ok, bne_self_eq_false,
    Bool.false_eq_true, ite_false, beamc_core.abi.CTX_OFF_X_REGS, encode.x86_64.RAX,
    encode.x86_64.R15] at h
  obtain ⟨e1, he1, hb1⟩ := xret_load_emits ⟨alloc.vec.Vec.new _⟩ (by simp [U32.max_eq])
  obtain ⟨e2, he2, hb2⟩ := (ret_spec e1 (by rw [hb1]; simp [xretLoad, U32.max_eq])).1
  obtain ⟨⟨r0, p⟩, hp, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  simp only [bind_ok, lift] at hp
  obtain ⟨x1, hx1, hp⟩ := (bind_eq_ok _ _ _).mp hp
  rw [he1] at hx1
  cases Result.ok_injective hx1
  obtain ⟨x2, hx2, hp⟩ := (bind_eq_ok _ _ _).mp hp
  rw [he2] at hx2
  cases Result.ok_injective hx2
  obtain ⟨_, _, hp⟩ := (bind_eq_ok _ _ _).mp hp
  have hp' := Result.ok_injective hp
  simp only [Prod.mk.injEq] at hp'
  obtain ⟨-, rfl⟩ := hp'
  refine ⟨?_, rfl⟩
  show e2.buf.val = _
  rw [hb2, hb1]
  simp [alloc.vec.Vec.new]

/-- **`check_xret` on x86-64**: accepting, `.text` holds `mov rax, [r15 + 104]; ret` at the walk's
`beamc_xret` offset. -/
theorem check_xret_x86 {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {v : Std.U32 × Std.U32}
    (h : encode.verify.check_xret prog out prims w false = ok (.Ok v, w')) :
    X86BytesAt out.text.val w.xret.val (xretLoad ++ [195#u8]) := by
  unfold encode.verify.check_xret at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  simp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨pmf, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨bytes, fixups⟩, hex, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hbv, hfx⟩ := expected_xret hex
  obtain ⟨⟨r, w1⟩, hceb, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases r with u | e
  rotate_left
  · branch_err e
  cases u
  obtain ⟨hle, hbytes, -⟩ := check_entry_bytes_spec hceb
  simp only [alloc.vec.Vec.deref, Slice.from_val] at hle hbytes
  have hbl : bytes.val.length = 5 := by rw [hbv]; rfl
  refine x86BytesAt_of_prefix (VerifyEnvPrim.prefix_of_getElem? ?_ fun q hq => ?_) (by omega)
  · rw [← hbv]; simp; omega
  · rw [List.getElem?_drop, ← hbv]
    rw [← hbv] at hq
    have := hbytes q (by simpa using hq) (by
      intro ⟨ff, hm, _⟩; simp [Slice.from_val, hfx] at hm)
    simpa [Slice.from_val] using this

/-! ## x-entry stubs -/

/-- `mov X86_ARGS[k], [r15 + 104 + 8 k]`: the bytes of one x-entry argument load. -/
def XEntryLoad (k : Nat) (bs : List Std.U8) : Prop :=
  ∃ (r : Std.U8) (d : Std.I32), encode.X86_ARGS.val[k]? = some r ∧ d.val = 104 + 8 * k ∧
    0 < bs.length ∧ decodeX86 (bs.map (·.bv)) =
      some ⟨0, true, [0x8B], r.bv.setWidth 4, some (.mem ((15#u8).bv.setWidth 4) d.bv), []⟩

theorem x86_args_len : encode.X86_ARGS.val.length = 6 := by
  simp [encode.X86_ARGS, Array.make]

/-- The register loads of `encode_xentry` (its first loop): with `n ≤ 6` parameters, argument
loads `i .. n`, one per parameter. -/
theorem xentry_loop0_spec (n : Std.Usize) (hn : n.val ≤ 6) :
    ∀ m (xe : Em) (i : Std.Usize) {xe' : Em} {i' : Std.Usize}, n.val - i.val = m → i.val ≤ n.val →
      xe.buf.val.length + 10 * (n.val - i.val) ≤ U32.max →
      encode.x86_64.encode_xentry_loop0 xe n 6#usize i = ok (xe', i') →
      i'.val = n.val ∧ xe'.buf.val.length ≤ xe.buf.val.length + 7 * (n.val - i.val) ∧
      ∃ bss : Nat → List Std.U8,
        (∀ k, i.val ≤ k → k < n.val → XEntryLoad k (bss k)) ∧
        xe'.buf.val = xe.buf.val ++ (List.range' i.val (n.val - i.val)).flatMap bss := by
  have hmax := usize_max_ge
  intro m
  induction m with
  | zero =>
    intro xe i xe' i' hm hi hl h
    have hge : ¬ (i < n) := by intro hc; have : i.val < n.val := hc; omega
    unfold encode.x86_64.encode_xentry_loop0 at h
    rw [loop] at h
    simp only [encode.x86_64.encode_xentry_loop0.body, hge, ite_false, bind_ok] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine ⟨by omega, by omega, fun _ => [], fun k h1 h2 => by omega, ?_⟩
    have : n.val - i.val = 0 := by omega
    simp [this]
  | succ m ih =>
    intro xe i xe' i' hm hi hl h
    have hlt : i < n := by show i.val < n.val; omega
    have hlt6 : i < 6#usize := by show i.val < (6#usize : Std.Usize).val; simp; omega
    obtain ⟨i5, hi5, vi5⟩ := uadd_ok i 1#usize (by simp; scalar_tac)
    unfold encode.x86_64.encode_xentry_loop0 at h
    rw [loop] at h
    obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.x86_64.encode_xentry_loop0.body, hlt, hlt6, ite_true, lift, bind_ok] at hc
    have hia : i.val < encode.X86_ARGS.val.length := by rw [x86_args_len]; omega
    have hix : Std.Array.index_usize encode.X86_ARGS i = ok (encode.X86_ARGS.val[i.val]) := by
      unfold Std.Array.index_usize
      rw [Std.Array.getElem?_Usize_eq, List.getElem?_eq_getElem hia]
    rw [hix, bind_ok] at hc
    obtain ⟨i3, hi3, hc⟩ := (bind_eq_ok _ _ _).mp hc
    obtain ⟨i4, hi4, hc⟩ := (bind_eq_ok _ _ _).mp hc
    obtain ⟨xe1, hxe1, hc⟩ := (bind_eq_ok _ _ _).mp hc
    rw [hi5, bind_ok] at hc
    cases Result.ok_injective hc
    dsimp only at h
    have v2 : (UScalar.hcast .I32 i).val = i.val := by
      rw [UScalar.hcast_val_eq]
      apply Int.bmod_eq_of_le <;> simp [IScalarTy.numBits] <;> omega
    have v3 : i3.val = 8 * i.val := by
      have hs := IScalar.mul_spec (x := (8#i32 : Std.I32)) (y := UScalar.hcast .I32 i)
        (by have := v2; scalar_tac) (by have := v2; scalar_tac)
      rw [hi3, WP.spec_ok] at hs
      rw [hs, v2]; simp
    have v4 : i4.val = 104 + 8 * i.val := by
      rw [VerifyBranchX86.iadd_val hi4, v3]
      simp [beamc_core.abi.CTX_OFF_X_REGS]
    obtain ⟨bs, ⟨e1, he1, hb1⟩, hlen, hdec⟩ := load_spec xe (encode.X86_ARGS.val[i.val]) 15#u8 i4
      (by rw [v4]; omega) (by decide) (by omega)
    have hr15 : encode.x86_64.R15 = 15#u8 := by simp [encode.x86_64.R15]
    rw [hr15, he1] at hxe1
    cases Result.ok_injective hxe1
    have hbs : bs.length ≤ 7 := by rw [hlen]; split <;> omega
    obtain ⟨hi', hlen', bss, hbss, hbuf⟩ := ih _ i5 (by simp at vi5; omega) (by simp at vi5; omega)
      (by rw [hb1]; simp at vi5 ⊢; omega) h
    refine ⟨hi', by rw [hb1] at hlen'; simp at hlen' vi5; omega,
      fun k => if k = i.val then bs else bss k, fun k h1 h2 => ?_, ?_⟩
    · by_cases hk : k = i.val
      · subst hk
        simp only [ite_true]
        exact ⟨_, i4, List.getElem?_eq_getElem hia, by rw [v4], by rw [hlen]; omega, hdec⟩
      · simp only [hk, ite_false]
        exact hbss k (by simp at vi5; omega) h2
    · rw [hbuf, hb1]
      have hsplit : n.val - i.val = (n.val - i5.val) + 1 := by simp at vi5; omega
      rw [hsplit, List.range'_succ]
      simp only [List.flatMap_cons, ite_true, List.append_assoc]
      congr 2
      have h5 : i5.val = i.val + 1 := by simp at vi5; omega
      rw [h5]
      apply List.flatMap_congr
      intro k hk
      have : k ≠ i.val := by
        rw [List.mem_range'] at hk; omega
      simp [this]

/-- **`encode_xentry`'s bytes** (`nparams ≤ 6`): one argument load per parameter, then `jmp rel32`
whose field is the function's fixup. -/
theorem expected_xentry {fi : Std.Usize} {f : mach.PhysMachFunction} {b : alloc.vec.Vec Std.U8}
    {fx : alloc.vec.Vec encode.FuncFixup} (hn : f.nparams.val ≤ 6)
    (h : encode.x86_64.expected_entry fi f 1#u8 = ok (b, fx)) :
    ∃ (bss : Nat → List Std.U8) (p : Std.U32),
      (∀ k < f.nparams.val, XEntryLoad k (bss k)) ∧
      b.val = (List.range f.nparams.val).flatMap bss ++ jmp32Bytes 0 ∧
      p.val = ((List.range f.nparams.val).flatMap bss).length + 1 ∧
      fx.val = [⟨p, UScalar.cast .U32 fi⟩] := by
  have hmax := usize_max_ge
  unfold encode.x86_64.expected_entry at h
  simp only [encode.x86_64.X86Emitter.new, bind_ok] at h
  rw [if_neg (by decide), if_pos (by decide)] at h
  obtain ⟨⟨_, p⟩, hp, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  unfold encode.x86_64.encode_xentry at hp
  simp only [lift, bind_ok] at hp
  have hnv : (UScalar.cast .Usize f.nparams).val = f.nparams.val := VerifyStepAddr.cast_usize_u32 _
  have hs : Slice.len (Array.to_slice encode.X86_ARGS) = 6#usize := by
    apply UScalar.eq_of_val_eq; simp [encode.X86_ARGS, Array.make, Array.to_slice]
  rw [hs] at hp
  obtain ⟨⟨xe, i1⟩, hl0, hp⟩ := (bind_eq_ok _ _ _).mp hp
  obtain ⟨hi1, hlenb, bss, hbss, hbuf⟩ := xentry_loop0_spec _ (by rw [hnv]; exact hn) _ _ 0#usize rfl
    (by simp) (by simp [alloc.vec.Vec.new, U32.max_eq]; (try rw [hnv]); omega) hl0
  obtain ⟨xe1, hl1, hp⟩ := (bind_eq_ok _ _ _).mp hp
  have hge : ¬ (i1 < UScalar.cast .Usize f.nparams) := by
    intro hc; have : i1.val < (UScalar.cast .Usize f.nparams).val := hc; omega
  unfold encode.x86_64.encode_xentry_loop1 at hl1
  rw [loop] at hl1
  simp only [encode.x86_64.encode_xentry_loop1.body, hge, ite_false, bind_ok] at hl1
  cases Result.ok_injective hl1
  have hbl : xe.buf.val.length + 5 ≤ U32.max := by
    have : xe.buf.val.length ≤ 42 := by
      have := hlenb; simp [alloc.vec.Vec.new] at this; (try rw [hnv] at this); omega
    rw [U32.max_eq]; omega
  obtain ⟨pos, xe2, hj, hpos, hb2, -⟩ := jmp32_spec xe hbl
  rw [hj] at hp
  simp only [bind_ok] at hp
  try dsimp only at hp
  simp only [push_ok (alloc.vec.Vec.new encode.FuncFixup) _ (by simp [alloc.vec.Vec.new, U32.max_eq]),
    bind_ok] at hp
  obtain ⟨_, _, hp⟩ := (bind_eq_ok _ _ _).mp hp
  have e2 := Result.ok_injective hp
  simp only [Prod.mk.injEq] at e2
  obtain ⟨-, rfl⟩ := e2
  have hfl : (List.range' 0 (UScalar.cast .Usize f.nparams).val) = List.range f.nparams.val := by
    rw [hnv, List.range_eq_range']
  refine ⟨bss, UScalar.cast .U32 pos, fun k hk => hbss k (Nat.zero_le _) (by rw [hnv]; exact hk),
    ?_, ?_, ?_⟩
  · show xe2.buf.val = _
    rw [hb2, hbuf, ← hfl]
    simp [alloc.vec.Vec.new, jmp32Bytes]
  · have hpv : (UScalar.cast .U32 pos).val = pos.val := by
      have : xe.buf.val.length ≤ 42 := by
        have := hlenb; simp [alloc.vec.Vec.new] at this; (try rw [hnv] at this); omega
      rw [UScalar.cast_val_eq]; simp; omega
    rw [hpv, hpos, hbuf, ← hfl]
    simp [alloc.vec.Vec.new]
  · first | rfl | simp [alloc.vec.Vec.from, Slice.from_val, alloc.vec.Vec.new]

/-- **`x86_entry` checks the x-entry stub**: accepting, a function whose image has an x-entry
(`xentry ≠ 0`) had `encode_xentry`'s bytes checked there. -/
theorem x86_entry_xentry {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {exp : Slice Std.U32} {si si' : Std.Usize} {en en' : encode.verify.Entries}
    {f : mach.PhysMachFunction} {cf : encode.CompiledFunc}
    (h : encode.verify.x86_entry prog out prims w fi exp si en = ok (.Ok (), w', si', en'))
    (hf : prog.functions.val[fi.val]? = some f) (hcf : out.funcs.val[fi.val]? = some cf)
    (hxe : cf.xentry ≠ 0#u32) :
    ∃ b fx w0 w1, encode.x86_64.expected_entry fi f 1#u8 = ok (b, fx) ∧
      encode.verify.check_entry_bytes prog out prims w0 cf.xentry (alloc.vec.Vec.deref b)
        (alloc.vec.Vec.deref fx) = ok (.Ok (), w1) := by
  unfold encode.verify.x86_entry at h
  simp only [vec_index_at _ _ _ hf, vec_index_at _ _ _ hcf, bind_ok] at h
  have hx : (cf.xentry != 0#u32) = true := by simpa using hxe
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨f1, ww⟩, hf1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hf1' : f1 = f := by
    split at hf1
    · obtain ⟨_, _, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
      have := Result.ok_injective hf1; simp only [Prod.mk.injEq] at this; exact this.1.symm
    · have := Result.ok_injective hf1; simp only [Prod.mk.injEq] at this; exact this.1.symm
  by_cases hcn : cf.cabi_symbol = none
  · simp only [hcn] at h
    change (if (cf.xentry != 0#u32) = true then _ else _) = _ at h
    rw [if_pos hx] at h
    obtain ⟨⟨bytes, fixups⟩, hex, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨r, w1⟩, hceb, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    rcases r with u | e
    rotate_left
    · branch_err e
    cases u
    exact ⟨_, _, _, _, (by rw [← hf1']; exact hex), hceb⟩
  · obtain ⟨nm, hnm⟩ := Option.ne_none_iff_exists'.mp hcn
    simp only [hnm] at h
    change (if ww = true then _ else _) = _ at h
    split at h
    swap
    · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨bytes0, fixups0⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨r, w1⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    rcases r with u | e
    rotate_left
    · branch_err e
    branch_ok u
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    try rw [if_pos hx] at h
    obtain ⟨⟨bytes, fixups⟩, hex, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨r1, w2⟩, hceb, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    rcases r1 with u1 | e1
    rotate_left
    · branch_err e1
    cases u1
    exact ⟨_, _, _, _, (by rw [← hf1']; exact hex), hceb⟩

/-- **An x-entry stub in `.text`** (`funcEntry`, `nparams ≤ 6`): when `x86_entry` accepts
function `fi` with an x-entry, the stub at `xentry` is one argument load per parameter, then
`jmp rel32` reaching the function's text offset. -/
theorem x86_entry_stub {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {exp : Slice Std.U32} {si si' : Std.Usize} {en en' : encode.verify.Entries}
    {f : mach.PhysMachFunction} {cf : encode.CompiledFunc}
    (h : encode.verify.x86_entry prog out prims w fi exp si en = ok (.Ok (), w', si', en'))
    (hf : prog.functions.val[fi.val]? = some f) (hcf : out.funcs.val[fi.val]? = some cf)
    (hxe : cf.xentry ≠ 0#u32) (hn : f.nparams.val ≤ 6) (hfi : fi.val ≤ U32.max)
    (htext : out.text.val.length ≤ U32.max) :
    ∃ (bss : Nat → List Std.U8) (de : BitVec 32),
      (∀ k < f.nparams.val, XEntryLoad k (bss k)) ∧
      X86BytesAt out.text.val cf.xentry.val ((List.range f.nparams.val).flatMap bss ++ jmp32Bytes de) ∧
      x86Target (cf.xentry.val + ((List.range f.nparams.val).flatMap bss).length) 5 de =
        some cf.text_offset.val := by
  obtain ⟨b, fx, w0, w1, hex, hceb⟩ := x86_entry_xentry h hf hcf hxe
  obtain ⟨bss, p, hloads, hb, hp, hfx⟩ := expected_xentry hn hex
  obtain ⟨hle, hbytes, hflds⟩ := check_entry_bytes_spec hceb
  simp only [alloc.vec.Vec.deref, Slice.from_val] at hle hbytes hflds
  set L := ((List.range f.nparams.val).flatMap bss).length with hL
  have hfv : (UScalar.cast .U32 fi).val = fi.val := by
    rw [UScalar.cast_val_eq]; simp; rw [U32.max_eq] at hfi; omega
  obtain ⟨q, cf', hq, hcf', htg⟩ := hflds ⟨p, UScalar.cast .U32 fi⟩ (by rw [hfx]; simp)
  simp only [hfv] at hcf'
  rw [hcf, Option.some.injEq] at hcf'
  subst hcf'
  obtain ⟨d, hle4, hbyt, htv⟩ := VerifyBranchLayoutX86.x86_target_val
    (by simpa [alloc.vec.Vec.deref] using htext) htg
  simp only [alloc.vec.Vec.deref, Slice.from_val] at hle4 hbyt
  have hbl : b.val.length = L + 5 := by rw [hb]; simp [jmp32Bytes, le32, hL]
  have hqv : q.val = cf.xentry.val + L + 1 := by simp only at hq; rw [hq, hp]; omega
  refine ⟨bss, d.bv, hloads, x86BytesAt_of_prefix (VerifyEnvPrim.prefix_of_getElem? ?_ fun x hx => ?_)
    (by omega), ?_⟩
  · simp [jmp32Bytes, le32, ← hL]; omega
  · rw [List.getElem?_drop]
    have hxl : x < L + 5 := by simpa [jmp32Bytes, le32, ← hL] using hx
    by_cases hfld : L + 1 ≤ x
    · have hk : x - (L + 1) < 4 := by omega
      have := hbyt (x - (L + 1)) hk
      rw [show q.val + (x - (L + 1)) = cf.xentry.val + x by omega] at this
      rw [this]
      simp only [List.getElem?_append_right (by omega : L ≤ x), jmp32Bytes, ← hL]
      rw [show x - L = (x - (L + 1)) + 1 by omega]
      simp
    · have hnf : ¬ InFixup fx.val x := by
        rintro ⟨ff, hm, h1, h2⟩
        rw [hfx] at hm; simp at hm; subst hm; rw [hp] at h1; omega
      rw [hbytes x (by omega) hnf, hb]
      by_cases hxL : x < L
      · rw [List.getElem?_append_left hxL, List.getElem?_append_left hxL]
      · have : x = L := by omega
        subst this
        rw [List.getElem?_append_right (le_refl _), List.getElem?_append_right (le_refl _)]
        simp [jmp32Bytes]
  · unfold x86Target
    have hv : ((cf.xentry.val + L : Nat) : Int) + ((5 : Nat) : Int) + d.bv.toInt =
        (cf.text_offset.val : Int) := by push_cast; omega
    dsimp only
    rw [hv]
    simp

/-! ## Every function's entries -/

theorem cxe_loop_false (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (prims : encode.prim_table.PrimTable) (hi : Std.Usize) (exp : alloc.vec.Vec Std.U32) :
    ∀ m (w : encode.verify.Walk) (en : encode.verify.Entries) (si : Std.Usize) (s : Str)
      (s1 : String) (fi : Std.Usize) {r : encode.verify.Walk × encode.verify.Entries × Bool × Str × String},
      hi.val - fi.val = m →
      encode.verify.check_x86_entries_loop prog.atom_table prog.functions prog.exports prog.literals
        prog.on_load prog.records out prims w hi exp en si false s s1 fi = ok r → r.2.2.1 = false := by
  intro m
  induction m with
  | _ =>
    intro w en si s s1 fi r hm h
    unfold encode.verify.check_x86_entries_loop at h
    rw [loop] at h
    obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.check_x86_entries_loop.body, Bool.false_eq_true, ite_false, ite_self] at hc
    cases Result.ok_injective hc
    dsimp only at h
    cases Result.ok_injective h
    rfl

/-- **`check_x86_entries`' loop**: accepting, `x86_entry` accepted every function `fi .. hi`. -/
theorem cxe_loop_spec (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (prims : encode.prim_table.PrimTable) (hi : Std.Usize) (exp : alloc.vec.Vec Std.U32) :
    ∀ m (w : encode.verify.Walk) (en : encode.verify.Entries) (si : Std.Usize) (s : Str)
      (s1 : String) (fi : Std.Usize) {w' : encode.verify.Walk} {en' : encode.verify.Entries}
      {s' : Str} {s1' : String}, hi.val - fi.val = m →
      encode.verify.check_x86_entries_loop prog.atom_table prog.functions prog.exports prog.literals
        prog.on_load prog.records out prims w hi exp en si true s s1 fi = ok (w', en', true, s', s1') →
      ∀ j : Std.Usize, fi.val ≤ j.val → j.val < hi.val → ∃ w0 en0 si0 w1 si1 en1,
        encode.verify.x86_entry prog out prims w0 j (alloc.vec.Vec.deref exp) si0 en0 =
          ok (.Ok (), w1, si1, en1) := by
  have hmax := usize_max_ge
  intro m
  induction m with
  | zero =>
    intro w en si s s1 fi w' en' s' s1' hm h j h1 h2
    omega
  | succ m ih =>
    intro w en si s s1 fi w' en' s' s1' hm h j h1 h2
    have hlt : fi < hi := by show fi.val < hi.val; omega
    obtain ⟨fi1, hfi1, vfi1⟩ := uadd_ok fi 1#usize (by simp; scalar_tac)
    unfold encode.verify.check_x86_entries_loop at h
    rw [loop] at h
    obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.check_x86_entries_loop.body, hlt, ite_true] at hc
    obtain ⟨⟨r, w1, si1, en1⟩, hr, hc⟩ := (bind_eq_ok _ _ _).mp hc
    try dsimp only at hc
    obtain ⟨⟨ro, s3, s4⟩, hro, hc⟩ := (bind_eq_ok _ _ _).mp hc
    have hc' : c = cont (w1, en1, si1, ro, s3, s4, fi1) := by
      simp [hfi1] at hc; first | exact hc.symm | exact hc
    subst hc'
    dsimp only at h
    cases r with
    | Err e =>
      simp only at hro
      cases Result.ok_injective hro
      have := cxe_loop_false prog out prims hi exp _ _ _ _ _ _ fi1 rfl (by
        unfold encode.verify.check_x86_entries_loop; exact h)
      simp at this
    | Ok u =>
      simp only at hro
      have e := Result.ok_injective hro
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      rcases Nat.lt_or_ge fi.val j.val with hj | hj
      · exact ih w1 en1 si1 s s1 fi1 (by simp at vfi1; omega) (by
          unfold encode.verify.check_x86_entries_loop; exact h) j (by simp at vfi1; omega) h2
      · have : j = fi := UScalar.eq_of_val_eq (by omega)
        subst this
        cases u
        exact ⟨_, _, _, _, _, _, hr⟩

/-- **`check_x86_entries`**: accepting, `x86_entry` accepted every function `lo .. hi`. -/
theorem check_x86_entries_spec {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {lo hi : Std.Usize}
    {en : encode.verify.Entries}
    (h : encode.verify.check_x86_entries prog out prims w lo hi = ok (.Ok en, w')) :
    ∃ exp : alloc.vec.Vec Std.U32,
      encode.export_index (alloc.vec.Vec.len prog.functions) (alloc.vec.Vec.deref prog.exports) =
        ok exp ∧
      ∀ j : Std.Usize, lo.val ≤ j.val → j.val < hi.val → ∃ w0 en0 si0 w1 si1 en1,
        encode.verify.x86_entry prog out prims w0 j (alloc.vec.Vec.deref exp) si0 en0 =
          ok (.Ok (), w1, si1, en1) := by
  unfold encode.verify.check_x86_entries at h
  obtain ⟨exp, hexp, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨w1, en1, ro, s1, s2⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  cases ro with
  | false => simp at h
  | true =>
  exact ⟨exp, hexp, cxe_loop_spec prog out prims hi exp _ _ _ _ _ _ lo rfl hl⟩

open VerifyStepAddr VerifyCursorX86 in
/-- **`funcEntry`** (x86-64, narrow build): when `verify_encoded_layout` accepts, every function
with an x-entry and at most 6 parameters has at `xentry` its argument loads, then `jmp rel32`
reaching the function's text offset. -/
theorem layout_funcEntry {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit) (htext : out.text.val.length ≤ U32.max) :
    ∀ (i : Nat) (f : mach.PhysMachFunction) (cf : encode.CompiledFunc),
      prog.functions.val[i]? = some f → out.funcs.val[i]? = some cf → cf.xentry ≠ 0#u32 →
      f.nparams.val ≤ 6 →
      ∃ (bss : Nat → List Std.U8) (de : BitVec 32),
        (∀ k < f.nparams.val, XEntryLoad k (bss k)) ∧
        X86BytesAt out.text.val cf.xentry.val
          ((List.range f.nparams.val).flatMap bss ++ jmp32Bytes de) ∧
        x86Target (cf.xentry.val + ((List.range f.nparams.val).flatMap bss).length) 5 de =
          some cf.text_offset.val := by
  intro i f cf hf hcf hxe hn
  have hnfn := layout_fn_count h
  have hi : i < prog.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  obtain ⟨fi, rfl⟩ := fn_usize hi
  have h0 := h
  unfold encode.verify.verify_encoded_layout at h0
  obtain ⟨all, _, ⟨val, chunks, t0, hwc, -, -, -⟩, -⟩ :=
    layout_loop_ok prog out wit _ 0#usize _ rfl (by simp [alloc.vec.Vec.with_capacity]) h0
  obtain ⟨Ws, Cs, lbs, sbs, -, -, -, -, -, ⟨wEnd, w1, r, -, -, hent, -⟩, -⟩ :=
    walk_chunk_cursor ht rfl hw.out_none hwc
  obtain ⟨exp, -, hx⟩ := check_x86_entries_spec hent
  obtain ⟨w0, en0, si0, w2, si2, en2, hxe'⟩ := hx fi (Nat.zero_le _) (by simpa using hi)
  exact x86_entry_stub hxe' hf hcf hxe hn (by omega) htext

end BeamcProofs.Sim.VerifyLocalX86
