/-
Workflow E, E3-In (x86-64), clause 5: the walk's code marks. A byte of `cov` marked code
(`≥ COV_CODE`) stays marked along every walk function `x86_step` and `check_x86_entries` reach
(`cover` only raises a byte's kind, a step's byte is written `COV_CODE`), and
`check_reloc_cover` accepts only when no relocation's window holds a code byte.
-/
import BeamcProofs.Sim.MachToIsa.VerifyBranchKeep
import BeamcProofs.Sim.MachToIsa.VerifyEnvField
import BeamcProofs.Sim.MachToIsa.VerifyLocalX86
import BeamcProofs.Sim.MachToIsa.ExternReloc

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyLocalX86

open beamc_core BeamcCore.Mach BeamcCore.Verify

/-- A relocation's patch window. -/
def relocWidth (r : encode.Relocation) : Nat := BeamcProofs.Sim.relocWidth r.kind

/-- No relocation's window holds byte `p`. -/
def NoRelocAt (relocs : List encode.Relocation) (p : Nat) : Prop :=
  ∀ rr ∈ relocs, ¬ (rr.offset.val ≤ p ∧ p < rr.offset.val + relocWidth rr)

/-- The opcode bytes of a local branch of `n` bytes (before its displacement): `jmp rel8`,
`jcc rel8`, `jmp rel32` have one, `jcc rel32` two. -/
def x86BranchOpcLen (n : Nat) : Nat := if n ≤ 3 then n - 1 else n - 4

end BeamcProofs.Sim.VerifyLocalX86

namespace BeamcProofs.Sim.VerifyCodeKeep

open beamc_core BeamcProofs
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyBranchKeep

/-! ## Code marks -/

theorem vimut {α} {v : alloc.vec.Vec α} {i : Std.Usize} {p : α × (α → alloc.vec.Vec α)}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok p) :
    ∃ hi : i.val < v.val.length, p.1 = v.val[i.val] ∧ ∀ y, (p.2 y).val = v.val.set i.val y := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨x, hx, h⟩ := (bind_eq_ok _ _ _).mp h
  have hx' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
    rw [alloc.vec.Vec.index_slice_index]; exact hx
  obtain ⟨hi, rfl⟩ := vidx_ok _ _ _ hx'
  cases Result.ok_injective h
  exact ⟨hi, rfl, fun y => by simp⟩


/-- Byte `j` of `cov` is marked code. -/
def Code (cov : alloc.vec.Vec Std.U8) (j : Nat) : Prop := 2 ≤ (cov.val.getD j 0#u8).val

/-- `b` has `a`'s length and keeps every code mark of `a` (stated `b ⊒ a`, the direction of the
keep lemmas). -/
def CK (b a : alloc.vec.Vec Std.U8) : Prop :=
  b.val.length = a.val.length ∧ ∀ j, Code a j → Code b j

@[refl] theorem CK.refl (a : alloc.vec.Vec Std.U8) : CK a a := ⟨rfl, fun _ h => h⟩

theorem CK.trans {a b c : alloc.vec.Vec Std.U8} (h1 : CK c b) (h2 : CK b a) : CK c a :=
  ⟨h1.1.trans h2.1, fun j h => h1.2 j (h2.2 j h)⟩

theorem code_lt {cov : alloc.vec.Vec Std.U8} {j : Nat} (h : Code cov j) : j < cov.val.length := by
  by_contra hc
  unfold Code at h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h
  simp at h

theorem getD_set_ne {l : List Std.U8} {i j : Nat} {y : Std.U8} (h : i ≠ j) :
    (l.set i y).getD j 0#u8 = l.getD j 0#u8 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

theorem getD_set_eq {l : List Std.U8} {i : Nat} {y : Std.U8} (h : i < l.length) :
    (l.set i y).getD i 0#u8 = y := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self h]

/-- Writing a byte `≥ 2` keeps every code mark and marks it. -/
theorem ck_set {v v' : alloc.vec.Vec Std.U8} {i : Nat} {y : Std.U8} (hy : 2 ≤ y.val)
    (hi : i < v.val.length) (h : v'.val = v.val.set i y) : CK v' v ∧ Code v' i := by
  refine ⟨⟨by rw [h]; simp, fun j hj => ?_⟩, ?_⟩
  · unfold Code at hj ⊢
    rw [h]
    by_cases hij : i = j
    · subst hij; rw [getD_set_eq hi]; exact hy
    · rw [getD_set_ne hij]; exact hj
  · unfold Code; rw [h, getD_set_eq hi]; exact hy

theorem cov_two : encode.verify.COV_CODE.val = 2 := by
  simp [encode.verify.COV_CODE]

/-! ## `cover` -/

/-- `cover`'s loop only raises bytes, to `v`, on `[i, end)`. -/
theorem cover_loop_spec (v : Std.U8) («end» : Std.Usize) :
    ∀ (c : alloc.vec.Vec Std.U8) (i : Std.Usize) (r : alloc.vec.Vec Std.U8),
      encode.verify.cover_loop c v i «end» = ok r →
      r.val.length = c.val.length ∧
      (∀ j, (c.val.getD j 0#u8).val ≤ (r.val.getD j 0#u8).val) ∧
      (∀ j, i.val ≤ j → j < «end».val → «end».val ≤ c.val.length → v.val ≤ (r.val.getD j 0#u8).val) := by
  intro c i r h
  unfold encode.verify.cover_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x => x.1.val.length = c.val.length ∧
      (∀ j, (c.val.getD j 0#u8).val ≤ (x.1.val.getD j 0#u8).val) ∧
      (∀ j, i.val ≤ j → j < x.2.val → «end».val ≤ c.val.length → v.val ≤ (x.1.val.getD j 0#u8).val) ∧
      i.val ≤ x.2.val)
    (fun r => r.val.length = c.val.length ∧
      (∀ j, (c.val.getD j 0#u8).val ≤ (r.val.getD j 0#u8).val) ∧
      (∀ j, i.val ≤ j → j < «end».val → «end».val ≤ c.val.length → v.val ≤ (r.val.getD j 0#u8).val))
    ?_ ?_ _ _ ⟨rfl, fun _ => le_rfl, fun j h1 h2 _ => absurd h2 (by dsimp only; omega), le_rfl⟩ h
  · rintro ⟨x, k⟩ ⟨y, k'⟩ ⟨hl, hm, hs, hik⟩ hb
    try dsimp only at *
    unfold encode.verify.cover_loop.body at hb
    split at hb
    swap
    · simp at hb
    rename_i hk
    obtain ⟨i1, hi1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨hix, rfl⟩ := vidx_ok _ _ _ hi1
    obtain ⟨y', hy', hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨k1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have vk1 := BeamcProofs.Sim.VerifyX86.uadd_val hk1
    simp only [ok.injEq, cont.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hkx : (x.val.getD k.val 0#u8) = x.val[k.val] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hix]
    split at hy'
    · rename_i hlt
      obtain ⟨_, hp, hy'⟩ := (bind_eq_ok _ _ _).mp hy'
      obtain ⟨hix', -, hset⟩ := vimut hp
      cases Result.ok_injective hy'
      have hset' := hset v
      refine ⟨by rw [hset']; simp [hl], fun j => ?_, fun j h1 h2 h3 => ?_, by simp at vk1 ⊢; omega⟩
      · rw [hset']
        by_cases hkj : k.val = j
        · subst hkj; rw [getD_set_eq hix]
          have := hm k.val; rw [hkx] at this
          have : x.val[k.val].val < v.val := hlt
          omega
        · rw [getD_set_ne hkj]; exact hm j
      · rw [hset']
        by_cases hkj : k.val = j
        · subst hkj; rw [getD_set_eq hix]
        · rw [getD_set_ne hkj]; exact hs j h1 (by simp at vk1; omega) h3
    · rename_i hge
      cases Result.ok_injective hy'
      refine ⟨hl, hm, fun j h1 h2 h3 => ?_, by simp at vk1 ⊢; omega⟩
      by_cases hkj : k.val = j
      · subst hkj; rw [hkx]
        have : ¬ x.val[k.val].val < v.val := hge
        omega
      · exact hs j h1 (by simp at vk1; omega) h3
  · rintro ⟨x, k⟩ y ⟨hl, hm, hs, hik⟩ hb
    try dsimp only at *
    unfold encode.verify.cover_loop.body at hb
    split at hb
    · obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      simp at hb
    · rename_i hk
      simp only [ok.injEq, done.injEq] at hb
      subst hb
      refine ⟨hl, hm, fun j h1 h2 h3 => hs j h1 (by
        have : ¬ k.val < «end».val := hk
        omega) h3⟩

/-- `cover` keeps every code mark. -/
theorem kc_cover {prog out prims w s l v res}
    (h : encode.verify.cover prog out prims w s l v = ok res) : CK res.2.cov w.cov := by
  unfold encode.verify.cover at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h; exact CK.refl _
  · obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    obtain ⟨hl, hm, -⟩ := cover_loop_spec _ _ _ _ _ hc
    exact ⟨hl, fun j hj => le_trans hj (hm j)⟩

/-- An accepted `cover` raises `[s, s + l)` to at least `v`. -/
theorem cover_sets {prog out prims w s l v w'}
    (h : encode.verify.cover prog out prims w s l v = ok (true, w')) :
    ∀ j, s.val ≤ j → j < s.val + l.val → v.val ≤ (w'.cov.val.getD j 0#u8).val := by
  unfold encode.verify.cover at h
  simp only [lift, bind_ok] at h
  obtain ⟨e, he, h⟩ := (bind_eq_ok _ _ _).mp h
  have ve := BeamcProofs.Sim.VerifyX86.uadd_val he
  split at h
  · simp at h
  · rename_i hle
    obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    obtain ⟨-, -, hs⟩ := cover_loop_spec _ _ _ _ _ hc
    intro j h1 h2
    have hle' : e.val ≤ w.cov.val.length := by
      have : ¬ (alloc.vec.Vec.len w.cov).val < e.val := hle
      simp at this; omega
    have hc1 : (UScalar.cast .Usize s).val = s.val := BeamcProofs.Ssa.cast_usize s
    have hc2 : (UScalar.cast .Usize l).val = l.val := BeamcProofs.Ssa.cast_usize l
    rw [hc1, hc2] at ve
    exact hs j (by rw [hc1]; exact h1) (by omega) hle'

/-! ## Every walk function keeps the code marks -/

set_option maxHeartbeats 100000

theorem kc_check_ret {prog out prims w pc res}
    (h : encode.verify.check_ret prog out prims w pc = ok res) :
    CK res.2.cov w.cov := by
  unfold encode.verify.check_ret at h
  vbk_bnd
  vbk_spl
  · vbk_bnd; vbk_bnd
    vbk_spl
    · vbk_bndx x hx
      vbk_kfin kc_cover hx
    · vbk_efin
  · vbk_efin

theorem kc_field_table {prog out prims w fi pc field res}
    (h : encode.verify.field_table prog out prims w fi pc field = ok res) :
    CK res.2.cov w.cov := by
  unfold encode.verify.field_table at h
  iterate 5 vbk_bnd
  vbk_rfin



theorem kc_claim_reloc {prog out prims w pos sym kind addend zf res}
    (h : encode.verify.claim_reloc prog out prims w pos sym kind addend zf = ok res) :
    CK res.2.cov w.cov := by
  unfold encode.verify.claim_reloc at h
  vbk_bnd
  vbk_spl
  · vbk_efin
  · vbk_bnd
    vbk_spl
    · vbk_efin
    · vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_rfin
      · vbk_efin

theorem kc_check_prim {prog out prims w fi loc id res}
    (h : encode.verify.check_prim prog out prims w fi loc id = ok res) :
    CK res.2.cov w.cov := by
  unfold encode.verify.check_prim at h
  vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_spl
  · vbk_efin
  vbk_spl
  · vbk_efin
  repeat vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_spl
  · vbk_efin
  vbk_spl
  · vbk_efin
  repeat vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_bnd
  vbk_spl
  · repeat vbk_bnd
    vbk_rfin
  · vbk_efin

theorem kc_stub_mark {w t sym addend res}
    (h : encode.verify.stub_mark w t sym addend = ok res) :
    CK res.cov w.cov := by
  unfold encode.verify.stub_mark at h
  vbk_bnd; vbk_bnd
  vbk_spl
  · repeat vbk_bnd
    vbk_rfin
  · repeat vbk_bnd
    vbk_rfin

theorem kc_claim_stub_relocs_loop {prog out prims w t relocs zf ok1 r res}
    (h : encode.verify.claim_stub_relocs_loop prog out prims w t relocs zf ok1 r = ok res) :
    CK res.1.cov w.cov := by
  unfold encode.verify.claim_stub_relocs_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => CK x.1.cov w.cov)
    (fun r => CK r.1.cov w.cov) ?_ ?_ _ _ (CK.refl _) h
  all_goals
    intro x y hx h
    change encode.verify.claim_stub_relocs_loop.body _ _ _ _ _ _ _ _ _ = _ at h
    unfold encode.verify.claim_stub_relocs_loop.body at h
    vbk_spl
    · vbk_bnd; vbk_bnd
      vbk_bndx c hc
      vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
      vbk_lleaf ((kc_cover hc).trans hx)
    · vbk_lleaf hx

theorem kc_claim_stub_relocs {prog out prims w t relocs zf res}
    (h : encode.verify.claim_stub_relocs prog out prims w t relocs zf = ok res) :
    CK res.2.cov w.cov := by
  unfold encode.verify.claim_stub_relocs at h
  vbk_bndx x hx
  vbk_spl
  · vbk_kfin (kc_claim_stub_relocs_loop hx)
  · vbk_bnd; vbk_kfin (kc_claim_stub_relocs_loop hx)

theorem kc_cover_stub_code {prog out prims w t n relocs res}
    (h : encode.verify.cover_stub_code prog out prims w t n relocs = ok res) : CK res.cov w.cov := by
  unfold encode.verify.cover_stub_code encode.verify.cover_stub_code_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => CK x.1.cov w.cov) (fun r => CK r.cov w.cov)
    ?_ ?_ _ _ (CK.refl _) h
  · rintro ⟨x, k⟩ ⟨x', k'⟩ hx hb
    try dsimp only at *
    change encode.verify.cover_stub_code_loop.body _ _ _ _ _ _ _ _ = _ at hb
    unfold encode.verify.cover_stub_code_loop.body at hb
    split at hb
    swap
    · simp at hb
    simp only [lift, bind_ok] at hb
    obtain ⟨b, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨x1, hx1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨k1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    simp only [ok.injEq, cont.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    split at hx1
    · cases Result.ok_injective hx1; exact hx
    · obtain ⟨_, _, hx1⟩ := (bind_eq_ok _ _ _).mp hx1
      obtain ⟨⟨_, wc⟩, hc, hx1⟩ := (bind_eq_ok _ _ _).mp hx1
      cases Result.ok_injective hx1
      exact (kc_cover hc).trans hx
  · rintro ⟨x, k⟩ y hx hb
    try dsimp only at *
    change encode.verify.cover_stub_code_loop.body _ _ _ _ _ _ _ _ = _ at hb
    unfold encode.verify.cover_stub_code_loop.body at hb
    split at hb
    · simp only [lift, bind_ok] at hb
      have h := hb
      clear hb
      repeat vbk_bnd
      cases Result.ok_injective h
    · simp only [ok.injEq, done.injEq] at hb
      subst hb; exact hx

theorem kc_check_x86_stub {prog out prims w t want relocs res}
    (h : encode.verify.check_x86_stub prog out prims w t want relocs = ok res) :
    CK res.2.cov w.cov := by
  unfold encode.verify.check_x86_stub at h
  vbk_spl
  · vbk_efin
  vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_bnd
    vbk_bndx x hx
    vbk_bndx y hy
    vbk_bnd
    vbk_spl
    · repeat vbk_bnd
      vbk_kfin ((kc_claim_stub_relocs hy).trans (kc_cover_stub_code hx))
    · vbk_bnd; vbk_kfin ((kc_claim_stub_relocs hy).trans (kc_cover_stub_code hx))
  · vbk_efin

theorem kc_field_func {prog out prims w fi pc field res}
    (h : encode.verify.field_func prog out prims w fi pc field = ok res) :
    CK res.2.cov w.cov := by
  unfold encode.verify.field_func at h
  vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_bnd; exact kc_claim_reloc h
  · vbk_bnd
    vbk_spl
    · vbk_efin
    vbk_bnd; vbk_bnd; vbk_bnd
    vbk_spl
    · vbk_efin
    vbk_bnd
    vbk_spl
    · vbk_efin
    · vbk_bndx y hy
      vbk_kfin (kc_cover hy)

theorem kc_field_prim {prog out prims w fi pc field res}
    (h : encode.verify.field_prim prog out prims w fi pc field = ok res) :
    CK res.2.cov w.cov := by
  unfold encode.verify.field_prim at h
  vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_efin
  · vbk_bndx x hx
    have hkx := kc_check_prim hx
    vbk_bnd
    vbk_spl
    · vbk_bndx y hy
      vbk_kfin ((kc_cover hy).trans hkx)
    · vbk_bnd; vbk_kfin hkx

theorem kc_field_reloc {prog out prims w fi pc field res}
    (h : encode.verify.field_reloc prog out prims w fi pc field = ok res) :
    CK res.2.cov w.cov := by
  unfold encode.verify.field_reloc at h
  vbk_spl
  · vbk_efin
  · vbk_bnd; vbk_bnd; exact kc_claim_reloc h
  all_goals vbk_efin

theorem kc_field_stub {prog out prims w fi pc field res}
    (h : encode.verify.field_stub prog out prims w fi pc field = ok res) :
    CK res.2.cov w.cov := by
  unfold encode.verify.field_stub at h
  vbk_spl
  · vbk_efin
  · vbk_efin
  · vbk_efin
  · vbk_efin
  · vbk_bnd; vbk_bnd
    vbk_spl
    · vbk_efin
    vbk_bnd
    vbk_spl
    · vbk_efin
    vbk_bnd; vbk_bnd
    vbk_spl
    · vbk_bnd; vbk_bnd
      vbk_spl
      · vbk_bndx x hx
        vbk_bnd
        vbk_spl
        · vbk_bndx y hy
          have k1 := kc_check_x86_stub hx
          have k2 := kc_stub_mark hy
          vbk_kfin (k2.trans k1)
        · have k1 := kc_check_x86_stub hx
          vbk_bnd; vbk_kfin k1
      · vbk_efin
    · vbk_spl
      · repeat vbk_bnd
        vbk_rfin
      · vbk_efin
  · vbk_efin

theorem kc_field_sym {prog out prims w fi pc field res}
    (h : encode.verify.field_sym prog out prims w fi pc field = ok res) :
    CK res.2.cov w.cov := by
  unfold encode.verify.field_sym at h
  vbk_bnd; vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_bnd
  vbk_spl
  · vbk_efin
  · vbk_bndx y hy
    vbk_kfin (kc_cover hy)

theorem kc_check_field {prog out prims w fi pc field res}
    (h : encode.verify.check_field prog out prims w fi pc field = ok res) :
    CK res.2.cov w.cov := by
  unfold encode.verify.check_field at h
  split at h
  next => exact kc_field_func h
  next => exact kc_field_reloc h
  next => exact kc_field_sym h
  next => exact kc_field_prim h
  next => exact kc_field_stub h
  next => exact kc_field_table h

set_option maxHeartbeats 800000 in
/-- **The byte loop of `check_bytes`** (`loop0`): it keeps every code mark, and accepting, it
marked code every byte outside the field windows from `p` on. -/
theorem cb_cov_loop0 {prog t v text v1 v2 v3 v4 i v5 v6 v7 v8 v9 v10 v11 v12 prims w pc
    v13 v14 n ok1 p res}
    (h : encode.verify.check_bytes_loop0 prog t v text v1 v2 v3 v4 i v5 v6 v7 v8 v9 v10 v11 v12 prims
      w pc v13 v14 n ok1 p = ok res) :
    CK res.1.cov w.cov ∧ (res.2 = true → ∀ q, p.val ≤ q → q < n.val →
      (∀ f ∈ v14.val, ¬ ((VerifyEnvField.fieldPos f).val ≤ q ∧ q < (VerifyEnvField.fieldPos f).val + 4)) →
      Code res.1.cov (pc.val + q)) := by
  unfold encode.verify.check_bytes_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x => CK x.1.cov w.cov ∧ p.val ≤ x.2.2.val ∧ (x.2.1 = true → ∀ q, p.val ≤ q → q < x.2.2.val →
      (∀ f ∈ v14.val, ¬ ((VerifyEnvField.fieldPos f).val ≤ q ∧ q < (VerifyEnvField.fieldPos f).val + 4)) →
      Code x.1.cov (pc.val + q)))
    (fun r => CK r.1.cov w.cov ∧ (r.2 = true → ∀ q, p.val ≤ q → q < n.val →
      (∀ f ∈ v14.val, ¬ ((VerifyEnvField.fieldPos f).val ≤ q ∧ q < (VerifyEnvField.fieldPos f).val + 4)) →
      Code r.1.cov (pc.val + q)))
    ?_ ?_ _ _ ⟨CK.refl _, le_rfl, fun _ q h1 h2 => absurd h2 (by dsimp only; omega)⟩ h
  · rintro ⟨x, a, k⟩ ⟨x', a', k'⟩ ⟨hx, hpk, hI⟩ hb
    try dsimp only at *
    change encode.verify.check_bytes_loop0.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at hb
    unfold encode.verify.check_bytes_loop0.body at hb
    split at hb
    swap
    · simp at hb
    rename_i hk
    split at hb
    swap
    · simp at hb
    rename_i ha
    obtain ⟨fw, hfw, hb⟩ := (bind_eq_ok _ _ _).mp hb
    rcases VerifyEnvField.field_at_spec hfw with ⟨rfl, -⟩ | ⟨rfl, f, hf, hpf⟩
    · simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, lift, bind_ok] at hb
      obtain ⟨i1, hi1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have vi1 := BeamcProofs.Sim.VerifyX86.uadd_val hi1
      obtain ⟨i3, hi3, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨i5, hi5, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨ok2, hok2, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨pm, hpm, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨p1, hp1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have vp1 := BeamcProofs.Sim.VerifyX86.uadd_val hp1
      obtain ⟨hil, -, hset⟩ := vimut hpm
      simp only [ok.injEq, cont.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl, rfl⟩ := hb
      have hidx : (UScalar.cast .Usize i1).val = pc.val + k.val := by
        rw [BeamcProofs.Ssa.cast_usize, vi1]
      rw [hidx] at hil
      obtain ⟨hck, hcode⟩ := ck_set (y := encode.verify.COV_CODE) (by rw [cov_two]) hil
        (by rw [hset, hidx])
      refine ⟨hck.trans hx, by simp at vp1; omega, fun ho q h1 h2 hq => ?_⟩
      have ha' : a = true := by
        split at hok2 <;> (cases Result.ok_injective hok2; first | simp at ho | exact ho)
      rcases Nat.lt_or_ge q k.val with hqk | hqk
      · exact hck.2 _ (hI ha' q h1 hqk hq)
      · have : q = k.val := by simp at vp1; omega
        subst this; exact hcode
    · simp only [show ((4#u32 : Std.U32) != 0#u32) = true by decide, ite_true] at hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨⟨b, wc⟩, hc, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨ok2, hok2, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨p1, hp1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have vp1 := BeamcProofs.Sim.VerifyX86.uadd_val hp1
      simp only [ok.injEq, cont.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl, rfl⟩ := hb
      have hck := kc_cover hc
      refine ⟨hck.trans hx, by simp at vp1; omega, fun ho q h1 h2 hq => ?_⟩
      have ha' : a = true := by
        split at hok2 <;> (cases Result.ok_injective hok2; first | simp at ho | exact ho)
      rcases Nat.lt_or_ge q k.val with hqk | hqk
      · exact hck.2 _ (hI ha' q h1 hqk hq)
      · exact absurd ⟨by rw [hpf]; omega, by rw [hpf]; simp at vp1; omega⟩
          (hq f (by simpa [alloc.vec.Vec.deref] using hf))
  · rintro ⟨x, a, k⟩ y ⟨hx, hpk, hI⟩ hb
    try dsimp only at *
    change encode.verify.check_bytes_loop0.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at hb
    unfold encode.verify.check_bytes_loop0.body at hb
    split at hb
    · rename_i hk
      split at hb
      · simp only [lift, bind_ok] at hb
        have h := hb
        clear hb
        repeat' (first | vbk_bnd | vbk_spl)
        all_goals cases Result.ok_injective h
      · simp only [ok.injEq, done.injEq] at hb
        subst hb
        rename_i ha
        exact ⟨hx, fun ho => absurd ho (by simpa using ha)⟩
    · rename_i hk
      simp only [ok.injEq, done.injEq] at hb
      subst hb
      exact ⟨hx, fun ho q h1 h2 hq => hI ho q h1 (by have : ¬ k.val < n.val := hk; omega) hq⟩

theorem kc_check_bytes_loop0 {prog t v text v1 v2 v3 v4 i v5 v6 v7 v8 v9 v10 v11 v12 prims w pc
    v13 v14 n ok1 p res}
    (h : encode.verify.check_bytes_loop0 prog t v text v1 v2 v3 v4 i v5 v6 v7 v8 v9 v10 v11 v12 prims
      w pc v13 v14 n ok1 p = ok res) :
    CK res.1.cov w.cov := (cb_cov_loop0 h).1

set_option maxHeartbeats 800000 in
/-- **The byte loop of `check_bytes`** (`loop2`): it keeps every code mark, and accepting, it
marked code every byte outside the field windows from `p` on. -/
theorem cb_cov_loop2 {prog t v text v1 v2 v3 v4 i v5 v6 v7 v8 v9 v10 v11 v12 prims w pc
    v13 v14 n ok1 p res}
    (h : encode.verify.check_bytes_loop2 prog t v text v1 v2 v3 v4 i v5 v6 v7 v8 v9 v10 v11 v12 prims
      w pc v13 v14 n ok1 p = ok res) :
    CK res.1.cov w.cov ∧ (res.2 = true → ∀ q, p.val ≤ q → q < n.val →
      (∀ f ∈ v14.val, ¬ ((VerifyEnvField.fieldPos f).val ≤ q ∧ q < (VerifyEnvField.fieldPos f).val + 4)) →
      Code res.1.cov (pc.val + q)) := by
  unfold encode.verify.check_bytes_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x => CK x.1.cov w.cov ∧ p.val ≤ x.2.2.val ∧ (x.2.1 = true → ∀ q, p.val ≤ q → q < x.2.2.val →
      (∀ f ∈ v14.val, ¬ ((VerifyEnvField.fieldPos f).val ≤ q ∧ q < (VerifyEnvField.fieldPos f).val + 4)) →
      Code x.1.cov (pc.val + q)))
    (fun r => CK r.1.cov w.cov ∧ (r.2 = true → ∀ q, p.val ≤ q → q < n.val →
      (∀ f ∈ v14.val, ¬ ((VerifyEnvField.fieldPos f).val ≤ q ∧ q < (VerifyEnvField.fieldPos f).val + 4)) →
      Code r.1.cov (pc.val + q)))
    ?_ ?_ _ _ ⟨CK.refl _, le_rfl, fun _ q h1 h2 => absurd h2 (by dsimp only; omega)⟩ h
  · rintro ⟨x, a, k⟩ ⟨x', a', k'⟩ ⟨hx, hpk, hI⟩ hb
    try dsimp only at *
    change encode.verify.check_bytes_loop2.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at hb
    unfold encode.verify.check_bytes_loop2.body at hb
    split at hb
    swap
    · simp at hb
    rename_i hk
    split at hb
    swap
    · simp at hb
    rename_i ha
    obtain ⟨fw, hfw, hb⟩ := (bind_eq_ok _ _ _).mp hb
    rcases VerifyEnvField.field_at_spec hfw with ⟨rfl, -⟩ | ⟨rfl, f, hf, hpf⟩
    · simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, lift, bind_ok] at hb
      obtain ⟨i1, hi1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have vi1 := BeamcProofs.Sim.VerifyX86.uadd_val hi1
      obtain ⟨i3, hi3, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨i5, hi5, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨ok2, hok2, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨pm, hpm, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨p1, hp1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have vp1 := BeamcProofs.Sim.VerifyX86.uadd_val hp1
      obtain ⟨hil, -, hset⟩ := vimut hpm
      simp only [ok.injEq, cont.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl, rfl⟩ := hb
      have hidx : (UScalar.cast .Usize i1).val = pc.val + k.val := by
        rw [BeamcProofs.Ssa.cast_usize, vi1]
      rw [hidx] at hil
      obtain ⟨hck, hcode⟩ := ck_set (y := encode.verify.COV_CODE) (by rw [cov_two]) hil
        (by rw [hset, hidx])
      refine ⟨hck.trans hx, by simp at vp1; omega, fun ho q h1 h2 hq => ?_⟩
      have ha' : a = true := by
        split at hok2 <;> (cases Result.ok_injective hok2; first | simp at ho | exact ho)
      rcases Nat.lt_or_ge q k.val with hqk | hqk
      · exact hck.2 _ (hI ha' q h1 hqk hq)
      · have : q = k.val := by simp at vp1; omega
        subst this; exact hcode
    · simp only [show ((4#u32 : Std.U32) != 0#u32) = true by decide, ite_true] at hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨⟨b, wc⟩, hc, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨ok2, hok2, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨p1, hp1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have vp1 := BeamcProofs.Sim.VerifyX86.uadd_val hp1
      simp only [ok.injEq, cont.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl, rfl⟩ := hb
      have hck := kc_cover hc
      refine ⟨hck.trans hx, by simp at vp1; omega, fun ho q h1 h2 hq => ?_⟩
      have ha' : a = true := by
        split at hok2 <;> (cases Result.ok_injective hok2; first | simp at ho | exact ho)
      rcases Nat.lt_or_ge q k.val with hqk | hqk
      · exact hck.2 _ (hI ha' q h1 hqk hq)
      · exact absurd ⟨by rw [hpf]; omega, by rw [hpf]; simp at vp1; omega⟩
          (hq f (by simpa [alloc.vec.Vec.deref] using hf))
  · rintro ⟨x, a, k⟩ y ⟨hx, hpk, hI⟩ hb
    try dsimp only at *
    change encode.verify.check_bytes_loop2.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at hb
    unfold encode.verify.check_bytes_loop2.body at hb
    split at hb
    · rename_i hk
      split at hb
      · simp only [lift, bind_ok] at hb
        have h := hb
        clear hb
        repeat' (first | vbk_bnd | vbk_spl)
        all_goals cases Result.ok_injective h
      · simp only [ok.injEq, done.injEq] at hb
        subst hb
        rename_i ha
        exact ⟨hx, fun ho => absurd ho (by simpa using ha)⟩
    · rename_i hk
      simp only [ok.injEq, done.injEq] at hb
      subst hb
      exact ⟨hx, fun ho q h1 h2 hq => hI ho q h1 (by have : ¬ k.val < n.val := hk; omega) hq⟩

theorem kc_check_bytes_loop2 {prog t v text v1 v2 v3 v4 i v5 v6 v7 v8 v9 v10 v11 v12 prims w pc
    v13 v14 n ok1 p res}
    (h : encode.verify.check_bytes_loop2 prog t v text v1 v2 v3 v4 i v5 v6 v7 v8 v9 v10 v11 v12 prims
      w pc v13 v14 n ok1 p = ok res) :
    CK res.1.cov w.cov := (cb_cov_loop2 h).1

theorem kc_check_bytes_loop1 {prog t v v1 v2 v3 v4 v5 i v6 v7 v8 v9 v10 v11 v12 v13 prims w fi pc
    v14 run_ok s s1 k res}
    (h : encode.verify.check_bytes_loop1 prog t v v1 v2 v3 v4 v5 i v6 v7 v8 v9 v10 v11 v12 v13 prims
      w fi pc v14 run_ok s s1 k = ok res) :
    CK res.1.cov w.cov := by
  unfold encode.verify.check_bytes_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => CK x.1.cov w.cov)
    (fun r => CK r.1.cov w.cov) ?_ ?_ _ _ (CK.refl _) h
  all_goals
    intro x y hx h
    change encode.verify.check_bytes_loop1.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at h
    unfold encode.verify.check_bytes_loop1.body at h
    vbk_spl
    · vbk_spl
      · vbk_bnd
        vbk_bndx c hc
        vbk_bnd; vbk_bnd
        vbk_lleaf ((kc_check_field hc).trans hx)
      · vbk_lleaf hx
    · vbk_lleaf hx

theorem kc_check_bytes_loop3 {prog t v v1 v2 v3 v4 v5 i v6 v7 v8 v9 v10 v11 v12 v13 prims w fi pc
    v14 run_ok s s1 k res}
    (h : encode.verify.check_bytes_loop3 prog t v v1 v2 v3 v4 v5 i v6 v7 v8 v9 v10 v11 v12 v13 prims
      w fi pc v14 run_ok s s1 k = ok res) :
    CK res.1.cov w.cov := by
  unfold encode.verify.check_bytes_loop3 at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => CK x.1.cov w.cov)
    (fun r => CK r.1.cov w.cov) ?_ ?_ _ _ (CK.refl _) h
  all_goals
    intro x y hx h
    change encode.verify.check_bytes_loop3.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at h
    unfold encode.verify.check_bytes_loop3.body at h
    vbk_spl
    · vbk_spl
      · vbk_bnd
        vbk_bndx c hc
        vbk_bnd; vbk_bnd
        vbk_lleaf ((kc_check_field hc).trans hx)
      · vbk_lleaf hx
    · vbk_lleaf hx

theorem kc_check_bytes {prog out prims w fi pc ex res}
    (h : encode.verify.check_bytes prog out prims w fi pc ex = ok res) :
    CK res.2.cov w.cov := by
  unfold encode.verify.check_bytes at h
  vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_bnd
  vbk_bnd
  vbk_spl
  · vbk_bnd
    vbk_spl
    · repeat vbk_bnd
      vbk_spl
      · vbk_efin
      · vbk_bndx c hc
        vbk_kfin (kc_cover hc)
    · vbk_bndx x hx
      vbk_spl
      · vbk_bnd
        vbk_bndx y hy
        vbk_spl
        · vbk_kfin ((kc_check_bytes_loop1 hy).trans (kc_check_bytes_loop0 hx))
        · vbk_kfin ((kc_check_bytes_loop1 hy).trans (kc_check_bytes_loop0 hx))
      · vbk_bnd; vbk_kfin (kc_check_bytes_loop0 hx)
  · vbk_bndx x hx
    vbk_spl
    · vbk_bnd
      vbk_bndx y hy
      vbk_spl
      · vbk_kfin ((kc_check_bytes_loop3 hy).trans (kc_check_bytes_loop2 hx))
      · vbk_kfin ((kc_check_bytes_loop3 hy).trans (kc_check_bytes_loop2 hx))
    · vbk_bnd; vbk_kfin (kc_check_bytes_loop2 hx)

theorem kc_x86_straight_len {prog out prims w fi s pc outlined ex res}
    (h : encode.verify.x86_straight_len prog out prims w fi s pc outlined ex = ok res) :
    CK res.2.cov w.cov := by
  unfold encode.verify.x86_straight_len at h
  iterate 6 vbk_bnd
  have k := kc_check_bytes h
  exact k

theorem kc_x86_place {prog out prims w s c res}
    (h : encode.verify.x86_place prog out prims w s c = ok res) :
    CK res.2.1.cov w.cov := by
  unfold encode.verify.x86_place at h
  have r0 : CK w.cov w.cov := CK.refl _
  vbk_spl
  · vbk_spl
    · vbk_bndx x hx
      have k := kc_check_ret hx
      vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_bnd; vbk_bnd
        vbk_spl
        · vbk_bnd; vbk_kfin k
        vbk_bnd; vbk_bnd
        vbk_spl
        · vbk_bnd; vbk_kfin k
        vbk_bnd; vbk_bnd
        vbk_spl
        · vbk_bnd; vbk_kfin k
        vbk_bnd
        vbk_spl
        · vbk_bnd; vbk_kfin k
        vbk_bndx c1 hc1
        vbk_bndx c2 hc2
        vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
        vbk_kfin ((kc_cover hc2).trans ((kc_cover hc1).trans k))
      · vbk_bnd; vbk_kfin k
    · vbk_bnd; vbk_bnd; vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_kfin r0
      vbk_bnd; vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_kfin r0
      vbk_bnd; vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_kfin r0
      vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_kfin r0
      vbk_bndx c1 hc1
      vbk_bndx c2 hc2
      vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
      vbk_kfin ((kc_cover hc2).trans ((kc_cover hc1).trans r0))
  vbk_spl
  · vbk_spl
    · vbk_bndx x hx
      have k := kc_check_ret hx
      vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_bnd; vbk_bnd
        vbk_spl
        · vbk_bnd; vbk_kfin k
        vbk_bnd; vbk_bnd
        vbk_spl
        · vbk_bnd; vbk_kfin k
        vbk_bnd; vbk_bnd
        vbk_spl
        · vbk_bnd; vbk_kfin k
        vbk_bnd
        vbk_spl
        · vbk_bnd; vbk_kfin k
        vbk_bndx c1 hc1
        vbk_bndx c2 hc2
        vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
        vbk_kfin ((kc_cover hc2).trans ((kc_cover hc1).trans k))
      · vbk_bnd; vbk_kfin k
    · vbk_bnd; vbk_bnd; vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_kfin r0
      vbk_bnd; vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_kfin r0
      vbk_bnd; vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_kfin r0
      vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_kfin r0
      vbk_bndx c1 hc1
      vbk_bndx c2 hc2
      vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
      vbk_kfin ((kc_cover hc2).trans ((kc_cover hc1).trans r0))
  vbk_spl
  · vbk_spl
    · vbk_bndx x hx
      have k := kc_check_ret hx
      vbk_bnd
      vbk_spl
      · vbk_kfin k
      · vbk_bnd; vbk_kfin k
    · repeat' (first | vbk_rfin | vbk_efin | vbk_spl)
  · repeat' (first | vbk_rfin | vbk_efin | vbk_spl)

theorem kc_check_entry_bytes_loop {prog t v v1 v2 v3 v4 v5 i v6 v7 v8 v9 v10 v11 v12 v13 prims w pc
    fixups ok1 fx res}
    (h : encode.verify.check_entry_bytes_loop prog t v v1 v2 v3 v4 v5 i v6 v7 v8 v9 v10 v11 v12 v13
      prims w pc fixups ok1 fx = ok res) :
    CK res.1.cov w.cov := by
  unfold encode.verify.check_entry_bytes_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => CK x.1.cov w.cov)
    (fun r => CK r.1.cov w.cov) ?_ ?_ _ _ (CK.refl _) h
  all_goals
    intro x y hx h
    change encode.verify.check_entry_bytes_loop.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at h
    unfold encode.verify.check_entry_bytes_loop.body at h
    vbk_spl
    · vbk_bnd; vbk_bnd; vbk_bnd
      vbk_bndx c hc
      vbk_bndx z hz
      have hz1 : CK z.1.cov c.2.cov := by
        clear h
        have h := hz
        clear hz
        vbk_spl
        · vbk_rfin
        · vbk_bnd; vbk_bnd; vbk_bnd
          vbk_spl
          · vbk_rfin
          · vbk_bnd; vbk_bnd; vbk_rfin
      vbk_bnd
      vbk_lleaf (hz1.trans ((kc_cover hc).trans hx))
    · vbk_lleaf hx

theorem kc_check_entry_bytes {prog out prims w pc bytes fixups res}
    (h : encode.verify.check_entry_bytes prog out prims w pc bytes fixups = ok res) :
    CK res.2.cov w.cov := by
  unfold encode.verify.check_entry_bytes at h
  vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_bnd
    vbk_bndx x hx
    vbk_bndx y hy
    have k := (kc_check_entry_bytes_loop hy).trans (kc_cover hx)
    vbk_spl
    · vbk_kfin k
    · vbk_bnd; vbk_kfin k
  · vbk_efin

theorem kc_x86_entry {prog out prims w fi exp si en res}
    (h : encode.verify.x86_entry prog out prims w fi exp si en = ok res) :
    CK res.2.1.cov w.cov := by
  unfold encode.verify.x86_entry at h
  vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_spl
    · vbk_bnd
      vbk_bndx x hx
      have k := kc_check_entry_bytes hx
      vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_bnd; vbk_kfin k
      · vbk_bnd; vbk_kfin k
    · vbk_rfin
  · vbk_spl
    · vbk_bnd; vbk_bnd
      vbk_spl
      · vbk_efin
      vbk_bnd; vbk_bnd
      vbk_bndx x hx
      have k := kc_check_entry_bytes hx
      vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_bnd
        vbk_spl
        · vbk_bnd
          vbk_bndx y hy
          have k2 := (kc_check_entry_bytes hy).trans k
          vbk_bnd
          vbk_spl
          · vbk_bnd; vbk_bnd; vbk_kfin k2
          · vbk_bnd; vbk_kfin k2
        · vbk_kfin k
      · vbk_bnd; vbk_kfin k
    · vbk_efin

theorem kc_check_x86_entries_loop {v v1 v2 v3 v4 v5 out prims w hi exp en si run_ok s s1 fi res}
    (h : encode.verify.check_x86_entries_loop v v1 v2 v3 v4 v5 out prims w hi exp en si run_ok s s1 fi
      = ok res) :
    CK res.1.cov w.cov := by
  unfold encode.verify.check_x86_entries_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => CK x.1.cov w.cov)
    (fun r => CK r.1.cov w.cov) ?_ ?_ _ _ (CK.refl _) h
  all_goals
    intro x y hx h
    change encode.verify.check_x86_entries_loop.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at h
    unfold encode.verify.check_x86_entries_loop.body at h
    vbk_spl
    · vbk_spl
      · vbk_bndx e he
        have k := (kc_x86_entry he).trans hx
        vbk_bnd; vbk_bnd
        vbk_lleaf k
      · vbk_lleaf hx
    · vbk_lleaf hx

theorem kc_check_x86_entries {prog out prims w lo hi res}
    (h : encode.verify.check_x86_entries prog out prims w lo hi = ok res) :
    CK res.2.cov w.cov := by
  unfold encode.verify.check_x86_entries at h
  vbk_bnd; vbk_bnd
  vbk_bndx x hx
  have k := kc_check_x86_entries_loop hx
  vbk_spl
  · vbk_kfin k
  · vbk_kfin k


theorem kc_check_xret {prog out prims w res}
    (h : encode.verify.check_xret prog out prims w false = ok res) : CK res.2.cov w.cov := by
  unfold encode.verify.check_xret at h
  vbk_bnd
  vbk_spl
  · vbk_efin
  simp only [Bool.false_eq_true, ite_false] at h
  vbk_bnd; vbk_bnd
  vbk_bndx x hx
  vbk_bnd
  vbk_spl
  · vbk_bnd; vbk_kfin (kc_check_entry_bytes hx)
  · vbk_bnd; vbk_kfin (kc_check_entry_bytes hx)

theorem kc_check_x86_branch {prog out prims w fi pc op res}
    (h : encode.verify.check_x86_branch prog out prims w fi pc op = ok res) : CK res.2.cov w.cov := by
  unfold encode.verify.check_x86_branch at h
  vbk_bnd
  vbk_spl
  · vbk_bnd; vbk_kfin (CK.refl _)
  vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_bnd; vbk_kfin (CK.refl _)
  vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_bnd; vbk_kfin (CK.refl _)
  vbk_bnd
  vbk_bndx c1 hc1
  vbk_bndx c2 hc2
  vbk_bndx w3 hw3
  have k3 : CK w3.cov c2.2.cov := by
    clear h
    have h := hw3
    clear hw3
    vbk_spl
    · repeat vbk_bnd
      vbk_rfin
    · vbk_rfin
  vbk_bnd; vbk_bnd
  vbk_bndx v hv
  vbk_okh
  simp only [Result.ok.injEq] at h
  subst h
  exact k3.trans ((kc_cover hc2).trans (kc_cover hc1))

theorem kc_x86_branch_len {prog out prims w fi s pc outlined res}
    (h : encode.verify.x86_branch_len prog out prims w fi s pc outlined = ok res) : CK res.2.cov w.cov := by
  unfold encode.verify.x86_branch_len at h
  vbk_spl
  · vbk_bnd; vbk_kfin (CK.refl _)
  vbk_spl
  · vbk_bnd; vbk_kfin (CK.refl _)
  iterate 7 vbk_bnd
  have k := kc_check_x86_branch h
  exact k

/-- **`x86_step` keeps every code mark.** -/
theorem kc_x86_step {prog out prims w o fi s c ex res}
    (h : encode.verify.x86_step prog out prims w o fi s c ex = ok res) : CK res.2.1.cov w.cov := by
  unfold encode.verify.x86_step at h
  vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_bnd; vbk_kfin (CK.refl _)
  vbk_bnd
  vbk_spl
  · vbk_bnd; vbk_kfin (CK.refl _)
  vbk_bnd; vbk_bnd
  vbk_bndx p hp
  have k1 := kc_x86_place hp
  vbk_bnd
  vbk_spl
  · vbk_bnd; vbk_bnd; vbk_bnd
    vbk_spl
    · vbk_bnd; vbk_bnd; vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
        vbk_spl
        · vbk_spl
          · vbk_bndx z hz
            have k2 := (kc_x86_branch_len hz).trans k1
            vbk_bnd
            vbk_spl
            · repeat vbk_bnd
              vbk_kfin k2
            · vbk_bnd; vbk_kfin k2
          · vbk_bnd; vbk_kfin k1
        · vbk_spl
          · vbk_bnd; vbk_kfin k1
          · vbk_bndx z hz
            have k2 := (kc_x86_straight_len hz).trans k1
            vbk_bnd
            vbk_spl
            · vbk_bnd; vbk_bnd
              vbk_spl
              · repeat vbk_bnd
                vbk_kfin k2
              · vbk_bnd; vbk_kfin k2
            · vbk_bnd; vbk_kfin k2
      · vbk_bnd; vbk_bnd; vbk_bnd
        vbk_spl
        · vbk_spl
          · vbk_bndx z hz
            have k2 := (kc_x86_branch_len hz).trans k1
            vbk_bnd
            vbk_spl
            · repeat vbk_bnd
              vbk_kfin k2
            · vbk_bnd; vbk_kfin k2
          · vbk_bnd; vbk_kfin k1
        · vbk_spl
          · vbk_bnd; vbk_kfin k1
          · vbk_bndx z hz
            have k2 := (kc_x86_straight_len hz).trans k1
            vbk_bnd
            vbk_spl
            · vbk_bnd; vbk_bnd
              vbk_spl
              · repeat vbk_bnd
                vbk_kfin k2
              · vbk_bnd; vbk_kfin k2
            · vbk_bnd; vbk_kfin k2
    · vbk_bnd; vbk_kfin k1
  · vbk_bnd; vbk_kfin k1




/-! ## Every walk function keeps `beamc_xret` and the primitive table's place (`wfix`) -/

open BeamcProofs.Sim.VerifyCursorX86 (wfix)

theorem kx_cover {prog out prims w s l v res}
    (h : encode.verify.cover prog out prims w s l v = ok res) :
    wfix res.2 = wfix w := by
  unfold encode.verify.cover at h
  iterate 4 vbk_bnd
  vbk_spl
  · vbk_rfin
  · vbk_bnd; vbk_rfin


theorem kx_check_ret {prog out prims w pc res}
    (h : encode.verify.check_ret prog out prims w pc = ok res) :
    wfix res.2 = wfix w := by
  unfold encode.verify.check_ret at h
  vbk_bnd
  vbk_spl
  · vbk_bnd; vbk_bnd
    vbk_spl
    · vbk_bndx x hx
      vbk_kfin kx_cover hx
    · vbk_efin
  · vbk_efin

theorem kx_field_table {prog out prims w fi pc field res}
    (h : encode.verify.field_table prog out prims w fi pc field = ok res) :
    wfix res.2 = wfix w := by
  unfold encode.verify.field_table at h
  iterate 5 vbk_bnd
  vbk_rfin



theorem kx_claim_reloc {prog out prims w pos sym kind addend zf res}
    (h : encode.verify.claim_reloc prog out prims w pos sym kind addend zf = ok res) :
    wfix res.2 = wfix w := by
  unfold encode.verify.claim_reloc at h
  vbk_bnd
  vbk_spl
  · vbk_efin
  · vbk_bnd
    vbk_spl
    · vbk_efin
    · vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_rfin
      · vbk_efin

theorem kx_check_prim {prog out prims w fi loc id res}
    (h : encode.verify.check_prim prog out prims w fi loc id = ok res) :
    wfix res.2 = wfix w := by
  unfold encode.verify.check_prim at h
  vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_spl
  · vbk_efin
  vbk_spl
  · vbk_efin
  repeat vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_spl
  · vbk_efin
  vbk_spl
  · vbk_efin
  repeat vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_bnd
  vbk_spl
  · repeat vbk_bnd
    vbk_rfin
  · vbk_efin

theorem kx_stub_mark {w t sym addend res}
    (h : encode.verify.stub_mark w t sym addend = ok res) :
    wfix res = wfix w := by
  unfold encode.verify.stub_mark at h
  vbk_bnd; vbk_bnd
  vbk_spl
  · repeat vbk_bnd
    vbk_rfin
  · repeat vbk_bnd
    vbk_rfin

theorem kx_claim_stub_relocs_loop {prog out prims w t relocs zf ok1 r res}
    (h : encode.verify.claim_stub_relocs_loop prog out prims w t relocs zf ok1 r = ok res) :
    wfix res.1 = wfix w := by
  unfold encode.verify.claim_stub_relocs_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => wfix x.1 = wfix w)
    (fun r => wfix r.1 = wfix w) ?_ ?_ _ _ (rfl) h
  all_goals
    intro x y hx h
    change encode.verify.claim_stub_relocs_loop.body _ _ _ _ _ _ _ _ _ = _ at h
    unfold encode.verify.claim_stub_relocs_loop.body at h
    vbk_spl
    · vbk_bnd; vbk_bnd
      vbk_bndx c hc
      vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
      vbk_lleaf ((kx_cover hc).trans hx)
    · vbk_lleaf hx

theorem kx_claim_stub_relocs {prog out prims w t relocs zf res}
    (h : encode.verify.claim_stub_relocs prog out prims w t relocs zf = ok res) :
    wfix res.2 = wfix w := by
  unfold encode.verify.claim_stub_relocs at h
  vbk_bndx x hx
  vbk_spl
  · vbk_kfin (kx_claim_stub_relocs_loop hx)
  · vbk_bnd; vbk_kfin (kx_claim_stub_relocs_loop hx)

theorem kx_cover_stub_code {prog out prims w t n relocs res}
    (h : encode.verify.cover_stub_code prog out prims w t n relocs = ok res) : wfix res = wfix w := by
  unfold encode.verify.cover_stub_code encode.verify.cover_stub_code_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => wfix x.1 = wfix w) (fun r => wfix r = wfix w)
    ?_ ?_ _ _ (rfl) h
  · rintro ⟨x, k⟩ ⟨x', k'⟩ hx hb
    try dsimp only at *
    change encode.verify.cover_stub_code_loop.body _ _ _ _ _ _ _ _ = _ at hb
    unfold encode.verify.cover_stub_code_loop.body at hb
    split at hb
    swap
    · simp at hb
    simp only [lift, bind_ok] at hb
    obtain ⟨b, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨x1, hx1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨k1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    simp only [ok.injEq, cont.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    split at hx1
    · cases Result.ok_injective hx1; exact hx
    · obtain ⟨_, _, hx1⟩ := (bind_eq_ok _ _ _).mp hx1
      obtain ⟨⟨_, wc⟩, hc, hx1⟩ := (bind_eq_ok _ _ _).mp hx1
      cases Result.ok_injective hx1
      exact (kx_cover hc).trans hx
  · rintro ⟨x, k⟩ y hx hb
    try dsimp only at *
    change encode.verify.cover_stub_code_loop.body _ _ _ _ _ _ _ _ = _ at hb
    unfold encode.verify.cover_stub_code_loop.body at hb
    split at hb
    · simp only [lift, bind_ok] at hb
      have h := hb
      clear hb
      repeat vbk_bnd
      cases Result.ok_injective h
    · simp only [ok.injEq, done.injEq] at hb
      subst hb; exact hx

theorem kx_check_x86_stub {prog out prims w t want relocs res}
    (h : encode.verify.check_x86_stub prog out prims w t want relocs = ok res) :
    wfix res.2 = wfix w := by
  unfold encode.verify.check_x86_stub at h
  vbk_spl
  · vbk_efin
  vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_bnd
    vbk_bndx x hx
    vbk_bndx y hy
    vbk_bnd
    vbk_spl
    · repeat vbk_bnd
      vbk_kfin ((kx_claim_stub_relocs hy).trans (kx_cover_stub_code hx))
    · vbk_bnd; vbk_kfin ((kx_claim_stub_relocs hy).trans (kx_cover_stub_code hx))
  · vbk_efin

theorem kx_field_func {prog out prims w fi pc field res}
    (h : encode.verify.field_func prog out prims w fi pc field = ok res) :
    wfix res.2 = wfix w := by
  unfold encode.verify.field_func at h
  vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_bnd; exact kx_claim_reloc h
  · vbk_bnd
    vbk_spl
    · vbk_efin
    vbk_bnd; vbk_bnd; vbk_bnd
    vbk_spl
    · vbk_efin
    vbk_bnd
    vbk_spl
    · vbk_efin
    · vbk_bndx y hy
      vbk_kfin (kx_cover hy)

theorem kx_field_prim {prog out prims w fi pc field res}
    (h : encode.verify.field_prim prog out prims w fi pc field = ok res) :
    wfix res.2 = wfix w := by
  unfold encode.verify.field_prim at h
  vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_efin
  · vbk_bndx x hx
    have hkx := kx_check_prim hx
    vbk_bnd
    vbk_spl
    · vbk_bndx y hy
      vbk_kfin ((kx_cover hy).trans hkx)
    · vbk_bnd; vbk_kfin hkx

theorem kx_field_reloc {prog out prims w fi pc field res}
    (h : encode.verify.field_reloc prog out prims w fi pc field = ok res) :
    wfix res.2 = wfix w := by
  unfold encode.verify.field_reloc at h
  vbk_spl
  · vbk_efin
  · vbk_bnd; vbk_bnd; exact kx_claim_reloc h
  all_goals vbk_efin

theorem kx_field_stub {prog out prims w fi pc field res}
    (h : encode.verify.field_stub prog out prims w fi pc field = ok res) :
    wfix res.2 = wfix w := by
  unfold encode.verify.field_stub at h
  vbk_spl
  · vbk_efin
  · vbk_efin
  · vbk_efin
  · vbk_efin
  · vbk_bnd; vbk_bnd
    vbk_spl
    · vbk_efin
    vbk_bnd
    vbk_spl
    · vbk_efin
    vbk_bnd; vbk_bnd
    vbk_spl
    · vbk_bnd; vbk_bnd
      vbk_spl
      · vbk_bndx x hx
        vbk_bnd
        vbk_spl
        · vbk_bndx y hy
          have k1 := kx_check_x86_stub hx
          have k2 := kx_stub_mark hy
          vbk_kfin (k2.trans k1)
        · have k1 := kx_check_x86_stub hx
          vbk_bnd; vbk_kfin k1
      · vbk_efin
    · vbk_spl
      · repeat vbk_bnd
        vbk_rfin
      · vbk_efin
  · vbk_efin

theorem kx_field_sym {prog out prims w fi pc field res}
    (h : encode.verify.field_sym prog out prims w fi pc field = ok res) :
    wfix res.2 = wfix w := by
  unfold encode.verify.field_sym at h
  vbk_bnd; vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_bnd
  vbk_spl
  · vbk_efin
  · vbk_bndx y hy
    vbk_kfin (kx_cover hy)

theorem kx_check_field {prog out prims w fi pc field res}
    (h : encode.verify.check_field prog out prims w fi pc field = ok res) :
    wfix res.2 = wfix w := by
  unfold encode.verify.check_field at h
  split at h
  next => exact kx_field_func h
  next => exact kx_field_reloc h
  next => exact kx_field_sym h
  next => exact kx_field_prim h
  next => exact kx_field_stub h
  next => exact kx_field_table h

theorem kx_check_bytes_loop0 {prog t v text v1 v2 v3 v4 i v5 v6 v7 v8 v9 v10 v11 v12 prims w pc
    v13 v14 n ok1 p res}
    (h : encode.verify.check_bytes_loop0 prog t v text v1 v2 v3 v4 i v5 v6 v7 v8 v9 v10 v11 v12 prims
      w pc v13 v14 n ok1 p = ok res) :
    wfix res.1 = wfix w := by
  unfold encode.verify.check_bytes_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => wfix x.1 = wfix w)
    (fun r => wfix r.1 = wfix w) ?_ ?_ _ _ rfl h
  all_goals
    intro x y hx h
    change encode.verify.check_bytes_loop0.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at h
    unfold encode.verify.check_bytes_loop0.body at h
    vbk_spl
    · vbk_spl
      · vbk_bnd
        vbk_spl
        · vbk_bnd
          vbk_bndx c hc
          vbk_bnd; vbk_bnd
          vbk_lleaf ((kx_cover hc).trans hx)
        · repeat vbk_bnd
          vbk_lleaf hx
      · vbk_lleaf hx
    · vbk_lleaf hx

theorem kx_check_bytes_loop2 {prog t v text v1 v2 v3 v4 i v5 v6 v7 v8 v9 v10 v11 v12 prims w pc
    v13 v14 n ok1 p res}
    (h : encode.verify.check_bytes_loop2 prog t v text v1 v2 v3 v4 i v5 v6 v7 v8 v9 v10 v11 v12 prims
      w pc v13 v14 n ok1 p = ok res) :
    wfix res.1 = wfix w := by
  unfold encode.verify.check_bytes_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => wfix x.1 = wfix w)
    (fun r => wfix r.1 = wfix w) ?_ ?_ _ _ rfl h
  all_goals
    intro x y hx h
    change encode.verify.check_bytes_loop2.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at h
    unfold encode.verify.check_bytes_loop2.body at h
    vbk_spl
    · vbk_spl
      · vbk_bnd
        vbk_spl
        · vbk_bnd
          vbk_bndx c hc
          vbk_bnd; vbk_bnd
          vbk_lleaf ((kx_cover hc).trans hx)
        · repeat vbk_bnd
          vbk_lleaf hx
      · vbk_lleaf hx
    · vbk_lleaf hx

theorem kx_check_bytes_loop1 {prog t v v1 v2 v3 v4 v5 i v6 v7 v8 v9 v10 v11 v12 v13 prims w fi pc
    v14 run_ok s s1 k res}
    (h : encode.verify.check_bytes_loop1 prog t v v1 v2 v3 v4 v5 i v6 v7 v8 v9 v10 v11 v12 v13 prims
      w fi pc v14 run_ok s s1 k = ok res) :
    wfix res.1 = wfix w := by
  unfold encode.verify.check_bytes_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => wfix x.1 = wfix w)
    (fun r => wfix r.1 = wfix w) ?_ ?_ _ _ (rfl) h
  all_goals
    intro x y hx h
    change encode.verify.check_bytes_loop1.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at h
    unfold encode.verify.check_bytes_loop1.body at h
    vbk_spl
    · vbk_spl
      · vbk_bnd
        vbk_bndx c hc
        vbk_bnd; vbk_bnd
        vbk_lleaf ((kx_check_field hc).trans hx)
      · vbk_lleaf hx
    · vbk_lleaf hx

theorem kx_check_bytes_loop3 {prog t v v1 v2 v3 v4 v5 i v6 v7 v8 v9 v10 v11 v12 v13 prims w fi pc
    v14 run_ok s s1 k res}
    (h : encode.verify.check_bytes_loop3 prog t v v1 v2 v3 v4 v5 i v6 v7 v8 v9 v10 v11 v12 v13 prims
      w fi pc v14 run_ok s s1 k = ok res) :
    wfix res.1 = wfix w := by
  unfold encode.verify.check_bytes_loop3 at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => wfix x.1 = wfix w)
    (fun r => wfix r.1 = wfix w) ?_ ?_ _ _ (rfl) h
  all_goals
    intro x y hx h
    change encode.verify.check_bytes_loop3.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at h
    unfold encode.verify.check_bytes_loop3.body at h
    vbk_spl
    · vbk_spl
      · vbk_bnd
        vbk_bndx c hc
        vbk_bnd; vbk_bnd
        vbk_lleaf ((kx_check_field hc).trans hx)
      · vbk_lleaf hx
    · vbk_lleaf hx

theorem kx_check_bytes {prog out prims w fi pc ex res}
    (h : encode.verify.check_bytes prog out prims w fi pc ex = ok res) :
    wfix res.2 = wfix w := by
  unfold encode.verify.check_bytes at h
  vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_bnd
  vbk_bnd
  vbk_spl
  · vbk_bnd
    vbk_spl
    · repeat vbk_bnd
      vbk_spl
      · vbk_efin
      · vbk_bndx c hc
        vbk_kfin (kx_cover hc)
    · vbk_bndx x hx
      vbk_spl
      · vbk_bnd
        vbk_bndx y hy
        vbk_spl
        · vbk_kfin ((kx_check_bytes_loop1 hy).trans (kx_check_bytes_loop0 hx))
        · vbk_kfin ((kx_check_bytes_loop1 hy).trans (kx_check_bytes_loop0 hx))
      · vbk_bnd; vbk_kfin (kx_check_bytes_loop0 hx)
  · vbk_bndx x hx
    vbk_spl
    · vbk_bnd
      vbk_bndx y hy
      vbk_spl
      · vbk_kfin ((kx_check_bytes_loop3 hy).trans (kx_check_bytes_loop2 hx))
      · vbk_kfin ((kx_check_bytes_loop3 hy).trans (kx_check_bytes_loop2 hx))
    · vbk_bnd; vbk_kfin (kx_check_bytes_loop2 hx)

theorem kx_x86_straight_len {prog out prims w fi s pc outlined ex res}
    (h : encode.verify.x86_straight_len prog out prims w fi s pc outlined ex = ok res) :
    wfix res.2 = wfix w := by
  unfold encode.verify.x86_straight_len at h
  iterate 6 vbk_bnd
  have k := kx_check_bytes h
  exact k

theorem kx_x86_place {prog out prims w s c res}
    (h : encode.verify.x86_place prog out prims w s c = ok res) :
    wfix res.2.1 = wfix w := by
  unfold encode.verify.x86_place at h
  have r0 : wfix w = wfix w := rfl
  vbk_spl
  · vbk_spl
    · vbk_bndx x hx
      have k := kx_check_ret hx
      vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_bnd; vbk_bnd
        vbk_spl
        · vbk_bnd; vbk_kfin k
        vbk_bnd; vbk_bnd
        vbk_spl
        · vbk_bnd; vbk_kfin k
        vbk_bnd; vbk_bnd
        vbk_spl
        · vbk_bnd; vbk_kfin k
        vbk_bnd
        vbk_spl
        · vbk_bnd; vbk_kfin k
        vbk_bndx c1 hc1
        vbk_bndx c2 hc2
        vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
        vbk_kfin ((kx_cover hc2).trans ((kx_cover hc1).trans k))
      · vbk_bnd; vbk_kfin k
    · vbk_bnd; vbk_bnd; vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_kfin r0
      vbk_bnd; vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_kfin r0
      vbk_bnd; vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_kfin r0
      vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_kfin r0
      vbk_bndx c1 hc1
      vbk_bndx c2 hc2
      vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
      vbk_kfin ((kx_cover hc2).trans ((kx_cover hc1).trans r0))
  vbk_spl
  · vbk_spl
    · vbk_bndx x hx
      have k := kx_check_ret hx
      vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_bnd; vbk_bnd
        vbk_spl
        · vbk_bnd; vbk_kfin k
        vbk_bnd; vbk_bnd
        vbk_spl
        · vbk_bnd; vbk_kfin k
        vbk_bnd; vbk_bnd
        vbk_spl
        · vbk_bnd; vbk_kfin k
        vbk_bnd
        vbk_spl
        · vbk_bnd; vbk_kfin k
        vbk_bndx c1 hc1
        vbk_bndx c2 hc2
        vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
        vbk_kfin ((kx_cover hc2).trans ((kx_cover hc1).trans k))
      · vbk_bnd; vbk_kfin k
    · vbk_bnd; vbk_bnd; vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_kfin r0
      vbk_bnd; vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_kfin r0
      vbk_bnd; vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_kfin r0
      vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_kfin r0
      vbk_bndx c1 hc1
      vbk_bndx c2 hc2
      vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
      vbk_kfin ((kx_cover hc2).trans ((kx_cover hc1).trans r0))
  vbk_spl
  · vbk_spl
    · vbk_bndx x hx
      have k := kx_check_ret hx
      vbk_bnd
      vbk_spl
      · vbk_kfin k
      · vbk_bnd; vbk_kfin k
    · repeat' (first | vbk_rfin | vbk_efin | vbk_spl)
  · repeat' (first | vbk_rfin | vbk_efin | vbk_spl)

theorem kx_check_entry_bytes_loop {prog t v v1 v2 v3 v4 v5 i v6 v7 v8 v9 v10 v11 v12 v13 prims w pc
    fixups ok1 fx res}
    (h : encode.verify.check_entry_bytes_loop prog t v v1 v2 v3 v4 v5 i v6 v7 v8 v9 v10 v11 v12 v13
      prims w pc fixups ok1 fx = ok res) :
    wfix res.1 = wfix w := by
  unfold encode.verify.check_entry_bytes_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => wfix x.1 = wfix w)
    (fun r => wfix r.1 = wfix w) ?_ ?_ _ _ (rfl) h
  all_goals
    intro x y hx h
    change encode.verify.check_entry_bytes_loop.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at h
    unfold encode.verify.check_entry_bytes_loop.body at h
    vbk_spl
    · vbk_bnd; vbk_bnd; vbk_bnd
      vbk_bndx c hc
      vbk_bndx z hz
      have hz1 : wfix z.1 = wfix c.2 := by
        clear h
        have h := hz
        clear hz
        vbk_spl
        · vbk_rfin
        · vbk_bnd; vbk_bnd; vbk_bnd
          vbk_spl
          · vbk_rfin
          · vbk_bnd; vbk_bnd; vbk_rfin
      vbk_bnd
      vbk_lleaf (hz1.trans ((kx_cover hc).trans hx))
    · vbk_lleaf hx

theorem kx_check_entry_bytes {prog out prims w pc bytes fixups res}
    (h : encode.verify.check_entry_bytes prog out prims w pc bytes fixups = ok res) :
    wfix res.2 = wfix w := by
  unfold encode.verify.check_entry_bytes at h
  vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_efin
  vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_bnd
    vbk_bndx x hx
    vbk_bndx y hy
    have k := (kx_check_entry_bytes_loop hy).trans (kx_cover hx)
    vbk_spl
    · vbk_kfin k
    · vbk_bnd; vbk_kfin k
  · vbk_efin

theorem kx_x86_entry {prog out prims w fi exp si en res}
    (h : encode.verify.x86_entry prog out prims w fi exp si en = ok res) :
    wfix res.2.1 = wfix w := by
  unfold encode.verify.x86_entry at h
  vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_spl
    · vbk_bnd
      vbk_bndx x hx
      have k := kx_check_entry_bytes hx
      vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_bnd; vbk_kfin k
      · vbk_bnd; vbk_kfin k
    · vbk_rfin
  · vbk_spl
    · vbk_bnd; vbk_bnd
      vbk_spl
      · vbk_efin
      vbk_bnd; vbk_bnd
      vbk_bndx x hx
      have k := kx_check_entry_bytes hx
      vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_bnd
        vbk_spl
        · vbk_bnd
          vbk_bndx y hy
          have k2 := (kx_check_entry_bytes hy).trans k
          vbk_bnd
          vbk_spl
          · vbk_bnd; vbk_bnd; vbk_kfin k2
          · vbk_bnd; vbk_kfin k2
        · vbk_kfin k
      · vbk_bnd; vbk_kfin k
    · vbk_efin

theorem kx_check_x86_entries_loop {v v1 v2 v3 v4 v5 out prims w hi exp en si run_ok s s1 fi res}
    (h : encode.verify.check_x86_entries_loop v v1 v2 v3 v4 v5 out prims w hi exp en si run_ok s s1 fi
      = ok res) :
    wfix res.1 = wfix w := by
  unfold encode.verify.check_x86_entries_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => wfix x.1 = wfix w)
    (fun r => wfix r.1 = wfix w) ?_ ?_ _ _ (rfl) h
  all_goals
    intro x y hx h
    change encode.verify.check_x86_entries_loop.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at h
    unfold encode.verify.check_x86_entries_loop.body at h
    vbk_spl
    · vbk_spl
      · vbk_bndx e he
        have k := (kx_x86_entry he).trans hx
        vbk_bnd; vbk_bnd
        vbk_lleaf k
      · vbk_lleaf hx
    · vbk_lleaf hx

theorem kx_check_x86_entries {prog out prims w lo hi res}
    (h : encode.verify.check_x86_entries prog out prims w lo hi = ok res) :
    wfix res.2 = wfix w := by
  unfold encode.verify.check_x86_entries at h
  vbk_bnd; vbk_bnd
  vbk_bndx x hx
  have k := kx_check_x86_entries_loop hx
  vbk_spl
  · vbk_kfin k
  · vbk_kfin k


theorem kx_check_x86_branch {prog out prims w fi pc op res}
    (h : encode.verify.check_x86_branch prog out prims w fi pc op = ok res) : wfix res.2 = wfix w := by
  unfold encode.verify.check_x86_branch at h
  vbk_bnd
  vbk_spl
  · vbk_bnd; vbk_kfin (rfl)
  vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_bnd; vbk_kfin (rfl)
  vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_bnd; vbk_kfin (rfl)
  vbk_bnd
  vbk_bndx c1 hc1
  vbk_bndx c2 hc2
  vbk_bndx w3 hw3
  have k3 : wfix w3 = wfix c2.2 := by
    clear h
    have h := hw3
    clear hw3
    vbk_spl
    · repeat vbk_bnd
      vbk_rfin
    · vbk_rfin
  vbk_bnd; vbk_bnd
  vbk_bndx v hv
  vbk_okh
  simp only [Result.ok.injEq] at h
  subst h
  exact k3.trans ((kx_cover hc2).trans (kx_cover hc1))

theorem kx_x86_branch_len {prog out prims w fi s pc outlined res}
    (h : encode.verify.x86_branch_len prog out prims w fi s pc outlined = ok res) : wfix res.2 = wfix w := by
  unfold encode.verify.x86_branch_len at h
  vbk_spl
  · vbk_bnd; vbk_kfin (rfl)
  vbk_spl
  · vbk_bnd; vbk_kfin (rfl)
  iterate 7 vbk_bnd
  have k := kx_check_x86_branch h
  exact k

/-- **`x86_step` keeps `beamc_xret` and the primitive table's place.** -/
theorem kx_x86_step {prog out prims w o fi s c ex res}
    (h : encode.verify.x86_step prog out prims w o fi s c ex = ok res) : wfix res.2.1 = wfix w := by
  unfold encode.verify.x86_step at h
  vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_bnd; vbk_kfin (rfl)
  vbk_bnd
  vbk_spl
  · vbk_bnd; vbk_kfin (rfl)
  vbk_bnd; vbk_bnd
  vbk_bndx p hp
  have k1 := kx_x86_place hp
  vbk_bnd
  vbk_spl
  · vbk_bnd; vbk_bnd; vbk_bnd
    vbk_spl
    · vbk_bnd; vbk_bnd; vbk_bnd
      vbk_spl
      · vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
        vbk_spl
        · vbk_spl
          · vbk_bndx z hz
            have k2 := (kx_x86_branch_len hz).trans k1
            vbk_bnd
            vbk_spl
            · repeat vbk_bnd
              vbk_kfin k2
            · vbk_bnd; vbk_kfin k2
          · vbk_bnd; vbk_kfin k1
        · vbk_spl
          · vbk_bnd; vbk_kfin k1
          · vbk_bndx z hz
            have k2 := (kx_x86_straight_len hz).trans k1
            vbk_bnd
            vbk_spl
            · vbk_bnd; vbk_bnd
              vbk_spl
              · repeat vbk_bnd
                vbk_kfin k2
              · vbk_bnd; vbk_kfin k2
            · vbk_bnd; vbk_kfin k2
      · vbk_bnd; vbk_bnd; vbk_bnd
        vbk_spl
        · vbk_spl
          · vbk_bndx z hz
            have k2 := (kx_x86_branch_len hz).trans k1
            vbk_bnd
            vbk_spl
            · repeat vbk_bnd
              vbk_kfin k2
            · vbk_bnd; vbk_kfin k2
          · vbk_bnd; vbk_kfin k1
        · vbk_spl
          · vbk_bnd; vbk_kfin k1
          · vbk_bndx z hz
            have k2 := (kx_x86_straight_len hz).trans k1
            vbk_bnd
            vbk_spl
            · vbk_bnd; vbk_bnd
              vbk_spl
              · repeat vbk_bnd
                vbk_kfin k2
              · vbk_bnd; vbk_kfin k2
            · vbk_bnd; vbk_kfin k2
    · vbk_bnd; vbk_kfin k1
  · vbk_bnd; vbk_kfin k1



/-! ## A step's bytes are marked code -/

/-- `cover` within `cov` accepts. -/
theorem cover_true {prog out prims w s l v b w'}
    (hle : s.val + l.val ≤ w.cov.val.length)
    (h : encode.verify.cover prog out prims w s l v = ok (b, w')) : b = true := by
  unfold encode.verify.cover at h
  simp only [lift, bind_ok] at h
  obtain ⟨e, he, h⟩ := (bind_eq_ok _ _ _).mp h
  have ve := BeamcProofs.Sim.VerifyX86.uadd_val he
  rw [BeamcProofs.Ssa.cast_usize, BeamcProofs.Ssa.cast_usize] at ve
  split at h
  · rename_i hgt
    exfalso
    have : (alloc.vec.Vec.len w.cov).val < e.val := hgt
    simp at this; omega
  · obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [ok.injEq, Prod.mk.injEq] at h
    exact h.1.symm

/-- `cover` within `cov` marks `[s, s + l)` with at least `v`. -/
theorem cover_marks {prog out prims w s l v b w'} (hv : 2 ≤ v.val)
    (hle : s.val + l.val ≤ w.cov.val.length)
    (h : encode.verify.cover prog out prims w s l v = ok (b, w')) :
    ∀ j, s.val ≤ j → j < s.val + l.val → Code w'.cov j := by
  have hb := cover_true hle h
  subst hb
  intro j h1 h2
  exact le_trans hv (cover_sets h j h1 h2)

set_option maxHeartbeats 800000 in
/-- **An accepted `check_bytes`** marks code every byte of the expectation outside its field
windows (on a walk whose `cov` is `.text`-long; the expectation is at most `u32::MAX` bytes). -/
theorem check_bytes_marks {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {pc : Std.U32} {ex : encode.verify.Expect} {n : Std.U32}
    (hl : w.cov.val.length = out.text.val.length) (hbl : ex.bytes.val.length ≤ U32.max)
    (h : encode.verify.check_bytes prog out prims w fi pc ex = ok (.Ok n, w')) :
    ∀ q, q < ex.bytes.val.length →
      (∀ f ∈ ex.fields.val, ¬ ((VerifyEnvField.fieldPos f).val ≤ q ∧ q < (VerifyEnvField.fieldPos f).val + 4)) →
      Code w'.cov (pc.val + q) := by
  intro q hq hqf
  have h0 := h
  have hnv : (UScalar.cast .U32 (alloc.vec.Vec.len ex.bytes)).val = ex.bytes.val.length := by
    simp; scalar_tac
  unfold encode.verify.check_bytes at h
  simp only [lift, bind_ok] at h
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  have vi3 := BeamcProofs.Sim.VerifyX86.uadd_val hi3
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  rename_i hle
  have hle' : pc.val + ex.bytes.val.length ≤ out.text.val.length := by
    have : ¬ (alloc.vec.Vec.len out.text).val < i3.val := hle
    rw [BeamcProofs.Ssa.cast_usize] at vi3
    have hbl : (alloc.vec.Vec.len ex.bytes).val = ex.bytes.val.length := by simp [alloc.vec.Vec.len]
    simp at this; omega
  by_cases hfe : ex.fields.val = []
  · have hfe' : alloc.vec.Vec.is_empty ex.fields = ok true := by
      simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, hfe]
    simp only [hfe', bind_ok, ite_true] at h
    by_cases hse : ex.sps.val = []
    · have hse' : alloc.vec.Vec.is_empty ex.sps = ok true := by
        simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, hse]
      obtain ⟨hn0, -, -⟩ := VerifyLocalX86.check_bytes_plain_len hfe hse h0
      simp only [hse', bind_ok, ite_true] at h
      repeat (first
        | (obtain ⟨⟨b, wc⟩, hc, h⟩ := (bind_eq_ok _ _ _).mp h
           have hfin := Result.ok_injective h
           simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hfin
           obtain ⟨rfl, rfl⟩ := hfin
           exact cover_marks (by rw [cov_two]) (by rw [hl, hn0]; exact hle') hc _ (by omega)
             (by rw [hn0]; omega))
        | (split at h; first | (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h) | skip)
        | (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h)
        | (simp only [core.slice.index.SliceIndexRangeFullSlice.index, alloc.vec.Vec.index, bind_ok] at h))
    · have hse' : alloc.vec.Vec.is_empty ex.sps = ok false := by
        simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, hse]
      simp only [hse', bind_ok, Bool.false_eq_true, ite_false] at h
      obtain ⟨⟨w1, ok1⟩, hl0, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if ok1 = true then _ else _) = _ at h
      split at h
      swap
      · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
      rename_i hok1
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨w2, run, s, s1⟩, hl1, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if run = true then _ else _) = _ at h
      split at h
      swap
      · simp at h
      have hfin := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hfin
      obtain ⟨-, rfl⟩ := hfin
      have hm := (cb_cov_loop0 hl0).2 hok1 q (Nat.zero_le _) (by rw [hnv]; exact hq)
        (by simpa [alloc.vec.Vec.deref] using hqf)
      exact (kc_check_bytes_loop1 hl1).2 _ hm
  · have hfe' : alloc.vec.Vec.is_empty ex.fields = ok false := by
      simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, hfe]
    simp only [hfe', bind_ok, Bool.false_eq_true, ite_false] at h
    obtain ⟨⟨w1, ok1⟩, hl0, h⟩ := (bind_eq_ok _ _ _).mp h
    change (if ok1 = true then _ else _) = _ at h
    split at h
    swap
    · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
    rename_i hok1
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨w2, run, s, s1⟩, hl1, h⟩ := (bind_eq_ok _ _ _).mp h
    change (if run = true then _ else _) = _ at h
    split at h
    swap
    · simp at h
    have hfin := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hfin
    obtain ⟨-, rfl⟩ := hfin
    have hm := (cb_cov_loop2 hl0).2 hok1 q (Nat.zero_le _) (by rw [hnv]; exact hq)
      (by simpa [alloc.vec.Vec.deref] using hqf)
    exact (kc_check_bytes_loop3 hl1).2 _ hm

/-! ## `check_reloc_cover` -/

theorem code_any_loop_spec (cov : Slice Std.U8) (start width : Std.Usize) :
    ∀ (any : Bool) (b : Std.Usize), encode.verify.code_any_loop cov start width any b = ok false →
      ∀ j, b.val ≤ j → j < width.val → start.val + j < cov.val.length →
        (cov.val.getD (start.val + j) 0#u8).val < 2 := by
  intro any b h
  unfold encode.verify.code_any_loop at h
  refine BeamcProofs.Opt.Escape.loop_success (β := Bool) _
    (fun x => x.1 = false → ∀ j, b.val ≤ j → j < x.2.val → start.val + j < cov.val.length →
        (cov.val.getD (start.val + j) 0#u8).val < 2)
    (fun r => r = false → ∀ j, b.val ≤ j → j < width.val → start.val + j < cov.val.length →
        (cov.val.getD (start.val + j) 0#u8).val < 2)
    ?_ ?_ _ _ (fun _ j h1 h2 _ => absurd h2 (by dsimp only; omega)) h rfl
  · rintro ⟨a, k⟩ ⟨a', k'⟩ hI hb
    try dsimp only at *
    unfold encode.verify.code_any_loop.body at hb
    split at hb
    swap
    · simp at hb
    rename_i hk
    obtain ⟨p, hp, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have vp := BeamcProofs.Sim.VerifyX86.uadd_val hp
    obtain ⟨a1, ha1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨k1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have vk1 := BeamcProofs.Sim.VerifyX86.uadd_val hk1
    simp only [ok.injEq, cont.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    intro ha j h1 h2 h3
    split at ha1
    · obtain ⟨i1, hi1, ha1⟩ := (bind_eq_ok _ _ _).mp ha1
      obtain ⟨hpl, rfl⟩ := sidx_ok _ _ _ hi1
      split at ha1
      · cases Result.ok_injective ha1; simp at ha
      · rename_i hge
        cases Result.ok_injective ha1
        rcases Nat.lt_or_ge j k.val with hjk | hjk
        · exact hI ha j h1 hjk h3
        · have : j = k.val := by simp at vk1; omega
          subst this
          rw [← vp]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpl]
          have : ¬ cov.val[p.val] ≥ encode.verify.COV_CODE := hge
          simp [encode.verify.COV_CODE] at this
          exact this
    · rename_i hge
      cases Result.ok_injective ha1
      rcases Nat.lt_or_ge j k.val with hjk | hjk
      · exact hI ha j h1 hjk h3
      · have : j = k.val := by simp at vk1; omega
        subst this
        exact absurd (by simp; omega) hge
  · rintro ⟨a, k⟩ y hI hb
    try dsimp only at *
    unfold encode.verify.code_any_loop.body at hb
    split at hb
    · have h := hb
      clear hb
      repeat vbk_bnd
      cases Result.ok_injective h
    · rename_i hk
      simp only [ok.injEq, done.injEq] at hb
      subst hb
      intro ha j h1 h2 h3
      exact hI ha j h1 (by have : ¬ k.val < width.val := hk; omega) h3

open VerifyLocalX86 (NoRelocAt)

theorem reloc_width_val {out : encode.CompiledProgram} {k : Std.Usize} {wd : Std.Usize}
    {rr : encode.Relocation} (hk : out.relocs.val[k.val]? = some rr)
    (h : encode.verify.reloc_width out k = ok wd) : wd.val = VerifyLocalX86.relocWidth rr := by
  unfold encode.verify.reloc_width at h
  obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hl, rfl⟩ := vidx_ok _ _ _ hr
  rw [List.getElem?_eq_getElem hl, Option.some.injEq] at hk
  rw [hk] at h
  unfold VerifyLocalX86.relocWidth
  cases hkd : rr.kind <;> simp only [hkd] at h <;> cases Result.ok_injective h <;>
    simp [hkd, BeamcProofs.Sim.relocWidth]

/-- **`check_reloc_cover` accepting**: no byte of any relocation's window is marked code. -/
theorem reloc_cover_spec {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w : encode.verify.Walk}
    (h : encode.verify.check_reloc_cover prog out prims w = ok (.Ok ())) :
    ∀ (k : Nat) rr, out.relocs.val[k]? = some rr → ∀ j, j < VerifyLocalX86.relocWidth rr → ¬ Code w.cov (rr.offset.val + j) := by
  unfold encode.verify.check_reloc_cover at h
  obtain ⟨ok1, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  have hok : ok1 = true := by
    cases ok1
    · simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      simp at h
    · rfl
  subst hok
  unfold encode.verify.check_reloc_cover_loop at hl
  have hq := BeamcProofs.Opt.Escape.loop_success (β := Bool) _
    (fun x => x.1.cov = w.cov ∧ (x.2.1 = true → ∀ (k : Nat) rr, k < x.2.2.val → out.relocs.val[k]? = some rr →
        ∀ j, j < VerifyLocalX86.relocWidth rr → ¬ Code w.cov (rr.offset.val + j)))
    (fun r => r = true → ∀ (k : Nat) rr, out.relocs.val[k]? = some rr →
        ∀ j, j < VerifyLocalX86.relocWidth rr → ¬ Code w.cov (rr.offset.val + j))
    ?_ ?_ _ _ ⟨rfl, fun _ k _ hk => absurd hk (by simp)⟩ hl
  · exact hq rfl
  · rintro ⟨x, a, k⟩ ⟨x', a', k'⟩ ⟨hx, hI⟩ hb
    try dsimp only at *
    unfold encode.verify.check_reloc_cover_loop.body at hb
    dsimp (config := { zeta := true }) only at hb
    split at hb
    swap
    · simp at hb
    rename_i hk
    obtain ⟨r, hr, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨hrl, rfl⟩ := vidx_ok _ _ _ hr
    simp only [lift, bind_ok] at hb
    obtain ⟨wd, hwd, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have hkr : out.relocs.val[k.val]? = some out.relocs.val[k.val] := List.getElem?_eq_getElem hrl
    have vwd := reloc_width_val hkr hwd
    obtain ⟨b, hbv, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨⟨ri, ok2⟩, hok2, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨k1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have vk1 := BeamcProofs.Sim.VerifyX86.uadd_val hk1
    simp only [ok.injEq, cont.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl, rfl⟩ := hb
    refine ⟨hx, fun ha k2 rr hk2 hrr j hj => ?_⟩
    have hoff : (UScalar.cast .Usize out.relocs.val[k.val].offset).val = out.relocs.val[k.val].offset.val :=
      BeamcProofs.Ssa.cast_usize _
    split at hok2
    · cases Result.ok_injective hok2; simp at ha
    rename_i hbf
    have hbf' : b = false := by simpa using hbf
    subst hbf'
    have hb2 : a = true := by
      obtain ⟨b1, -, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
      obtain ⟨b2, hb2, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
      simp only [ok.injEq, Prod.mk.injEq] at hok2
      obtain ⟨-, rfl⟩ := hok2
      split at hb2
      · cases Result.ok_injective hb2; exact ha
      · obtain ⟨b3, -, hb2⟩ := (bind_eq_ok _ _ _).mp hb2
        split at hb2 <;> (cases Result.ok_injective hb2; first | simp at ha | exact ha)
    rcases Nat.lt_or_ge k2 k.val with hlt | hge
    · exact hI hb2 k2 rr hlt hrr j hj
    · have : k2 = k.val := by simp at vk1; omega
      subst this
      rw [hkr, Option.some.injEq] at hrr
      subst hrr
      intro hc
      have hca := code_any_loop_spec _ _ _ false 0#usize hbv j (Nat.zero_le _) (by rw [vwd]; exact hj)
        (by rw [hoff]; simpa [alloc.vec.Vec.deref, hx] using code_lt hc)
      rw [hoff] at hca
      unfold Code at hc
      simp only [alloc.vec.Vec.deref, hx, Slice.from_val] at hca
      omega
  · rintro ⟨x, a, k⟩ y ⟨hx, hI⟩ hb
    try dsimp only at *
    unfold encode.verify.check_reloc_cover_loop.body at hb
    dsimp (config := { zeta := true }) only at hb
    split at hb
    · simp only [lift, bind_ok] at hb
      have h := hb
      clear hb
      repeat' (first | vbk_bnd | vbk_spl)
      all_goals cases Result.ok_injective h
    · rename_i hk
      simp only [ok.injEq, done.injEq] at hb
      subst hb
      intro ha k2 rr hrr j hj
      have hk2 : k2 < out.relocs.val.length := (List.getElem?_eq_some_iff.mp hrr).1
      exact hI ha k2 rr (by have : ¬ k.val < out.relocs.val.length := hk; omega) hrr j hj

/-- A code byte of the walk `check_reloc_cover` accepted is under no relocation. -/
theorem noReloc_of_code {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w : encode.verify.Walk}
    (h : encode.verify.check_reloc_cover prog out prims w = ok (.Ok ())) {p : Nat}
    (hp : Code w.cov p) : NoRelocAt out.relocs.val p := by
  intro rr hrr ⟨h1, h2⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hrr
  have := reloc_cover_spec h k _ (List.getElem?_eq_getElem hk) (p - out.relocs.val[k].offset.val)
    (by omega)
  rw [show out.relocs.val[k].offset.val + (p - out.relocs.val[k].offset.val) = p by omega] at this
  exact this hp

end BeamcProofs.Sim.VerifyCodeKeep
