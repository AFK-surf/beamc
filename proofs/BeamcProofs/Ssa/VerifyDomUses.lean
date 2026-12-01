import BeamcProofs.Ssa.VerifyCommon

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Ssa
open BeamcCore.Opt

/-- The numeric conditions that the verifier checks for an operand. A cross-segment
interval must be related to graph dominance separately. -/
def CheckedUse (d : ssa.verify.DomInfo) (v : ssa.ValId) (node : Std.U32)
    (pos : Std.I64) : Prop :=
  ∃ hv : v.val < d.def_node.val.length,
    let dn := d.def_node.val[v.val]
    dn ≠ ssa.verify.NONE ∧
    ((dn = node ∧ ∃ hp : v.val < d.def_pos.val.length, d.def_pos.val[v.val].val < pos.val) ∨
      (dn ≠ node ∧
        ∃ (hdp : dn.val < d.pre.val.length) (hdq : dn.val < d.post.val.length)
          (hup : node.val < d.pre.val.length) (huq : node.val < d.post.val.length),
          d.pre.val[dn.val] ≠ ssa.verify.NONE ∧ d.pre.val[node.val] ≠ ssa.verify.NONE ∧
          d.pre.val[dn.val].val < d.pre.val[node.val].val ∧
          d.post.val[node.val].val < d.post.val[dn.val].val))

theorem check_use_sound (d : ssa.verify.DomInfo) (v : ssa.ValId) (node : Std.U32)
    (pos : Std.I64) (h : ssa.verify.check_use d v node pos = ok 0#u8) :
    CheckedUse d v node pos := by
  unfold ssa.verify.check_use at h
  simp only [lift, bind_ok] at h
  split at h
  · simp [ssa.verify.VERIFY_UNDEFINED] at h
  · rw [bind_eq_ok] at h
    obtain ⟨dn, hdn, h⟩ := h
    obtain ⟨hv, hdn⟩ := vidx_ok _ _ _ hdn
    simp only [cast_usize] at hv hdn
    refine ⟨hv, ?_⟩
    dsimp only
    rw [← hdn]
    split at h
    · simp [ssa.verify.VERIFY_UNDEFINED] at h
    · rename_i hd
      refine ⟨hd, ?_⟩
      split at h
      · rename_i hsame
        left
        rw [bind_eq_ok] at h
        obtain ⟨dp, hdp, h⟩ := h
        obtain ⟨hp, hpv⟩ := vidx_ok _ _ _ hdp
        simp only [cast_usize] at hp hpv
        refine ⟨hsame, hp, ?_⟩
        rw [← hpv]
        split at h
        · simp [ssa.verify.VERIFY_USE_BEFORE_DEF] at h
        · rename_i hlt
          have : ¬ pos.val ≤ dp.val := by simpa using hlt
          omega
      · rename_i hdiff
        right
        rw [bind_eq_ok] at h
        obtain ⟨dp, hdp, h⟩ := h
        rw [bind_eq_ok] at h
        obtain ⟨dq, hdq, h⟩ := h
        rw [bind_eq_ok] at h
        obtain ⟨up, hup, h⟩ := h
        rw [bind_eq_ok] at h
        obtain ⟨uq, huq, h⟩ := h
        obtain ⟨hdpl, hdpv⟩ := vidx_ok _ _ _ hdp
        obtain ⟨hdql, hdqv⟩ := vidx_ok _ _ _ hdq
        obtain ⟨hupl, hupv⟩ := vidx_ok _ _ _ hup
        obtain ⟨huql, huqv⟩ := vidx_ok _ _ _ huq
        simp only [cast_usize] at hdpl hdpv hdql hdqv hupl hupv huql huqv
        refine ⟨hdiff, hdpl, hdql, hupl, huql, ?_⟩
        rw [← hdpv, ← hdqv, ← hupv, ← huqv]
        split at h
        · simp [ssa.verify.VERIFY_NOT_DOMINATED] at h
        · rename_i hdpn
          split at h
          · simp [ssa.verify.VERIFY_NOT_DOMINATED] at h
          · rename_i hupn
            split at h
            · simp [ssa.verify.VERIFY_NOT_DOMINATED] at h
            · rename_i hpre
              split at h
              · simp [ssa.verify.VERIFY_NOT_DOMINATED] at h
              · rename_i hpost
                have hp : ¬ up.val ≤ dp.val := by simpa using hpre
                have hq : ¬ dq.val ≤ uq.val := by simpa using hpost
                exact ⟨hdpn, hupn, by omega, by omega⟩

theorem check_uses_sound (d : ssa.verify.DomInfo) (uses : Slice ssa.ValId)
    (node : Std.U32) (pos : Std.I64) (h : ssa.verify.check_uses d uses node pos = ok 0#u8) :
    ∀ v ∈ uses.val, CheckedUse d v node pos := by
  unfold ssa.verify.check_uses ssa.verify.check_uses_loop at h
  rw [c_ok] at h
  refine loop_ind _ (fun (z : Std.U8 × Std.Usize) => uses.val.length - z.2.val)
    (fun z => z.1 = 0#u8 → ∀ j (hj : j < uses.val.length), j < z.2.val →
      CheckedUse d uses.val[j] node pos)
    (fun e => e = 0#u8 → ∀ v ∈ uses.val, CheckedUse d v node pos) ?_ _ _
    (fun _ _ _ hj => by simp at hj) h rfl
  rintro ⟨e, k⟩ hinv
  simp only at hinv
  constructor
  · intro y hy
    simp only [ssa.verify.check_uses_loop.body] at hy
    split at hy
    · simp [bind_eq_ok] at hy
    · rename_i hge
      simp at hy
      subst y
      intro h0 v hv
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      exact hinv h0 j hj (by simp [Slice.len] at hge; scalar_tac)
  · intro x' hx'
    simp only [ssa.verify.check_uses_loop.body] at hx'
    split at hx'
    · rename_i hlt
      rw [bind_eq_ok] at hx'
      obtain ⟨e', he', hx'⟩ := hx'
      rw [bind_eq_ok] at hx'
      obtain ⟨k', hk', hx'⟩ := hx'
      simp at hx'
      subst x'
      have hnext := add1_ok _ _ hk'
      refine ⟨fun h0 j hj hjk => ?_, ?_⟩
      · have he0 : e = 0#u8 := by
          split at he'
          · rename_i he
            simpa only [c_ok] using he
          · have heq : e = e' := by simpa using he'
            exact heq.trans h0
        by_cases hj' : j = k.val
        · subst j
          simp only [c_ok, he0, ↓reduceIte] at he'
          rw [bind_eq_ok] at he'
          obtain ⟨v, hv, he'⟩ := he'
          obtain ⟨_, rfl⟩ := sidx_ok _ _ _ hv
          exact check_use_sound _ _ _ _ (he'.trans (congrArg ok h0))
        · exact hinv he0 j hj (by simp only at hjk; omega)
      · simp [Slice.len] at hlt
        have hk : k.val < uses.val.length := by scalar_tac
        simp only
        omega
    · simp at hx'

end BeamcProofs.Ssa
