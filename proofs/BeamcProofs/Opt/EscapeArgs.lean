import BeamcProofs.Opt.EscapeClaims

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Opt.Escape
open BeamcCore.Opt BeamcProofs.Ssa

def ArgClaim (claims : Slice witness.NoEscapeParam) (idx : ClaimIndex) (indexed : Bool)
    (live : Slice Bool) (callee param : Std.U32) : Prop :=
  if indexed then SupportedIndexedClaim idx live callee param else SupportedClaim claims live callee param

def CallArgsOK (args : Slice ssa.ValId) (v : ssa.ValId) (callee : Std.U32)
    (claims : Slice witness.NoEscapeParam) (idx : ClaimIndex) (indexed : Bool) (live : Slice Bool) : Prop :=
  ∀ j : Std.Usize, ∀ hj : j.val < args.val.length, args.val[j.val] = v →
    ArgClaim claims idx indexed live callee (UScalar.cast .U32 j)

theorem direct_args_read_only_sound (args : Slice ssa.ValId) (v : ssa.ValId) (callee : Std.U32)
    (claims : Slice witness.NoEscapeParam) (idx : ClaimIndex) (indexed : Bool) (live : Slice Bool)
    (h : opt.escape.direct_args_read_only args v callee claims idx indexed live = ok true) :
    CallArgsOK args v callee claims idx indexed live := by
  unfold opt.escape.direct_args_read_only opt.escape.direct_args_read_only_loop at h
  refine loop_success _ (fun (s : Bool × Std.Usize) => s.1 = true →
      ∀ j : Std.Usize, ∀ hj : j.val < args.val.length, j.val < s.2.val → args.val[j.val] = v →
        ArgClaim claims idx indexed live callee (UScalar.cast .U32 j))
    (fun b => b = true → CallArgsOK args v callee claims idx indexed live)
    ?_ ?_ _ true (by simp) h rfl
  · rintro ⟨valid, k⟩ s' hinv hstep
    simp only at hinv
    simp only [opt.escape.direct_args_read_only_loop.body] at hstep
    split at hstep
    · rw [bind_eq_ok] at hstep; obtain ⟨x, hx, hstep⟩ := hstep
      obtain ⟨hk, rfl⟩ := sidx_ok _ _ _ hx
      simp only [ssa.ValId.Insts.CoreCmpPartialEqValId.eq, bind_ok] at hstep
      rw [bind_eq_ok] at hstep; obtain ⟨valid', hvalid', hstep⟩ := hstep
      rw [bind_eq_ok] at hstep; obtain ⟨next, hnext, hstep⟩ := hstep
      simp at hstep
      subst s'
      have hnext := add1_ok _ _ hnext
      intro hv j hj hjnext hjv
      simp only at hv hjnext
      subst valid'
      have hcurrent : valid = true ∧ (args.val[k.val] = v →
          ArgClaim claims idx indexed live callee (UScalar.cast .U32 k)) := by
        by_cases he : args.val[k.val] = v
        · simp only [he, decide_true, ↓reduceIte, lift, bind_ok] at hvalid'
          rw [bind_eq_ok] at hvalid'; obtain ⟨holds, hholds, hvalid'⟩ := hvalid'
          have hb : valid = true ∧ holds = true := by simpa using hvalid'
          refine ⟨hb.1, fun _ => ?_⟩
          rw [hb.2] at hholds
          cases indexed
          · simp only [Bool.false_eq_true, ↓reduceIte] at hholds
            exact claim_holds_sound _ _ _ _ hholds
          · simp only [↓reduceIte] at hholds
            exact claim_holds_idx_sound _ _ _ _ hholds
        · simp [he] at hvalid'
          exact ⟨hvalid', fun he' => (he he').elim⟩
      by_cases he : j = k
      · subst j; exact hcurrent.2 hjv
      · have hval : j.val ≠ k.val := fun h => he (UScalar.eq_of_val_eq h)
        exact hinv hcurrent.1 j hj (by omega) hjv
    · simp at hstep
  · rintro ⟨valid, k⟩ b hinv hdone
    simp only at hinv
    simp only [opt.escape.direct_args_read_only_loop.body] at hdone
    split at hdone
    · simp [bind_eq_ok] at hdone
    · rename_i hge
      simp at hdone
      subst b
      intro hb j hj hv
      have hlen : args.val.length ≤ k.val := by simp [Slice.len] at hge; scalar_tac
      exact hinv hb j hj (by omega) hv

end BeamcProofs.Opt.Escape
