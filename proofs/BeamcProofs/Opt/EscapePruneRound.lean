import BeamcProofs.Opt.EscapePruneClaim

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Opt.Escape
open BeamcCore.Opt BeamcProofs.Ssa

def CheckedLivePrefix (p : ssa.SsaProgram) (claims : Slice witness.NoEscapeParam)
    (idx : ClaimIndex) (live : Slice Bool) (n : Nat) : Prop :=
  ∀ i : Nat, i < n → live.val[i]? = some true → ClaimChecked p claims idx live i

theorem stable_round_checked (p : ssa.SsaProgram) (claims : Slice witness.NoEscapeParam)
    (idx : ClaimIndex) (live out : alloc.vec.Vec Bool)
    (h : opt.escape.prune_live_round p claims idx live = ok (false, out)) :
    CheckedLivePrefix p claims idx out.slice out.val.length := by
  unfold opt.escape.prune_live_round opt.escape.prune_live_round_loop at h
  refine loop_success _
    (fun (s : alloc.vec.Vec Bool × Bool × Std.Usize) => s.2.1 = false →
      CheckedLivePrefix p claims idx s.1.slice s.2.2.val)
    (fun (s : Bool × alloc.vec.Vec Bool) => s.1 = false →
      CheckedLivePrefix p claims idx s.2.slice s.2.val.length)
    ?_ ?_ _ _ (by intro _ i hi; simp at hi) h rfl
  · rintro ⟨bits, flag, i⟩ state hinv hstep
    simp only [opt.escape.prune_live_round_loop.body] at hstep
    change (if i < alloc.vec.Vec.len bits then _ else _) = _ at hstep
    split at hstep
    · simp only [lift, bind_ok, alloc.vec.Vec.deref_mut] at hstep
      change Std.bind (opt.escape.prune_live_claim p claims idx bits.slice i) _ = _ at hstep
      rw [bind_eq_ok] at hstep; obtain ⟨⟨changed, next⟩, hprune, hstep⟩ := hstep
      change Std.bind (i + 1#usize) _ = _ at hstep
      rw [bind_eq_ok] at hstep; obtain ⟨j, hj, hstep⟩ := hstep
      simp at hstep
      subst state
      intro hflag
      have he : flag = false ∧ changed = false := by simpa using hflag
      rw [he.2] at hprune
      obtain ⟨rfl, hc⟩ := stable_claim_checked _ _ _ _ _ _ hprune
      change CheckedLivePrefix p claims idx bits.slice j.val
      intro x hx hb
      have hj' := add1_ok _ _ hj
      by_cases hlt : x < i.val
      · exact hinv he.1 x hlt hb
      · have heq : x = i.val := by omega
        subst x
        exact hc hb
    · simp at hstep
  · rintro ⟨bits, flag, i⟩ output hinv hdone
    simp only [opt.escape.prune_live_round_loop.body] at hdone
    change (if i < alloc.vec.Vec.len bits then _ else _) = _ at hdone
    split at hdone
    · simp [bind_eq_ok, lift, alloc.vec.Vec.deref_mut] at hdone
    · rename_i hge
      simp at hdone
      subst output
      intro hflag x hx hb
      have hlen : bits.val.length ≤ i.val := by simpa using hge
      exact hinv hflag x (Nat.lt_of_lt_of_le hx hlen) hb

/-- The common exit for the sequential and parallel worklists always returns a
post-fixed set. The previous rounds serve only to propose that set. -/
theorem close_live_claims_sound (p : ssa.SsaProgram) (claims : Slice witness.NoEscapeParam)
    (idx : ClaimIndex) (live out : alloc.vec.Vec Bool)
    (h : opt.escape.close_live_claims p claims idx live = ok out) :
    CheckedLivePrefix p claims idx out.slice out.val.length := by
  unfold opt.escape.close_live_claims opt.escape.close_live_claims_loop at h
  refine loop_success _
    (fun (s : alloc.vec.Vec Bool × Bool) => s.2 = false →
      CheckedLivePrefix p claims idx s.1.slice s.1.val.length)
    (fun s => CheckedLivePrefix p claims idx s.slice s.val.length)
    ?_ ?_ _ _ (by simp) h
  · rintro ⟨bits, changed⟩ next hinv hstep
    simp only [opt.escape.close_live_claims_loop.body] at hstep
    split at hstep
    · rw [bind_eq_ok] at hstep; obtain ⟨⟨changed', bits'⟩, hround, hstep⟩ := hstep
      simp at hstep
      subst next
      intro hf
      change changed' = false at hf
      rw [hf] at hround
      exact stable_round_checked _ _ _ _ _ hround
    · simp at hstep
  · rintro ⟨bits, changed⟩ output hinv hdone
    simp only [opt.escape.close_live_claims_loop.body] at hdone
    split at hdone
    · simp [bind_eq_ok] at hdone
    · rename_i hf
      simp at hdone
      subst output
      exact hinv (by simpa using hf)

end BeamcProofs.Opt.Escape
