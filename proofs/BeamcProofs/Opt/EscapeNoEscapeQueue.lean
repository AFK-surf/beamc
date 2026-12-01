import BeamcProofs.Opt.EscapeClaims

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Opt.Escape
open BeamcCore.Opt BeamcProofs.Ssa

abbrev Run := opt.escape.NoescapeRun

abbrev RunFields := alloc.vec.Vec Bool × ClaimIndex × alloc.vec.Vec (alloc.vec.Vec Std.U32) ×
  alloc.vec.Vec Bool × alloc.vec.Vec Std.U32 × Std.Usize × Std.Usize × alloc.vec.Vec Bool

def runFields (s : Run) : RunFields :=
  (s.live, s.idx, s.callers_of_fn, s.queued, s.work, s.head, s.tail, s.dirty)

def claimState (s : Run) : ClaimIndex × alloc.vec.Vec Bool := (s.idx, s.live)

theorem enqueue_preserves_claim_state (s next : Run) (i : Std.U32)
    (h : opt.escape.NoescapeRun.enqueue_live_claim s i = ok next) : claimState next = claimState s := by
  unfold opt.escape.NoescapeRun.enqueue_live_claim at h
  simp only [lift, bind_ok] at h
  rw [bind_eq_ok] at h; obtain ⟨active, _, h⟩ := h
  split at h
  · rw [bind_eq_ok] at h; obtain ⟨queued, _, h⟩ := h
    split at h
    · exact congrArg claimState (Result.ok_injective h).symm
    · rw [bind_eq_ok] at h; obtain ⟨⟨_, back⟩, _, h⟩ := h
      change Std.bind _ _ = ok next at h
      rw [bind_eq_ok] at h; obtain ⟨⟨queued', work'⟩, _, h⟩ := h
      change Std.bind (s.tail + 1#usize) _ = ok next at h
      rw [bind_eq_ok] at h; obtain ⟨tail', _, h⟩ := h
      have he := congrArg claimState (Result.ok_injective h).symm
      exact he
  · exact congrArg claimState (Result.ok_injective h).symm

theorem recheck_caller_preserves_claim_state (s next : Run) (caller : Std.Usize)
    (h : opt.escape.NoescapeRun.recheck_caller s caller = ok next) : claimState next = claimState s := by
  unfold opt.escape.NoescapeRun.recheck_caller at h
  rw [bind_eq_ok] at h; obtain ⟨dirty, _, h⟩ := h
  change (if caller >= alloc.vec.Vec.len s.idx then ok { s with dirty := dirty } else _) = ok next at h
  split at h
  · have he := congrArg claimState (Result.ok_injective h).symm
    exact he
  · rw [bind_eq_ok] at h; obtain ⟨output, hloop, h⟩ := h
    have hlive : ∃ r : Run, output = runFields r ∧ claimState r = claimState s := by
      unfold opt.escape.NoescapeRun.recheck_caller_loop at hloop
      refine loop_success _ (fun (k : Run × Std.Usize) => claimState k.1 = claimState s)
        (fun out => ∃ r, out = runFields r ∧ claimState r = claimState s) ?_ ?_ _ _ rfl hloop
      · rintro ⟨current, i⟩ state hinv hstep
        simp only [opt.escape.NoescapeRun.recheck_caller_loop.body] at hstep
        rw [bind_eq_ok] at hstep; obtain ⟨bucket, _, hstep⟩ := hstep
        split at hstep
        · rw [bind_eq_ok] at hstep; obtain ⟨⟨param, cid⟩, _, hstep⟩ := hstep
          change Std.bind (opt.escape.NoescapeRun.enqueue_live_claim current cid) _ = _ at hstep
          rw [bind_eq_ok] at hstep; obtain ⟨st, hs, hstep⟩ := hstep
          rw [bind_eq_ok] at hstep; obtain ⟨j, _, hstep⟩ := hstep
          simp at hstep
          subst state
          exact (enqueue_preserves_claim_state _ _ _ hs).trans hinv
        · simp at hstep
      · rintro ⟨current, i⟩ out hinv hdone
        simp only [opt.escape.NoescapeRun.recheck_caller_loop.body] at hdone
        rw [bind_eq_ok] at hdone; obtain ⟨bucket, _, hdone⟩ := hdone
        split at hdone
        · simp [bind_eq_ok] at hdone
        · simp at hdone
          subst out
          exact ⟨current, rfl, hinv⟩
    obtain ⟨r, rfl, hr⟩ := hlive
    change ok r = ok next at h
    exact (congrArg claimState (Result.ok_injective h).symm).trans hr

theorem recheck_callers_preserves_claim_state (s next : Run) (fi : Std.Usize)
    (h : opt.escape.NoescapeRun.recheck_callers s fi = ok next) : claimState next = claimState s := by
  unfold opt.escape.NoescapeRun.recheck_callers at h
  change (if fi >= alloc.vec.Vec.len s.callers_of_fn then ok s else _) = ok next at h
  split at h
  · exact congrArg claimState (Result.ok_injective h).symm
  · rw [bind_eq_ok] at h; obtain ⟨output, hloop, h⟩ := h
    have hlive : ∃ r : Run, output = runFields r ∧ claimState r = claimState s := by
      unfold opt.escape.NoescapeRun.recheck_callers_loop at hloop
      refine loop_success _ (fun (k : Run × Std.Usize) => claimState k.1 = claimState s)
        (fun out => ∃ r, out = runFields r ∧ claimState r = claimState s) ?_ ?_ _ _ rfl hloop
      · rintro ⟨current, i⟩ state hinv hstep
        simp only [opt.escape.NoescapeRun.recheck_callers_loop.body] at hstep
        rw [bind_eq_ok] at hstep; obtain ⟨callers, _, hstep⟩ := hstep
        split at hstep
        · rw [bind_eq_ok] at hstep; obtain ⟨caller, _, hstep⟩ := hstep
          simp only [lift, bind_ok] at hstep
          rw [bind_eq_ok] at hstep; obtain ⟨st, hs, hstep⟩ := hstep
          rw [bind_eq_ok] at hstep; obtain ⟨j, _, hstep⟩ := hstep
          simp at hstep
          subst state
          exact (recheck_caller_preserves_claim_state _ _ _ hs).trans hinv
        · simp at hstep
      · rintro ⟨current, i⟩ out hinv hdone
        simp only [opt.escape.NoescapeRun.recheck_callers_loop.body] at hdone
        rw [bind_eq_ok] at hdone; obtain ⟨callers, _, hdone⟩ := hdone
        split at hdone
        · simp [bind_eq_ok] at hdone
        · simp at hdone
          subst out
          exact ⟨current, rfl, hinv⟩
    obtain ⟨r, rfl, hr⟩ := hlive
    change ok r = ok next at h
    exact (congrArg claimState (Result.ok_injective h).symm).trans hr

end BeamcProofs.Opt.Escape
