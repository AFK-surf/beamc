import BeamcProofs.Opt.EscapeNoEscapeStep
import BeamcProofs.Opt.EscapePruneRound
import BeamcProofs.Opt.EscapeReadOnlyIndex

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Opt.Escape
open BeamcCore.Opt BeamcProofs.Ssa

def NoEscapePostfixed (p : ssa.SsaProgram) (claims : Slice witness.NoEscapeParam)
    (live : Slice Bool) : Prop :=
  ∀ i : Nat, live.val[i]? = some true →
    ∃ claim, claims.val[i]? = some claim ∧
      ∃ (hf : claim.func.val < p.functions.val.length)
        (he : 0 < p.functions.val[claim.func.val].blocks.val.length)
        (hp : claim.param.val < p.functions.val[claim.func.val].blocks.val[0].params.val.length),
      ReadOnlyFunction claims (alloc.vec.Vec.new _) false live
        p.functions.val[claim.func.val].blocks.val[0].params.val[claim.param.val]
        p.functions.val[claim.func.val]

theorem initial_run_index (p : ssa.SsaProgram) (claims : Slice witness.NoEscapeParam)
    (run : Run) (h : opt.escape.NoescapeRun.new p claims = ok run)
    (hfit : claims.val.length ≤ 2 ^ U32.numBits) :
    IndexedClaimsPrefix run.idx claims claims.val.length := by
  unfold opt.escape.NoescapeRun.new at h
  rw [bind_eq_ok] at h; obtain ⟨calls, _, h⟩ := h
  unfold opt.escape.NoescapeRun.with_calls at h
  rw [bind_eq_ok] at h; obtain ⟨⟨p', live⟩, _, h⟩ := h
  change Std.bind (opt.escape.build_claim_index _ _) _ = _ at h
  rw [bind_eq_ok] at h; obtain ⟨idx, hidx, h⟩ := h
  have hmatch := (claim_index_matches _ _ _ hfit hidx).2
  rw [bind_eq_ok] at h; obtain ⟨callers, _, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨queued, _, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨work, _, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨⟨work', tail⟩, _, h⟩ := h
  change Std.bind (alloc.vec.Vec.resize _ _ _ _) _ = _ at h
  rw [bind_eq_ok] at h; obtain ⟨dirty, _, h⟩ := h
  have hsame : idx = run.idx := congrArg opt.escape.NoescapeRun.idx (Result.ok_injective h)
  exact hsame ▸ hmatch

/-- Every retained claim names an existing entry parameter. Every use of that parameter
is read-only or passes it to another retained claim in the same final set. -/
theorem verify_noescape_sound (p : ssa.SsaProgram) (claims : Slice witness.NoEscapeParam)
    (live : alloc.vec.Vec Bool) (hfit : claims.val.length ≤ 2 ^ U32.numBits)
    (h : opt.escape.verify_noescape p claims = ok live) : NoEscapePostfixed p claims live.slice := by
  unfold opt.escape.verify_noescape at h
  rw [bind_eq_ok] at h; obtain ⟨run, hrun, hfin⟩ := h
  have hidx := initial_run_index p claims run hrun hfit
  unfold opt.escape.NoescapeRun.finish at hfin
  rw [bind_eq_ok] at hfin; obtain ⟨proposal, hloop, hclose⟩ := hfin
  have hpres := (finish_worklist_claim_state _ _ _ _ hloop).1
  have hidx' : IndexedClaimsPrefix proposal.idx claims claims.val.length := hpres.symm ▸ hidx
  have hchecked := close_live_claims_sound p claims proposal.idx proposal.live live hclose
  intro i hi
  have hbound := List.getElem?_eq_some_iff.mp hi
  obtain ⟨claim, hclaim, hf, he, hp, hcheck⟩ := hchecked i hbound.1 hi
  exact ⟨claim, hclaim, hf, he, hp,
    read_only_of_index _ _ _ hidx' _ _ (read_only_uses_idx_sound _ _ _ _ hcheck)⟩

end BeamcProofs.Opt.Escape
