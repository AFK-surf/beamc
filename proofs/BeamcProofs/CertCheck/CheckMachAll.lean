import BeamcProofs.CertCheck.CutInv
import BeamcProofs.CertCheck.TgtCover
import BeamcProofs.CertCheck.PathGrows
import BeamcProofs.CertCheck.ArenaFactsOk
import BeamcProofs.CertCheck.ValKeys
import BeamcProofs.CertCheck.RegRoles

/-! # `CHECKMACH-ALL-PATHS` (LV, `cut_sound` rank): every listed path has an accepted run

`check_mach_listed`'s last loop runs `path_code` on every certificate path `p`, at the cut
`find_cut` gives for the path's tgt start block, and accepts only when each returns `VALID`.
`path_code` returns `VALID` only when `path` does. A path of cut `ci` (`PathOfCut`, rule 4) is
exactly one whose `find_cut` is `ci` (as a `U32`), so for `ci < 2 ^ 32` the accepted run is at `ci`.
Each run only grows the arena (`PathGrows.path_fr`), so `arena_facts_ok` on the last one holds of each run's end.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CheckMachAll

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.CertCheck.TgtCover (PathOfCut)
open BeamcProofs.CertCheck.CutWalk (GcGrows EndFacts)
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)

variable {World : Type}

/-- Path `q`'s acceptance, at every cut it is a path of (below `2 ^ 32`), from an arena that grew out of `aI`, in
one that grew into `aE`. -/
def PathAcc (f : BeamcCore.Opt.ssa.SsaFunction)
    (segs : Slice opt_verify.seg.Segment) (cert : BeamcCore.Opt.certfmt.Cert)
    (bifs : Slice (Std.U32 × Std.U32 × Std.Usize)) (abi : certcheck_mach.path_check.Abi)
    (q : Std.Usize) (aI aE : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop :=
  ∃ ar0 w0 ar', Fr aI ar0 ∧ Fr ar' aE ∧
    ∀ ci : Std.Usize, certcheck_mach.path_check.path_of_cut cert.cut q ci = ok true → ci.val < 2 ^ 32 →
    ∃ w', certcheck_mach.path_check.path ar0 f segs cert q ci bifs abi w0 =
      ok (opt_verify.VALID, ar', w')

theorem PathAcc.mono {f : BeamcCore.Opt.ssa.SsaFunction} {segs : Slice opt_verify.seg.Segment}
    {cert : BeamcCore.Opt.certfmt.Cert} {bifs : Slice (Std.U32 × Std.U32 × Std.Usize)}
    {abi : certcheck_mach.path_check.Abi} {q : Std.Usize} {i j a b : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : PathAcc f segs cert bifs abi q j a) (g0 : Fr i j) (g : Fr a b) : PathAcc f segs cert bifs abi q i b := by
  obtain ⟨ar0, w0, ar', fr0, fr, H⟩ := h
  exact ⟨ar0, w0, ar', g0.trans fr0, fr.trans g, H⟩

/-- **`path_code` accepting path `p`** gives `path` accepting it at its cut, and only grows the arena. -/
theorem pathCode_acc (gcG : GcGrows) {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {segs : Slice opt_verify.seg.Segment}
    {cert : BeamcCore.Opt.certfmt.Cert} {p : Std.Usize} {budget : Std.U64}
    {bifs : Slice (Std.U32 × Std.U32 × Std.Usize)} {abi : certcheck_mach.path_check.Abi}
    {work : Std.U64} {ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {w2 : Std.U64}
    (h : certcheck_mach.path_check.path_code ar f segs cert p budget bifs abi work =
      ok (opt_verify.VALID, ar1, w2)) :
    PathAcc f segs cert bifs abi p ar ar1 ∧ Fr ar ar1 := by
  unfold certcheck_mach.path_check.path_code at h
  peel_bind h as pc with hpc
  split at h
  · ok_inj h; exact absurd h.1 (by unfold certcheck.CC_FORMAT opt_verify.VALID; decide)
  rename_i hlen
  peel_bind h as i1 with hi1
  peel_bind h as ci with hci
  split at h
  · ok_inj h; exact absurd h.1 (by unfold certcheck.CC_FORMAT opt_verify.VALID; decide)
  peel_bind h
  peel_bind h
  peel_bind h
  peel_bind h
  peel_bind h
  peel_bind h as work1
  split at h
  · ok_inj h; exact absurd h.1 (by unfold certcheck.CC_WORK opt_verify.VALID; decide)
  peel_bind h as i6 with hi6
  peel_bind h as ⟨code, ar2, work2⟩ with hp
  change (if code = opt_verify.VALID then _ else _) = _ at h
  have hcode : code = opt_verify.VALID := by
    split at h
    · assumption
    · ok_inj h; exact h.1
  subst hcode
  have ha : ar1 = ar2 := by
    rw [if_pos rfl] at h
    split at h
    · ok_inj h; exact absurd h.1 (by unfold certcheck.CC_WORK opt_verify.VALID; decide)
    · ok_inj h; exact h.2.1.symm
  subst ha
  refine ⟨⟨ar, work1, ar1, Fr.refl _, Fr.refl _, fun ci' hpoc hlt => ⟨work2, ?_⟩⟩,
    BeamcProofs.CertCheck.PathGrows.path_fr gcG hp⟩
  -- `path_of_cut p ci'` read the same `find_cut`: `ci = ci'` as a `U32`
  unfold certcheck_mach.path_check.path_of_cut at hpoc
  rw [hpc] at hpoc
  simp only [bind_ok] at hpoc
  have hlen' : alloc.vec.Vec.len pc.g_blocks = 1#usize := by
    by_contra hne; exact hlen (by simpa using hne)
  rw [if_pos hlen', hi1] at hpoc
  simp only [bind_ok, hci] at hpoc
  obtain ⟨i3, hi3, hpoc⟩ := (bind_eq_ok _ _ _).mp hpoc
  have e := Result.ok_injective hpoc
  simp only [decide_eq_true_eq] at e
  have hi3' := Result.ok_injective hi3
  have hi6' := Result.ok_injective hi6
  have hv : i6 = ci' := by
    apply UScalar.eq_of_val_eq
    rw [← hi6', BeamcProofs.Ssa.cast_usize, e, ← hi3']
    simp only [UScalar.cast_val_eq, UScalarTy.numBits]
    exact Nat.mod_eq_of_lt (by simpa using hlt)
  subst hv
  exact hp


/-- Growth under a last arena in bounds is growth of the node list. -/
theorem nodes_of_fr {a b e : BeamcCore.Opt.ssa_sym.sym.Arena} (g0 : Fr a b) (g : Fr b e) (no : e.overflow = false)
    (bd : e.nodes.val.length < 4294967295) : a.nodes.val <+: b.nodes.val := by
  have hlen : ∀ x : BeamcCore.Opt.ssa_sym.sym.Arena,
      (BeamcProofs.SsaSym.Ext.absArena x).length = x.nodes.val.length := by
    intro x
    simp [BeamcProofs.SsaSym.Ext.absArena]
  have bE : (BeamcProofs.SsaSym.Ext.absArena e).length < BeamcProofs.SsaSym.NONE := by
    rw [hlen]
    exact bd
  have nb : b.overflow = false := by
    cases hb : b.overflow
    · rfl
    · exact absurd (g.1 hb) (by rw [no]; decide)
  exact BeamcProofs.SsaSym.Ext.ext_prefix (g0.2 nb (lt_of_le_of_lt (g.2 no bE).length_le bE))

set_option maxHeartbeats 1000000 in
/-- **`CHECKMACH-ALL-PATHS`**: an accepted `check_mach_listed` accepts every certificate path at its
cut (`PathAcc`), with the BIF keys it computes, from an arena that grew out of the first one, and its last arena,
which did not overflow, bounds each run's. -/
theorem checkMach_allPaths (gcG : GcGrows) {f : BeamcCore.Opt.ssa.SsaFunction}
    {vals : Slice BeamcCore.Opt.witness.ValFact} {segs : Slice opt_verify.seg.Segment}
    {cert : BeamcCore.Opt.certfmt.Cert} {abi : certcheck_mach.path_check.Abi}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {bv : alloc.vec.Vec (Std.U32 × Std.U32 × Std.Usize)}
    (h : certcheck_mach.path_check.check_mach_listed ar f vals segs cert abi =
      ok (opt_verify.VALID, ar'))
    (hb : certcheck_mach.path_check.bif_keys f abi = ok bv) :
    ar'.overflow = false ∧ Fr ar ar' ∧ ∀ q : Std.Usize, q.val < cert.cut.paths.val.length →
      PathAcc f segs cert (alloc.vec.Vec.deref bv) abi q ar ar' := by
  unfold certcheck_mach.path_check.check_mach_listed at h
  -- CUTS-U32 (main): more than `u32::MAX` cuts is refused
  peel_bind h as nU
  peel_bind h as mU
  by_cases hcu : nU > mU
  · rw [if_pos hcu] at h; (ok_inj h; exact absurd h.1 (by first | (unfold certcheck.CC_FORMAT opt_verify.VALID; decide) | (unfold certcheck.CC_ENTRY opt_verify.VALID; decide) | (unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide)))
  rw [if_neg hcu] at h
  change (if (Slice.len vals != alloc.vec.Vec.len f.val_types) = true then _ else _) = _ at h
  by_cases hc : (Slice.len vals != alloc.vec.Vec.len f.val_types) = true
  · rw [if_pos hc] at h; (ok_inj h; exact absurd h.1 (by first | (unfold certcheck.CC_FORMAT opt_verify.VALID; decide) | (unfold certcheck.CC_ENTRY opt_verify.VALID; decide) | (unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide)))
  rw [if_neg hc] at h
  change (if (Slice.len segs != alloc.vec.Vec.len cert.cut.cuts) = true then _ else _) = _ at h
  by_cases hc : (Slice.len segs != alloc.vec.Vec.len cert.cut.cuts) = true
  · rw [if_pos hc] at h; (ok_inj h; exact absurd h.1 (by first | (unfold certcheck.CC_FORMAT opt_verify.VALID; decide) | (unfold certcheck.CC_ENTRY opt_verify.VALID; decide) | (unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide)))
  rw [if_neg hc] at h
  change (if (alloc.vec.Vec.len cert.contracts != alloc.vec.Vec.len cert.cut.cuts) = true then _ else _) = _ at h
  by_cases hc : (alloc.vec.Vec.len cert.contracts != alloc.vec.Vec.len cert.cut.cuts) = true
  · rw [if_pos hc] at h; (ok_inj h; exact absurd h.1 (by first | (unfold certcheck.CC_FORMAT opt_verify.VALID; decide) | (unfold certcheck.CC_ENTRY opt_verify.VALID; decide) | (unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide)))
  rw [if_neg hc] at h
  change (if (alloc.vec.Vec.len cert.cut_rank != alloc.vec.Vec.len cert.cut.cuts) = true then _ else _) = _ at h
  by_cases hc : (alloc.vec.Vec.len cert.cut_rank != alloc.vec.Vec.len cert.cut.cuts) = true
  · rw [if_pos hc] at h; (ok_inj h; exact absurd h.1 (by first | (unfold certcheck.CC_FORMAT opt_verify.VALID; decide) | (unfold certcheck.CC_ENTRY opt_verify.VALID; decide) | (unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide)))
  rw [if_neg hc] at h
  change (if (alloc.vec.Vec.len cert.paths != alloc.vec.Vec.len cert.cut.paths) = true then _ else _) = _ at h
  by_cases hc : (alloc.vec.Vec.len cert.paths != alloc.vec.Vec.len cert.cut.paths) = true
  · rw [if_pos hc] at h; (ok_inj h; exact absurd h.1 (by first | (unfold certcheck.CC_FORMAT opt_verify.VALID; decide) | (unfold certcheck.CC_ENTRY opt_verify.VALID; decide) | (unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide)))
  rw [if_neg hc] at h
  peel_bind h as b
  by_cases hc : b = true
  · rw [if_pos hc] at h; (ok_inj h; exact absurd h.1 (by first | (unfold certcheck.CC_FORMAT opt_verify.VALID; decide) | (unfold certcheck.CC_ENTRY opt_verify.VALID; decide) | (unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide)))
  rw [if_neg hc] at h
  change (if (alloc.vec.Vec.len cert.cut.inv != alloc.vec.Vec.len cert.cut.cuts) = true then _ else _) = _ at h
  by_cases hc : (alloc.vec.Vec.len cert.cut.inv != alloc.vec.Vec.len cert.cut.cuts) = true
  · rw [if_pos hc] at h; (ok_inj h; exact absurd h.1 (by first | (unfold certcheck.CC_FORMAT opt_verify.VALID; decide) | (unfold certcheck.CC_ENTRY opt_verify.VALID; decide) | (unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide)))
  rw [if_neg hc] at h
  peel_bind h as code with hc0
  by_cases hc : (code != opt_verify.VALID) = true
  · rw [if_pos hc] at h; ok_inj h; simp [h.1] at hc
  rw [if_neg hc] at h
  peel_bind h as entry
  by_cases hc : entry = ssa_sym.sym.NONE
  · rw [if_pos hc] at h; (ok_inj h; exact absurd h.1 (by first | (unfold certcheck.CC_FORMAT opt_verify.VALID; decide) | (unfold certcheck.CC_ENTRY opt_verify.VALID; decide) | (unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide)))
  rw [if_neg hc] at h
  peel_bind h
  peel_bind h as ⟨e1, i9⟩
  change (if (i9 != 0#u32) = true then _ else _) = _ at h
  by_cases hc : (i9 != 0#u32) = true
  · rw [if_pos hc] at h; (ok_inj h; exact absurd h.1 (by first | (unfold certcheck.CC_FORMAT opt_verify.VALID; decide) | (unfold certcheck.CC_ENTRY opt_verify.VALID; decide) | (unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide)))
  rw [if_neg hc] at h
  peel_bind h
  peel_bind h
  peel_bind h as b1
  change (if b1 = true then _ else _) = _ at h
  by_cases hc : b1 = true
  · rw [if_pos hc] at h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h as bifs0 with hbk
    rw [hb] at hbk
    cases Result.ok_injective hbk
    peel_bind h as ⟨ar1, code1⟩ with h3
    change (if ar1.overflow = true then _ else _) = _ at h
    by_cases hc : ar1.overflow = true
    · rw [if_pos hc] at h; (ok_inj h; exact absurd h.1 (by first | (unfold certcheck.CC_FORMAT opt_verify.VALID; decide) | (unfold certcheck.CC_ENTRY opt_verify.VALID; decide) | (unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide)))
    rw [if_neg hc] at h
    ok_inj h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simpa using hc, ?_⟩
    unfold certcheck_mach.path_check.check_mach_listed_loop3 at h3
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun x : BeamcCore.Opt.ssa_sym.sym.Arena × Std.U8 × Std.U64 × Std.Usize =>
        x.2.1 = opt_verify.VALID → Fr ar x.1 ∧ ∀ q : Std.Usize, q.val < x.2.2.2.val →
          PathAcc f segs cert (alloc.vec.Vec.deref bv) abi q ar x.1)
      (fun r : BeamcCore.Opt.ssa_sym.sym.Arena × Std.U8 =>
        r.2 = opt_verify.VALID → Fr ar r.1 ∧ ∀ q : Std.Usize, q.val < cert.cut.paths.val.length →
          PathAcc f segs cert (alloc.vec.Vec.deref bv) abi q ar r.1)
      ?_ ?_ _ _ (fun _ => ⟨Fr.refl _, fun q hq => absurd hq (by simp)⟩) h3 rfl
    · rintro ⟨a1, c1, w1, p1⟩ y' inv step
      unfold certcheck_mach.path_check.check_mach_listed_loop3.body at step
      dsimp only at step inv
      split at step
      · split at step
        · rename_i hlt hcv
          peel_bind step as ⟨code2, ar2, work2⟩ with hpc
          peel_bind step as p2 with hp2
          ok_inj step
          subst step
          intro hv
          simp only at hv
          subst hv
          obtain ⟨acc, fr⟩ := pathCode_acc gcG hpc
          obtain ⟨g0, inv⟩ := inv hcv
          refine ⟨g0.trans fr, fun q hq => ?_⟩
          have hp2v : p2.val = p1.val + 1 := by
            have := UScalar.add_equiv p1 1#usize
            rw [hp2] at this; simp at this; omega
          simp only at hq
          rcases Nat.lt_or_ge q.val p1.val with hl | hl
          · exact (inv q hl).mono (Fr.refl _) fr
          · have hq' : q = p1 := UScalar.eq_of_val_eq (by omega)
            subst hq'
            exact acc.mono g0 (Fr.refl _)
        · ok_inj step
      · ok_inj step
    · rintro ⟨a1, c1, w1, p1⟩ y inv step
      unfold certcheck_mach.path_check.check_mach_listed_loop3.body at step
      dsimp only at step inv
      split at step
      · split at step
        · peel_bind step
          peel_bind step
          ok_inj step
        · ok_inj step
          subst step
          intro hv; exact absurd hv (by assumption)
      · ok_inj step
        subst step
        rename_i hge
        intro hv
        exact ⟨(inv hv).1, fun q hq => (inv hv).2 q (by simp only [alloc.vec.Vec.len, not_lt] at hge; scalar_tac)⟩
  · rw [if_neg hc] at h; (ok_inj h; exact absurd h.1 (by first | (unfold certcheck.CC_FORMAT opt_verify.VALID; decide) | (unfold certcheck.CC_ENTRY opt_verify.VALID; decide) | (unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide)))


/-- **`CHECKMACH-ALL-PATHS` for the cut hop** (`rank_of_pathsOf`'s `acc`): with `check_mach_listed`
accepted on `X`'s data (its BIF keys `X.bifs`) and at most `2 ^ 32` segments (cut indices are
`U32`), every path of a cut has an accepted `path` run at that cut. `arena_facts_ok` accepted the last arena,
so each run's end is well formed and no value has two leaves there (`ValKeys.valUniq_of_check`), and each run starts
in an arena that grew out of the producer's (`hP`). `typed` (SRC-TYPED, `EndFacts`; from the accepted run by
`TypedOpsOk.typedOps_of_checkMach`) asks of that one arena that its operation nodes be typed, and `lin` (LITS-IN) that
its literal addresses be linked ones. `hreg`: every register it reads is a role
(`RegRoles.checkMach_leaves`, from the whole `check_mach`). -/
theorem acc_of_checkMach (gcG : GcGrows) {X : BeamcProofs.CertCheck.CutWalk.CutCtx World}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {bv : alloc.vec.Vec (Std.U32 × Std.U32 × Std.Usize)}
    {vals : Slice BeamcCore.Opt.witness.ValFact}
    (h : certcheck_mach.path_check.check_mach_listed ar X.f vals X.segs X.cert X.abi =
      ok (opt_verify.VALID, ar'))
    (hP : X.arP = ar) (hb : certcheck_mach.path_check.bif_keys X.f X.abi = ok bv)
    (hfa : certcheck_mach.arena_facts_ok ar' = ok true)
    (typed : BeamcProofs.SsaSym.TypedOps X.f (BeamcProofs.SsaSym.Ext.absArena ar'))
    (lin : BeamcProofs.RouteB.Cut.Word.LitsIn X.linked ar')
    (hreg : BeamcProofs.CertCheck.RegsIn.LeavesIn
      (fun r => ∃ q ∈ (alloc.vec.Vec.deref X.abi.reg_roles).val, q.val = r) ar')
    (hbifs : X.bifs = alloc.vec.Vec.deref bv) (hseg : X.segs.val.length ≤ 2 ^ 32) :
    ∀ x ci, ci < X.segs.val.length → PathOfCut X.cert.cut x ci →
      ∃ (pi ci' : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64),
        pi.val = x ∧ ci'.val = ci ∧ BeamcProofs.CertCheck.CutWalk.Accepted X pi ci' ar0 w0 := by
  intro x ci hci hpo
  obtain ⟨hp, p', ci', hpx, hcx, hpoc⟩ := hpo
  obtain ⟨no, -, all⟩ := checkMach_allPaths gcG h hb
  obtain ⟨fa, len⟩ := BeamcProofs.CertCheck.ArenaFactsOk.facts_of_ok hfa no
  obtain ⟨ar0, w0, ar'', fr0, fr, H⟩ := all p' (by rw [hpx]; exact hp)
  obtain ⟨w'', hrun⟩ := H ci' hpoc (by rw [hcx]; exact lt_of_lt_of_le hci hseg)
  refine ⟨p', ci', ar0, w0, hpx, hcx, ar'', w'', ?_,
    BeamcProofs.CertCheck.PathGrows.endFacts_down fr
      ⟨fa, by omega, typed, BeamcProofs.CertCheck.ValKeys.valUniq_of_check hfa, lin, by omega⟩, ?_⟩
  · rw [hbifs]; exact hrun
  · refine ⟨?_, ⟨hpoc, by rw [hcx]; exact Nat.lt_of_lt_of_le hci hseg⟩,
      hreg.of_prefix (nodes_of_fr fr (Fr.refl _) no (by omega))⟩
    rw [hP]
    exact nodes_of_fr fr0 ((BeamcProofs.CertCheck.PathGrows.path_fr gcG hrun).trans fr) no (by omega)

end BeamcProofs.CertCheck.CheckMachAll
