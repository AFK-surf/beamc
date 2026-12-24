import BeamcProofs.CertCheck.BarStepOnce
import BeamcProofs.CertCheck.EndReady
import BeamcProofs.CertCheck.PairedStep
import BeamcProofs.RouteB.Checker.CutPathsOf

/-!
# The rank of the cut hop's listed paths (LV, `cut_sound` rank; the raise's path P2, U1)

`rank_of_pathsOf` (rule 2): a listed path whose source never progresses ends at a cut of lower rank. Its source does not
move at the last step either (`movesOf`), so it has no source block, or it goes to a cut along the exception edge of
a call that raised. The second has the call's barrier step, where the source moves (`raise_end_barrier`): the source
walk consumes a pair at the call's row (`raise_pair_lt`), and a target walk without a barrier step records none
(`walk_no_bars`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.CutPathsOf

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.CutRank
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.ArmsReach (ArmRun)
open BeamcProofs.CertCheck.CutEndLabel (EndsEdge body_none runInv_walk walk_end)
open BeamcProofs.CertCheck.TgtCover (PathOfCut)

variable {World : Type}

theorem valid_ne_format : opt_verify.VALID ≠ certcheck.CC_FORMAT := by
  unfold opt_verify.VALID certcheck.CC_FORMAT; decide

theorem valid_ne_size : opt_verify.VALID ≠ opt_verify.REJECT_SIZE := by
  unfold opt_verify.VALID opt_verify.REJECT_SIZE; decide

/-- **A path with no src block** (`f_blocks = []`): the src walk stutters to the start block's edge
and the path's end is that block, or it rejects. -/
theorem src_walk_empty {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {cert : BeamcCore.Opt.certfmt.Cert} {ci : Std.Usize} {px : BeamcCore.Opt.certfmt.PathExt}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ps : certcheck_mach.path_check.P} {w : Std.U64}
    {fo : certcheck_mach.path_check.SrcOut} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps' : certcheck_mach.path_check.P} {w' : Std.U64}
    (h : certcheck_mach.path_check.src_walk ar f cert ci px pc ps w = ok (fo, ar', ps', w'))
    (he : pc.f_blocks.val = []) :
    (∃ t a, fo = .Edge t a ∧ pc.«end» = .Block t) ∨
      ∃ c, fo = .Bad c ∧ c ≠ opt_verify.VALID := by
  unfold certcheck_mach.path_check.src_walk at h
  dsimp only at h
  by_cases c1 : (alloc.vec.Vec.len pc.f_blocks != alloc.vec.Vec.len pc.f_arms) = true
  · rw [if_pos c1] at h; ok_inj h; exact .inr ⟨_, h.1.symm, fun e => valid_ne_format e.symm⟩
  rw [if_neg c1] at h
  by_cases c2 : ci ≥ alloc.vec.Vec.len cert.cut.cuts
  · rw [if_pos c2] at h; ok_inj h; exact .inr ⟨_, h.1.symm, fun e => valid_ne_format e.symm⟩
  rw [if_neg c2] at h
  peel_bind h as ⟨_, start⟩
  peel_bind h as b with hemp
  have hb : b = true := by
    unfold alloc.vec.Vec.is_empty at hemp
    have := Result.ok_injective hemp
    rw [← this]; simp [he]
  subst hb
  rw [if_pos rfl, if_pos rfl] at h
  cases hend : pc.«end» with
  | Block b1 =>
    rw [hend] at h
    dsimp only at h
    by_cases c3 : (b1 != start) = true
    · rw [if_pos c3] at h; ok_inj h; exact .inr ⟨_, h.1.symm, fun e => valid_ne_format e.symm⟩
    rw [if_neg c3] at h
    peel_bind h as ⟨params, ar1⟩
    change (if ar1.overflow = true then
        ok (certcheck_mach.path_check.SrcOut.Bad opt_verify.REJECT_SIZE, ar1, ps, w)
      else ok (certcheck_mach.path_check.SrcOut.Edge b1 params, ar1, ps, w)) = _ at h
    by_cases c4 : ar1.overflow = true
    · rw [if_pos c4] at h; ok_inj h; exact .inr ⟨_, h.1.symm, fun e => valid_ne_size e.symm⟩
    rw [if_neg c4] at h
    ok_inj h; exact .inl ⟨b1, params, h.1.symm, rfl⟩
  | SelfTail | Exit | Infeasible =>
    rw [hend] at h
    dsimp only at h
    ok_inj h
    exact .inr ⟨_, h.1.symm, fun e => BeamcProofs.CertCheck.PathRank.valid_ne_end e.symm⟩

/-- **A path without a barrier step passes none.** -/
theorem walk_no_bars {s : opt_verify.seg.Segment} {ch : Slice Std.U32} {tr : List (Nat × Nat)} {x0 y : Walk.WState}
    {ps0 ps : certcheck_mach.path_check.P} {n : Nat} (w : WalkRun s ch x0 ps0 n y ps) (h0 : x0.2.2.2.2 = true)
    (c0 : CurRun s ch x0.2.2.1 tr)
    (nb : ∀ j (hj : j < tr.length), BeamcProofs.CertCheck.CutShape.barrierAt s (tr[j]).1 = false)
    (b0 : ps0.bars.val = []) :
    ps.bars.val = [] ∧ (y.2.2.2.2 = false → ∀ a b c d, y.2.2.2.1 ≠ .Barrier a b c d) := by
  induction w with
  | refl => exact ⟨b0, fun h => by rw [h0] at h; cases h⟩
  | @iter n y z ps w hit ih =>
    refine ⟨ih.1, fun hz a b c d he => ?_⟩
    have hr := Walk.iter_running hit
    obtain ⟨ar', st', cur', ev', run'⟩ := z
    simp only at hz he
    subst hz he
    have hb := (iter_barrier_iff hit (fun _ k h => by cases h)).mpr ⟨rfl, _, _, _, _, rfl⟩
    rcases (runInv_walk w h0 c0).1 hr with run | hn
    · obtain ⟨cc, t, ht⟩ := ArmRun.head run
      have hj : n < tr.length := by
        by_contra hc
        rw [List.drop_eq_nil_of_le (by omega)] at ht
        cases ht
      rw [List.drop_eq_getElem_cons hj] at ht
      have h1 := nb n hj
      rw [(List.cons.inj ht).1] at h1
      simp only at h1
      rw [h1] at hb
      cases hb
    · obtain ⟨ar, st, cur, ev, run⟩ := y
      simp only at hr hn
      subst hr
      have e := body_none hn hit
      simp at e
  | @event n ar st cur ev ps ar2 st2 ps1 cur2 w ht ih =>
    refine ⟨?_, fun h => by cases h⟩
    rw [List.eq_nil_iff_forall_not_mem]
    intro b hb
    rcases BeamcProofs.CertCheck.BarStepOnce.tgtEvent_bars ht b hb with h | ⟨a, o, i, g, he, -⟩
    · rw [ih.1] at h
      cases h
    · exact ih.2 rfl a o i g he

/-- **A path to a cut that a raise leaves has a barrier step**, the call's: such a path moves the source. -/
theorem raise_end_barrier {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    (hA : Accepted X pi ci ar0 w0) (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length)
    {tr : List (Nat × Nat)} (r : ArmRun X.segs.val[ci.val] 0 (X.cert.cut.paths.val[pi.val]).g_arms.val tr)
    (he : EndsEdge X.segs.val[ci.val] tr) (hr : RaiseEnd X.f X.cert.cut.paths.val[pi.val])
    (nb : ∀ j (hj : j < tr.length),
      BeamcProofs.CertCheck.CutShape.barrierAt X.segs.val[ci.val] (tr[j]).1 = false) : False := by
  have c0 : CurRun X.segs.val[ci.val] (alloc.vec.Vec.deref (X.cert.cut.paths.val[pi.val]).g_arms)
      { step := 0#u32, choice := 0#u32 } tr := by
    unfold CurRun
    simpa using r
  obtain ⟨-, hpx, arS0, psS0, wS0, fo, arE, psE, wE, e, hs0, hwalk,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, we⟩,
    pairs, -, -⟩ := src_walk_end hA
  obtain ⟨gb, ws, rfl⟩ := he.edge (walk_end we rfl c0)
  -- the source walk ends along an edge too
  obtain ⟨t, a, rfl⟩ : ∃ t a, fo = .Edge t a := by
    cases fo with
    | Edge t a => exact ⟨t, a, rfl⟩
    | Exit ts =>
      obtain ⟨ar, w, h, -⟩ := pairs
      unfold certcheck_mach.path_check.exit_ok at h
      exfalso
      cases ts <;> simp [certcheck.CC_END, opt_verify.VALID] at h
    | Raise c rr =>
      obtain ⟨ar, w, h, -⟩ := pairs
      unfold certcheck_mach.path_check.raise_ok at h
      exfalso
      simp [certcheck.CC_END, opt_verify.VALID] at h
    | Bad c =>
      exfalso
      obtain ⟨_, _, _, _, _, fo2, _, _, _, hs2, hwalk2, hbad, -⟩ := src_walk_of_accepted hA
      obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs0 hs2
      have e2 := Result.ok_injective (hwalk.symm.trans hwalk2)
      simp only [Prod.mk.injEq] at e2
      obtain rfl := hbad c e2.1.symm
      exact src_walk_nv hwalk rfl
  have nbE : ∀ e, certcheck_mach.path_check.SrcOut.Edge t a ≠ .Bad e := fun _ h => by cases h
  obtain ⟨biE, gE, chE, lastE⟩ := src_walk_trace hwalk nbE hr.ne
  have h1 := (raise_pair_lt chE lastE hr rfl _ _ rfl (by
    rw [List.getElem?_eq_getElem (List.length_pos_iff.mpr hr.ne)]; rfl) (.inl rfl)).2
  apply h1
  have h2 : psE.bars = psS0.bars := congrArg (·.1) (walk_cursors chE nbE).log
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    -, -, -, -, -, hloop, -, -, -, -, -, -, rfl⟩ := hs0
  obtain ⟨n, stp, e1, -, w⟩ := path_loop1_walk hloop
  show psE.bars.val = []
  rw [h2]
  exact (walk_no_bars w rfl c0 nb rfl).1

/-- **Rule 2 for the cut hop** (`RankOb`): every listed path is shorter than `M`, and a path whose
src never progresses ends at a cut of lower rank. Such a path has no source block: one that a raise leaves
has the call's barrier step (`raise_end_barrier`). Premises: every listed path is accepted by some
run (`CHECKMACH-ALL-PATHS`: `CheckMachAll.acc_of_checkMach`, from `check_mach_listed`'s acceptance)
and `M` above every length (the composition's choice). The end cut is the checker's own (`find_cut` of the walk's
end label, which `walk_end` ties to the trace's last step), so no uniqueness of a src block's cut is needed. -/
theorem rank_of_pathsOf {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi}
    {paths : List CPath} {M : Nat} {T : BeamcProofs.CertCheck.CutChecked.MTrace X mabi}
    {B : Nat → Prop} {Cut : Nat × Nat → Prop} {E : Nat → Nat} {W : BeamcProofs.CertCheck.CutWalk.SegCalls}
    {cm : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets}
    {Exit : BeamcProofs.Spec.FullMachine.State World → BeamcProofs.Sim.MachEv.State World → Prop}
    (hP : PathsOf X paths)
    (acc : ∀ x ci, ci < X.segs.val.length → PathOfCut X.cert.cut x ci →
      ∃ (pi ci' : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64),
        pi.val = x ∧ ci'.val = ci ∧ Accepted X pi ci' ar0 w0)
    (lenM : ∀ p ∈ paths, p.shape.len < M) :
    CutCompose.RankOb (cutChecked X mabi paths M (cutRankOf X) T B Cut E W cm ma pw Exit) := by
  intro p hp
  refine ⟨lenM p hp, fun hsrc => ?_⟩
  obtain ⟨x, ci, hx, hs, t, po, r, rfl⟩ := (hP p).mp hp
  simp only [cpathOf, cutChecked] at hsrc ⊢
  have hm := BeamcProofs.CertCheck.CutShape.moves_false_of_src r hsrc
  obtain ⟨pi, ci', ar0, w0, rfl, rfl, hA⟩ := acc _ _ hs po
  have he : (X.cert.cut.paths.val[pi.val]).f_blocks.val = [] := by
    rcases movesOf_false.mp hm with h | ⟨h1, h2⟩
    · exact h
    · exact (raise_end_barrier hA hx hs r h1 h2 (BeamcProofs.CertCheck.CutShape.no_barrier_of_src hsrc)).elim
  obtain ⟨ar', w', hacc, -⟩ := hA
  obtain ⟨hpc, hpx, hseg, hk, ar4, w1, st, env, rd, lits, bf, ar3, br, ar5, w2,
    st3, ps, cur, tend, mem, heap, heap0, room, ar7, fo, ar8, ps1, w3, tr, al, hloop, -, -, -, -, -, -, -, hsw,
    hend⟩ := BeamcProofs.CertCheck.PathRank.path_valid hacc
  rcases src_walk_empty hsw he with ⟨tb, a, rfl, hblk⟩ | ⟨c, rfl, hc⟩
  · rcases hend with ⟨_, he'⟩ | ⟨_, _, he'⟩ | he' |
      ⟨t', a', he', hb', ec, hec, hcut, ⟨gb, ws, ecU, htend, hfc, hecv⟩, hrank⟩
    · cases he'
    · cases he'
    · cases he'
    · obtain ⟨h1, h2, hlt⟩ := hrank he
      cases he'
      -- the walk ends at the trace's last step, at the segment end the checker's `find_cut` reads
      obtain ⟨n, stp, e, hte, w⟩ := BeamcProofs.CertCheck.CutWalk.path_loop1_walk hloop
      have c0 : BeamcProofs.CertCheck.CutWalk.CurRun X.segs.val[ci'.val]
          (alloc.vec.Vec.deref (X.cert.cut.paths.val[pi.val]).g_arms)
          { step := 0#u32, choice := 0#u32 } t := by
        unfold BeamcProofs.CertCheck.CutWalk.CurRun
        simpa using r
      obtain ⟨hlast, e0, he0, a0, s0, ar1, st1, hres⟩ :=
        BeamcProofs.CertCheck.CutEndLabel.walk_end w rfl c0
      rw [htend] at hte
      cases hte
      obtain ⟨args, rfl⟩ := BeamcProofs.CertCheck.CutEndLabel.resolveEnd_edge hres
      have heq : BeamcProofs.CertCheck.CutEndLabel.endCutOfTrace X.cert.cut X.segs.val[ci'.val] t = ec :=
        BeamcProofs.CertCheck.CutEndLabel.endCutOfTrace_eq ⟨cur.step, gb, ecU, args, hlast, he0, hfc, hecv⟩
      first | rw [heq] | simp only [endCutOf, heq]
      simp only [cutRankOf, List.getElem?_eq_getElem h1,
        List.getElem?_eq_getElem h2, Option.map_some, Option.getD_some]
      exact hlt
  · rcases hend with ⟨_, he'⟩ | ⟨_, _, he'⟩ | he' | ⟨_, _, he', -⟩
    · cases he'
    · cases he'
    · cases he'; exact absurd rfl hc
    · cases he'

end BeamcProofs.RouteB.Checker.CutPathsOf
