import BeamcProofs.RouteB.Checker.CutStepGlue
import BeamcProofs.CertCheck.CutShape
import BeamcProofs.CertCheck.CutEndLabel

/-!
# `PathsOf`: the cut hop's listed paths are the certificate's (LV, `cut_sound` rank / determined)

`cutChecked X mabi paths …` takes its paths as an argument. `PathsOf X paths` fixes them: a
`CPath` is listed exactly when it is the shape (`CutShape`) of a certificate path `x` of some cut
`ci` (`PathOfCut`, rule 4) read off that path's arm run (`ArmRun`, rule 3):

* `len` the trace length, `choice` `choiceAt`, `startCut` `ci`;
* `src` `srcAt` with `moves` (`movesOf`): the path walks a src block (`f_blocks ≠ []`; with no src
  block `src_walk` accepts only a `Block` end at the start block, `src_walk_empty`);
* `endCut` the first cut whose block is the path's end block (`endCutOf`; `0` for a path that does
  not end at a block, whose end is `Exit`, not a contract).

`determined_of_pathsOf` gives `DeterminedOb` (rule 3 (a)(b)(c)) from `CutShape.shape_determined`
and rule 4's path uniqueness per cut (`CutGood`, from `tgt_cover_sound`): two listed paths of one
cut agreeing on the choices through `i` have the same src progress at `i`, end at `i + 1`
together, and, ending there, have the same arms, so they are the same certificate path and end at
the same cut.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.CutPathsOf

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.CutRank
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.ArmsReach (ArmRun)
open BeamcProofs.CertCheck.CutShape (choiceAt srcAt shape_determined)
open BeamcProofs.CertCheck.TgtCover (PathOfCut CutGood)

variable {World : Type}

/-- The path moves the src: it walks a src block, or it does not end at a block edge. -/
def movesOf (pc : BeamcCore.Opt.opt_verify.cut.PathCert) : Bool := !pc.f_blocks.val.isEmpty

/-- The cut a path ends at: the checker's own end cut, `find_cut` of the tgt end label at the
trace's last step (`CutEndLabel.endCutOfTrace`; `0` for a path that does not end at an edge). -/
noncomputable abbrev endCutOf (cut : BeamcCore.Opt.opt_verify.cut.CutCert) (s : opt_verify.seg.Segment)
    (tr : List (Nat × Nat)) : Nat :=
  BeamcProofs.CertCheck.CutEndLabel.endCutOfTrace cut s tr

/-- The rank of cut `c` in the certificate (`0` past the table). -/
def cutRankOf (X : CutCtx World) (c : Nat) : Nat := ((X.cert.cut_rank.val[c]?).map (·.val)).getD 0

/-- The `CPath` of certificate path `pc`, started at cut `ci`, read off its arm trace `tr` in
segment `s`. -/
noncomputable def cpathOf (cut : BeamcCore.Opt.opt_verify.cut.CutCert) (s : opt_verify.seg.Segment)
    (pc : BeamcCore.Opt.opt_verify.cut.PathCert) (ci : Nat) (tr : List (Nat × Nat)) : CPath where
  shape := { len := tr.length, src := srcAt s tr (movesOf pc), startCut := ci,
             endCut := endCutOf cut s tr }
  choice := choiceAt tr

/-- **The listed paths are the certificate's.** -/
def PathsOf (X : CutCtx World) (paths : List CPath) : Prop :=
  ∀ p, p ∈ paths ↔
    ∃ (x ci : Nat) (hx : x < X.cert.cut.paths.val.length) (hs : ci < X.segs.val.length)
      (tr : List (Nat × Nat)),
      PathOfCut X.cert.cut x ci ∧
      ArmRun X.segs.val[ci] 0 (X.cert.cut.paths.val[x]).g_arms.val tr ∧
      p = cpathOf X.cert.cut X.segs.val[ci] (X.cert.cut.paths.val[x]) ci tr

/-- **Rule 3 (a)(b)(c) for the cut hop**: the listed paths are prefix-determined. -/
theorem determined_of_pathsOf {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi}
    {paths : List CPath} {M : Nat} {cutRank : Nat → Nat} {T : BeamcProofs.CertCheck.CutChecked.MTrace X mabi} {B : Nat → Prop} {Cut : Nat × Nat → Prop} {E : Nat → Nat} {W : BeamcProofs.CertCheck.CutWalk.SegCalls}
    {cm : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets}
    {Exit : BeamcProofs.Spec.FullMachine.State World → BeamcProofs.Sim.MachEv.State World → Prop}
    (hP : PathsOf X paths) (good : ∀ ci, ci < X.segs.val.length → CutGood X.segs X.cert.cut ci) :
    CutCompose.DeterminedOb (cutChecked X mabi paths M cutRank T B Cut E W cm ma pw Exit) := by
  intro c π i b p q hp hq ep eq hpb hqb
  obtain ⟨x1, c1, hx1, hs1, t1, po1, r1, rfl⟩ := (hP p).mp hp
  obtain ⟨x2, c2, hx2, hs2, t2, po2, r2, rfl⟩ := (hP q).mp hq
  obtain ⟨e1, l1, ch1⟩ := ep
  obtain ⟨e2, l2, ch2⟩ := eq
  simp only [cpathOf] at e1 e2 l1 l2 ch1 ch2 hpb hqb ⊢
  subst e1; subst e2
  have hch : ∀ j, j ≤ i → choiceAt t1 j = choiceAt t2 j := by
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · rw [ch1 j hj, ch2 j hj]
    · rw [hpb, hqb]
  -- the same certificate path when the arms agree (rule 4 uniqueness per cut)
  have uniq : (X.cert.cut.paths.val[x1]).g_arms.val = (X.cert.cut.paths.val[x2]).g_arms.val →
      x1 = x2 := by
    intro ha
    refine (good _ hs1).2.2 x1 x2 hx1 hx2 po1 po2 ?_
    rcases h1 : (X.cert.cut.paths.val[x1]).g_arms with ⟨s1⟩
    rcases h2 : (X.cert.cut.paths.val[x2]).g_arms with ⟨s2⟩
    rw [h1, h2] at ha
    have : s1 = s2 := Aeneas.Std.Slice.ext _ _ ha
    subst this; rfl
  obtain ⟨hsrc, hlen, hend⟩ := shape_determined (m1 := movesOf X.cert.cut.paths.val[x1])
    (m2 := movesOf X.cert.cut.paths.val[x2]) r1 r2
    (fun ha => by obtain rfl := uniq ha; rfl) l1 l2 hch
  refine ⟨hsrc, hlen, fun h => ?_⟩
  obtain rfl := uniq (hend h)
  rw [BeamcProofs.CertCheck.CutEndLabel.armRun_func r1 r2 rfl]


theorem valid_ne_format : opt_verify.VALID ≠ certcheck.CC_FORMAT := by
  unfold opt_verify.VALID certcheck.CC_FORMAT; decide

theorem valid_ne_size : opt_verify.VALID ≠ opt_verify.REJECT_SIZE := by
  unfold opt_verify.VALID opt_verify.REJECT_SIZE; decide

/-- **A path with no src block** (`f_blocks = []`): the src walk stutters to the start block's edge
and the path's end is that block, or it rejects. -/
theorem src_walk_empty {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {cert : BeamcCore.Opt.certfmt.Cert} {ci : Std.Usize} {px : BeamcCore.Opt.certfmt.PathExt} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {ps : certcheck_mach.path_check.P} {w : Std.U64}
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

/-- **Rule 2 for the cut hop** (`RankOb`): every listed path is shorter than `M`, and a path whose
src never progresses ends at a cut of lower rank. Premises: every listed path is accepted by some
run (`CHECKMACH-ALL-PATHS`: `CheckMachAll.acc_of_checkMach`, from `check_mach_listed`'s acceptance) and `M` above every length (the
composition's choice). The end cut is the checker's own (`find_cut` of the walk's end label, which
`walk_end` ties to the trace's last step), so no uniqueness of a src block's cut is needed. -/
theorem rank_of_pathsOf {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi}
    {paths : List CPath} {M : Nat} {T : BeamcProofs.CertCheck.CutChecked.MTrace X mabi} {B : Nat → Prop} {Cut : Nat × Nat → Prop} {E : Nat → Nat} {W : BeamcProofs.CertCheck.CutWalk.SegCalls}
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
  have he : (X.cert.cut.paths.val[x]).f_blocks.val = [] := by
    simpa [movesOf] using hm
  obtain ⟨pi, ci', ar0, w0, rfl, rfl, ar', w', hacc, -⟩ := acc _ _ hs po
  obtain ⟨hpc, hpx, hseg, hk, ar4, w1, st, env, rd, lits, bf, ar3, br, ar5, w2,
    st3, ps, cur, tend, mem, heap, heap0, room, ar7, fo, ar8, ps1, w3, tr, al, mv, pst, hloop, -, -, -, -, -, -, -, hsw,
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
