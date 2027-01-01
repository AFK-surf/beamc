import BeamcProofs.CertCheck.SrcBarRow
import BeamcProofs.CertCheck.EndReady
import BeamcProofs.CertCheck.SrcSteps

/-!
# The source after a tail BIF (SRC-TAIL-LEFT; LV)

A barrier paired with a `TailCallBif`: the source is at the block's terminator (`barrier_ready`), and the call's step
returns from the function, owed until the target's own `Return`. `srcLeft_of_row` is the src side of the walk's
invariant after it (`CutInv.SrcLeft`): the accepted src walk ends at that terminator (`walk_exit_tail`), so its arena
is the path's last one, in bounds and typed, and every barrier pair is consumed.

Named premise: `gone` (the call's return: the source's next step returns `v`, and the pinned result word represents
it). That the call's result is a `Fresh` node (**SRC-ROW-AT-DST**: the pairing names the terminator, which defines no
value) is `tail_fresh`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.AliveStep (barrier_alive)
open BeamcProofs.CertCheck.PendPin (Pend PendVal Rets)
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)
open BeamcProofs.SsaSym (Env EnvTyped NONE)
open BeamcProofs.SsaSym.Ext (absArena absTermSym Log iteB_f iteB_t LeftTerm src_term_left src_term_edge src_term_pair
  src_term_raise)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- **A `LeftTerm` has one arm.** -/
theorem term_bif_arm {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : certcheck_mach.path_check.P} {b : Std.Usize} {arm : Std.U32}
    {w w' : Std.U64} {o : certcheck_mach.path_check.SrcOut} {blk : BeamcCore.Opt.ssa.SsaBlock}
    (h : certcheck_mach.path_check.src_term ar f px ps b arm w = ok (o, ar', ps', w'))
    (nb : ∀ e, o ≠ .Bad e) (hb : f.blocks.val[b.val]? = some blk) (hbif : LeftTerm blk.term) :
    arm = 0#u32 := by
  rcases hbif with ⟨m, fn, args, hbif⟩ | ⟨m, fn, args, hbif⟩ | ⟨fn, args, hbif⟩
  case inr.inl => exact (BeamcProofs.SsaSym.Ext.src_term_apply h nb hb hbif).1
  case inr.inr => exact (BeamcProofs.SsaSym.Ext.src_term_fun h nb hb hbif).1
  have bad : ∀ {c : Std.U8} {a a' : BeamcCore.Opt.ssa_sym.sym.Arena} {q q' : certcheck_mach.path_check.P}
      {d d' : Std.U64}, ok (certcheck_mach.path_check.SrcOut.Bad c, a, q, d) ≠ ok (o, a', q', d') := fun e => by
    have e' := Result.ok_injective e
    simp only [Prod.mk.injEq] at e'
    exact nb _ e'.1.symm
  unfold certcheck_mach.path_check.src_term at h
  obtain ⟨sb, hsb, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
  have eb : f.blocks.val[b.val] = blk := by
    rw [List.getElem?_eq_getElem lt] at hb; exact Option.some.inj hb
  obtain ⟨uses, hu, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
  obtain ⟨⟨ops, ar1⟩, hs, h3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
  cases hov : ar1.overflow
  case true => exact absurd (iteB_t hov h3) bad
  have h4 := iteB_f hov h3
  obtain ⟨b1, hb1, h5⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h4
  cases hb1f : b1
  case true => exact absurd (iteB_t hb1f h5) bad
  have h6 := iteB_f hb1f h5
  rw [eb, hbif] at h6
  cases c1 : (arm != 0#u32)
  case true => exact absurd (iteB_t c1 h6) bad
  simpa using c1

/-- A `LeftTerm` that did not fail exits. -/
theorem term_bif_exit {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' : certcheck_mach.path_check.P}
    {b : Std.Usize} {arm : Std.U32} {w w' : Std.U64} {o : certcheck_mach.path_check.SrcOut}
    {blk : BeamcCore.Opt.ssa.SsaBlock}
    (h : certcheck_mach.path_check.src_term ar f px ps b arm w = ok (o, ar', ps', w'))
    (nb : ∀ e, o ≠ .Bad e) (hb : f.blocks.val[b.val]? = some blk) (hbif : LeftTerm blk.term) :
    ∃ ts, o = .Exit ts := by
  cases o with
  | Bad e => exact absurd rfl (nb e)
  | Exit ts => exact ⟨ts, rfl⟩
  | Edge t a =>
    exfalso
    have h2 := (src_term_edge h hb).2
    rcases hbif with ⟨_, _, _, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩ <;> rw [h'] at h2 <;> simp at h2
  | Raise c r =>
    exfalso
    obtain ⟨_, _, _, h2, -⟩ := src_term_raise h hb
    rw [h2] at hbif
    rcases hbif with ⟨_, _, _, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩ <;> cases h'

/-- **From a row at a `LeftTerm` the src walk ends at its exit**: its last state is the one `src_term` leaves. -/
theorem walk_end_tail {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {x xe : WSt}
    (ch : Relation.ReflTransGen (ContStep (walkBody f px pc)) x xe)
    {ye} (last : walkBody f px pc xe = ok (done ye)) (nb : ∀ e, xe.2.2.2.1 ≠ .Bad e)
    {b : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {bu : Std.Usize} {fr : Std.U32} {z : BState}
    (h2 : RowAt f px pc x b sb bu fr z) (hk : z.2.2.2.1.val = sb.instrs.val.length)
    (hbif : LeftTerm sb.term) :
    ∃ (arm : Std.U32) (ts : ssa_sym.ssa.TermSym) (ar' : BeamcCore.Opt.ssa_sym.sym.Arena)
      (ps1 : certcheck_mach.path_check.P) (w' : Std.U64),
      certcheck_mach.path_check.src_term z.1 f px z.2.1 bu arm z.2.2.1 = ok (.Exit ts, ar', ps1, w') ∧
      xe.1 = ar' ∧ xe.2.1.next_bar = ps1.next_bar ∧ xe.2.1.bars = ps1.bars ∧ xe.2.2.2.1 = .Exit ts ∧
      xe.2.1.step.val = ps1.step.val + 1 ∧ xe.2.1.env = ps1.env ∧ xe.2.1.readable = ps1.readable := by
  have hbk := h2.blk
  rw [← h2.hbu] at hbk
  have hsb : f.blocks.val[bu.val]? = some sb := by rw [h2.hbu]; exact h2.hsb
  rcases Relation.ReflTransGen.cases_head ch with rfl | ⟨x1, hs, rest⟩
  · exact (last_not_going last h2.going hbk).elim
  have nb1 := step_nb hs rest nb
  obtain ⟨ar, ps, w, out, bi, going⟩ := x
  obtain ⟨-, -, o, more, ar1, ps2, w1, bi1, hblk, -, rfl⟩ := walk_cont hs
  simp only at hbk nb1
  obtain ⟨bu1, ps3, ⟨hbi, arm1, sb1, fr1, nfail, arR, psR, wR, left, k1, hbu, harm, hsb1, hfr, -, chR,
    stop, tl⟩, after⟩ := src_block_spec hblk nb1
  have hbb : bu1 = bu := by
    apply UScalar.eq_of_val_eq
    rw [List.getElem?_eq_getElem hbi] at hbk
    simp only [Option.map_some, Option.some.injEq] at hbk
    rw [hbu]; exact hbk
  subst hbb
  obtain rfl : sb1 = sb := Option.some.inj (hsb1.symm.trans hsb)
  have hzR : RowAt f px pc (ar, ps, w, out, bi, going) bu1.val sb1 bu1 fr1 z :=
    rowAt_block h2.going hbk hsb harm hfr (.inr ⟨sb1, bu1, fr, h2.hbu.symm ▸ h2⟩)
  have chz := rtg_to_last hzR.rows chR (blk_stop stop)
  have ez : z = (arR, psR, wR, k1, left) := by
    rcases Relation.ReflTransGen.cases_head chz with e | ⟨d, h, -⟩
    · exact e
    · exfalso
      obtain ⟨a0, p0, w0, k0, l0⟩ := z
      have h1 : k0.val < (alloc.vec.Vec.len sb1.instrs).val := (blk_cont h).1
      have h2 : (alloc.vec.Vec.len sb1.instrs).val = sb1.instrs.val.length := rfl
      simp only at hk
      omega
  subst ez
  have hl : left = none := hzR.left
  rcases tl with ⟨h, -⟩ | ⟨-, -, ps4, st3, ⟨i2, -, ht⟩, hst3, rfl⟩
  · rw [hl] at h; cases h
  obtain ⟨ts, rfl⟩ := term_bif_exit ht nb1 hsb hbif
  rcases after with ⟨t, a, h, -⟩ | ⟨-, hm, rfl⟩
  · cases h
  · subst hm
    rcases Relation.ReflTransGen.cases_head rest with e | ⟨x2, h2, -⟩
    · rw [← e]; exact ⟨i2, ts, _, _, _, ht, rfl, rfl, rfl, rfl, succ32 hst3, rfl, rfl⟩
    · have := (walk_cont h2).1
      cases this

/-- **At a `LeftTerm`'s exit the src walk ends**: its last state is the one `src_term` leaves. -/
theorem walk_exit_tail {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {x xe : WSt}
    (ch : Relation.ReflTransGen (ContStep (walkBody f px pc)) x xe)
    {ye} (last : walkBody f px pc xe = ok (done ye)) (nb : ∀ e, xe.2.2.2.1 ≠ .Bad e)
    {b : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {bu : Std.Usize} {fr : Std.U32} {z : BState}
    (h2 : RowAt f px pc x b sb bu fr z) (hk : z.2.2.2.1.val = sb.instrs.val.length)
    (hbif : LeftTerm sb.term) {arm : Std.U32} {ts : ssa_sym.ssa.TermSym}
    {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps1 : certcheck_mach.path_check.P} {w' : Std.U64}
    (hst : certcheck_mach.path_check.src_term z.1 f px z.2.1 bu arm z.2.2.1 = ok (.Exit ts, ar', ps1, w')) :
    xe.1 = ar' ∧ xe.2.1.next_bar = ps1.next_bar ∧ xe.2.1.bars = ps1.bars ∧ xe.2.2.2.1 = .Exit ts ∧
      xe.2.1.step.val = ps1.step.val + 1 ∧ xe.2.1.env = ps1.env ∧ xe.2.1.readable = ps1.readable := by
  have hsb : f.blocks.val[bu.val]? = some sb := by rw [h2.hbu]; exact h2.hsb
  obtain ⟨arm', ts', _, _, _, ht, e1, e2, e3, e4, e5, e6⟩ := walk_end_tail ch last nb h2 hk hbif
  obtain rfl : arm' = arm := (term_bif_arm ht (fun e h => by cases h) hsb hbif).trans
    (term_bif_arm hst (fun e h => by cases h) hsb hbif).symm
  rw [hst] at ht
  simp only [Result.ok.injEq, Prod.mk.injEq] at ht
  obtain ⟨h0, rfl, rfl, -⟩ := ht
  cases h0
  exact ⟨e1, e2, e3, e4, e5, e6⟩

variable {X : CutCtx World} {pi : Std.Usize}

set_option maxHeartbeats 2000000 in
/-- **A `LeftTerm`'s result is the target's own node** (SRC-ROW-AT-DST at a terminator): the pairing entry names the
walk's step there (`pair_barrier`), which `src_row_at` finds no row at (`rowAt_term_none`), so `paired_results` has no
value for the barrier and the target made a `Fresh` node. An earlier pair cannot give one: it names an earlier barrier
(`Paired`), whose step is another (`barStep_once`). -/
theorem tail_fresh (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows) {ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (sf : SegFwd X.segs.val[ci.val]) {tr : List (Nat × Nat)} (ct : PathTrace X pi ci tr)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (no2 : ar2.overflow = false)
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0)
    {hpx : pi.val < X.cert.paths.val.length}
    {x' : WSt} {b' : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {bu : Std.Usize} {fr : Std.U32} {z : BState}
    (h1 : Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val])) (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x')
    (h2 : RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z)
    (hk : z.2.2.2.1.val = sb.instrs.val.length) (hbif : LeftTerm sb.term)
    {arm : Std.U32} {ts : ssa_sym.ssa.TermSym} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps1 : certcheck_mach.path_check.P} {w' : Std.U64}
    (hst : certcheck_mach.path_check.src_term z.1 X.f X.cert.paths.val[pi.val] z.2.1 bu arm z.2.2.1 =
      ok (.Exit ts, ar', ps1, w'))
    (hn : z.2.1.next_pair.val = psT.bars.val.length) :
    ∀ bar r, ps'.bars.val[psT.bars.val.length]? = some bar → bar.results.val = [r] →
      ∃ k, ar'.nodes.val[r.val]? = some (.Fresh k) ∧ ¬ Pend psT r.val := by
  intro bar r hbarT hr
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have hsb : X.f.blocks.val[bu.val]? = some sb := by rw [h2.hbu]; exact h2.hsb
  have syZ : SrcSync X pi 0 arS0 psS0 wS0 b' z.2.2.2.1.val z.1 z.2.1 :=
    srcSync_row (hpc := hpc) (hpx := hpx) h1 h2
  have hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
    intro he
    have := h2.blk
    rw [he] at this; simp at this
  obtain ⟨-, -, ⟨-, pre2⟩, hnb0, -, -⟩ := barrier_epochs R gcG ht hy hs hpc hsg hi hte
  obtain ⟨-, preZ, logZ, curZ, -⟩ := src_sync_facts_of hA hs syZ hnb0 (fun _ he => absurd he hne)
  -- the walk ends here
  obtain ⟨_, _, arS0', psS0', wS0', fo, arE, psE, wE, hs', hwalk, hbad, hall⟩ := src_walk_of_accepted hA
  obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs hs'
  have nb : ∀ e, fo ≠ .Bad e := by
    intro e he
    have := hbad e he
    subst this
    exact src_walk_nv hwalk he
  obtain ⟨hbarE, hpairE⟩ := hall nb
  have finE := fin_of_accepted hA _ _ _ hs hpc hpx _ _ _ _ hwalk
  obtain ⟨biE, gE, chE, last⟩ := src_walk_trace hwalk nb hne
  have rest := rtg_to_last h1 chE last
  obtain ⟨e1, e2, -, -, e5, -, -⟩ := walk_exit_tail rest last nb h2 hk hbif hst
  simp only at e1 e2 e5
  subst e1
  have n01 : z.1.nodes.val <+: arE.nodes.val :=
    BeamcProofs.SsaSym.Ext.ext_prefix ((termFr _ _ _ _ _ _ _ _ _ _ _ hst).2 finE.1 (by have := finE.2.1; omega))
  -- the terminator's own pair, and the counter there
  obtain ⟨ara, op', imm', us', rs', r', hpb, -, -, -⟩ := src_term_left hst hsb hbif
  obtain ⟨barz, -, hpz, -⟩ := pair_barrier_pairs hpb
  have hnb1 := (BeamcProofs.SsaSym.Ext.pair_barrier_next_bar hpb).1
  have hstep1 : ps1.step.val = z.2.1.step.val :=
    congrArg (·.2.val) (BeamcProofs.SsaSym.Ext.pair_barrier_next_bar hpb).2
  obtain ⟨s0, p0, q0⟩ := srcStart_zero hs
  have fit : z.2.1.step.val + 1 < 4294967296 := by
    have : psE.step.val < 4294967296 := by scalar_tac
    omega
  have c0 : Cnt X.f X.cert.cut.paths.val[pi.val] (0#usize : Std.Usize).val psS0'.step.val := by
    rw [s0]; first | exact Cnt.zero | simpa using (Cnt.zero (f := X.f) (pc := X.cert.cut.paths.val[pi.val]))
  obtain ⟨pz, noRow⟩ := rowAt_term_none h1 rest nb c0 ⟨by omega, fun j hj => by have hj' : j < psS0'.next_pair.val := hj; omega⟩ h2 hk fit
  -- every pair is consumed by the walk's end, the terminator's last
  have lenP : (X.cert.paths.val[pi.val]).pairs.val.length = z.2.1.next_pair.val + 1 := by
    have a : psE.next_bar.val = psE.next_pair.val := (walk_cursors chE nb).2 hnb0
    have b : psE.next_pair.val = (X.cert.paths.val[pi.val]).pairs.val.length := congrArg UScalar.val hpairE
    have c : psE.next_bar.val = ps1.next_bar.val := congrArg UScalar.val e2
    omega
  -- the barrier's results
  obtain ⟨vals, ar1, res, nw, prev, hv, l1, g1, -, -, -, hb1⟩ := barrier_alive gcG.2 hte
  have no1 : ar1.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g1 no2
  have hres : bar.results = res := by
    rw [hb1, List.getElem?_append_right (Nat.le_refl _)] at hbarT
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hbarT
    rw [← hbarT]
  rw [hres] at hr
  rcases l1.2.2.2 r (by rw [hr]; exact List.mem_singleton_self _) with hin | hnew
  · -- no value of the pairing table is one
    exfalso
    rcases hv with h0 | ⟨e, he, hes, rfl⟩
    · rw [h0] at hin; cases hin
    have before := bars_before R ht hy hs
    unfold TgtAt at ht
    obtain ⟨_, _, _, w1, ar3, st0', stM', env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, smf0, q0, -, -, hpr, -, hsm, -, -, hasp, -, hw⟩ := ht
    obtain ⟨-, -, -, ⟨ws0, hps0⟩⟩ := apply_src_projs_fields hasp
    obtain ⟨_, _, crun⟩ := ct
    have cr0 : CurRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
        { step := 0#u32, choice := 0#u32 } tr := by
      unfold CurRun
      simpa [BeamcProofs.Ssa.deref_val] using crun
    have once := BeamcProofs.CertCheck.BarStepOnce.barStep_once sf (WalkRun.iter hw hi) rfl cr0 (by rw [hps0]; rfl)
    have hbr := BeamcProofs.CertCheck.ResVal.walkRun_barRes hw
    obtain ⟨j, p, x, hp, hep, hx⟩ := paired_results_from hpr e (by rw [hbr, hps0] at he; exact he)
    have hj : j < z.2.1.next_pair.val + 1 := by
      rw [← lenP]; exact (List.getElem?_eq_some_iff.mp hp).1
    by_cases hjz : j = z.2.1.next_pair.val
    · subst hjz
      rw [hpz] at hp
      have ep := Option.some.inj hp
      rw [← ep] at hx
      have := noRow _ hx
      cases this
    · obtain ⟨q, b, hq, hb, hqb, -⟩ := pz.2 j (by omega)
      rw [hp] at hq
      obtain rfl := Option.some.inj hq
      rw [show z.2.1.bars = psS0'.bars from congrArg (·.1) logZ, before j (by omega)] at hb
      exact once b (List.mem_of_getElem? hb) (hqb.symm.trans (hep.symm.trans hes))
  · obtain ⟨lo, hi'⟩ := hnew no1
    have h1' : ar1.nodes.val[r.val]? = some ar1.nodes.val[r.val] := List.getElem?_eq_getElem hi'
    obtain ⟨k, hkn⟩ := l1.2.2.1 no1 _ _ lo h1'
    rw [hkn] at h1'
    refine ⟨k, BeamcProofs.CertCheck.AddSound.prefix_getElem? (g1.1.trans (pre2.trans (preZ.trans n01))) h1', ?_⟩
    rintro ⟨e, he, -, v, hv, hvr⟩
    unfold TgtAt at ht
    obtain ⟨_, _, _, w1, ar3, st0', _, env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, smf0, q0, -, -, hpr, -, -, -, -, hasp, -, hw⟩ := ht
    obtain ⟨p4s, o4s, -, ⟨ws0, hps0⟩⟩ := apply_src_projs_fields hasp
    have hbr := BeamcProofs.CertCheck.ResVal.walkRun_barRes hw
    have g4 : ar4.nodes.val <+: y.1.nodes.val := p4s.trans (walkRun_grow R gcG (barGrows gcG) hw (.inl hy)).1
    have g42 := BeamcProofs.CertCheck.LiveWalk.grows_trans
      (walkRun_grow R gcG (barGrows gcG) (WalkRun.iter hw hi) (.inr fun k hk => by cases hk))
      (tgt_event_grow (barGrows gcG) hte)
    have no4 : ar4.overflow = false :=
      BeamcProofs.CertCheck.LiveWalk.ovf_of_grows
        (BeamcProofs.CertCheck.LiveWalk.grows_trans ⟨p4s, o4s⟩ g42) no2
    obtain ⟨_, hfr⟩ := BeamcProofs.CertCheck.PairedVal.paired_results_fresh hpr
    have hlen : v.val < ar4.nodes.val.length := by
      rcases hfr e (by rw [hbr, hps0] at he; exact he) v hv with h | ⟨_, h, -⟩ | ⟨_, h, -⟩
      · rw [no4] at h; cases h
      · exact (List.getElem?_eq_some_iff.mp h).1
      · exact (List.getElem?_eq_some_iff.mp h).1
    have hlenG : ar4.nodes.val.length ≤ ar.nodes.val.length :=
      (p4s.trans (walkRun_grow R gcG (barGrows gcG) (WalkRun.iter hw hi)
        (.inr fun k hk => by cases hk)).1).length_le
    omega

set_option maxHeartbeats 2000000 in
/-- **The src side after a barrier paired with a `LeftTerm`** (SRC-TAIL-LEFT). -/
theorem srcLeft_of_row (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows) {ci : Std.Usize} {c : Nat}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (sf : SegFwd X.segs.val[ci.val]) {tr : List (Nat × Nat)} (ct : PathTrace X pi ci tr)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (no2 : ar2.overflow = false)
    {Es : Env} {pw : Rets} {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {npin : Nat → Option (BitVec 64)}
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) (envT : EnvTyped X.f Es) (hlit : Es.literal = X.link.literal)
    (hnames : X.SrcNames Es)
    -- the source at the terminator (`barrier_ready`)
    {hpx : pi.val < X.cert.paths.val.length}
    {x' : WSt} {b' : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {bu : Std.Usize} {fr : Std.U32} {z : BState}
    {σ1 σ' : State World}
    (h1 : Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val])) (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x')
    (h2 : RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z)
    (hk : z.2.2.2.1.val = sb.instrs.val.length) (hbif : LeftTerm sb.term)
    {arm : Std.U32} {ts : ssa_sym.ssa.TermSym} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps1 : certcheck_mach.path_check.P} {w' : Std.U64}
    (hst : certcheck_mach.path_check.src_term z.1 X.f X.cert.paths.val[pi.val] z.2.1 bu arm z.2.2.1 =
      ok (.Exit ts, ar', ps1, w'))
    (hq : ps1.next_pair.val = z.2.1.next_pair.val + 1) (hn : z.2.1.next_pair.val = psT.bars.val.length)
    (at1 : SrcAtPos X.linked X.runtime X.code X.f X.base X.m X.entry Es b' z.2.2.2.1.val z.1 z.2.1 σ1)
    (link : ValLinkV z.1 z.1 vn Es) (vin : VnIn z.1 vn)
    (noDead : DeadIsMapGet z.1 z.2.1 psT vn Es)
    (pend : PendVal pw z.1 psT vn Es)
    {rv : Std.U32 → FullVal → Prop}
    -- the call's return
    (gone : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ' ∧
      σ'.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b' + sb.instrs.val.length ∧
      SrcLeaves X σ' fun v =>
      ∀ bar r, ps'.bars.val[psT.bars.val.length]? = some bar → bar.results.val = [r] → rv r v)
    (hsmf : SmfForEs X pi ci ar0 w0 ps' Es) :
    SrcLeft X c σ' pi ci ar0 w0 arS0 psS0 wS0 ps' (excVn psT ps' npin vn) pw st2.epoch.val rv := by
  have hsb : X.f.blocks.val[bu.val]? = some sb := by rw [h2.hbu]; exact h2.hsb
  have syZ : SrcRows X pi (cutBlock X c) arS0 psS0 wS0 b' z.2.2.2.1.val z.1 z.2.1 :=
    srcRows_row (hpc := hpc) (hpx := hpx) h1 h2
  have hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
    intro he
    have := h2.blk
    rw [he] at this; simp at this
  obtain ⟨-, hep, ⟨-, pre2⟩, hnb0, -, -⟩ :=
    barrier_epochs R gcG ht (BeamcProofs.RouteB.Checker.Walk.iter_running hi) hs hpc hsg hi hte
  obtain ⟨okZ, preZ, logZ, curZ, -⟩ := src_sync_facts_of hA hs (.inl syZ) hnb0 (fun _ he => absurd he hne)
  obtain ⟨hlen', res, hbar, hbar', -⟩ := tgt_bar_pend R gcG ht hs hpc hsg sf ct hi hte no2 pre2
  -- the pair
  obtain ⟨ara, op', imm', us', rs', r, hpb, hr, hts, -⟩ := src_term_left hst hsb hbif
  obtain ⟨bar0, hb0, rfl, henv1, hread1, hdec⟩ := pair_barrier_shape hpb
  have hbz : z.2.1.bars.val[z.2.1.next_bar.val]? =
      some { step, op, imm, args, results := res, epoch := st.epoch } := by
    rw [show z.2.1.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbar
  rw [hb0] at hbz
  cases hbz
  simp only at hr
  obtain ⟨hq1, hq2, lg, -, -⟩ : ps1.next_pair.val = z.2.1.next_pair.val + 1 ∧
      ps1.next_bar.val = z.2.1.next_bar.val + 1 ∧ Log ps1 = Log z.2.1 ∧ True ∧ True := by
    rcases src_term_pair hst hsb (fun e h => by cases h) with h | ⟨a, b, c, -⟩
    · have := congrArg UScalar.val (kept_pair h)
      omega
    · exact ⟨a, b, congrArg (·.1.1) c, trivial, trivial⟩
  -- the walk ends here
  obtain ⟨_, _, arS0', psS0', wS0', fo, arE, psE, wE, hs', hwalk, hbad, hall⟩ := src_walk_of_accepted hA
  obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs hs'
  have nb : ∀ e, fo ≠ .Bad e := by
    intro e he
    have := hbad e he
    subst this
    exact src_walk_nv hwalk he
  obtain ⟨hbarE, -⟩ := hall nb
  have finE := fin_of_accepted hA _ _ _ hs hpc hpx _ _ _ _ hwalk
  have endE := end_of_accepted hA _ _ _ hs hpc hpx _ _ _ _ hwalk
  obtain ⟨biE, gE, chE, last⟩ := src_walk_trace hwalk nb hne
  obtain ⟨e1, e2, e3, eo, -, henvE, hreadE⟩ := walk_exit_tail (rtg_to_last h1 chE last) last nb h2 hk hbif hst
  simp only at e1 e2 e3 eo
  subst e1
  have n01 : z.1.nodes.val <+: arE.nodes.val :=
    BeamcProofs.SsaSym.Ext.ext_prefix ((termFr _ _ _ _ _ _ _ _ _ _ _ hst).2 finE.1 (by have := finE.2.1; omega))
  obtain ⟨kids1, wf1⟩ := finE.2.2 _ (List.prefix_refl _)
  have typed1 : BeamcProofs.SsaSym.TypedOps X.f (absArena arE) := endE.2.2.1
  have hps := BeamcProofs.CertCheck.EventBarrier.tgtEvent_barrier_ps hte
  obtain ⟨safe, hpcσ, hgone⟩ := gone
  -- the exit's symbol
  obtain ⟨rs, rfl, hrs⟩ : ∃ rs, ts = .Return rs ∧ rs.val = [r] := by
    cases ts <;> simp only [absTermSym, reduceCtorEq, BeamcProofs.SsaSym.TermSym.ret.injEq] at hts
    rename_i rs
    obtain ⟨a, ha, hav⟩ := List.map_eq_singleton_iff.mp hts
    exact ⟨rs, rfl, by rw [ha, UScalar.eq_of_val_eq hav]⟩
  -- the answer has no SSA value, so no paired result is among the barrier's: the value map stays
  have evn : excVn psT ps' npin vn = vn := by
    refine excVn_eq fun x hp hres _ => ?_
    exfalso
    obtain ⟨bar, hb, u, hu, rfl⟩ := id hres
    rw [hbar'] at hb
    obtain rfl := Option.some.inj hb
    simp only at hu
    rw [hr] at hu
    obtain rfl := List.mem_singleton.mp hu
    obtain ⟨_, hnp⟩ :=
      tail_fresh R gcG hA ht hpc hsg sf ct hi hte no2 hs h1 h2 hk hbif hst hn _ u hbar' hr
    exact hnp.2 hp
  rw [evn]
  refine ⟨hpx, bu, sb, z.1, arE, z.2.1, ps1, arm, z.2.2.1, w', rs, r, Es, hsb, ?_, hst, hrs, by omega, ?_,
    by omega, finE, preZ.trans n01, lg.trans logZ, typed1,
    (tail_fresh R gcG hA ht hpc hsg sf ct hi hte no2 hs h1 h2 hk hbif hst hn _ r hbar' hr).imp fun _ h => h.1, hgone.imp fun _ h _ =>
      h _ r hbar' hr, envT, hlit, ValLinkV.grow n01 vin link,
    (by
      intro i t v hd hv
      have h0 := DeadIsMapGet.grow n01 vin noDead i t v hd hv
      refine ⟨?_, ?_⟩
      · obtain ⟨bar, hb, hop, himm, hr'⟩ := h0.1
        exact ⟨bar, hps.2 bar hb, hop, himm, hr'⟩
      · exact h0.2),
    pend.of_push n01 hps.1 hps.2, ?_, safe, hnames,
    by rw [h2.hbu]; exact hpcσ, ⟨fun _ _ _ _ _ hw => ?_, hsmf⟩⟩
  · exact ⟨by rw [h2.hbu, ← hk]; exact syZ, hbif, fun _ => hne⟩
  · have e4 : ps1.next_bar.val = ps1.bars.val.length := by
      rw [← e2, hbarE, ← e3]; rfl
    omega
  swap
  · rw [hwalk] at hw
    cases Result.ok_injective hw
    exact ⟨eo, rfl, henvE, hreadE⟩
  refine ⟨(at1.ok.2.2.2.1.prefix (absArena_pre n01)).dec (BeamcProofs.SsaSym.Ext.NewDec.of_eq hdec), ?_⟩
  -- the epochs up to the barrier's
  intro s0 lit pol ep hle hlt
  simp only [Prod.mk.injEq] at lg
  have hle' : certcheck_mach.path_check.lit_ep_of z.2.1 s0 = ok (some (lit, pol, ep)) := by
    rw [← hle]
    simp only [certcheck_mach.path_check.lit_ep_of, certcheck_mach.path_check.lit_ep_of_loop,
      certcheck_mach.path_check.lit_ep_of_loop.body, lg.2.2.1]
  have ok1 := epochOk_at at1.ok hb0 hle' (by simp only; omega)
  exact EpochOk.lits lg.1 lg.2.1 lg.2.2.1 lg.2.2.2.1 lg.2.2.2.2.1 lg.2.2.2.2.2.1 lg.2.2.2.2.2.2
    (ok1.extend n01 at1.ok.1 kids1 wf1.1 typed1 envT)

end BeamcProofs.CertCheck.CutWalk
