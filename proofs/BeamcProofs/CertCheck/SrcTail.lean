import BeamcProofs.CertCheck.SrcBarRow
import BeamcProofs.CertCheck.EndReady

/-!
# The source after a tail BIF (SRC-TAIL-LEFT; LV)

A barrier paired with a `TailCallBif`: the source is at the block's terminator (`barrier_ready`), and the call's step
returns from the function, owed until the target's own `Return`. `srcLeft_of_row` is the src side of the walk's
invariant after it (`CutInv.SrcLeft`): the accepted src walk ends at that terminator (`walk_exit_tail`), so its arena
is the path's last one, in bounds and typed, and every barrier pair is consumed.

Named premises: `fresh` (**SRC-ROW-AT-DST**: the call's result is a `Fresh` node, since the pairing names the
terminator, which defines no value) and `gone` (the call's return: the source's next step returns `v`, and the
pinned result word represents it).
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
open BeamcProofs.SsaSym.Ext (absArena absTermSym Log iteB_f iteB_t src_term_bif src_term_edge src_term_pair
  src_term_raise)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- **A `TailCallBif` has one arm.** -/
theorem term_bif_arm {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : certcheck_mach.path_check.P} {b : Std.Usize} {arm : Std.U32}
    {w w' : Std.U64} {o : certcheck_mach.path_check.SrcOut} {blk : BeamcCore.Opt.ssa.SsaBlock} {m fn args}
    (h : certcheck_mach.path_check.src_term ar f px ps b arm w = ok (o, ar', ps', w'))
    (nb : ∀ e, o ≠ .Bad e) (hb : f.blocks.val[b.val]? = some blk) (hbif : blk.term = .TailCallBif m fn args) :
    arm = 0#u32 := by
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

/-- A `TailCallBif` that did not fail exits. -/
theorem term_bif_exit {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' : certcheck_mach.path_check.P}
    {b : Std.Usize} {arm : Std.U32} {w w' : Std.U64} {o : certcheck_mach.path_check.SrcOut}
    {blk : BeamcCore.Opt.ssa.SsaBlock} {m fn args}
    (h : certcheck_mach.path_check.src_term ar f px ps b arm w = ok (o, ar', ps', w'))
    (nb : ∀ e, o ≠ .Bad e) (hb : f.blocks.val[b.val]? = some blk) (hbif : blk.term = .TailCallBif m fn args) :
    ∃ ts, o = .Exit ts := by
  cases o with
  | Bad e => exact absurd rfl (nb e)
  | Exit ts => exact ⟨ts, rfl⟩
  | Edge t a =>
    exfalso
    have h2 := (src_term_edge h hb).2
    rw [hbif] at h2
    simp at h2
  | Raise c r =>
    exfalso
    obtain ⟨_, _, _, h2, -⟩ := src_term_raise h hb
    rw [hbif] at h2
    cases h2

/-- **From a row at a `TailCallBif` the src walk ends at its exit**: its last state is the one `src_term` leaves. -/
theorem walk_end_tail {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {x xe : WSt}
    (ch : Relation.ReflTransGen (ContStep (walkBody f px pc)) x xe)
    {ye} (last : walkBody f px pc xe = ok (done ye)) (nb : ∀ e, xe.2.2.2.1 ≠ .Bad e)
    {b : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {bu : Std.Usize} {fr : Std.U32} {z : BState}
    (h2 : RowAt f px pc x b sb bu fr z) (hk : z.2.2.2.1.val = sb.instrs.val.length) {m fn args}
    (hbif : sb.term = .TailCallBif m fn args) :
    ∃ (arm : Std.U32) (ts : ssa_sym.ssa.TermSym) (ar' : BeamcCore.Opt.ssa_sym.sym.Arena)
      (ps1 : certcheck_mach.path_check.P) (w' : Std.U64),
      certcheck_mach.path_check.src_term z.1 f px z.2.1 bu arm z.2.2.1 = ok (.Exit ts, ar', ps1, w') ∧
      xe.1 = ar' ∧ xe.2.1.next_bar = ps1.next_bar ∧ xe.2.1.bars = ps1.bars ∧ xe.2.2.2.1 = .Exit ts := by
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
  rcases tl with ⟨h, -⟩ | ⟨-, -, ps4, st3, ⟨i2, -, ht⟩, -, rfl⟩
  · rw [hl] at h; cases h
  obtain ⟨ts, rfl⟩ := term_bif_exit ht nb1 hsb hbif
  rcases after with ⟨t, a, h, -⟩ | ⟨-, hm, rfl⟩
  · cases h
  · subst hm
    rcases Relation.ReflTransGen.cases_head rest with e | ⟨x2, h2, -⟩
    · rw [← e]; exact ⟨i2, ts, _, _, _, ht, rfl, rfl, rfl, rfl⟩
    · have := (walk_cont h2).1
      cases this

/-- **At a `TailCallBif`'s exit the src walk ends**: its last state is the one `src_term` leaves. -/
theorem walk_exit_tail {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {x xe : WSt}
    (ch : Relation.ReflTransGen (ContStep (walkBody f px pc)) x xe)
    {ye} (last : walkBody f px pc xe = ok (done ye)) (nb : ∀ e, xe.2.2.2.1 ≠ .Bad e)
    {b : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {bu : Std.Usize} {fr : Std.U32} {z : BState}
    (h2 : RowAt f px pc x b sb bu fr z) (hk : z.2.2.2.1.val = sb.instrs.val.length) {m fn args}
    (hbif : sb.term = .TailCallBif m fn args) {arm : Std.U32} {ts : ssa_sym.ssa.TermSym}
    {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps1 : certcheck_mach.path_check.P} {w' : Std.U64}
    (hst : certcheck_mach.path_check.src_term z.1 f px z.2.1 bu arm z.2.2.1 = ok (.Exit ts, ar', ps1, w')) :
    xe.1 = ar' ∧ xe.2.1.next_bar = ps1.next_bar ∧ xe.2.1.bars = ps1.bars ∧ xe.2.2.2.1 = .Exit ts := by
  have hsb : f.blocks.val[bu.val]? = some sb := by rw [h2.hbu]; exact h2.hsb
  obtain ⟨arm', ts', _, _, _, ht, e1, e2, e3, e4⟩ := walk_end_tail ch last nb h2 hk hbif
  obtain rfl : arm' = arm := (term_bif_arm ht (fun e h => by cases h) hsb hbif).trans
    (term_bif_arm hst (fun e h => by cases h) hsb hbif).symm
  rw [hst] at ht
  simp only [Result.ok.injEq, Prod.mk.injEq] at ht
  obtain ⟨h0, rfl, rfl, -⟩ := ht
  cases h0
  exact ⟨e1, e2, e3, e4⟩

variable {X : CutCtx World} {pi : Std.Usize}

set_option maxHeartbeats 2000000 in
/-- **The src side after a barrier paired with a `TailCallBif`** (SRC-TAIL-LEFT). -/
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
    (hk : z.2.2.2.1.val = sb.instrs.val.length) {m fn cargs} (hbif : sb.term = .TailCallBif m fn cargs)
    {arm : Std.U32} {ts : ssa_sym.ssa.TermSym} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps1 : certcheck_mach.path_check.P} {w' : Std.U64}
    (hst : certcheck_mach.path_check.src_term z.1 X.f X.cert.paths.val[pi.val] z.2.1 bu arm z.2.2.1 =
      ok (.Exit ts, ar', ps1, w'))
    (hq : ps1.next_pair.val = z.2.1.next_pair.val + 1) (hn : z.2.1.next_pair.val = psT.bars.val.length)
    (at1 : SrcAtPos X.linked X.runtime X.code X.f X.base X.m X.entry Es b' z.2.2.2.1.val z.1 z.2.1 σ1)
    (link : ValLinkV z.1 z.1 vn Es) (vin : VnIn z.1 vn) (pend : PendVal pw z.1 psT vn Es)
    {rv : Std.U32 → FullVal → Prop}
    -- SRC-ROW-AT-DST, at the terminator
    (fresh : ∀ bar r, ps'.bars.val[psT.bars.val.length]? = some bar → bar.results.val = [r] →
      ∃ k, ar'.nodes.val[r.val]? = some (.Fresh k))
    -- the call's return
    (gone : ∃ v, SrcGone X σ' v ∧ BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ' ∧
      ∀ bar r, ps'.bars.val[psT.bars.val.length]? = some bar → bar.results.val = [r] → rv r v) :
    SrcLeft X c σ' pi ci arS0 psS0 wS0 ps' (excVn psT ps' npin vn) pw st2.epoch.val rv := by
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
  obtain ⟨ara, imm', rs', r, hpb, hr, hts, -⟩ := src_term_bif hst hsb hbif
  obtain ⟨bar0, hb0, rfl, -, -, hdec⟩ := pair_barrier_shape hpb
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
    · exact ⟨a, b, congrArg (·.1) c, trivial, trivial⟩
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
  obtain ⟨e1, e2, e3, eo⟩ := walk_exit_tail (rtg_to_last h1 chE last) last nb h2 hk hbif hst
  simp only at e1 e2 e3 eo
  subst e1
  have n01 : z.1.nodes.val <+: arE.nodes.val :=
    BeamcProofs.SsaSym.Ext.ext_prefix ((termFr _ _ _ _ _ _ _ _ _ _ _ hst).2 finE.1 (by have := finE.2.1; omega))
  obtain ⟨kids1, wf1⟩ := finE.2.2 _ (List.prefix_refl _)
  have typed1 : BeamcProofs.SsaSym.TypedOps X.f (absArena arE) := endE.2.2.1
  have hps := BeamcProofs.CertCheck.EventBarrier.tgtEvent_barrier_ps hte
  obtain ⟨v, hgone, safe, hrv⟩ := gone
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
    obtain ⟨k, hk1⟩ := fresh _ u hbar' hr
    obtain ⟨_, ⟨v2, hv2, -⟩, -⟩ := pend u.val hp
    rw [BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hv2] at hk1
    simp at hk1
  rw [evn]
  refine ⟨hpx, bu, sb, z.1, arE, z.2.1, ps1, arm, z.2.2.1, w', rs, r, Es, v, hsb, ?_, hst, hrs, by omega, ?_,
    by omega, finE, preZ.trans n01, lg.trans logZ, typed1, fresh _ r hbar' hr, fun _ =>
      hrv _ r hbar' hr, hgone, envT, hlit, ValLinkV.grow n01 vin link, pend.of_push n01 hps.1 hps.2, ?_, safe, hnames,
    fun _ _ _ _ _ hw => ?_⟩
  · exact ⟨by rw [h2.hbu, ← hk]; exact syZ, ⟨m, fn, cargs, hbif⟩, fun _ => hne⟩
  · have e4 : ps1.next_bar.val = ps1.bars.val.length := by
      rw [← e2, hbarE, ← e3]; rfl
    omega
  swap
  · rw [hwalk] at hw
    cases Result.ok_injective hw
    exact ⟨eo, rfl⟩
  refine ⟨(at1.ok.2.2.2.1.prefix (absArena_pre n01)).dec (BeamcProofs.SsaSym.Ext.NewDec.of_eq hdec), ?_⟩
  -- the epochs up to the barrier's
  intro s0 lit pol ep hle hlt
  simp only [Prod.mk.injEq] at lg
  have hle' : certcheck_mach.path_check.lit_ep_of z.2.1 s0 = ok (some (lit, pol, ep)) := by
    rw [← hle]
    simp only [certcheck_mach.path_check.lit_ep_of, certcheck_mach.path_check.lit_ep_of_loop,
      certcheck_mach.path_check.lit_ep_of_loop.body, lg.2.2.1]
  have ok1 := epochOk_at at1.ok hb0 hle' (by simp only; omega)
  exact EpochOk.lits lg.2.1 lg.2.2.1 lg.2.2.2.1 lg.2.2.2.2.1 lg.2.2.2.2.2
    (ok1.extend n01 at1.ok.1 kids1 wf1.1 typed1 envT)

end BeamcProofs.CertCheck.CutWalk
