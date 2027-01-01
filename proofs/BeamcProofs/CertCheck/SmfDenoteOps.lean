import BeamcProofs.CertCheck.SmfExecLoop
import BeamcProofs.CertCheck.SmfStepSound
import BeamcProofs.CertCheck.CutTrace
import BeamcProofs.SsaSym.SrcWalk
import BeamcProofs.SsaSym.Instr

-- ===== SmfDenoteBridge.lean =====
/-!
# Bridging `SmfExecLoop.advance_smf_after_branch_loop0_denote` through `maybe_advance_smf`
and `WalkRun` directly to `StayRuns.smfFacts`.

This module provides:
1. `maybe_advance_smf_denote`: preserves `TagsSound`, `SizesSound`, and `SmfDenoteAt` across
   `maybe_advance_smf` back in the original arena `ar`.
2. `smfFacts_of_maybe_advance_denote`: closes the exact 3-conjunct goal of `StayRuns.smfFacts`
   using `maybe_advance_smf_denote` + `maybe_advance_smf_frame` + `smfFacts_of_sound`.
3. `walkRun_smfDenoteAt`: propagates `SmfDenoteAt` across any `WalkRun` sequence of `iter` and
   `event` steps.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SmfDenoteBridge

open BeamcCore.CertCheck
open BeamcCore.Opt.ssa (SsaFunction SsaBlock ValId)
open BeamcProofs.Spec
open BeamcProofs.Spec.FullSsa
open BeamcProofs.CertCheck.SrcMustFacts (TagsSound SizesSound OnlyFactsChanged)
open BeamcProofs.CertCheck.SmfExecAdvance (SmfDenoteAt maybe_advance_smf_loop_preserves_denoteAt)
open BeamcProofs.CertCheck.SmfExecLoop (advance_smf_after_branch_loop0_denote)
open BeamcProofs.CertCheck.SmfAdvanceSound
  (arena_snapshot_eq tagsSound_of_prefix_terms sizesSound_of_prefix_terms)
open BeamcProofs.CertCheck.SmfBranchBridge (maybe_advance_smf_frame)
open BeamcProofs.CertCheck.SmfCurSound (smfFacts_of_sound)
open BeamcProofs.Ssa (bind_eq_ok)

private theorem bind_ok_4 {α β γ δ ε} {x : Result (α × β × γ × δ)}
    {f : α → β → γ → δ → Result ε} {r : ε}
    (h : (do let (a, b, c, d) ← x; f a b c d) = ok r) :
    ∃ a b c d, x = ok (a, b, c, d) ∧ f a b c d = ok r := by
  rw [bind_eq_ok] at h; obtain ⟨⟨a, b, c, d⟩, hx, h⟩ := h; exact ⟨a, b, c, d, hx, h⟩

/-- `maybe_advance_smf` preserves `terms`, `raw`, `TagsSound`, `SizesSound`, and `SmfDenoteAt`
back in the original arena `ar`. -/
theorem maybe_advance_smf_denote
    {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {f : SsaFunction} {base : Nat} {entry : List ValId}
    {code : Std.U8} {is_branch_ev : Bool}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P}
    {st0 st st' : certcheck_mach.MState}
    {smf smf' : certcheck_mach.path_check.SmfCur} {work work' : Std.U64}
    {E : BeamcProofs.SsaSym.Env} {ev : Std.U32 → Option FullVal}
    (hterms : ∀ w ∈ st0.terms.val, w.val < ar.nodes.val.length)
    (hinv0 : SmfDenoteAt runtime p m f base entry pc E ar smf)
    (hidx0 : BeamcProofs.CertCheck.SmfExecLoop.IdxInBlock f pc smf)
    (hsw0 : ar.nodes.val.length ≤ 2 ^ 20 ∧ (BeamcProofs.SsaSym.Ext.absArena ar).WF)
    (htm0 : st.terms = st0.terms) (hraw0 : st.raw = st0.raw)
    (ht0 : TagsSound ar st0 ev st.tags.val)
    (hz0 : SizesSound ar st0 ev st.sizes.val)
    (hpure : ∀ a a' sm (blk : Std.U32) b ins uses args isym env' (idx' : Std.Usize),
      ar.nodes.val <+: a'.nodes.val →
      a.nodes.val.length ≤ 2 ^ 20 →
      (BeamcProofs.SsaSym.Ext.absArena a).WF →
      SmfDenoteAt runtime p m f base entry pc E a sm →
      sm.done = false →
      pc.f_blocks.val[sm.bi.val]? = some blk →
      f.blocks.val[blk.val]? = some b →
      b.instrs.val[sm.idx.val]? = some ins →
      ssa.verify.instr_uses ins (alloc.vec.Vec.new ValId) = ok uses →
      certcheck_mach.path_check.advance_smf_after_branch_loop0_loop0
        sm.env uses (alloc.vec.Vec.new Std.U32) false 0#usize = ok (args, false) →
      certcheck_mach.path_check.instr_sym a f ins (alloc.vec.Vec.deref args) = ok (isym, a') →
      a'.overflow = false →
      isym.kind = .Pure →
      isym.fails = ssa_sym.sym.NONE →
      isym.exit = none →
      certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1
        sm.env isym.defs 0#usize = ok env' →
      idx'.val = sm.idx.val + 1 →
      SmfDenoteAt runtime p m f base entry pc E a' { sm with idx := idx', env := env' } ∧
        a'.nodes.val.length ≤ 2 ^ 20 ∧ (BeamcProofs.SsaSym.Ext.absArena a').WF)
    (hmarker : ∀ a sm (blk : Std.U32) b ins (idx' : Std.Usize),
      SmfDenoteAt runtime p m f base entry pc E a sm →
      sm.done = false →
      pc.f_blocks.val[sm.bi.val]? = some blk →
      f.blocks.val[blk.val]? = some b →
      b.instrs.val[sm.idx.val]? = some ins →
      idx'.val = sm.idx.val + 1 →
      (match ins with | .Line _ | .HeapCheck _ | .RedsCheck _ => True | _ => False) →
      SmfDenoteAt runtime p m f base entry pc E a { sm with idx := idx' })
    (hjump : ∀ a sm (blk next_blk : Std.U32) b sb target args vals env' (bi' : Std.Usize),
      SmfDenoteAt runtime p m f base entry pc E a sm →
      sm.done = false →
      pc.f_blocks.val[sm.bi.val]? = some blk →
      f.blocks.val[blk.val]? = some b →
      b.term = .Jump target args →
      sm.idx.val = b.instrs.val.length →
      pc.f_blocks.val[bi'.val]? = some next_blk →
      f.blocks.val[next_blk.val]? = some sb →
      next_blk.val = target.val →
      sb.params.val.length = args.val.length →
      bi'.val = sm.bi.val + 1 →
      certcheck_mach.path_check.advance_smf_after_branch_loop0_loop58
        sm.env args (alloc.vec.Vec.new Std.U32) 0#usize = ok vals →
      certcheck_mach.path_check.advance_smf_after_branch_loop0_loop59
        sm.env sb.params vals 0#usize = ok env' →
      SmfDenoteAt runtime p m f base entry pc E a { sm with bi := bi', idx := 0#usize, env := env' })
    (htake : ∀ ar0 a s sm (blk : Std.U32) b cond then_bb then_args else_bb else_args
        (arm : Std.U32) (i6 : Std.Usize) cond_node i7 s1 d w w' took a' s' sm',
      ar.nodes.val <+: a.nodes.val →
      ar0.nodes.val.length ≤ 2 ^ 20 →
      (BeamcProofs.SsaSym.Ext.absArena a).WF →
      SmfDenoteAt runtime p m f base entry pc E ar0 sm →
      sm.done = false →
      pc.f_blocks.val[sm.bi.val]? = some blk →
      f.blocks.val[blk.val]? = some b →
      b.term = .Branch cond then_bb then_args else_bb else_args →
      sm.idx.val = b.instrs.val.length →
      (arm = 0#u32 ∨ arm = 1#u32) →
      i6.val = cond.val →
      certcheck_mach.path_check.env_get (alloc.vec.Vec.deref sm.env) i6 = ok cond_node →
      cond_node ≠ ssa_sym.sym.NONE →
      certcheck_mach.path_check.justifies ar0 ps px d cond_node (decide (arm = 0#u32)) w = ok (true, a, w') →
      a.overflow = false →
      certcheck_mach.smf_tail_ok a f (alloc.vec.Vec.len ar.nodes) = ok true →
      (if arm = 0#u32 then i7.val = then_bb.val ∧ s1 = alloc.vec.Vec.deref then_args
        else i7.val = else_bb.val ∧ s1 = alloc.vec.Vec.deref else_args) →
      s.terms = st0.terms → s.raw = st0.raw →
      TagsSound a st0 ev s.tags.val → SizesSound a st0 ev s.sizes.val →
      sm.env.val.length = smf.env.val.length →
      certcheck_mach.path_check.smf_take_branch a f pc s sm i7 s1 = ok (took, a', s', sm') →
      a.nodes.val <+: a'.nodes.val ∧ s'.terms = st0.terms ∧ s'.raw = st0.raw ∧
        TagsSound a' st0 ev s'.tags.val ∧ SizesSound a' st0 ev s'.sizes.val ∧
        SmfDenoteAt runtime p m f base entry pc E a' sm' ∧
        (sm'.done = false → a'.nodes.val.length ≤ 2 ^ 20 ∧ (BeamcProofs.SsaSym.Ext.absArena a').WF) ∧
        sm'.env.val.length = sm.env.val.length)
    (h : certcheck_mach.path_check.maybe_advance_smf code is_branch_ev ar f pc px ps st smf work =
      ok (st', smf', work')) :
    st'.terms = st0.terms ∧ st'.raw = st0.raw ∧
      TagsSound ar st0 ev st'.tags.val ∧ SizesSound ar st0 ev st'.sizes.val ∧
      SmfDenoteAt runtime p m f base entry pc E ar smf' := by
  unfold certcheck_mach.path_check.maybe_advance_smf at h
  rw [ite_eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · rw [ite_eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · rw [ite_eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
      · have hr := Result.ok_injective h
        obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj hr
        exact ⟨htm0, hraw0, ht0, hz0, hinv0⟩
      · rw [bind_eq_ok] at h; obtain ⟨ar_smf, hsnap, h⟩ := h
        have hsnap_eq := arena_snapshot_eq hsnap
        subst hsnap_eq
        obtain ⟨ar1, st1, smf1, w1, hadv, h⟩ := bind_ok_4 h
        rw [bind_eq_ok] at h; obtain ⟨⟨i, i1, i2, b, v⟩, hlp, h⟩ := h
        have hr := Result.ok_injective h
        obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj hr
        unfold certcheck_mach.path_check.advance_smf_after_branch at hadv
        rw [bind_eq_ok] at hadv
        obtain ⟨⟨a', s', bi, idx, dec, dn, env', w'⟩, hloop, hadv⟩ := hadv
        have hr2 := Result.ok_injective hadv
        obtain ⟨rfl, rfl, rfl, -⟩ := Prod.mk.inj hr2
        obtain ⟨hpre, htm1, hraw1, ht1, hz1, hinv1⟩ :=
          advance_smf_after_branch_loop0_denote
            hinv0 hidx0 hsw0 htm0 hraw0 ht0 hz0 hpure hmarker hjump htake hloop
        have hinv_back :=
          maybe_advance_smf_loop_preserves_denoteAt hpre (by rfl) hinv1 hlp
        exact ⟨htm1, hraw1,
          tagsSound_of_prefix_terms hpre hterms ht1,
          sizesSound_of_prefix_terms hpre hterms hz1,
          hinv_back⟩
    · have hr := Result.ok_injective h
      obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj hr
      exact ⟨htm0, hraw0, ht0, hz0, hinv0⟩
  · have hr := Result.ok_injective h
    obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj hr
    exact ⟨htm0, hraw0, ht0, hz0, hinv0⟩

/-- Closes the exact 3-conjunct goal of `StayRuns.smfFacts` from `maybe_advance_smf_denote`. -/
theorem smfFacts_of_maybe_advance_denote
    {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {base : Nat} {entry : List ValId}
    {cfg : BeamcProofs.CertCheck.CutWalk.SmfCtx}
    {f : SsaFunction} {Zn : BeamcProofs.CertCheck.Region.Zones}
    {npin : Nat → Option (BitVec 64)}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P}
    {st2 st3 : certcheck_mach.MState}
    {ev : certcheck_mach.Ev}
    {q q' : BeamcProofs.CertCheck.CutWalk.SmfState}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {E : BeamcProofs.SsaSym.Env} {evVal : Std.U32 → Option FullVal}
    (hterms : ∀ w ∈ st2.terms.val, w.val < ar.nodes.val.length)
    (hagree : ∀ (w ov : Std.U32) (v : FullVal),
      w ∈ st2.terms.val → ar.nodes.val[w.val]? = some (.Val ov) →
      vn w.val = some (.Term, v) → evVal ov = some v)
    (hnoOvf : ar.overflow = false)
    (hsmall : ar.nodes.val.length ≤ 4294967295)
    (hwf : BeamcProofs.SsaSym.W.Arena.WF (BeamcProofs.RouteB.Checker.MachInv.wArena ar))
    (hty : ∀ b u t v, b ∈ st2.terms.val → ar.nodes.val[b.val]? = some (.Val u) →
      f.val_types.val[u.val]? = some .Term → vn b.val = some (t, v) → t = .Term)
    (hinv0 : SmfDenoteAt runtime p m cfg.f base entry cfg.pc E ar q.1)
    (hidx0 : BeamcProofs.CertCheck.SmfExecLoop.IdxInBlock cfg.f cfg.pc q.1)
    (hsw0 : ar.nodes.val.length ≤ 2 ^ 20 ∧ (BeamcProofs.SsaSym.Ext.absArena ar).WF)
    (hpure : ∀ a a' sm (blk : Std.U32) b ins uses args isym env' (idx' : Std.Usize),
      ar.nodes.val <+: a'.nodes.val →
      a.nodes.val.length ≤ 2 ^ 20 →
      (BeamcProofs.SsaSym.Ext.absArena a).WF →
      SmfDenoteAt runtime p m cfg.f base entry cfg.pc E a sm →
      sm.done = false →
      cfg.pc.f_blocks.val[sm.bi.val]? = some blk →
      cfg.f.blocks.val[blk.val]? = some b →
      b.instrs.val[sm.idx.val]? = some ins →
      ssa.verify.instr_uses ins (alloc.vec.Vec.new ValId) = ok uses →
      certcheck_mach.path_check.advance_smf_after_branch_loop0_loop0
        sm.env uses (alloc.vec.Vec.new Std.U32) false 0#usize = ok (args, false) →
      certcheck_mach.path_check.instr_sym a cfg.f ins (alloc.vec.Vec.deref args) = ok (isym, a') →
      a'.overflow = false →
      isym.kind = .Pure →
      isym.fails = ssa_sym.sym.NONE →
      isym.exit = none →
      certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1
        sm.env isym.defs 0#usize = ok env' →
      idx'.val = sm.idx.val + 1 →
      SmfDenoteAt runtime p m cfg.f base entry cfg.pc E a' { sm with idx := idx', env := env' } ∧
        a'.nodes.val.length ≤ 2 ^ 20 ∧ (BeamcProofs.SsaSym.Ext.absArena a').WF)
    (hmarker : ∀ a sm (blk : Std.U32) b ins (idx' : Std.Usize),
      SmfDenoteAt runtime p m cfg.f base entry cfg.pc E a sm →
      sm.done = false →
      cfg.pc.f_blocks.val[sm.bi.val]? = some blk →
      cfg.f.blocks.val[blk.val]? = some b →
      b.instrs.val[sm.idx.val]? = some ins →
      idx'.val = sm.idx.val + 1 →
      (match ins with | .Line _ | .HeapCheck _ | .RedsCheck _ => True | _ => False) →
      SmfDenoteAt runtime p m cfg.f base entry cfg.pc E a { sm with idx := idx' })
    (hjump : ∀ a sm (blk next_blk : Std.U32) b sb target args vals env' (bi' : Std.Usize),
      SmfDenoteAt runtime p m cfg.f base entry cfg.pc E a sm →
      sm.done = false →
      cfg.pc.f_blocks.val[sm.bi.val]? = some blk →
      cfg.f.blocks.val[blk.val]? = some b →
      b.term = .Jump target args →
      sm.idx.val = b.instrs.val.length →
      cfg.pc.f_blocks.val[bi'.val]? = some next_blk →
      cfg.f.blocks.val[next_blk.val]? = some sb →
      next_blk.val = target.val →
      sb.params.val.length = args.val.length →
      bi'.val = sm.bi.val + 1 →
      certcheck_mach.path_check.advance_smf_after_branch_loop0_loop58
        sm.env args (alloc.vec.Vec.new Std.U32) 0#usize = ok vals →
      certcheck_mach.path_check.advance_smf_after_branch_loop0_loop59
        sm.env sb.params vals 0#usize = ok env' →
      SmfDenoteAt runtime p m cfg.f base entry cfg.pc E a { sm with bi := bi', idx := 0#usize, env := env' })
    (htake : ∀ ar0 a s sm (blk : Std.U32) b cond then_bb then_args else_bb else_args
        (arm : Std.U32) (i6 : Std.Usize) cond_node i7 s1 d w w' took a' s' sm',
      ar.nodes.val <+: a.nodes.val →
      ar0.nodes.val.length ≤ 2 ^ 20 →
      (BeamcProofs.SsaSym.Ext.absArena a).WF →
      SmfDenoteAt runtime p m cfg.f base entry cfg.pc E ar0 sm →
      sm.done = false →
      cfg.pc.f_blocks.val[sm.bi.val]? = some blk →
      cfg.f.blocks.val[blk.val]? = some b →
      b.term = .Branch cond then_bb then_args else_bb else_args →
      sm.idx.val = b.instrs.val.length →
      (arm = 0#u32 ∨ arm = 1#u32) →
      i6.val = cond.val →
      certcheck_mach.path_check.env_get (alloc.vec.Vec.deref sm.env) i6 = ok cond_node →
      cond_node ≠ ssa_sym.sym.NONE →
      certcheck_mach.path_check.justifies ar0 ps cfg.px d cond_node (decide (arm = 0#u32)) w = ok (true, a, w') →
      a.overflow = false →
      certcheck_mach.smf_tail_ok a cfg.f (alloc.vec.Vec.len ar.nodes) = ok true →
      (if arm = 0#u32 then i7.val = then_bb.val ∧ s1 = alloc.vec.Vec.deref then_args
        else i7.val = else_bb.val ∧ s1 = alloc.vec.Vec.deref else_args) →
      s.terms = st2.terms → s.raw = st2.raw →
      TagsSound a st2 evVal s.tags.val → SizesSound a st2 evVal s.sizes.val →
      sm.env.val.length = q.1.env.val.length →
      certcheck_mach.path_check.smf_take_branch a cfg.f cfg.pc s sm i7 s1 = ok (took, a', s', sm') →
      a.nodes.val <+: a'.nodes.val ∧ s'.terms = st2.terms ∧ s'.raw = st2.raw ∧
        TagsSound a' st2 evVal s'.tags.val ∧ SizesSound a' st2 evVal s'.sizes.val ∧
        SmfDenoteAt runtime p m cfg.f base entry cfg.pc E a' sm' ∧
        (sm'.done = false → a'.nodes.val.length ≤ 2 ^ 20 ∧ (BeamcProofs.SsaSym.Ext.absArena a').WF) ∧
        sm'.env.val.length = sm.env.val.length)
    (hsmf : BeamcProofs.CertCheck.CutWalk.smfStep cfg ar ps st2 ev q st3 q')
    (hnf : BeamcProofs.CertCheck.FactDefs.NodeFacts ar st2 vn) :
    BeamcProofs.CertCheck.FactDefs.NodeFacts ar st3 vn ∧
      (∀ v, BeamcProofs.CertCheck.CutWalk.ViewFacts f Zn npin ar st2 v →
        BeamcProofs.CertCheck.CutWalk.ViewFacts f Zn npin ar st3 v) ∧
      (∀ E' ρ,
        BeamcProofs.RouteB.Checker.MachInv.PathVal (BeamcProofs.RouteB.Checker.MachInv.wArena ar) E' ρ →
        E'.valNode = vn →
        BeamcProofs.CertCheck.Walk.Pinned npin ar.nodes.val.length ρ →
        BeamcProofs.CertCheck.LiveWalk.Cov E'.live ar st2 →
        BeamcProofs.CertCheck.CutWalk.ViewFacts f Zn npin ar st2 E'.view →
        (∀ a x, E'.view.stable a = some x → a + 8 ≤ 2 ^ 64) →
        BeamcProofs.CertCheck.Region.RegionFacts Zn E' ρ st2 →
        BeamcProofs.CertCheck.Region.RegionFacts Zn E' ρ st3) := by
  obtain ⟨isb, _, -, -, hma⟩ := hsmf
  have hfm := maybe_advance_smf_frame hma
  obtain ⟨htm3, -, ht3, hz3, -⟩ :=
    maybe_advance_smf_denote
      hterms hinv0 hidx0 hsw0 rfl rfl (TagsSound.init ar st2 evVal) (SizesSound.init ar st2 evVal)
      hpure hmarker hjump htake hma
  exact smfFacts_of_sound htm3 hfm hagree hnoOvf hsmall hwf hty ht3 hz3 hnf

/-- Propagates `SmfDenoteAt` across any `WalkRun` sequence of `iter` and `event` steps. -/
theorem walkRun_smfDenoteAt
    {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {base : Nat} {entry : List ValId}
    {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {cfg : BeamcProofs.CertCheck.CutWalk.SmfCtx}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    {q0 : BeamcProofs.CertCheck.CutWalk.SmfState}
    {E : BeamcProofs.SsaSym.Env}
    {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps : certcheck_mach.path_check.P}
    {q : BeamcProofs.CertCheck.CutWalk.SmfState}
    (h0 : SmfDenoteAt runtime p m cfg.f base entry cfg.pc E x0.1 q0.1)
    (hpre_iter : ∀ y z,
      BeamcProofs.RouteB.Checker.Walk.Iter s choices y z →
      y.1.nodes.val <+: z.1.nodes.val)
    (hpre_ev : ∀ ar st cur ev ps1 ar2 st2 ps2 cur2,
      certcheck_mach.path_check.tgt_event ar s st ps1 cur ev =
        ok ((opt_verify.VALID, none), ar2, st2, ps2, cur2) →
      ar.nodes.val <+: ar2.nodes.val)
    (hstep_smf : ∀ ar2 ps2 st2 ev q1 st3 q2,
      SmfDenoteAt runtime p m cfg.f base entry cfg.pc E ar2 q1.1 →
      BeamcProofs.CertCheck.CutWalk.smfStep cfg ar2 ps2 st2 ev q1 st3 q2 →
      SmfDenoteAt runtime p m cfg.f base entry cfg.pc E ar2 q2.1)
    (h : BeamcProofs.CertCheck.CutWalk.WalkRun s choices cfg x0 ps0 q0 n y ps q) :
    SmfDenoteAt runtime p m cfg.f base entry cfg.pc E y.1 q.1 := by
  induction h with
  | refl => exact h0
  | iter _ hi ih => exact ih.mono_prefix (hpre_iter _ _ hi)
  | event _ hte hsmf ih =>
    exact hstep_smf _ _ _ _ _ _ _ (ih.mono_prefix (hpre_ev _ _ _ _ _ _ _ _ _ hte)) hsmf

end BeamcProofs.CertCheck.SmfDenoteBridge

-- ===== SmfDenoteOps.lean =====
/-!
# Leaf step obligations (`hmarker`, `hjump`, `hpure`) for `SmfDenoteBridge.maybe_advance_smf_denote`

Provides:
- `safeFrom_next`: preserves `SafeFrom` across a single `.next` step.
- `marker_step_denote`: discharges `hmarker` for `.Line` / `.HeapCheck` / `.RedsCheck` using
  `SsaSym.SrcWalk.marker_rows` (or any `MarkerStep`).
- `jump_step_denote`: discharges `hjump` for `SsaTerm.Jump` using `EnvDenoteSmf.write_params`.
- `pure_step_denote`: discharges `hpure` for single-def pure instructions using
  `SmfExecSound.write_single_def_hit` and `EnvDenoteSmf.write_single_def`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SmfDenoteOps

open BeamcCore.CertCheck
open BeamcCore.Opt.ssa (SsaFunction SsaBlock ValId)
open BeamcProofs.Spec
open BeamcProofs.Spec.FullMachine (State RegFile)
open BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot blockPc)
open BeamcProofs.Top (SafeFrom)
open BeamcProofs.SsaSym (denote)
open BeamcProofs.SsaSym.Ext (absArena)
open BeamcProofs.CertCheck.SmfExecAdvance (EnvDenoteSmf SmfDenoteAt)
open BeamcProofs.CertCheck.SmfLoopSpecs (write_defs_spec gather_args_spec write_params_spec)
open BeamcProofs.CertCheck.SmfExecSound (write_single_def_hit)
open BeamcProofs.Ssa (bind_eq_ok)

private theorem bind_ok_2 {α β γ} {x : Result (α × β)}
    {f : α → β → Result γ} {r : γ}
    (h : (do let (a, b) ← x; f a b) = ok r) :
    ∃ a b, x = ok (a, b) ∧ f a b = ok r := by
  rw [bind_eq_ok] at h; obtain ⟨⟨a, b⟩, hx, h⟩ := h; exact ⟨a, b, hx, h⟩

/-- `SafeFrom` is preserved across any single `.next` step of the source step function. -/
theorem safeFrom_next {S : Type} {step : BeamcProofs.Opt.FullPassSound.StepFn S} {s s' : S}
    {tr : BeamcProofs.Spec.Trace}
    (hsafe : SafeFrom step s)
    (hstep : step s = .next tr s') :
    SafeFrom step s' := by
  intro n trace s'' hseg
  exact hsafe (n + 1) (tr ++ trace) s''
    (BeamcProofs.Opt.FullPassSound.Segment.cons (BeamcProofs.Top.resumeStep_next hstep) hseg)

/-- Marker instructions (`.Line`, `.HeapCheck`, `.RedsCheck`) preserve `SmfDenoteAt`:
their step advances `pc` by 1 and leaves `σ.frame.regs` unchanged. -/
theorem marker_step_denote
    {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {f : SsaFunction} {base : Nat} {entry : List ValId}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {E : BeamcProofs.SsaSym.Env}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {sm : certcheck_mach.path_check.SmfCur}
    {idx' : Std.Usize}
    (h : SmfDenoteAt runtime p m f base entry pc E ar sm)
    (hdn : sm.done = false)
    (hidx : idx'.val = sm.idx.val + 1)
    (hstep : ∀ (blk : Std.U32) (b : SsaBlock) (σ : State World),
      pc.f_blocks.val[sm.bi.val]? = some blk →
      f.blocks.val[blk.val]? = some b →
      σ.currentModule = m →
      σ.frame.point.pc = blockPc f base blk.val + sm.idx.val →
      SafeFrom (FullSsa.step runtime p) σ →
      ∃ tr σ',
        FullSsa.step runtime p σ = .next tr σ' ∧
        σ'.currentModule = m ∧
        σ'.frame.point.pc = blockPc f base blk.val + sm.idx.val + 1 ∧
        σ'.frame.regs = σ.frame.regs) :
    SmfDenoteAt runtime p m f base entry pc E ar { sm with idx := idx' } where
  envIn := h.envIn
  atDone _ := by
    obtain ⟨blk, b, σ, hb1, hb2, hm, hpc, hsafe, hagree⟩ := h.atDone hdn
    obtain ⟨tr, σ', hst, hm', hpc', hregs'⟩ := hstep blk b σ hb1 hb2 hm hpc hsafe
    refine ⟨blk, b, σ', hb1, hb2, hm', ?_, safeFrom_next hsafe hst, ?_⟩
    · rw [hidx]; exact hpc'
    · rw [hregs']; exact hagree

/-- Unconditional `Jump` step preserving `SmfDenoteAt`. -/
theorem jump_step_denote
    {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {f : SsaFunction} {base : Nat} {entry : List ValId}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {E : BeamcProofs.SsaSym.Env}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {sm : certcheck_mach.path_check.SmfCur}
    {next_blk : Std.U32} {sb : SsaBlock}
    {args : alloc.vec.Vec ValId}
    {vals env' : alloc.vec.Vec Std.U32}
    {bi' : Std.Usize}
    (h : SmfDenoteAt runtime p m f base entry pc E ar sm)
    (hdn : sm.done = false)
    (hnb : pc.f_blocks.val[bi'.val]? = some next_blk)
    (hsb : f.blocks.val[next_blk.val]? = some sb)
    (hgather : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop58
      sm.env args (alloc.vec.Vec.new Std.U32) 0#usize = ok vals)
    (hwrite : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop59
      sm.env sb.params vals 0#usize = ok env')
    (hwrite_hit : ∀ (k : Nat) (d : ValId) (w : Std.U32),
      sb.params.val[k]? = some d → env'.val[d.val]? = some w → vals.val[k]? = some w)
    (hstep : ∀ (blk : Std.U32) (b : SsaBlock) (σ : State World),
      pc.f_blocks.val[sm.bi.val]? = some blk →
      f.blocks.val[blk.val]? = some b →
      σ.currentModule = m →
      σ.frame.point.pc = blockPc f base blk.val + sm.idx.val →
      SafeFrom (FullSsa.step runtime p) σ →
      EnvDenoteSmf f entry ar E sm.env.val σ.frame.regs →
      ∃ tr σ',
        FullSsa.step runtime p σ = .next tr σ' ∧
        σ'.currentModule = m ∧
        σ'.frame.point.pc = blockPc f base next_blk.val ∧
        (∀ (u : Std.U32), (∀ (k : Nat) (d : ValId), sb.params.val[k]? = some d → d ≠ u) →
          σ'.frame.regs (slot entry u) = σ.frame.regs (slot entry u)) ∧
        (∀ (k : Nat) (d a : ValId) (w : Std.U32),
          sb.params.val[k]? = some d → args.val[k]? = some a →
          env'.val[d.val]? = some w → vals.val[k]? = some w →
          sm.env.val[a.val]? = some w →
          σ'.frame.regs (slot entry d) = σ.frame.regs (slot entry a)))
    (hraw_edge : ∀ (k : Nat) (d a : ValId),
      sb.params.val[k]? = some d → args.val[k]? = some a →
      (BeamcProofs.SsaSym.Ext.RawId f a ↔ BeamcProofs.SsaSym.Ext.RawId f d)) :
    SmfDenoteAt runtime p m f base entry pc E ar
      { sm with bi := bi', idx := 0#usize, env := env' } where
  envIn := by
    have ⟨_, hgs⟩ := gather_args_spec rfl (Nat.zero_le _)
      (fun _ _ hj _ => by simp [alloc.vec.Vec.new] at hj) hgather
    have ⟨_, hws⟩ := write_params_spec hwrite
    intro u w hw hwne
    rcases hws u w hw with hold | ⟨k, d, -, -, hval⟩
    · exact h.envIn u w hold hwne
    · obtain ⟨a, -, henva⟩ := hgs k w hval hwne
      exact h.envIn a.val w henva hwne
  atDone _ := by
    obtain ⟨blk, b, σ, hb1, hb2, hm, hpc, hsafe, hagree⟩ := h.atDone hdn
    obtain ⟨tr, σ', hst, hm', hpc', hother, hparam⟩ := hstep blk b σ hb1 hb2 hm hpc hsafe hagree
    refine ⟨next_blk, sb, σ', hnb, hsb, hm', by simpa using hpc', safeFrom_next hsafe hst, ?_⟩
    exact EnvDenoteSmf.write_params hgather hwrite hagree hother hparam hwrite_hit hraw_edge

/-- Single-definition pure instruction step preserving `SmfDenoteAt`. -/
theorem pure_single_def_denote
    {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {f : SsaFunction} {base : Nat} {entry : List ValId}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {E : BeamcProofs.SsaSym.Env}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {sm : certcheck_mach.path_check.SmfCur}
    {defs : alloc.vec.Vec (ValId × Std.U32)}
    {env' : alloc.vec.Vec Std.U32}
    {dst : ValId} {node : Std.U32} {idx' : Std.Usize} {val : FullVal}
    (hpre : ar.nodes.val <+: ar'.nodes.val)
    (h : SmfDenoteAt runtime p m f base entry pc E ar sm)
    (hdn : sm.done = false)
    (hdefs : defs.val = [(dst, node)])
    (hlt : dst.val < sm.env.val.length)
    (hnode_lt : node.val < ar'.nodes.val.length)
    (hloop : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1
      sm.env defs 0#usize = ok env')
    (hidx : idx'.val = sm.idx.val + 1)
    (hval : denote (absArena ar') E node.val = some val)
    (hslot : ∀ u, slot entry u = slot entry dst → u = dst)
    (hstep : ∀ (blk : Std.U32) (b : SsaBlock) (σ : State World),
      pc.f_blocks.val[sm.bi.val]? = some blk →
      f.blocks.val[blk.val]? = some b →
      σ.currentModule = m →
      σ.frame.point.pc = blockPc f base blk.val + sm.idx.val →
      SafeFrom (FullSsa.step runtime p) σ →
      EnvDenoteSmf f entry ar' E sm.env.val σ.frame.regs →
      ∃ tr σ',
        FullSsa.step runtime p σ = .next tr σ' ∧
        σ'.currentModule = m ∧
        σ'.frame.point.pc = blockPc f base blk.val + sm.idx.val + 1 ∧
        σ'.frame.regs = σ.frame.regs.write (slot entry dst) val) :
    SmfDenoteAt runtime p m f base entry pc E ar' { sm with idx := idx', env := env' } where
  envIn := by
    have ⟨_, hspec⟩ := write_defs_spec hloop
    intro u w hw hwne
    rcases hspec u w hw with hold | ⟨d, hmem, _⟩
    · exact h.envIn.mono hpre u w hold hwne
    · rw [hdefs, List.mem_singleton] at hmem
      obtain ⟨-, rfl⟩ := Prod.mk.inj hmem
      exact hnode_lt
  atDone _ := by
    obtain ⟨blk, b, σ, hb1, hb2, hm, hpc, hsafe, hagree⟩ := h.atDone hdn
    have hagree' := hagree.mono_prefix hpre
    obtain ⟨tr, σ', hst, hm', hpc', hregs'⟩ := hstep blk b σ hb1 hb2 hm hpc hsafe hagree'
    refine ⟨blk, b, σ', hb1, hb2, hm', ?_, safeFrom_next hsafe hst, ?_⟩
    · rw [hidx]; exact hpc'
    · rw [hregs']
      exact EnvDenoteSmf.write_single_def hdefs hloop hagree'
        (write_single_def_hit hdefs hlt hloop) hnode_lt hval hslot

/-- When `prm.val` has no duplicates and `write_params` (`loop59`) succeeds, every in-bounds
parameter index `d = prm[k]` in `env'` holds `vals[k]`. -/
theorem write_params_hit
    {env env' : alloc.vec.Vec Std.U32}
    {prm : alloc.vec.Vec ValId}
    {vals : alloc.vec.Vec Std.U32}
    (hnodup : prm.val.Nodup)
    (hwrite : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop59 env prm vals 0#usize = ok env') :
    ∀ (k : Nat) (d : ValId) (w : Std.U32),
      prm.val[k]? = some d → env'.val[d.val]? = some w → vals.val[k]? = some w := by
  unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop59 at hwrite
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.advance_smf_after_branch_loop0_loop59.body prm vals x.1 x.2)
    (fun x => x.1.val.length = env.val.length ∧
      ∀ (k : Nat) (d : ValId) (w : Std.U32),
        k < x.2.val → prm.val[k]? = some d → x.1.val[d.val]? = some w → vals.val[k]? = some w)
    (fun r => ∀ (k : Nat) (d : ValId) (w : Std.U32),
      prm.val[k]? = some d → r.val[d.val]? = some w → vals.val[k]? = some w)
    ?_ ?_ (env, 0#usize) env' ⟨rfl, fun _ _ _ h => by simp at h⟩ hwrite
  · rintro ⟨v1, i1⟩ ⟨v2, i2⟩ ⟨hlen1, hinv1⟩ step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop59.body at step
    dsimp only at hlen1 hinv1 step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨hlt, step⟩ | ⟨_, step⟩
    · rw [bind_eq_ok] at step; obtain ⟨vi, hvi, step⟩ := step
      obtain ⟨hvi_lt, hvi_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvi
      rw [bind_eq_ok] at step; obtain ⟨i1u, hi1u, step⟩ := step
      have hi1u_val : i1u.val = vi.val := by
        have := Result.ok_injective hi1u
        rw [← this]; exact BeamcProofs.CertCheck.ArenaFactsOk.cast_u32_usize vi
      rw [bind_eq_ok] at step; obtain ⟨v1', hv1', step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨i2', hi2', step⟩ := step
      have hi2_val : i2'.val = i1.val + 1 := by
        have e := UScalar.add_equiv i1 1#usize
        rw [hi2'] at e; simp at e; exact e.2.1
      have hr := ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
      rw [ite_eq_iff] at hv1'; rcases hv1' with ⟨hltv, hv1'⟩ | ⟨hgev, hv1'⟩
      · rw [bind_eq_ok] at hv1'; obtain ⟨i3, hi3, hv1'⟩ := hv1'
        obtain ⟨hi3_lt, hi3_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi3
        rw [bind_eq_ok] at hv1'; obtain ⟨i4, hi4, hv1'⟩ := hv1'
        have hi4_val : i4.val = vi.val := by
          have := Result.ok_injective hi4
          rw [← this]; exact BeamcProofs.CertCheck.ArenaFactsOk.cast_u32_usize vi
        rw [bind_eq_ok] at hv1'; obtain ⟨⟨_, back⟩, hmut, hv1'⟩ := hv1'
        have hback := Result.ok_injective hv1'
        subst hback
        have hset : (back i3).val = v1.val.set i4.val i3 :=
          (BeamcProofs.CertCheck.ArenaFactsOk.vec_index_mut_get hmut).2.2 i3
        refine ⟨by rw [hset, List.length_set, hlen1], fun k d w hk hpk hw => ?_⟩
        rw [hset] at hw
        by_cases hki : k = i1.val
        · subst hki
          have hdeq : d = vi := Option.some.inj (by rw [← hpk, List.getElem?_eq_getElem hvi_lt, hvi_eq])
          subst hdeq
          rw [hi4_val, List.getElem?_set_self (by
            have : i1u.val < v1.val.length := by simpa [alloc.vec.Vec.len] using hltv
            omega)] at hw
          have hweq : i3 = w := Option.some.inj hw
          subst hweq
          rw [List.getElem?_eq_getElem hi3_lt, hi3_eq]
        · have hklt : k < i1.val := by omega
          have hdne : i4.val ≠ d.val := by
            intro heq
            have hdeq : vi = d := UScalar.eq_of_val_eq (by omega)
            subst hdeq
            have hk' : k < prm.val.length := (List.getElem?_eq_some_iff.mp hpk).1
            have hkp : prm.val[k]'hk' = prm.val[i1.val]'hvi_lt := by
              have h1 : prm.val[k]'hk' = vi := by
                have := List.getElem?_eq_getElem hk'
                rw [this] at hpk; exact Option.some.inj hpk
              exact h1.trans hvi_eq
            have hfin := (List.nodup_iff_injective_getElem.mp hnodup) (a₁ := ⟨k, hk'⟩) (a₂ := ⟨i1.val, hvi_lt⟩) hkp
            exact hki (congrArg Fin.val hfin)
          rw [List.getElem?_set_ne hdne] at hw
          exact hinv1 k d w hklt hpk hw
      · have hr2 := Result.ok_injective hv1'
        subst hr2
        refine ⟨hlen1, fun k d w hk hpk hw => ?_⟩
        by_cases hki : k = i1.val
        · subst hki
          have hdeq : d = vi := Option.some.inj (by rw [← hpk, List.getElem?_eq_getElem hvi_lt, hvi_eq])
          subst hdeq
          have hlen_w : d.val < v1.val.length := (List.getElem?_eq_some_iff.mp hw).1
          have hge_w : v1.val.length ≤ i1u.val := by simpa [alloc.vec.Vec.len] using hgev
          omega
        · exact hinv1 k d w (by omega) hpk hw
    · nomatch Result.ok_injective step
  · rintro ⟨v1, i1⟩ r ⟨_, hinv1⟩ step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop59.body at step
    dsimp only at hinv1 step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨hge, step⟩
    · rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · have hr := ControlFlow.done.inj (Result.ok_injective step)
      subst hr
      intro k d w hpk hw
      have hk_lt : k < prm.val.length := (List.getElem?_eq_some_iff.mp hpk).1
      have hge_len : prm.val.length ≤ i1.val := by simpa [alloc.vec.Vec.len] using hge
      exact hinv1 k d w (by omega) hpk hw

/-- Pure instruction with no definitions (`defs.val = []`) preserves `env` identically. -/
theorem write_defs_empty
    {env env' : alloc.vec.Vec Std.U32}
    {defs : alloc.vec.Vec (ValId × Std.U32)}
    (hdefs : defs.val = [])
    (hloop : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1 env defs 0#usize = ok env') :
    env' = env := by
  unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1 at hloop
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1.body defs x.1 x.2)
    (fun x => x.1 = env)
    (fun r => r = env)
    ?_ ?_ (env, 0#usize) env' rfl hloop
  · rintro ⟨v1, i1⟩ ⟨v2, i2⟩ hinv step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1.body at step
    dsimp only at hinv step
    rw [ite_eq_iff] at step; rcases step with ⟨hlt, _⟩ | ⟨_, step⟩
    · have : i1.val < defs.val.length := by simpa [alloc.vec.Vec.len] using hlt
      rw [hdefs] at this; simp at this
    · nomatch Result.ok_injective step
  · rintro ⟨v1, i1⟩ r hinv step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1.body at step
    dsimp only at hinv step
    rw [ite_eq_iff] at step; rcases step with ⟨hlt, _⟩ | ⟨_, step⟩
    · have : i1.val < defs.val.length := by simpa [alloc.vec.Vec.len] using hlt
      rw [hdefs] at this; simp at this
    · have hr := ControlFlow.done.inj (Result.ok_injective step)
      rw [← hr]; exact hinv

end BeamcProofs.CertCheck.SmfDenoteOps

-- ===== SmfTakeBranchDenote.lean =====
/-!
# `htake` obligation (`smf_take_branch_denote`) for `SmfDenoteBridge.maybe_advance_smf_denote`

Proves the exact postcondition of `htake` in `SmfDenoteBridge.maybe_advance_smf_denote` for both
`took = false` (closed automatically via `SmfDenoteAt.done_true`) and `took = true` (combining
`SmfCurSound.smf_take_branch_loop{0,1,2}` with `PrefixAt` and `SmfBranchBridge.smf_take_branch_frame`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SmfTakeBranchDenote

open BeamcCore.CertCheck
open BeamcCore.Opt.ssa (SsaFunction SsaBlock ValId)
open BeamcProofs.Spec
open BeamcProofs.Spec.FullMachine (State RegFile)
open BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot blockPc Link)
open BeamcProofs.Top (SafeFrom)
open BeamcProofs.CertCheck.SrcMustFacts (TagsSound SizesSound src_must_facts_from_frame)
open BeamcProofs.CertCheck.SmfCurSound
  (resolveAlias nodeOrig smf_take_branch_loop1_resolve smf_take_branch_loop2_resolve)
open BeamcProofs.CertCheck.SmfStepSound
  (RegsAgreeSmf prefixAt_of_resolve smf_take_branch_sound_of_prefixAt)
open BeamcProofs.CertCheck.SmfExecAdvance (EnvDenoteSmf SmfDenoteAt)
open BeamcProofs.Ssa (bind_eq_ok)

/-- Full `htake` postcondition for `smf_take_branch` inside `maybe_advance_smf_denote`:
handles all early `took = false` exits via `SmfDenoteAt.done_true`, and on `took = true`
combines `smf_take_branch_loop{0,1,2}`, `src_must_facts_from_frame`, and
`smf_take_branch_sound_of_prefixAt` with the caller-supplied `next_blk` state `σ'`. -/
theorem smf_take_branch_denote
    {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {f : SsaFunction} {base : Nat} {entry : List ValId} {link : Link}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {E : BeamcProofs.SsaSym.Env} {ev : Std.U32 → Option FullVal}
    {ar0 a a' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st0 s s' : certcheck_mach.MState}
    {sm sm' : certcheck_mach.path_check.SmfCur}
    {next_blk : Std.Usize} {next_args : Slice ValId} {took : Bool}
    (hpre0 : ar0.nodes.val <+: a.nodes.val)
    (hinv : SmfDenoteAt runtime p m f base entry pc E ar0 sm)
    (hev : ∀ ov v, ev ov = some v → E.val ov.val = some v)
    (hraw_f : BeamcProofs.SsaSym.Ext.RawFlow f)
    (hnone : ev ssa_sym.sym.NONE = none)
    (hcode : ∀ blk idx (b : SsaBlock) (ins : BeamcCore.Opt.ssa.SsaInstr),
      f.blocks.val[blk]? = some b → b.instrs.val[idx]? = some ins →
      match ins with
      | .TupleGet .. | .ConsHead .. | .ConsTail ..
      | .RedsCheck .. | .HeapCheck .. | .Line ..
      | .ConstSmall .. | .ConstAtom .. | .ConstNil .. | .ConstFloatBits ..
      | .ConstLiteral .. | .BoxI64 .. | .MakeTuple .. =>
        ∃ b', BeamcProofs.Opt.Extracted.CoreToFullSsa.instr f base entry ins link = some b' ∧
          (p.blocks m)[blockPc f base blk + idx]? = some b'
      | .MakeCons d hd tl =>
        (p.blocks m)[blockPc f base blk + idx]? =
          some (.ext (.primitive .makeCons
            [BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry hd,
             BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry tl]
            [BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry d] none))
      | _ => True)
    (hterm : ∀ blk (b : SsaBlock) target args,
      f.blocks.val[blk]? = some b → b.term = .Jump target args →
      ∃ e, BeamcProofs.Opt.Extracted.CoreToFullSsa.edge f base entry target args.val = some e ∧
        (p.blocks m)[blockPc f base blk + b.instrs.val.length]? =
          some (.control (.condBr (.constant (.bool true)) e e)))
    (htm : s.terms = st0.terms) (hraw : s.raw = st0.raw)
    (ht : TagsSound a st0 ev s.tags.val)
    (hz : SizesSound a st0 ev s.sizes.val)
    (hlen : sm.env.val.length ≤ ssa_sym.sym.NONE.val)
    (hnext : ∀ (blk' : Std.U32) (sb : SsaBlock) (v vals : alloc.vec.Vec Std.U32)
        (ia : alloc.vec.Vec (Std.U32 × Std.U32)) (bi' : Std.Usize),
      pc.f_blocks.val[bi'.val]? = some blk' →
      bi'.val = sm.bi.val + 1 →
      blk'.val = next_blk.val →
      f.blocks.val[next_blk.val]? = some sb →
      v.val.length = sm.env.val.length →
      (∀ (u : Std.U32) w, v.val[u.val]? = some w → resolveAlias ia.val u = nodeOrig a w) →
      (∀ (j : Nat) (w : Std.U32), vals.val[j]? = some w → w ≠ ssa_sym.sym.NONE →
        ∃ u : ValId, next_args.val[j]? = some u ∧ sm.env.val[u.val]? = some w) →
      ∃ σ' : State World,
        σ'.currentModule = m ∧
        σ'.frame.point.pc = blockPc f base next_blk.val ∧
        SafeFrom (FullSsa.step runtime p) σ' ∧
        EnvDenoteSmf f entry a E v.val σ'.frame.regs ∧
        (∀ (u : Std.U32) (w : Std.U32), v.val[u.val]? = some w →
          nodeOrig a w ≠ ssa_sym.sym.NONE → ¬ BeamcProofs.SsaSym.Ext.RawId f u →
          ∀ val, ev (nodeOrig a w) = some val → σ'.frame.regs (slot entry u) = some val) ∧
        (∀ (u : Nat) (w : Std.U32), v.val[u]? = some w → w ≠ ssa_sym.sym.NONE → w.val < a.nodes.val.length) ∧
        (∀ (u : Std.U32), v.val.length ≤ u.val → ¬ BeamcProofs.SsaSym.Ext.RawId f u →
          resolveAlias ia.val u = ssa_sym.sym.NONE ∨
          ∀ val, ev (resolveAlias ia.val u) = some val → σ'.frame.regs (slot entry u) = some val))
    (htb : certcheck_mach.path_check.smf_take_branch a f pc s sm next_blk next_args =
      ok (took, a', s', sm')) :
    a.nodes.val <+: a'.nodes.val ∧ s'.terms = st0.terms ∧ s'.raw = st0.raw ∧
      TagsSound a' st0 ev s'.tags.val ∧ SizesSound a' st0 ev s'.sizes.val ∧
      SmfDenoteAt runtime p m f base entry pc E a' sm' := by
  have hinv_a := hinv.mono_prefix hpre0
  unfold certcheck_mach.path_check.smf_take_branch at htb
  rw [bind_eq_ok] at htb; obtain ⟨i, hi_add, htb⟩ := htb
  dsimp only at htb
  split at htb
  · have hr := Result.ok_injective htb
    obtain ⟨-, rfl, rfl, rfl⟩ := Prod.mk.inj hr
    exact ⟨List.prefix_refl _, htm, hraw, ht, hz, hinv_a.done_true⟩
  · rename_i hlt_bi
    rw [bind_eq_ok] at htb; obtain ⟨i2, hi2, htb⟩ := htb
    rw [bind_eq_ok] at htb; obtain ⟨i3, hi3, htb⟩ := htb
    split at htb
    · have hr := Result.ok_injective htb
      obtain ⟨-, rfl, rfl, rfl⟩ := Prod.mk.inj hr
      exact ⟨List.prefix_refl _, htm, hraw, ht, hz, hinv_a.done_true⟩
    · rename_i hne_blk
      split at htb
      · have hr := Result.ok_injective htb
        obtain ⟨-, rfl, rfl, rfl⟩ := Prod.mk.inj hr
        exact ⟨List.prefix_refl _, htm, hraw, ht, hz, hinv_a.done_true⟩
      · rename_i hlt_nb
        rw [bind_eq_ok] at htb; obtain ⟨sb, hsb, htb⟩ := htb
        split at htb
        · have hr := Result.ok_injective htb
          obtain ⟨-, rfl, rfl, rfl⟩ := Prod.mk.inj hr
          exact ⟨List.prefix_refl _, htm, hraw, ht, hz, hinv_a.done_true⟩
        · rw [bind_eq_ok] at htb; obtain ⟨vals, hvals, htb⟩ := htb
          rw [bind_eq_ok] at htb; obtain ⟨ia0, hia0, htb⟩ := htb
          rw [bind_eq_ok] at htb; obtain ⟨⟨v, ia1⟩, hia1, htb⟩ := htb
          change (do
            let i7 ← sm.dec + 1#usize
            let i8 ← sm.bi + 1#usize
            let st1 ← certcheck_mach.path_check.src_must_facts_from a f s next_blk ia1
            ok (true, a, st1, { sm with bi := i8, idx := 0#usize, dec := i7, env := v })) = ok _ at htb
          rw [bind_eq_ok] at htb; obtain ⟨i7, -, htb⟩ := htb
          rw [bind_eq_ok] at htb; obtain ⟨i8, hi8, htb⟩ := htb
          rw [bind_eq_ok] at htb; obtain ⟨st1, hsf, htb⟩ := htb
          have hr := Result.ok_injective htb
          obtain ⟨-, rfl, rfl, rfl⟩ := Prod.mk.inj hr
          have hia0_res := smf_take_branch_loop1_resolve
            (fun u hu => absurd hu (by simp)) (fun u _ => rfl) hlen hia0
          have hia1_res := smf_take_branch_loop2_resolve
            (fun u w hw => hia0_res u (List.getElem?_eq_some_iff.mp hw).1 w hw) hia1
          have hvals_mem : ∀ (j : Nat) (w : Std.U32), vals.val[j]? = some w → w ≠ ssa_sym.sym.NONE →
              ∃ u : ValId, next_args.val[j]? = some u ∧ sm.env.val[u.val]? = some w :=
            BeamcProofs.CertCheck.SmfAt.smf_take_branch_loop0_spec
              (fun j w hj _ => by simp [alloc.vec.Vec.new] at hj) (by simp [alloc.vec.Vec.new]) hvals
          have hbi_val : i8.val = sm.bi.val + 1 := by
            have e := UScalar.add_equiv sm.bi 1#usize
            rw [hi8] at e; simp at e; exact e.2.1
          have hi_val : i.val = sm.bi.val + 1 := by
            have e := UScalar.add_equiv sm.bi 1#usize
            rw [hi_add] at e; simp at e; exact e.2.1
          have hi2_get : pc.f_blocks.val[i8.val]? = some i2 := by
            have ⟨hlt, heq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi2
            rw [hbi_val, ← hi_val, List.getElem?_eq_getElem hlt, heq]
          have hsb_get : f.blocks.val[next_blk.val]? = some sb := by
            have ⟨hlt, heq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
            rw [List.getElem?_eq_getElem hlt, heq]
          have hi2_val : i2.val = next_blk.val := by
            have hcast : i3.val = i2.val := by
              have := Result.ok_injective hi3
              rw [← this]; exact BeamcProofs.CertCheck.ArenaFactsOk.cast_u32_usize i2
            have heq : i3.val = next_blk.val := by simpa using hne_blk
            omega
          obtain ⟨σ', hm', hpc', hsafe', hagree', hagree_ra', henvIn', hhi'⟩ :=
            hnext i2 sb v vals ia1 i8 hi2_get hbi_val hi2_val hsb_get hia1_res.1 hia1_res.2 hvals_mem
          have hfm := src_must_facts_from_frame hsf
          unfold certcheck_mach.path_check.src_must_facts_from at hsf
          have hsound := BeamcProofs.CertCheck.SrcMustFacts.src_must_facts_loop0_sound
            (BeamcProofs.CertCheck.SmfPrefixSound.prefixSound_of_safe runtime p m f base entry link ev
              hraw_f hnone
              (fun blk idx b ins hb hins => by
                cases ins <;> first | trivial | exact hcode blk idx b _ hb hins) hterm)
            (blk := next_blk) (idx := 0#usize) (aliases := ia1)
            (steps := 0#usize) (jumps := 0#usize) (done1 := false)
            htm hraw ht hz
            (fun _ => prefixAt_of_resolve hm' hpc' hsafe' hia1_res.2
              hagree_ra' hhi')
            hsf
          refine ⟨List.prefix_refl _, by rw [hfm]; exact htm, by rw [hfm]; exact hraw, hsound.1, hsound.2, ?_⟩
          exact ⟨henvIn', fun _ => ⟨i2, sb, σ', hi2_get, by rw [hi2_val]; exact hsb_get, hm',
            by simpa [hi2_val] using hpc', hsafe', hagree'⟩⟩

end BeamcProofs.CertCheck.SmfTakeBranchDenote

-- ===== SmfLeafOps.lean =====
/-!
# Leaf step discharges (`hmarker`, `hjump`, `hpure`) for `SmfDenoteBridge.maybe_advance_smf_denote`

Connects the extracted checker loops to the existing `SsaSym` library:
- `marker_leaf`: discharges `hmarker` via `SsaSym.SrcWalk.marker_rows` and `SmfDenoteOps.marker_step_denote`.
- `argsDenote_of_read_uses`: derives `SsaSym.Instr.ArgsDenote` from `EnvDenoteSmf`, `read_uses_spec`, and `cc_uses_eq`.
- `pure_leaf`: discharges `hpure` via `SsaSym.Extracted.instr_sym_realizes`, `SsaSym.Instr.instrSym_sound`,
  and `SmfDenoteOps.{pure_single_def_denote, write_defs_empty}`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SmfLeafOps

open BeamcCore.CertCheck
open BeamcCore.Opt.ssa (SsaFunction SsaBlock ValId SsaInstr)
open BeamcProofs.Spec
open BeamcProofs.Spec.FullMachine (State RegFile)
open BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
  (slot slot_injective blockPc instr instrExt instrOperands ExtCtx Link)
open BeamcProofs.SsaSym (denote ArgsDenote instrSym_sound)
open BeamcProofs.SsaSym.Ext
  (absArena absInstrSym instr_sym_realizes marker_rows cc_uses_eq pure_step symOperands)
open BeamcProofs.CertCheck.SmfExecAdvance (EnvDenoteSmf SmfDenoteAt)
open BeamcProofs.CertCheck.SmfLoopSpecs (read_uses_spec)
open BeamcProofs.CertCheck.SmfDenoteOps
  (marker_step_denote pure_single_def_denote write_defs_empty safeFrom_next)

/-- Discharges `hmarker` for `.Line`, `.HeapCheck`, and `.RedsCheck` using `SsaSym.SrcWalk.marker_rows`. -/
theorem marker_leaf
    {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {names : ExtCtx} {f : SsaFunction} {base : Nat} {entry : List ValId} {link : Link}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {E : BeamcProofs.SsaSym.Env}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {sm : certcheck_mach.path_check.SmfCur}
    {blk : Std.U32} {b : SsaBlock} {ins : SsaInstr} {idx' : Std.Usize}
    (h : SmfDenoteAt runtime p m f base entry pc E ar sm)
    (hdn : sm.done = false)
    (hblk : pc.f_blocks.val[sm.bi.val]? = some blk)
    (hb : f.blocks.val[blk.val]? = some b)
    (hins : b.instrs.val[sm.idx.val]? = some ins)
    (hidx : idx'.val = sm.idx.val + 1)
    (hmk : match ins with | .Line _ | .HeapCheck _ | .RedsCheck _ => True | _ => False)
    (hcode : ∀ (blk0 idx0 : Nat) (b0 : SsaBlock) (ins0 : SsaInstr),
      f.blocks.val[blk0]? = some b0 → b0.instrs.val[idx0]? = some ins0 →
      ∃ row, instrExt names f base entry ins0 link none = some row ∧
        (p.blocks m)[blockPc f base blk0 + idx0]? = some row) :
    SmfDenoteAt runtime p m f base entry pc E ar { sm with idx := idx' } := by
  refine marker_step_denote h hdn hidx ?_
  intro blk1 b1 σ hb1 hb2 hm hpc _
  have hblk_eq : blk1 = blk := Option.some.inj (hb1.symm.trans hblk)
  subst blk1
  have hb_eq : b1 = b := Option.some.inj (hb2.symm.trans hb)
  subst b1
  obtain ⟨row, hlow, hrow⟩ := hcode blk.val sm.idx.val b ins hb hins
  have hm_or : (∃ l, ins = .Line l) ∨ (∃ w, ins = .HeapCheck w) ∨ (∃ c, ins = .RedsCheck c) := by
    cases ins <;> simp_all
  obtain ⟨tr, σ', hexec, -, hregs, hpc', hm', -⟩ := marker_rows runtime p σ hm_or hlow
  refine ⟨tr, σ', ?_, hm'.trans hm, by omega, hregs⟩
  unfold FullSsa.step
  rw [hm, hpc, hrow]
  exact hexec

/-- Derives `SsaSym.Instr.ArgsDenote` from `EnvDenoteSmf`, `read_uses_spec`, and `cc_uses_eq`. -/
theorem argsDenote_of_read_uses
    {entry : List ValId} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {E : BeamcProofs.SsaSym.Env} {sm : certcheck_mach.path_check.SmfCur}
    {regs : RegFile} {ins : SsaInstr}
    {uses : alloc.vec.Vec ValId} {args : alloc.vec.Vec Std.U32}
    (hagree : EnvDenoteSmf f entry ar E sm.env.val regs)
    (huses : ssa.verify.instr_uses ins (alloc.vec.Vec.new ValId) = ok uses)
    (hread : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop0
      sm.env uses (alloc.vec.Vec.new Std.U32) false 0#usize = ok (args, false))
    (hsym_eq : symOperands ins = instrOperands ins)
    (hnotraw : ∀ u ∈ instrOperands ins, ¬ BeamcProofs.SsaSym.Ext.RawId f u) :
    ArgsDenote (absArena ar) E entry regs (instrOperands ins) (args.val.map (·.val)) := by
  have ⟨hlen, hspec⟩ := read_uses_spec (by simp [alloc.vec.Vec.new])
    (fun _ _ h => by simp [alloc.vec.Vec.new] at h) hread
  have huses_eq : uses.val = instrOperands ins := (cc_uses_eq huses).trans hsym_eq
  refine List.forall₂_iff_get.mpr ⟨by rw [List.length_map, hlen, huses_eq], fun k hk1 hk2 => ?_⟩
  have hk_args : k < args.val.length := by simpa [List.length_map] using hk2
  have hk_uses : k < uses.val.length := by rw [huses_eq]; exact hk1
  obtain ⟨hne, u, hu, henv⟩ := hspec k args.val[k] (List.getElem?_eq_getElem hk_args)
  have hu_eq : u = (instrOperands ins)[k]'hk1 := by
    have := List.getElem?_eq_some_iff.mp hu
    have h1 : uses.val[k]'hk_uses = u := this.2
    simp only [huses_eq] at h1
    exact h1.symm
  subst hu_eq
  obtain ⟨_, hd⟩ := hagree ((instrOperands ins)[k]'hk1) args.val[k] henv hne
  simpa using hd (hnotraw _ (List.getElem_mem hk1))

/-- Discharges `hpure` for pure instructions with 0 or 1 definitions using `instr_sym_realizes`,
`instrSym_sound`, and `pure_single_def_denote` / `write_defs_empty`. -/
theorem pure_leaf
    {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {f : SsaFunction} {base : Nat} {entry : List ValId} {link : Link}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {E : BeamcProofs.SsaSym.Env}
    {a a' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {sm : certcheck_mach.path_check.SmfCur}
    {blk : Std.U32} {b : SsaBlock} {ins : SsaInstr}
    {uses : alloc.vec.Vec ValId} {args : alloc.vec.Vec Std.U32}
    {isym : BeamcCore.Opt.ssa_sym.ssa.InstrSym} {env' : alloc.vec.Vec Std.U32} {idx' : Std.Usize}
    (hpre : a.nodes.val <+: a'.nodes.val)
    (h : SmfDenoteAt runtime p m f base entry pc E a sm)
    (hdn : sm.done = false)
    (hblk : pc.f_blocks.val[sm.bi.val]? = some blk)
    (hb : f.blocks.val[blk.val]? = some b)
    (hins : b.instrs.val[sm.idx.val]? = some ins)
    (huses : ssa.verify.instr_uses ins (alloc.vec.Vec.new ValId) = ok uses)
    (hread : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop0
      sm.env uses (alloc.vec.Vec.new Std.U32) false 0#usize = ok (args, false))
    (hisym : certcheck_mach.path_check.instr_sym a f ins (alloc.vec.Vec.deref args) = ok (isym, a'))
    (hnoOvf : a'.overflow = false)
    (hkind : isym.kind = BeamcCore.Opt.ssa_sym.ssa.Kind.Pure)
    (hfails : isym.fails = ssa_sym.sym.NONE)
    (hexit : isym.exit = none)
    (hwrite : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1
      sm.env isym.defs 0#usize = ok env')
    (hidx : idx'.val = sm.idx.val + 1)
    (hlit : E.literal = link.literal)
    (hbound : (absArena a').length < BeamcProofs.SsaSym.NONE)
    (hwf : (absArena a).WF)
    (hcode : ∀ (blk0 idx0 : Nat) (b0 : SsaBlock) (ins0 : SsaInstr),
      f.blocks.val[blk0]? = some b0 → b0.instrs.val[idx0]? = some ins0 →
      ∃ row, instr f base entry ins0 link = some row ∧
        (p.blocks m)[blockPc f base blk0 + idx0]? = some row)
    (hdef_case :
      isym.defs.val = [] ∨
      ∃ (dst : ValId) (node : Std.U32),
        isym.defs.val = [(dst, node)] ∧ dst.val < sm.env.val.length)
    (hstep_pure : ∀ (row : Block) (σ : State World),
      (p.blocks m)[blockPc f base blk.val + sm.idx.val]? = some row →
      instr f base entry ins link = some row →
      σ.currentModule = m →
      σ.frame.point.pc = blockPc f base blk.val + sm.idx.val →
      EnvDenoteSmf f entry a' E sm.env.val σ.frame.regs →
      (isym.defs.val = [] →
        ∃ tr σ',
          FullSsa.step runtime p σ = .next tr σ' ∧
          σ'.currentModule = m ∧
          σ'.frame.point.pc = blockPc f base blk.val + sm.idx.val + 1 ∧
          σ'.frame.regs = σ.frame.regs) ∧
      (∀ dst node, isym.defs.val = [(dst, node)] →
        ∃ val tr σ',
          denote (absArena a') E node.val = some val ∧
          FullSsa.step runtime p σ = .next tr σ' ∧
          σ'.currentModule = m ∧
          σ'.frame.point.pc = blockPc f base blk.val + sm.idx.val + 1 ∧
          σ'.frame.regs = σ.frame.regs.write (slot entry dst) val)) :
    SmfDenoteAt runtime p m f base entry pc E a' { sm with idx := idx', env := env' } := by
  have _hreal := instr_sym_realizes hisym hnoOvf hbound
  rcases hdef_case with hempty | ⟨dst, node, hdefs, hlt_dst⟩
  · have henv_eq : env' = sm.env := write_defs_empty hempty hwrite
    subst henv_eq
    refine ⟨h.envIn.mono hpre, fun _ => ?_⟩
    obtain ⟨blk1, b1, σ, hb1, hb2, hm, hpc, hsafe, hagree⟩ := h.atDone hdn
    have hblk_eq : blk1 = blk := Option.some.inj (hb1.symm.trans hblk)
    subst blk1
    have hb_eq : b1 = b := Option.some.inj (hb2.symm.trans hb)
    subst b1
    obtain ⟨row, hlow, hrow⟩ := hcode blk.val sm.idx.val b ins hb hins
    have hagree' := hagree.mono_prefix hpre
    obtain ⟨tr, σ', hst, hm', hpc', hregs'⟩ := (hstep_pure row σ hrow hlow hm hpc hagree').1 hempty
    refine ⟨blk, b, σ', hb1, hb2, hm', by rw [hidx]; exact hpc', safeFrom_next hsafe hst, ?_⟩
    rw [hregs']; exact hagree'
  · have ⟨h_all_in, hspec⟩ := BeamcProofs.CertCheck.SmfLoopSpecs.write_defs_spec hwrite
    -- `node` is in `a'` whenever `denote (absArena a') E node.val = some val`.
    obtain ⟨blk1, b1, σ, hb1, hb2, hm, hpc, hsafe, hagree⟩ := h.atDone hdn
    have hblk_eq : blk1 = blk := Option.some.inj (hb1.symm.trans hblk)
    subst blk1
    have hb_eq : b1 = b := Option.some.inj (hb2.symm.trans hb)
    subst b1
    obtain ⟨row, hlow, hrow⟩ := hcode blk.val sm.idx.val b ins hb hins
    have hagree' := hagree.mono_prefix hpre
    obtain ⟨val, tr, σ', hval, hst, hm', hpc', hregs'⟩ :=
      (hstep_pure row σ hrow hlow hm hpc hagree').2 dst node hdefs
    have hnode_lt : node.val < a'.nodes.val.length := by
      have hne_none : node.val < (absArena a').length := by
        rw [denote.eq_def] at hval
        cases hg : (absArena a')[node.val]? with
        | none => simp [hg] at hval
        | some nd => exact (List.getElem?_eq_some_iff.mp hg).1
      simpa [absArena] using hne_none
    refine pure_single_def_denote hpre h hdn hdefs hlt_dst hnode_lt hwrite hidx hval
      (fun u hu => slot_injective entry hu) ?_
    intro blk2 b2 σ2 hb1' hb2' hm2 hpc2 _ hagree2
    have hblk_eq2 : blk2 = blk := Option.some.inj (hb1'.symm.trans hblk)
    subst blk2
    obtain ⟨val2, tr2, σ2', hval2, hst2, hm2', hpc2', hregs2'⟩ :=
      (hstep_pure row σ2 hrow hlow hm2 hpc2 hagree2).2 dst node hdefs
    have hveq : val2 = val := Option.some.inj (hval2.symm.trans hval)
    subst hveq
    exact ⟨tr2, σ2', hst2, hm2', hpc2', hregs2'⟩

end BeamcProofs.CertCheck.SmfLeafOps
