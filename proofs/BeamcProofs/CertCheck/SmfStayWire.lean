import BeamcProofs.CertCheck.SmfDenoteOps
import BeamcProofs.RouteB.Checker.JustifiesSound
import BeamcProofs.CertCheck.WalkPrefix

-- ===== SmfStayWire.lean =====
/-!
# Single-entrypoint wiring for `StayRuns.smfFacts`

`smfFacts_dispatch` closes the exact 3-conjunct goal of `StayRuns.smfFacts`:
- For any non-`Branch` event, it delegates immediately to `SmfStepSound.smfFacts_of_nonbranch_ev`.
- For any `Branch` event, it chains `smf_cur_init_denoteAt` → `walkRun_smfDenoteAt` →
  `smfFacts_of_maybe_advance_denote` using the leaf obligations from `SmfLeafOps`,
  `SmfDenoteOps`, and `SmfTakeBranchDenote`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SmfStayWire

open BeamcCore.CertCheck
open BeamcCore.Opt.ssa (SsaFunction SsaBlock ValId SsaInstr)
open BeamcProofs.Spec
open BeamcProofs.Spec.FullMachine (State)
open BeamcProofs.Spec.FullSsa
open BeamcProofs.Top (SafeFrom)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)
open BeamcProofs.CertCheck.SrcMustFacts (TagsSound SizesSound)
open BeamcProofs.CertCheck.SmfExecAdvance (SmfDenoteAt smf_cur_init_denoteAt)
open BeamcProofs.CertCheck.SmfDenoteBridge (smfFacts_of_maybe_advance_denote walkRun_smfDenoteAt)
open BeamcProofs.CertCheck.SmfStepSound (smfFacts_of_nonbranch_ev)
open BeamcProofs.CertCheck.CutWalk (SmfCtx SmfState smfStep WalkRun ViewFacts)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)

/-- Closes `StayRuns.smfFacts` by dispatching on whether `ev` is a `.Branch`. -/
theorem smfFacts_dispatch
    {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {base : Nat} {entry : List ValId}
    {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {cfg : SmfCtx} {f : SsaFunction} {Zn : BeamcProofs.CertCheck.Region.Zones}
    {npin : Nat → Option (BitVec 64)}
    {x0 y : WState} {ps0 ps : certcheck_mach.path_check.P}
    {q0 q q' : SmfState} {n : Nat}
    {st2 st3 : certcheck_mach.MState}
    {ev : certcheck_mach.Ev}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {E : BeamcProofs.SsaSym.Env} {evVal : Std.U32 → Option FullVal}
    (hsmf : smfStep cfg y.1 ps st2 ev q st3 q')
    (hnf : BeamcProofs.CertCheck.FactDefs.NodeFacts y.1 st2 vn)
    (hbranch_ok : (∃ a b c, ev = certcheck_mach.Ev.Branch a b c) →
      (∀ w ∈ st2.terms.val, w.val < y.1.nodes.val.length) ∧
      (∀ (w ov : Std.U32) (v : FullVal),
        w ∈ st2.terms.val → y.1.nodes.val[w.val]? = some (.Val ov) →
        vn w.val = some (.Term, v) → evVal ov = some v) ∧
      y.1.overflow = false ∧
      y.1.nodes.val.length ≤ 4294967295 ∧
      BeamcProofs.SsaSym.W.Arena.WF (BeamcProofs.RouteB.Checker.MachInv.wArena y.1) ∧
      (∀ b u t v, b ∈ st2.terms.val → y.1.nodes.val[b.val]? = some (.Val u) →
        f.val_types.val[u.val]? = some .Term → vn b.val = some (t, v) → t = .Term) ∧
      SmfDenoteAt runtime p m cfg.f base entry cfg.pc E x0.1 q0.1 ∧
      BeamcProofs.CertCheck.SmfExecLoop.IdxInBlock cfg.f cfg.pc q.1 ∧
      (y.1.nodes.val.length ≤ 2 ^ 20 ∧ (BeamcProofs.SsaSym.Ext.absArena y.1).WF) ∧
      (∀ y1 z1, Iter s choices y1 z1 → y1.1.nodes.val <+: z1.1.nodes.val) ∧
      (∀ ar st cur ev1 ps1 ar2 st2' ps2 cur2,
        certcheck_mach.path_check.tgt_event ar s st ps1 cur ev1 =
          ok ((opt_verify.VALID, none), ar2, st2', ps2, cur2) →
        ar.nodes.val <+: ar2.nodes.val) ∧
      WalkRun s choices cfg x0 ps0 q0 n y ps q ∧
      (∀ a a' sm (blk : Std.U32) b ins uses args isym env' (idx' : Std.Usize),
        y.1.nodes.val <+: a'.nodes.val →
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
        isym.kind = BeamcCore.Opt.ssa_sym.ssa.Kind.Pure →
        isym.fails = ssa_sym.sym.NONE →
        isym.exit = none →
        certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1
          sm.env isym.defs 0#usize = ok env' →
        idx'.val = sm.idx.val + 1 →
        SmfDenoteAt runtime p m cfg.f base entry cfg.pc E a' { sm with idx := idx', env := env' } ∧
          a'.nodes.val.length ≤ 2 ^ 20 ∧ (BeamcProofs.SsaSym.Ext.absArena a').WF) ∧
      (∀ a sm (blk : Std.U32) b ins (idx' : Std.Usize),
        SmfDenoteAt runtime p m cfg.f base entry cfg.pc E a sm →
        sm.done = false →
        cfg.pc.f_blocks.val[sm.bi.val]? = some blk →
        cfg.f.blocks.val[blk.val]? = some b →
        b.instrs.val[sm.idx.val]? = some ins →
        idx'.val = sm.idx.val + 1 →
        (match ins with | .Line _ | .HeapCheck _ | .RedsCheck _ => True | _ => False) →
        SmfDenoteAt runtime p m cfg.f base entry cfg.pc E a { sm with idx := idx' }) ∧
      (∀ a sm (blk next_blk : Std.U32) b sb target args vals env' (bi' : Std.Usize),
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
        SmfDenoteAt runtime p m cfg.f base entry cfg.pc E a { sm with bi := bi', idx := 0#usize, env := env' }) ∧
      (∀ ar0 a s1' sm (blk : Std.U32) b cond then_bb then_args else_bb else_args
          (arm : Std.U32) (i6 : Std.Usize) cond_node i7 s1 d w w' took a' s' sm',
        y.1.nodes.val <+: a.nodes.val →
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
        certcheck_mach.smf_tail_ok a cfg.f (alloc.vec.Vec.len y.1.nodes) = ok true →
        (if arm = 0#u32 then i7.val = then_bb.val ∧ s1 = alloc.vec.Vec.deref then_args
          else i7.val = else_bb.val ∧ s1 = alloc.vec.Vec.deref else_args) →
        s1'.terms = st2.terms → s1'.raw = st2.raw →
        TagsSound a st2 evVal s1'.tags.val → SizesSound a st2 evVal s1'.sizes.val →
        sm.env.val.length = q.1.env.val.length →
        certcheck_mach.path_check.smf_take_branch a cfg.f cfg.pc s1' sm i7 s1 = ok (took, a', s', sm') →
        a.nodes.val <+: a'.nodes.val ∧ s'.terms = st2.terms ∧ s'.raw = st2.raw ∧
          TagsSound a' st2 evVal s'.tags.val ∧ SizesSound a' st2 evVal s'.sizes.val ∧
          SmfDenoteAt runtime p m cfg.f base entry cfg.pc E a' sm' ∧
          (sm'.done = false → a'.nodes.val.length ≤ 2 ^ 20 ∧ (BeamcProofs.SsaSym.Ext.absArena a').WF) ∧
          sm'.env.val.length = sm.env.val.length) ∧
      (∀ ar2 ps2 st2' ev1 q1 st3' q2,
        SmfDenoteAt runtime p m cfg.f base entry cfg.pc E ar2 q1.1 →
        smfStep cfg ar2 ps2 st2' ev1 q1 st3' q2 →
        SmfDenoteAt runtime p m cfg.f base entry cfg.pc E ar2 q2.1)) :
    BeamcProofs.CertCheck.FactDefs.NodeFacts y.1 st3 vn ∧
      (∀ v, ViewFacts f Zn npin y.1 st2 v → ViewFacts f Zn npin y.1 st3 v) ∧
      (∀ E' ρ,
        BeamcProofs.RouteB.Checker.MachInv.PathVal (BeamcProofs.RouteB.Checker.MachInv.wArena y.1) E' ρ →
        E'.valNode = vn →
        BeamcProofs.CertCheck.Walk.Pinned npin y.1.nodes.val.length ρ →
        BeamcProofs.CertCheck.LiveWalk.Cov E'.live y.1 st2 →
        ViewFacts f Zn npin y.1 st2 E'.view →
        (∀ a x, E'.view.stable a = some x → a + 8 ≤ 2 ^ 64) →
        BeamcProofs.CertCheck.Region.RegionFacts Zn E' ρ st2 →
        BeamcProofs.CertCheck.Region.RegionFacts Zn E' ρ st3) := by
  by_cases hbr : ∃ a b c, ev = certcheck_mach.Ev.Branch a b c
  · obtain ⟨hterms, hagree, hnoOvf, hsmall, hwf, hty, hinv0, hidx_q, hsw0, hpre_iter, hpre_ev, hwy,
      hpure, hmarker, hjump, htake, hstep_smf⟩ := hbranch_ok hbr
    have hinv_y : SmfDenoteAt runtime p m cfg.f base entry cfg.pc E y.1 q.1 :=
      walkRun_smfDenoteAt hinv0 hpre_iter hpre_ev hstep_smf hwy
    exact smfFacts_of_maybe_advance_denote
      hterms hagree hnoOvf hsmall hwf hty hinv_y hidx_q hsw0 hpure hmarker hjump htake hsmf hnf
  · refine smfFacts_of_nonbranch_ev ?_ hsmf hnf
    intro a b c heq
    exact hbr ⟨a, b, c, heq⟩

/-- Convenience wrapper for `StayRuns.smfFacts` extracting `hterms`, `hnoOvf`, `hsmall`, and `hwf`
directly from `Facts y.1` and `CohAtP`. -/
theorem smfFacts_dispatch_of_facts
    {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {base : Nat} {entry : List ValId}
    {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {cfg : SmfCtx} {f : SsaFunction} {Zn : BeamcProofs.CertCheck.Region.Zones}
    {npin : Nat → Option (BitVec 64)}
    {x0 y : WState} {ps0 ps : certcheck_mach.path_check.P}
    {q0 q q' : SmfState} {n : Nat}
    {st2 st3 : certcheck_mach.MState}
    {ev : certcheck_mach.Ev}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {E : BeamcProofs.SsaSym.Env} {evVal : Std.U32 → Option FullVal}
    {P : BeamcProofs.SsaSym.W.WEnv → Prop}
    {R : BeamcProofs.SsaSym.W.Reads}
    {hv : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : BeamcProofs.SsaSym.W.Openings}
    (hfa : BeamcProofs.CertCheck.Walk.Facts y.1)
    (hco : BeamcProofs.CertCheck.Walk.CohAtP P Zn R hv cm ma vn npin ps.lits (y.1, st2))
    (hsmf : smfStep cfg y.1 ps st2 ev q st3 q')
    (hnf : BeamcProofs.CertCheck.FactDefs.NodeFacts y.1 st2 vn)
    (hbranch_ok : (∃ a b c, ev = certcheck_mach.Ev.Branch a b c) →
      (∀ (w ov : Std.U32) (v : FullVal),
        w ∈ st2.terms.val → y.1.nodes.val[w.val]? = some (.Val ov) →
        vn w.val = some (.Term, v) → evVal ov = some v) ∧
      (∀ b u t v, b ∈ st2.terms.val → y.1.nodes.val[b.val]? = some (.Val u) →
        f.val_types.val[u.val]? = some .Term → vn b.val = some (t, v) → t = .Term) ∧
      SmfDenoteAt runtime p m cfg.f base entry cfg.pc E x0.1 q0.1 ∧
      BeamcProofs.CertCheck.SmfExecLoop.IdxInBlock cfg.f cfg.pc q.1 ∧
      (y.1.nodes.val.length ≤ 2 ^ 20 ∧ (BeamcProofs.SsaSym.Ext.absArena y.1).WF) ∧
      (∀ y1 z1, Iter s choices y1 z1 → y1.1.nodes.val <+: z1.1.nodes.val) ∧
      (∀ ar st cur ev1 ps1 ar2 st2' ps2 cur2,
        certcheck_mach.path_check.tgt_event ar s st ps1 cur ev1 =
          ok ((opt_verify.VALID, none), ar2, st2', ps2, cur2) →
        ar.nodes.val <+: ar2.nodes.val) ∧
      WalkRun s choices cfg x0 ps0 q0 n y ps q ∧
      (∀ a a' sm (blk : Std.U32) b ins uses args isym env' (idx' : Std.Usize),
        y.1.nodes.val <+: a'.nodes.val →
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
        isym.kind = BeamcCore.Opt.ssa_sym.ssa.Kind.Pure →
        isym.fails = ssa_sym.sym.NONE →
        isym.exit = none →
        certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1
          sm.env isym.defs 0#usize = ok env' →
        idx'.val = sm.idx.val + 1 →
        SmfDenoteAt runtime p m cfg.f base entry cfg.pc E a' { sm with idx := idx', env := env' } ∧
          a'.nodes.val.length ≤ 2 ^ 20 ∧ (BeamcProofs.SsaSym.Ext.absArena a').WF) ∧
      (∀ a sm (blk : Std.U32) b ins (idx' : Std.Usize),
        SmfDenoteAt runtime p m cfg.f base entry cfg.pc E a sm →
        sm.done = false →
        cfg.pc.f_blocks.val[sm.bi.val]? = some blk →
        cfg.f.blocks.val[blk.val]? = some b →
        b.instrs.val[sm.idx.val]? = some ins →
        idx'.val = sm.idx.val + 1 →
        (match ins with | .Line _ | .HeapCheck _ | .RedsCheck _ => True | _ => False) →
        SmfDenoteAt runtime p m cfg.f base entry cfg.pc E a { sm with idx := idx' }) ∧
      (∀ a sm (blk next_blk : Std.U32) b sb target args vals env' (bi' : Std.Usize),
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
        SmfDenoteAt runtime p m cfg.f base entry cfg.pc E a { sm with bi := bi', idx := 0#usize, env := env' }) ∧
      (∀ ar0 a s1' sm (blk : Std.U32) b cond then_bb then_args else_bb else_args
          (arm : Std.U32) (i6 : Std.Usize) cond_node i7 s1 d w w' took a' s' sm',
        y.1.nodes.val <+: a.nodes.val →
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
        certcheck_mach.smf_tail_ok a cfg.f (alloc.vec.Vec.len y.1.nodes) = ok true →
        (if arm = 0#u32 then i7.val = then_bb.val ∧ s1 = alloc.vec.Vec.deref then_args
          else i7.val = else_bb.val ∧ s1 = alloc.vec.Vec.deref else_args) →
        s1'.terms = st2.terms → s1'.raw = st2.raw →
        TagsSound a st2 evVal s1'.tags.val → SizesSound a st2 evVal s1'.sizes.val →
        sm.env.val.length = q.1.env.val.length →
        certcheck_mach.path_check.smf_take_branch a cfg.f cfg.pc s1' sm i7 s1 = ok (took, a', s', sm') →
        a.nodes.val <+: a'.nodes.val ∧ s'.terms = st2.terms ∧ s'.raw = st2.raw ∧
          TagsSound a' st2 evVal s'.tags.val ∧ SizesSound a' st2 evVal s'.sizes.val ∧
          SmfDenoteAt runtime p m cfg.f base entry cfg.pc E a' sm' ∧
          (sm'.done = false → a'.nodes.val.length ≤ 2 ^ 20 ∧ (BeamcProofs.SsaSym.Ext.absArena a').WF) ∧
          sm'.env.val.length = sm.env.val.length) ∧
      (∀ ar2 ps2 st2' ev1 q1 st3' q2,
        SmfDenoteAt runtime p m cfg.f base entry cfg.pc E ar2 q1.1 →
        smfStep cfg ar2 ps2 st2' ev1 q1 st3' q2 →
        SmfDenoteAt runtime p m cfg.f base entry cfg.pc E ar2 q2.1)) :
    BeamcProofs.CertCheck.FactDefs.NodeFacts y.1 st3 vn ∧
      (∀ v, ViewFacts f Zn npin y.1 st2 v → ViewFacts f Zn npin y.1 st3 v) ∧
      (∀ E' ρ,
        BeamcProofs.RouteB.Checker.MachInv.PathVal (BeamcProofs.RouteB.Checker.MachInv.wArena y.1) E' ρ →
        E'.valNode = vn →
        BeamcProofs.CertCheck.Walk.Pinned npin y.1.nodes.val.length ρ →
        BeamcProofs.CertCheck.LiveWalk.Cov E'.live y.1 st2 →
        ViewFacts f Zn npin y.1 st2 E'.view →
        (∀ a x, E'.view.stable a = some x → a + 8 ≤ 2 ^ 64) →
        BeamcProofs.CertCheck.Region.RegionFacts Zn E' ρ st2 →
        BeamcProofs.CertCheck.Region.RegionFacts Zn E' ρ st3) := by
  refine smfFacts_dispatch (runtime := runtime) (p := p) (m := m) (base := base) (entry := entry)
    (s := s) (choices := choices) (x0 := x0) (ps0 := ps0) (q0 := q0) (n := n)
    (E := E) (evVal := evVal) hsmf hnf (fun hbr => ?_)
  obtain ⟨hagree, hty, hinv0, hidx_q, hsw0, hpre_iter, hpre_ev, hwy, hpure, hmarker, hjump, htake, hstep_smf⟩ :=
    hbranch_ok hbr
  exact ⟨hco.2.2.1.2.1, hagree, hfa.2.2.1, hfa.2.2.2.1, hfa.1, hty,
    hinv0, hidx_q, hsw0, hpre_iter, hpre_ev, hwy, hpure, hmarker, hjump, htake, hstep_smf⟩

end BeamcProofs.CertCheck.SmfStayWire

-- ===== SmfJustifyBridge.lean =====
/-!
# Bridging `JustifiesSound.justifiesFails_ok` and `SmfExecAdvance.env_get_denote` into `SmfTakeBranchDenote.smf_take_branch_denote`

This module closes the `htake` obligation of `SmfStayWire.smfFacts_dispatch_of_facts` up to the
branch target state `σ'` (`hnext`) and the `JustifiesSound.Ok` invariant (`hok`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SmfJustifyBridge

open BeamcCore.CertCheck
open BeamcCore.Opt.ssa (SsaFunction SsaBlock ValId)
open BeamcProofs.Spec
open BeamcProofs.Spec.FullMachine (State)
open BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc Link)
open BeamcProofs.Top (SafeFrom)
open BeamcProofs.CertCheck.SrcMustFacts (TagsSound SizesSound)
open BeamcProofs.CertCheck.SmfCurSound (resolveAlias nodeOrig)
open BeamcProofs.CertCheck.SmfExecAdvance (EnvDenoteSmf SmfDenoteAt env_get_denote)
open BeamcProofs.CertCheck.SmfTakeBranchDenote (smf_take_branch_denote)
open BeamcProofs.RouteB.Cut.Word (Ok justifiesFails_ok)
open BeamcProofs.RouteB.Cut.Wexpand (SrcFreshNone)

/-- Combines `justifiesFails_ok`, `env_get_denote`, and `smf_take_branch_denote` to discharge
the `htake` obligation of `SmfStayWire.smfFacts_dispatch_of_facts`. -/
theorem htake_of_justifies_ok
    {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {S : Nat → Prop} {f : SsaFunction} {base : Nat} {entry : List ValId} {link : Link}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P}
    {E : BeamcProofs.SsaSym.Env} {ev : Std.U32 → Option FullVal}
    {ar0 a a' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st0 s s' : certcheck_mach.MState}
    {sm sm' : certcheck_mach.path_check.SmfCur}
    {blk : Std.U32} {b : SsaBlock}
    {cond : ValId} {arm : Std.U32} {i6 : Std.Usize} {cond_node : Std.U32}
    {i7 : Std.Usize} {s1 : Slice ValId} {d : BeamcCore.Opt.certfmt.Decision}
    {w w' : Std.U64} {took : Bool}
    (hsrc_fresh : SrcFreshNone E)
    (hpre0 : ar0.nodes.val <+: a.nodes.val)
    (hinv : SmfDenoteAt runtime p m f base entry pc E ar0 sm)
    (hdn : sm.done = false)
    (hblk : pc.f_blocks.val[sm.bi.val]? = some blk)
    (hb : f.blocks.val[blk.val]? = some b)
    (hi6 : i6.val = cond.val)
    (hget : certcheck_mach.path_check.env_get (alloc.vec.Vec.deref sm.env) i6 = ok cond_node)
    (hjust : certcheck_mach.path_check.justifies ar0 ps px d cond_node (decide (arm = 0#u32)) w =
      ok (true, a, w'))
    (hnoOvf : a.overflow = false)
    (hbound : (BeamcProofs.SsaSym.Ext.absArena a).length < BeamcProofs.SsaSym.NONE)
    (hok : Ok S f E a ps)
    (hev : ∀ ov, E.val ov.val = ev ov)
    (hraw_f : BeamcProofs.SsaSym.Ext.RawFlow f)
    (hnone : ev ssa_sym.sym.NONE = none)
    (hcode : ∀ blk0 idx0 (b0 : SsaBlock) (ins0 : BeamcCore.Opt.ssa.SsaInstr),
      f.blocks.val[blk0]? = some b0 → b0.instrs.val[idx0]? = some ins0 →
      match ins0 with
      | .TupleGet .. | .ConsHead .. | .ConsTail ..
      | .RedsCheck .. | .HeapCheck .. | .Line ..
      | .ConstSmall .. | .ConstAtom .. | .ConstNil .. | .ConstFloatBits ..
      | .ConstLiteral .. | .BoxI64 .. | .MakeTuple .. =>
        ∃ b', BeamcProofs.Opt.Extracted.CoreToFullSsa.instr f base entry ins0 link = some b' ∧
          (p.blocks m)[blockPc f base blk0 + idx0]? = some b'
      | .MakeCons d hd tl =>
        (p.blocks m)[blockPc f base blk0 + idx0]? =
          some (.ext (.primitive .makeCons
            [BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry hd,
             BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry tl]
            [BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry d] none))
      | _ => True)
    (hterm : ∀ blk0 (b0 : SsaBlock) target args,
      f.blocks.val[blk0]? = some b0 → b0.term = .Jump target args →
      ∃ e, BeamcProofs.Opt.Extracted.CoreToFullSsa.edge f base entry target args.val = some e ∧
        (p.blocks m)[blockPc f base blk0 + b0.instrs.val.length]? =
          some (.control (.condBr (.constant (.bool true)) e e)))
    (htm : s.terms = st0.terms) (hraw : s.raw = st0.raw)
    (ht : TagsSound a st0 ev s.tags.val)
    (hz : SizesSound a st0 ev s.sizes.val)
    (hlen : sm.env.val.length ≤ ssa_sym.sym.NONE.val)
    (hnext : (BeamcProofs.SsaSym.denoteFails (BeamcProofs.SsaSym.Ext.absArena a) E cond_node.val =
        some (decide (arm = 0#u32)) ∨
      BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena a) E cond_node.val =
        some (.bool (decide (arm = 0#u32)))) →
      ∀ (blk' : Std.U32) (sb : SsaBlock) (v vals : alloc.vec.Vec Std.U32)
        (ia : alloc.vec.Vec (Std.U32 × Std.U32)) (bi' : Std.Usize),
      pc.f_blocks.val[bi'.val]? = some blk' →
      bi'.val = sm.bi.val + 1 →
      blk'.val = i7.val →
      f.blocks.val[i7.val]? = some sb →
      v.val.length = sm.env.val.length →
      (∀ (u : Std.U32) w0, v.val[u.val]? = some w0 → resolveAlias ia.val u = nodeOrig a w0) →
      (∀ (j : Nat) (w0 : Std.U32), vals.val[j]? = some w0 → w0 ≠ ssa_sym.sym.NONE →
        ∃ u : ValId, s1.val[j]? = some u ∧ sm.env.val[u.val]? = some w0) →
      ∃ σ' : State World,
        σ'.currentModule = m ∧
        σ'.frame.point.pc = blockPc f base i7.val ∧
        SafeFrom (FullSsa.step runtime p) σ' ∧
        EnvDenoteSmf f entry a E v.val σ'.frame.regs ∧
        (∀ (u : Std.U32) (w : Std.U32), v.val[u.val]? = some w →
          BeamcProofs.CertCheck.SmfCurSound.nodeOrig a w ≠ ssa_sym.sym.NONE →
          ¬ BeamcProofs.SsaSym.Ext.RawId f u →
          ∀ val, ev (BeamcProofs.CertCheck.SmfCurSound.nodeOrig a w) = some val →
            σ'.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry u) = some val) ∧
        (∀ (u : Nat) (w0 : Std.U32), v.val[u]? = some w0 → w0 ≠ ssa_sym.sym.NONE → w0.val < a.nodes.val.length) ∧
        (∀ (u : Std.U32), v.val.length ≤ u.val → ¬ BeamcProofs.SsaSym.Ext.RawId f u →
          resolveAlias ia.val u = ssa_sym.sym.NONE ∨
          ∀ val, ev (resolveAlias ia.val u) = some val → σ'.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry u) = some val))
    (hcond_def : (BeamcProofs.SsaSym.denoteFails (BeamcProofs.SsaSym.Ext.absArena a) E cond_node.val).isSome ∨
      (BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena a) E cond_node.val).isSome)
    (htb : certcheck_mach.path_check.smf_take_branch a f pc s sm i7 s1 = ok (took, a', s', sm')) :
    a.nodes.val <+: a'.nodes.val ∧ s'.terms = st0.terms ∧ s'.raw = st0.raw ∧
      TagsSound a' st0 ev s'.tags.val ∧ SizesSound a' st0 ev s'.sizes.val ∧
      SmfDenoteAt runtime p m f base entry pc E a' sm' := by
  have hjf := justifiesFails_ok (S := S) (f := f) hsrc_fresh
    ar0 ps px d cond_node (decide (arm = 0#u32)) w a w' hjust hnoOvf hbound
  have hcond_eq := hjf.2.2.2 hok hcond_def
  exact smf_take_branch_denote hpre0 hinv (fun ov _ h => by rw [hev ov]; exact h) hraw_f hnone hcode hterm htm hraw ht hz hlen (hnext hcond_eq) htb

end BeamcProofs.CertCheck.SmfJustifyBridge

-- ===== SmfBranchClose.lean =====
/-!
# Arena-prefix and leaf-bundle closure helpers for `StayRuns.smfFacts`

Provides:
- `tgt_event_prefix`: extracts `ar.nodes.val <+: ar2.nodes.val` from `WalkPrefix.tgt_event_grow`.
- `iter_prefix`: extracts `y.1.nodes.val <+: z.1.nodes.val` from `WalkPrefix.iter_grows_v`.
- `smfFacts_close`: single wrapper combining `SmfStayWire.smfFacts_dispatch_of_facts`,
  `SmfLeafOps.marker_leaf`, and `tgt_event_prefix` / `iter_prefix`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SmfBranchClose

open BeamcCore.CertCheck
open BeamcCore.Opt.ssa (SsaFunction SsaBlock ValId SsaInstr)
open BeamcProofs.Spec
open BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc instrExt ExtCtx Link)
open BeamcProofs.CertCheck.SrcMustFacts (TagsSound SizesSound)
open BeamcProofs.CertCheck.SmfExecAdvance (SmfDenoteAt)
open BeamcProofs.CertCheck.SmfLeafOps (marker_leaf)
open BeamcProofs.CertCheck.SmfStayWire (smfFacts_dispatch_of_facts)
open BeamcProofs.CertCheck.CutWalk
  (SmfCtx SmfState smfStep WalkRun ViewFacts BarGrows GcGrows tgt_event_grow)
open BeamcProofs.RouteB.Checker.Walk (WState Iter iter_running)

/-- Extracts the arena-node prefix from `WalkPrefix.tgt_event_grow`. -/
theorem tgt_event_prefix (bar : BarGrows) {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {seg : opt_verify.seg.Segment} {st st2 : certcheck_mach.MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    ar.nodes.val <+: ar2.nodes.val :=
  (tgt_event_grow bar h).1

/-- Extracts the arena-node prefix from `WalkPrefix.iter_grows_v`. -/
theorem iter_prefix (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows)
    {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {y z : WState}
    (hi : Iter s choices y z)
    (hstep : ∃ stp, s.steps.val[y.2.2.1.step.val]? = some stp)
    (nobad : z.2.2.2.2 = false → ∀ k, z.2.2.2.1 = certcheck_mach.Ev.Bad k → k = opt_verify.VALID) :
    y.1.nodes.val <+: z.1.nodes.val := by
  obtain ⟨stp, hstp⟩ := hstep
  obtain ⟨ar1, st1, cur1, ev1, run1⟩ := y
  obtain ⟨ar2, st2, cur2, ev2, run2⟩ := z
  have hr : run1 = true := iter_running hi
  subst hr
  exact (BeamcProofs.CertCheck.Walk.iter_grows_v R s choices stp hi hstp nobad
    (fun roots kept room entered arF stF hgc => gcG.1 ar1 arF st1 stF roots kept room entered hgc)).1

/-- Closes `StayRuns.smfFacts` with `tgt_event_prefix`, `iter_prefix`, and `marker_leaf`
already discharged. -/
theorem smfFacts_close
    {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {names : ExtCtx} {base : Nat} {entry : List ValId} {link : Link}
    {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {cfg : SmfCtx} {f : SsaFunction} {Zn : BeamcProofs.CertCheck.Region.Zones}
    {npin : Nat → Option (BitVec 64)}
    {x0 y : WState} {ps0 ps : certcheck_mach.path_check.P}
    {q0 q q' : SmfState} {n : Nat}
    {st2 st3 : certcheck_mach.MState}
    {ev : certcheck_mach.Ev}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {E : BeamcProofs.SsaSym.Env} {evVal : Std.U32 → Option FullVal}
    {P : BeamcProofs.SsaSym.W.WEnv → Prop}
    {R : BeamcProofs.SsaSym.W.Reads}
    {hv : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : BeamcProofs.SsaSym.W.Openings}
    (bar : BarGrows)
    (hfa : BeamcProofs.CertCheck.Walk.Facts y.1)
    (hco : BeamcProofs.CertCheck.Walk.CohAtP P Zn R hv cm ma vn npin ps.lits (y.1, st2))
    (hsmf : smfStep cfg y.1 ps st2 ev q st3 q')
    (hnf : BeamcProofs.CertCheck.FactDefs.NodeFacts y.1 st2 vn)
    (hbranch_ok : (∃ a b c, ev = certcheck_mach.Ev.Branch a b c) →
      (∀ (blk0 idx0 : Nat) (b0 : SsaBlock) (ins0 : SsaInstr),
        cfg.f.blocks.val[blk0]? = some b0 → b0.instrs.val[idx0]? = some ins0 →
        ∃ row, instrExt names cfg.f base entry ins0 link none = some row ∧
          (p.blocks m)[blockPc cfg.f base blk0 + idx0]? = some row) ∧
      (∀ (w ov : Std.U32) (v : FullVal),
        w ∈ st2.terms.val → y.1.nodes.val[w.val]? = some (.Val ov) →
        vn w.val = some (.Term, v) → evVal ov = some v) ∧
      (∀ b u t v, b ∈ st2.terms.val → y.1.nodes.val[b.val]? = some (.Val u) →
        f.val_types.val[u.val]? = some .Term → vn b.val = some (t, v) → t = .Term) ∧
      SmfDenoteAt runtime p m cfg.f base entry cfg.pc E x0.1 q0.1 ∧
      BeamcProofs.CertCheck.SmfExecLoop.IdxInBlock cfg.f cfg.pc q.1 ∧
      (y.1.nodes.val.length ≤ 2 ^ 20 ∧ (BeamcProofs.SsaSym.Ext.absArena y.1).WF) ∧
      (∀ y1 z1, Iter s choices y1 z1 → y1.1.nodes.val <+: z1.1.nodes.val) ∧
      WalkRun s choices cfg x0 ps0 q0 n y ps q ∧
      (∀ a a' sm (blk : Std.U32) b ins uses args isym env' (idx' : Std.Usize),
        y.1.nodes.val <+: a'.nodes.val →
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
        isym.kind = BeamcCore.Opt.ssa_sym.ssa.Kind.Pure →
        isym.fails = ssa_sym.sym.NONE →
        isym.exit = none →
        certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1
          sm.env isym.defs 0#usize = ok env' →
        idx'.val = sm.idx.val + 1 →
        SmfDenoteAt runtime p m cfg.f base entry cfg.pc E a' { sm with idx := idx', env := env' } ∧
          a'.nodes.val.length ≤ 2 ^ 20 ∧ (BeamcProofs.SsaSym.Ext.absArena a').WF) ∧
      (∀ a sm (blk next_blk : Std.U32) b sb target args vals env' (bi' : Std.Usize),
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
        SmfDenoteAt runtime p m cfg.f base entry cfg.pc E a { sm with bi := bi', idx := 0#usize, env := env' }) ∧
      (∀ ar0 a s1' sm (blk : Std.U32) b cond then_bb then_args else_bb else_args
          (arm : Std.U32) (i6 : Std.Usize) cond_node i7 s1 d w w' took a' s' sm',
        y.1.nodes.val <+: a.nodes.val →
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
        certcheck_mach.smf_tail_ok a cfg.f (alloc.vec.Vec.len y.1.nodes) = ok true →
        (if arm = 0#u32 then i7.val = then_bb.val ∧ s1 = alloc.vec.Vec.deref then_args
          else i7.val = else_bb.val ∧ s1 = alloc.vec.Vec.deref else_args) →
        s1'.terms = st2.terms → s1'.raw = st2.raw →
        TagsSound a st2 evVal s1'.tags.val → SizesSound a st2 evVal s1'.sizes.val →
        sm.env.val.length = q.1.env.val.length →
        certcheck_mach.path_check.smf_take_branch a cfg.f cfg.pc s1' sm i7 s1 = ok (took, a', s', sm') →
        a.nodes.val <+: a'.nodes.val ∧ s'.terms = st2.terms ∧ s'.raw = st2.raw ∧
          TagsSound a' st2 evVal s'.tags.val ∧ SizesSound a' st2 evVal s'.sizes.val ∧
          SmfDenoteAt runtime p m cfg.f base entry cfg.pc E a' sm' ∧
          (sm'.done = false → a'.nodes.val.length ≤ 2 ^ 20 ∧ (BeamcProofs.SsaSym.Ext.absArena a').WF) ∧
          sm'.env.val.length = sm.env.val.length) ∧
      (∀ ar2 ps2 st2' ev1 q1 st3' q2,
        SmfDenoteAt runtime p m cfg.f base entry cfg.pc E ar2 q1.1 →
        smfStep cfg ar2 ps2 st2' ev1 q1 st3' q2 →
        SmfDenoteAt runtime p m cfg.f base entry cfg.pc E ar2 q2.1)) :
    BeamcProofs.CertCheck.FactDefs.NodeFacts y.1 st3 vn ∧
      (∀ v, ViewFacts f Zn npin y.1 st2 v → ViewFacts f Zn npin y.1 st3 v) ∧
      (∀ E' ρ,
        BeamcProofs.RouteB.Checker.MachInv.PathVal (BeamcProofs.RouteB.Checker.MachInv.wArena y.1) E' ρ →
        E'.valNode = vn →
        BeamcProofs.CertCheck.Walk.Pinned npin y.1.nodes.val.length ρ →
        BeamcProofs.CertCheck.LiveWalk.Cov E'.live y.1 st2 →
        ViewFacts f Zn npin y.1 st2 E'.view →
        (∀ a x, E'.view.stable a = some x → a + 8 ≤ 2 ^ 64) →
        BeamcProofs.CertCheck.Region.RegionFacts Zn E' ρ st2 →
        BeamcProofs.CertCheck.Region.RegionFacts Zn E' ρ st3) := by
  refine smfFacts_dispatch_of_facts (runtime := runtime) (p := p) (m := m) (base := base)
    (entry := entry) (s := s) (choices := choices) (x0 := x0) (ps0 := ps0) (q0 := q0) (n := n)
    (E := E) (evVal := evVal) hfa hco hsmf hnf (fun hbr => ?_)
  obtain ⟨hcode_ext, hagree, hty, hinv0, hidx_q, hsw0, hpre_iter, hwy, hpure, hjump, htake, hstep_smf⟩ :=
    hbranch_ok hbr
  refine ⟨hagree, hty, hinv0, hidx_q, hsw0, hpre_iter,
    fun _ _ _ _ _ _ _ _ _ hte => tgt_event_prefix bar hte,
    hwy, hpure,
    fun _ _ _ _ ins _ hinv hdn hblk hb hins hidx hmk =>
      marker_leaf (ins := ins) hinv hdn hblk hb hins hidx
        (match ins, hmk with
         | .Line _, _ | .HeapCheck _, _ | .RedsCheck _, _ => trivial) hcode_ext,
    hjump, htake, hstep_smf⟩

end BeamcProofs.CertCheck.SmfBranchClose

-- ===== SmfRowsBridge.lean =====
/-!
# Bridging `SsaSym.Ext.RowsAt` to `SmfBranchClose` / `SmfJustifyBridge` code obligations

Derives:
- `hcode_ext_of_rowsAt`: `instrExt` lowering for every instruction in `f.blocks`.
- `hterm_jump_of_rowsAt`: `termBlockExt` lowering for every `.Jump` terminator in `f.blocks`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SmfRowsBridge

open BeamcCore.Opt.ssa (SsaFunction SsaBlock ValId SsaInstr BlockId)
open BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
  (blockPc instrExt resumeAt edge termBlockExt termExt term blockExt_rows ExtCtx Link)
open BeamcProofs.SsaSym.Ext (RowsAt)

/-- Derives `instrExt` lowering (with `resumeAt`) for every instruction in `f.blocks` from `RowsAt`. -/
theorem hcode_ext_of_rowsAt
    {names : ExtCtx} {code : Program} {m : Nat}
    {f : SsaFunction} {base : Nat} {entry : List ValId} {link : Link}
    (hrows : ∀ b, b < f.blocks.val.length → RowsAt names code m f base entry link b) :
    ∀ (blk0 idx0 : Nat) (b0 : SsaBlock) (ins0 : SsaInstr),
      f.blocks.val[blk0]? = some b0 → b0.instrs.val[idx0]? = some ins0 →
      ∃ row, instrExt names f base entry ins0 link (resumeAt f base entry b0 idx0) = some row ∧
        (code.blocks m)[blockPc f base blk0 + idx0]? = some row := by
  intro blk0 idx0 b0 ins0 hb0 hins0
  have hlt : blk0 < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb0).1
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := hrows blk0 hlt
  obtain rfl : b0 = blk := Option.some.inj (hb0.symm.trans hb')
  obtain ⟨-, fwd, -⟩ := blockExt_rows hbe
  obtain ⟨row, hrw, hlow⟩ := fwd idx0 ins0 hins0
  exact ⟨row, hlow, hcode idx0 row hrw⟩

/-- Derives the `hterm` obligation of `SmfJustifyBridge.htake_of_justifies_ok` from `RowsAt`. -/
theorem hterm_jump_of_rowsAt
    {names : ExtCtx} {code : Program} {m : Nat}
    {f : SsaFunction} {base : Nat} {entry : List ValId} {link : Link}
    (hrows : ∀ b, b < f.blocks.val.length → RowsAt names code m f base entry link b) :
    ∀ (blk0 : Nat) (b0 : SsaBlock) (target : BlockId) (args : alloc.vec.Vec ValId),
      f.blocks.val[blk0]? = some b0 → b0.term = .Jump target args →
      ∃ e, edge f base entry target args.val = some e ∧
        (code.blocks m)[blockPc f base blk0 + b0.instrs.val.length]? =
          some (.control (.condBr (.constant (.bool true)) e e)) := by
  intro blk0 b0 target args hb0 hterm
  have hlt : blk0 < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb0).1
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := hrows blk0 hlt
  obtain rfl : b0 = blk := Option.some.inj (hb0.symm.trans hb')
  obtain ⟨hrl, -, back⟩ := blockExt_rows hbe
  obtain ⟨row, hrw⟩ : ∃ row, rws[b0.instrs.val.length]? = some row :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have htb : termBlockExt f base entry b0.term link
      (blockPc f base blk0 + b0.instrs.val.length) = some row := by
    rcases back b0.instrs.val.length row hrw with ⟨i, hi, -⟩ | ⟨-, htb⟩
    · simp at hi
    · exact htb
  rw [hterm] at htb
  simp only [termBlockExt, termExt, term, Option.bind_eq_bind] at htb
  cases he : edge f base entry target args.val with
  | none => simp [he] at htb
  | some e =>
    simp [he] at htb
    subst htb
    exact ⟨e, rfl, hcode b0.instrs.val.length _ hrw⟩

/-- For marker instructions (`.Line`, `.HeapCheck`, `.RedsCheck`), `instrExt` ignores `resumeAt`,
so `RowsAt` yields the `none`-resume lowering directly. -/
theorem instrExt_marker_none
    {names : ExtCtx} {f : SsaFunction} {base : Nat} {entry : List ValId}
    {ins0 : SsaInstr} {link : Link} {r : Option BeamcProofs.Spec.FullSsa.Edge}
    (hmk : (∃ l, ins0 = .Line l) ∨ (∃ w, ins0 = .HeapCheck w) ∨ (∃ c, ins0 = .RedsCheck c)) :
    instrExt names f base entry ins0 link r = instrExt names f base entry ins0 link none := by
  rcases hmk with ⟨l, rfl⟩ | ⟨w, rfl⟩ | ⟨c, rfl⟩ <;> rfl

/-- Discharges `SmfDenoteAt` across a marker instruction directly from `RowsAt` (no `none` mismatch). -/
theorem marker_leaf_of_rowsAt
    {World : Type} {runtime : BeamcProofs.Spec.Runtime World} {p : Program} {m : Nat}
    {names : ExtCtx} {f : SsaFunction} {base : Nat} {entry : List ValId} {link : Link}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {E : BeamcProofs.SsaSym.Env} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {sm : BeamcCore.CertCheck.certcheck_mach.path_check.SmfCur}
    {blk : Std.U32} {b : SsaBlock} {ins : SsaInstr} {idx' : Std.Usize}
    (hrows : ∀ b0, b0 < f.blocks.val.length → RowsAt names p m f base entry link b0)
    (h : BeamcProofs.CertCheck.SmfExecAdvance.SmfDenoteAt runtime p m f base entry pc E ar sm)
    (hdn : sm.done = false)
    (hblk : pc.f_blocks.val[sm.bi.val]? = some blk)
    (hb : f.blocks.val[blk.val]? = some b)
    (hins : b.instrs.val[sm.idx.val]? = some ins)
    (hidx : idx'.val = sm.idx.val + 1)
    (hmk : match ins with | .Line _ | .HeapCheck _ | .RedsCheck _ => True | _ => False) :
    BeamcProofs.CertCheck.SmfExecAdvance.SmfDenoteAt runtime p m f base entry pc E ar { sm with idx := idx' } := by
  refine BeamcProofs.CertCheck.SmfDenoteOps.marker_step_denote h hdn hidx ?_
  intro blk1 b1 σ hb1 hb2 hm hpc _
  have hblk_eq : blk1 = blk := Option.some.inj (hb1.symm.trans hblk)
  subst blk1
  have hb_eq : b1 = b := Option.some.inj (hb2.symm.trans hb)
  subst b1
  obtain ⟨row, hlow, hrow⟩ := hcode_ext_of_rowsAt hrows blk.val sm.idx.val b ins hb hins
  have hm_or : (∃ l, ins = .Line l) ∨ (∃ w, ins = .HeapCheck w) ∨ (∃ c, ins = .RedsCheck c) := by
    cases ins <;> simp_all
  rw [instrExt_marker_none hm_or] at hlow
  obtain ⟨tr, σ', hexec, -, hregs, hpc', hm', -⟩ :=
    BeamcProofs.SsaSym.Ext.marker_rows runtime p σ hm_or hlow
  refine ⟨tr, σ', ?_, hm'.trans hm, by omega, hregs⟩
  unfold BeamcProofs.Spec.FullSsa.step
  rw [hm, hpc, hrow]
  exact hexec

end BeamcProofs.CertCheck.SmfRowsBridge
