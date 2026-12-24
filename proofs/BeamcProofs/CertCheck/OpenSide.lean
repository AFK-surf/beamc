import BeamcProofs.CertCheck.BarrierInArena
import BeamcProofs.CertCheck.NoNewValue

/-!
# What an event leaves for SRC-MOVE and OPEN-SIDE, from the walk alone (LV)

* `gc_event_kind`: a `Gc` event is a collection step's or `B_BIFCMP`'s.
* `openPrem_gc`: `OpenPrem` after a `Gc` event (`StayPrem.op`), from the machine's two parts, `ctxAddr` and `tgt`.
* `callPrem_of`: `CallPrem` at a paired barrier from `CallTgt`: its `OpenPrem`, `InArena` and the two `NoNewVal` are the
  walk's own.

Named premise: `swf` (the writes of a `B_BIFCMP` step are well formed in the walk's arena: `BifCmpSwf.segWF_bifcmp`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CallMove

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.ArmsReach
open BeamcProofs.CertCheck.CutEndLabel
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.RouteB.Checker.WalkStateAt
open BeamcProofs.CertCheck.Walk (Facts InArena)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations)
open BeamcProofs.Spec FullMachine

variable {World : Type}

set_option maxHeartbeats 3000000 in
/-- **A `Gc` event is a collection step's or a `B_BIFCMP`'s.** -/
theorem gc_event_kind {s : opt_verify.seg.Segment} {choices : Slice Std.U32} {y : WState}
    {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st' : certcheck_mach.MState} {cur' : certcheck_mach.Cursor} {k}
    (h : Iter s choices y (ar', st', cur', .Gc k, false)) :
    ∃ stp, s.steps.val[y.2.2.1.step.val]? = some stp ∧ ((∃ sp ro ke rm, stp.kind = .Gc sp ro ke rm) ∨
      ∃ imm args ro, stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro) := by
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running h
  obtain ⟨ar, st, cur, ev, run⟩ := y
  simp only at hr
  subst hr
  unfold Iter at h
  simp only at h ⊢
  -- an iteration that goes on, or stops with another event, is not this one
  have no : ∀ {z : WState} {G : Prop},
      (ok (cont z) : Result (ControlFlow WState (certcheck_mach.Ev × BeamcCore.Opt.ssa_sym.sym.Arena ×
        certcheck_mach.MState × certcheck_mach.Cursor))) = ok (cont (ar', st', cur', .Gc k, false)) →
      (z.2.2.2.1 ≠ .Gc k ∨ z.2.2.2.2 = true) → G := by
    intro z G e hz
    cases Result.ok_injective e
    rcases hz with hz | hz
    · exact absurd rfl hz
    · cases hz
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte] at h
  split at h
  · exact no h (.inl (by simp))
  peel_bind h as i with hi
  split at h
  · exact no h (.inl (by simp))
  peel_bind h as i2 with hi2
  peel_bind h as stp with hstp
  have hs := step_at hi2 hstp
  split at h
  · -- `Float`
    rename_i hk
    split at h
    · peel_bind h
      split at h
      · exact no h (.inl (by simp))
      peel_bind h
      peel_bind h
      split at h
      · exact no h (.inl (by simp))
      peel_bind h
      peel_bind h
      peel_bind h
      peel_bind h as ⟨p, ar1, st1⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      split at h
      · exact no h (.inl (by simp))
      split at h
      · exact no h (.inl (by simp))
      peel_bind h as ⟨b, ar2, st2⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      split at h
      · exact no h (.inl (by simp))
      · exact no h (.inl (by simp))
    · peel_bind h as ⟨b, ar1, st1⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      split at h
      · exact no h (.inr rfl)
      · exact no h (.inl (by simp))
  · -- `Stutter`
    rename_i hk
    peel_bind h as ⟨b, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h
    · exact no h (.inr rfl)
    · exact no h (.inl (by simp))
  · -- `Barrier`
    rename_i op imm args roots hk
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · rename_i hop
      exact ⟨stp, hs, .inr ⟨imm, args, roots, by rw [hk, hop]⟩⟩
    · peel_bind h as ⟨a, ar1, st1⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      peel_bind h
      split at h
      · exact no h (.inl (by simp))
      peel_bind h
      split at h
      · exact no h (.inl (by simp))
      peel_bind h
      exact no h (.inl (by simp))
  · -- `Gc`
    rename_i hk
    exact ⟨stp, hs, .inl ⟨_, _, _, _, hk⟩⟩
  · -- `Branch`
    rename_i hk
    peel_bind h
    split at h
    · exact no h (.inl (by simp))
    peel_bind h
    peel_bind h
    split at h
    · exact no h (.inl (by simp))
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h as ⟨c, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h
    · exact no h (.inl (by simp))
    peel_bind h as ⟨ar2, st2⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h <;> exact no h (.inl (by simp))
  · -- `Join`
    rename_i hk
    peel_bind h as ⟨b, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h
    · exact no h (.inr rfl)
    · exact no h (.inl (by simp))
  · -- `End`
    rename_i hk
    peel_bind h as o
    split at h
    · exact no h (.inl (by simp))
    peel_bind h as ⟨o1, ar1, st1⟩
    change (match o1 with | none => _ | some r => _) = _ at h
    split at h
    · exact no h (.inl (by simp))
    peel_bind h
    split at h
    · exact no h (.inl (by simp))
    · exact no h (.inl (by simp))

/-- **`OpenPrem` after a `Gc` event** of an accepted path. -/
theorem openPrem_gc (R : Reads) (gcG : GcGrows) {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {c : Nat} {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls} {σs : State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {w0 : Std.U64} {i : Nat} {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    {s : opt_verify.seg.Segment} {choices : Slice Std.U32} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P} {k}
    (hi : Iter s choices y (ar, st, cur, .Gc k, false))
    (hte : certcheck_mach.path_check.tgt_event ar s st psT cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa2 : Facts ar2)
    (swf : ∀ stp imm args ro, s.steps.val[y.2.2.1.step.val]? = some stp →
      stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro →
      BeamcProofs.CertCheck.Walk.SegWF (wArena y.1) (alloc.vec.Vec.deref stp.writes))
    (ctx : σt'.proc.ctxAddr = σt.proc.ctxAddr) (tpc : TgtPc X W pin ci σt' (restart ar2 st2 cur2)) :
    OpenPrem X W pin ci σt σt' (restart ar2 st2 cur2) ps' := by
  obtain ⟨_, _, _, coh, -, -, -, ⟨pf, al⟩, -⟩ := hb
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have fa : Facts ar := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2))
    (tgt_event_grow (barGrows gcG) hte) fa2
  have fy : Facts y.1 := BeamcProofs.CertCheck.Walk.facts_back' (a := (y.1, y.2.1)) (b := (ar, st))
    (iter_grow hi (good_of_event hte)) fa
  refine ⟨?_, BeamcProofs.CertCheck.PendBarrier.alive_event R gcG ht hi hte fa2.2.2.1 al, ctx, tpc⟩
  obtain ⟨stp, hstp, ⟨sp, ro, ke, rm, hk⟩ | ⟨imm, args, ro, hk⟩⟩ := gc_event_kind hi
  · obtain ⟨arH, hom⟩ := BeamcProofs.CertCheck.StartGrows.homesInv_tgtAt' R gcG ht (.inl hr)
    obtain ⟨rv, -⟩ := BeamcProofs.CertCheck.PendBarrier.res_at gcG R ht hr fy.2.2.1
    exact (pend_gc_step R hi hte hstp hk fa coh.1 hom pf fun x hx => by
      obtain ⟨e, he, -, v, hv, rfl⟩ := hx
      exact rv e he v hv).2
  · exact pend_bifcmp_step R gcG hi hte hstp hk coh.1 (swf stp _ _ _ hstp hk) pf

/-- **What the machine and the source's walk owe one path at a paired barrier** (`CallPrem` less what the target's walk
gives by itself). -/
structure CallTgt (X : CutCtx World) (entryCsr : Nat → BitVec 64) (pin : EntryPin) (c : Nat)
    (cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) (W : SegCalls)
    (σs : State World) (σt σt' : BeamcProofs.Sim.MachEv.State World) (pi ci : Std.Usize)
    (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64) (s : opt_verify.seg.Segment)
    (y : WState) (psT ps' : certcheck_mach.path_check.P) (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
    (st : certcheck_mach.MState) (cur : certcheck_mach.Cursor) (step : Std.U32)
    (ar2 : BeamcCore.Opt.ssa_sym.sym.Arena) (st2 : certcheck_mach.MState) (cur2 : certcheck_mach.Cursor) : Prop where
  ctxAddr : σt'.proc.ctxAddr = σt.proc.ctxAddr
  pc : TgtPc X W pin ci σt' (restart ar2 st2 cur2)
  tgt : BarTgt (ValOf X c σs (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) pi ci ar0 w0 (pw pi ar0 w0) y psT)
    X entryCsr pin W ci (cm pi ar0 w0) (ma pi ar0 w0) σt σt' s y (restart ar2 st2 cur2) ar st cur step psT ps'
  own : ∀ (hpx : pi.val < X.cert.paths.val.length) sb bu fr (z z' : BState),
    ContStep (blkBody X.f X.cert.paths.val[pi.val] bu fr (alloc.vec.Vec.len sb.instrs)) z z' →
    z'.2.1.next_pair.val = z.2.1.next_pair.val + 1 →
    X.f.blocks.val[bu.val]? = some sb →
    ∀ ins bar, sb.instrs.val[z.2.2.2.1.val]? = some ins → (∀ a b c e, ins ≠ .Send a b c e) →
    z.2.1.bars.val[z.2.1.next_bar.val]? = some bar → ∀ d r, verifierDestinations ins = [d] →
      bar.results.val = [r] → z'.1.nodes.val[r.val]? = some (.Val d)
  fresh : ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 →
    ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
      x' b' sb bu fr (z : BState) arm ts ar' ps1 w' m fn args,
    Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val]
      X.cert.cut.paths.val[pi.val])) (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x' →
    RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z →
    z.2.2.2.1.val = sb.instrs.val.length → sb.term = .TailCallBif m fn args →
    certcheck_mach.path_check.src_term z.1 X.f X.cert.paths.val[pi.val] z.2.1 bu arm z.2.2.1 =
      ok (.Exit ts, ar', ps1, w') → z.2.1.next_pair.val = psT.bars.val.length →
    ∀ bar r, ps'.bars.val[psT.bars.val.length]? = some bar → bar.results.val = [r] →
      ∃ k, ar'.nodes.val[r.val]? = some (.Fresh k)

/-- **`CallPrem` at a paired barrier**, before an accepted path's last step. -/
theorem callPrem_of (R : Reads) (gcG : GcGrows) {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {c : Nat} {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls} {σs : State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {w0 : Std.U64} {tr : List (Nat × Nat)} (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr) {i : Nat}
    (hlt : i + 1 < tr.length) {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa2 : Facts ar2)
    (P : CallTgt X entryCsr pin c cm ma pw W σs σt σt' pi ci ar0 w0 X.segs.val[ci.val] y psT ps' ar st cur step
      ar2 st2 cur2) :
    CallPrem X entryCsr pin c cm ma pw W σs σt σt' pi ci ar0 w0 X.segs.val[ci.val] y psT ps' ar st cur step
      ar2 st2 cur2 := by
  obtain ⟨_, _, _, coh, -, -, -, ⟨pf, al⟩, -⟩ := hb
  obtain ⟨sia, pf2, al2⟩ := BeamcProofs.CertCheck.BarrierInArena.open_barrier' R gcG ht hi hte fa2.2.2.1
    ⟨coh.1, coh.2.1, coh.2.2.1⟩ pf al
  obtain ⟨n1, n2⟩ := BeamcProofs.CertCheck.NoNewValue.event_noNew R hA ct hlt ht hpc hsg hi hte
  exact
    { op := ⟨pf2, al2, P.ctxAddr, P.pc⟩
      sia := sia
      nnv := n1
      nnv2 := n2
      tgt := P.tgt
      own := P.own
      fresh := P.fresh }

end BeamcProofs.CertCheck.CallMove
