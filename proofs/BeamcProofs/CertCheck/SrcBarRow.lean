import BeamcProofs.CertCheck.BarrierReady
import BeamcProofs.CertCheck.BarStepOnce
import BeamcProofs.CertCheck.AliveStep
import BeamcProofs.CertCheck.PairedDisj
import BeamcProofs.CertCheck.PendFreeStart
import BeamcProofs.CertCheck.ExcVn
import BeamcProofs.SsaSym.SrcBarDenote

/-!
# The src side of a paired barrier (EVENT-STEP; LV)

`srcPart_barrier_row`: the source is at the row the target's barrier is paired with (`barrier_ready`); when
the call has returned (`SrcRet`: the value on the row's destination, the machine at the next row), the src
side of the walk's invariant (`SrcPart`) holds at the next row, for the record after the barrier. The
row's destination is bound to the barrier's result, the leaf of that very value, which
has meant the returned value since the path's start (`tgt_bar_pend`, `PendVal`), so the valuation does not change
(`evn`).

A `GetException` lands with three results (`ExcLand`, `ExcRet`), each bound to its own leaf the same way; the raw stack
trace's is the tuple in memory, not the source's value (`SameVal`).

Named premise besides `barrier_ready`'s: `ret` (`SrcRet`, from the call's contract: `ResumeOk`, or the runtime row's
result; or `ExcRet`). That the row binds its own destination's leaf (SRC-ROW-AT-DST) is the row's check (`SrcRowBarrier.BarBinds`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.CertCheck.WalkRecord
open BeamcProofs.CertCheck.AliveStep (barrier_alive)
open BeamcProofs.CertCheck.PendPin (Pend PendVal Rets ValAt)
open BeamcProofs.CertCheck.ArmsReach (ArmRun)
open BeamcProofs.CertCheck.BarStepOnce (SegFwd barStep_once)
open BeamcProofs.RouteB.Checker.MachInv (wArena)
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)
open BeamcProofs.SsaSym (Env denote laneOf valType valTypeCode EnvTyped NONE)
open BeamcProofs.SsaSym.Ext (absArena absNode EnvDenote envOf Log)
open BeamcProofs.SsaSym.Ext (iteB_f iteB_t iteP_f iteP_t)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot blockPc)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations)
open BeamcProofs.Spec FullMachine

variable {World : Type}

theorem vidx_get {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  have e : v[i.val]? = v.val[i.val]? := rfl
  rw [e, List.getElem?_eq_getElem h]

/-- **A consumed pair**: its barrier, the results handed over, and the environment kept. -/
theorem pair_barrier_shape {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps1 : certcheck_mach.path_check.P} {key} {w w1 : Std.U64} {r : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.pair_barrier ar f px ps key w = ok (some r, ar1, ps1, w1)) :
    ∃ bar, ps.bars.val[ps.next_bar.val]? = some bar ∧ r = bar.results ∧ envOf ps1 = envOf ps ∧
      ps1.readable = ps.readable ∧ ps1.decided = ps.decided := by
  unfold certcheck_mach.path_check.pair_barrier at h
  have bad : ∀ {a a' : BeamcCore.Opt.ssa_sym.sym.Arena} {q q' : certcheck_mach.path_check.P} {d d' : Std.U64},
      ok (none, a, q, d) ≠ ok (some r, a', q', d') := fun e => by have e' := Result.ok_injective e; simp at e'
  by_cases c1 : ps.next_pair >= alloc.vec.Vec.len px.pairs
  · exact absurd (iteP_t c1 h) bad
  replace h := iteP_f c1 h
  by_cases c2 : ps.next_bar >= alloc.vec.Vec.len ps.bars
  · exact absurd (iteP_t c2 h) bad
  replace h := iteP_f c2 h
  obtain ⟨⟨ts, ss⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨bar, h2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases c3 : (ts != bar.step)
  case true => exact absurd (iteB_t c3 h) bad
  replace h := iteB_f c3 h
  cases c4 : (ss != ps.step)
  case true => exact absurd (iteB_t c4 h) bad
  replace h := iteB_f c4 h
  rcases key with ⟨i2, v, v1⟩
  cases c5 : (bar.op != i2)
  case true => exact absurd (iteB_t c5 h) bad
  replace h := iteB_f c5 h
  obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases c6 : b
  case true => exact absurd (iteB_t c6 h) bad
  replace h := iteB_f c6 h
  obtain ⟨sa, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨al, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases c7 : (alloc.vec.Vec.len bar.args != al)
  case true => exact absurd (iteB_t c7 h) bad
  replace h := iteB_f c7 h
  obtain ⟨⟨b1, ar1', w1'⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases c8 : b1
  · exact absurd (iteB_f c8 h) bad
  replace h := iteB_t c8 h
  obtain ⟨res, hres, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i5, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i6, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hr, -, rfl, -⟩ : some res = some r ∧ ar1' = ar1 ∧ _ = ps1 ∧ w1' = w1 := by
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2⟩
  obtain ⟨l2, e2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h2
  rw [BeamcProofs.SsaSym.Ext.clone_u32] at hres
  refine ⟨bar, by rw [List.getElem?_eq_getElem l2, ← e2], ?_, rfl, rfl, rfl⟩
  rw [← Option.some.inj hr, ← Result.ok_injective hres]

/-! ## The target's record -/

theorem bars_grow (R : BeamcProofs.SsaSym.W.Reads) {s : opt_verify.seg.Segment} {ch : Slice Std.U32}
    {a b : RState} (h : Relation.ReflTransGen (MStep s ch) a b) :
    ∃ C, b.2.bars.val = a.2.bars.val ++ C := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | tail _ hs ih =>
    obtain ⟨C, hC⟩ := ih
    cases hs with
    | iter _ => exact ⟨C, hC⟩
    | event ht =>
      cases tgt_event_rec R ht with
      | same _ _ _ e => exact ⟨C, by rw [e]; exact hC⟩
      | lit _ _ _ _ _ _ _ _ _ e _ => exact ⟨C, by simp only at hC ⊢; rw [e]; exact hC⟩
      | gc _ _ _ _ _ _ _ _ e _ _ => exact ⟨C, by simp only at hC ⊢; rw [e]; exact hC⟩
      | barrier res L prev nw _ _ _ _ e _ _ _ =>
        exact ⟨C ++ [_], by simp only at hC ⊢; rw [e, hC, List.append_assoc]⟩

set_option maxHeartbeats 1000000 in
/-- **A barrier's result that is a value's leaf is pending until the walk passes the barrier**: for the
barrier the walk of `TgtAt` stops at, in any arena past the one the src walk starts from. The event passes it:
it is not pending after it (one pairing entry has it, `paired_results_disj`). A new result is
`Fresh`; the others are the paired values of the barrier's `bar_res` entry. -/
theorem tgt_bar_pend (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows) {X : CutCtx World}
    {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) (sf : SegFwd X.segs.val[ci.val])
    {tr : List (Nat × Nat)} (ct : PathTrace X pi ci tr)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (no2 : ar2.overflow = false) (pre2 : ar2.nodes.val <+: arS0.nodes.val) :
    ps'.bars.val.length = psT.bars.val.length + 1 ∧
    ∃ res : alloc.vec.Vec Std.U32, psS0.bars.val[psT.bars.val.length]? =
        some { step, op, imm, args, results := res, epoch := st.epoch } ∧
      ps'.bars.val[psT.bars.val.length]? =
        some { step, op, imm, args, results := res, epoch := st.epoch } ∧
      ∀ t ∈ res.val, ∀ {aS : BeamcCore.Opt.ssa_sym.sym.Arena}, arS0.nodes.val <+: aS.nodes.val →
        ∀ v, aS.nodes.val[t.val]? = some (.Val v) →
          Pend psT t.val ∧ ¬ Pend ps' t.val ∧ ValAt ar t.val v.val := by
  obtain ⟨vals, ar1, res, nw, prev, hv, l1, g1, -, -, -, hb1⟩ := barrier_alive gcG.2 hte
  -- the src walk's record has this very barrier
  obtain ⟨_, _, arE, stE, curE, stp, e, psE, run, hlog, -, -, -⟩ := tgt_rest R ht (iter_running hi) hs
  have hz : Relation.ReflTransGen (MStep X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)) (y, psT)
      ((ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true), ps') :=
    (Relation.ReflTransGen.single (.iter hi)).tail (.event hte)
  obtain ⟨C, hC⟩ := bars_grow R (rtg_rest hz run end_stuck)
  simp only at hC
  have hbar : psS0.bars.val[psT.bars.val.length]? =
      some { step, op, imm, args, results := res, epoch := st.epoch } := by
    rw [show psS0.bars = psE.bars from congrArg (·.1) hlog, hC, hb1, List.append_assoc,
      List.getElem?_append_right le_rfl]
    simp
  refine ⟨by rw [hb1]; simp, res, hbar, by rw [hb1]; simp, fun t htr aS preS v hnode => ?_⟩
  have no1 : ar1.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g1 no2
  rcases l1.2.2.2 t htr with hin | hnew
  · rcases hv with h0 | ⟨e, he, hes, rfl⟩
    · rw [h0] at hin; cases hin
    · unfold TgtAt at ht
      obtain ⟨_, _, _, w1, ar3, st0', stM', env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, -, -, hpr, -, hsm, -, -, hasp, hw⟩ := ht
      obtain ⟨p4s, o4s, -, ⟨ws0, hps0⟩⟩ := apply_src_projs_fields hasp
      obtain ⟨_, _, crun⟩ := ct
      have c0 : CurRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
          { step := 0#u32, choice := 0#u32 } tr := by
        unfold CurRun
        simpa [BeamcProofs.Ssa.deref_val] using crun
      have no4 : ar4.overflow = false :=
        BeamcProofs.CertCheck.LiveWalk.ovf_of_grows
          (BeamcProofs.CertCheck.LiveWalk.grows_trans ⟨p4s, o4s⟩
            (walkRun_grow R gcG (barGrows gcG) ((hw.iter hi).event hte) (.inl rfl))) no2
      refine ⟨⟨e, he, fun b hb hbs => barStep_once sf (WalkRun.iter hw hi) rfl c0 (by rw [hps0]; rfl) b hb (hbs.trans hes),
        t, hin, rfl⟩, ?_, ?_⟩
      · rintro ⟨e', he', hn, u, hu, hut⟩
        obtain rfl : u = t := UScalar.eq_of_val_eq hut
        rw [BeamcProofs.CertCheck.ResVal.tgtEvent_barRes hte] at he'
        have hbr := BeamcProofs.CertCheck.ResVal.walkRun_barRes hw
        obtain rfl := BeamcProofs.CertCheck.PairedVal.paired_results_disj hpr no4
          e (by rw [hbr, hps0] at he; exact he)
          e' (by rw [hbr, hps0] at he'; exact he') u hin hu
        exact hn _ (by rw [hb1]; exact List.mem_append_right _ (List.mem_singleton_self _)) hes.symm
      · have hval := BeamcProofs.CertCheck.ResVal.resVal_run R gcG (WalkRun.iter hw hi)
          (.inr fun _ h => by cases h)
          (fun e he u hu => by
            rcases BeamcProofs.CertCheck.PendFreeStart.resVal_start
              (ps := startP env rd lits bf br trs al) rfl hpr no4 e (by rw [hps0] at he; exact he) u hu with
              ⟨k, hk⟩ | ⟨j, hj⟩
            · exact .inl ⟨k, BeamcProofs.CertCheck.AddSound.prefix_getElem? p4s hk⟩
            · exact .inr ⟨j, BeamcProofs.CertCheck.AddSound.prefix_getElem? p4s hj⟩)
          e he t hin
        rcases hval with ⟨k, hk⟩ | ⟨j, hj⟩
        · have hk' := BeamcProofs.CertCheck.AddSound.prefix_getElem?
            (((l1.1.trans g1.1).trans pre2).trans preS) hk
          rw [hnode] at hk'
          simp only [Option.some.injEq, BeamcCore.Opt.ssa_sym.sym.Node.Val.injEq] at hk'
          exact ⟨k, hk, by rw [hk']⟩
        · have hj' := BeamcProofs.CertCheck.AddSound.prefix_getElem?
            (((l1.1.trans g1.1).trans pre2).trans preS) hj
          rw [hnode] at hj'
          cases hj'
  · exfalso
    obtain ⟨lo, hi'⟩ := hnew no1
    have h1 : ar1.nodes.val[t.val]? = some ar1.nodes.val[t.val] := List.getElem?_eq_getElem hi'
    obtain ⟨k, hk⟩ := l1.2.2.1 no1 _ _ lo h1
    rw [hk] at h1
    rw [BeamcProofs.CertCheck.AddSound.prefix_getElem? (g1.1.trans (pre2.trans preS)) h1] at hnode
    simp at hnode

/-! ## The src walk's position -/

variable {X : CutCtx World} {pi : Std.Usize} {b0 : Nat}

/-- A row the walk has reached is a row boundary of it. -/
theorem srcRows_row {hpc : pi.val < X.cert.cut.paths.val.length} {hpx : pi.val < X.cert.paths.val.length}
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    {x' : WSt} {b' : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {bu : Std.Usize} {fr : Std.U32} {z : BState}
    (h1 : Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val])) (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x')
    (h2 : RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z) :
    SrcRows X pi b0 arS0 psS0 wS0 b' z.2.2.2.1.val z.1 z.2.1 := by
  obtain ⟨a, p, w, o, bi, g⟩ := x'
  obtain ⟨a1, p1, ww, k, l⟩ := z
  obtain ⟨hg, hblk, hbu, hsb, ⟨arm, harm, hfr⟩, hrows, hl⟩ := h2
  simp only at hg hl
  subst hg hl
  exact ⟨hpc, hpx, .inr ⟨a, p, w, o, bi, h1, hblk, .inr ⟨ww, k, sb, arm, fr, bu, hbu, hsb, harm, hfr, hrows, rfl⟩⟩⟩

/-- So it is a sync point. -/
theorem srcSync_row {hpc : pi.val < X.cert.cut.paths.val.length} {hpx : pi.val < X.cert.paths.val.length}
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    {x' : WSt} {b' : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {bu : Std.Usize} {fr : Std.U32} {z : BState}
    (h1 : Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val])) (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x')
    (h2 : RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z) :
    SrcSync X pi b0 arS0 psS0 wS0 b' z.2.2.2.1.val z.1 z.2.1 :=
  .inl (srcRows_row (hpc := hpc) (hpx := hpx) h1 h2)

/-- **How the source lands after the call of row `ins`** (CALLPOST's src half): at the next row, with the
returned value on the row's destination (that the prophecy names it is `RetWord.pwVal_at`). -/
structure SrcRet (runtime : Runtime World) (code : FullSsa.Program) (entry : List BeamcCore.Opt.ssa.ValId)
    (ins : BeamcCore.Opt.ssa.SsaInstr) (σ σ' : State World) : Prop where
  md : σ'.currentModule = σ.currentModule
  pc : σ'.frame.point.pc = σ.frame.point.pc + 1
  none' : verifierDestinations ins = [] → σ'.frame.regs = σ.frame.regs
  val : ∀ d, verifierDestinations ins = [d] → ∃ v, σ'.frame.regs = σ.frame.regs.write (slot entry d) v
  safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) σ'
  /-- `GetException` has three results, and lands on its own. -/
  one : ∀ d a x, ins ≠ .Prim d .GetException a x
  /-- `MapGetElements` has multiple results, and lands on its own. -/
  noMap : ∀ d a x, ins ≠ .Prim d .MapGetElements a x

/-- **`y`, what a word of memory represents, is the source's value `v` of `d`**: the same, or for a raw stack trace the
tuple that `v` is in memory (EXC-RAW). -/
def SameVal (X : CutCtx World) (d : BeamcCore.Opt.ssa.ValId) (y v : FullVal) : Prop :=
  (¬ BeamcProofs.SsaSym.Ext.RawId X.f d → y = v) ∧
    (BeamcProofs.SsaSym.Ext.RawId X.f d → BeamcProofs.SsaSym.Ext.RawView X.rawMark (some y) (some v))

/-- **How the source lands after a `GetException`**: at the next row, with `vs` in the row's destinations. -/
structure ExcLand (X : CutCtx World) (ins : BeamcCore.Opt.ssa.SsaInstr) (σ σ' : State World) (vs : List FullVal) :
    Prop where
  exc : ∃ d op a x, ins = .Prim d op a x ∧ (op = .MapGetElements → x = none)
  md : σ'.currentModule = σ.currentModule
  pc : σ'.frame.point.pc = σ.frame.point.pc + 1
  safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ'
  len : (verifierDestinations ins).length = vs.length
  regs : σ'.frame.regs = BeamcProofs.SsaSym.Ext.writesOf X.entry (verifierDestinations ins) vs σ.frame.regs

/-- **A paired `GetException` returned**: the source lands, and for each result of the barrier the prophecy names its
destination's value (PW-VAL). -/
def ExcRet (X : CutCtx World) (psT ps' : certcheck_mach.path_check.P) (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (pw : Rets)
    (ins : BeamcCore.Opt.ssa.SsaInstr) (σ σ' : State World) : Prop :=
  ∃ vs, ExcLand X ins σ σ' vs ∧ ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ (j : Nat) d r v,
    (verifierDestinations ins)[j]? = some d → bar.results.val[j]? = some r → vs[j]? = some v → Pend psT r.val →
    ¬ Pend ps' r.val → ValAt ar r.val d.val → ∃ y, pw.val d.val = some y ∧ SameVal X d y v

/-- `Ok` at a barrier's row covers the barrier's epoch. -/
theorem epochOk_at {S : Nat → Prop} {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env}
    {a : BeamcCore.Opt.ssa_sym.sym.Arena} {q : certcheck_mach.path_check.P} (h : Ok S f V a q)
    {bar : certcheck_mach.path_check.Bar} (hb : q.bars.val[q.next_bar.val]? = some bar)
    {s0 lit : Std.U32} {pol : Bool} {ep : Std.U32}
    (hl : certcheck_mach.path_check.lit_ep_of q s0 = ok (some (lit, pol, ep)))
    (le : ep.val ≤ bar.epoch.val) : EpochOk S f V a q ep := by
  refine h.2.2.2.2 s0 lit pol ep hl ?_
  obtain ⟨lt, he⟩ := List.getElem?_eq_some_iff.mp hb
  unfold certcheck_mach.path_check.before_next_bar
  dsimp only
  have hn : ¬ q.next_bar >= alloc.vec.Vec.len q.bars := by
    intro h
    have h' : q.bars.val.length ≤ q.next_bar.val := h
    omega
  rw [ite_eq_right hn, vidx_get _ _ lt, he]
  simp only [Std.bind_ok]
  congr 1
  simpa using le

/-- **A pair is of its barrier's operation.** -/
theorem pair_bar_op {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps1 : certcheck_mach.path_check.P} {key} {w w1 : Std.U64} {r : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.pair_barrier ar f px ps key w = ok (some r, ar1, ps1, w1)) :
    ∃ bar, ps.bars.val[ps.next_bar.val]? = some bar ∧ bar.op = key.1 := by
  unfold certcheck_mach.path_check.pair_barrier at h
  have bad : ∀ {a a' : BeamcCore.Opt.ssa_sym.sym.Arena} {q q' : certcheck_mach.path_check.P} {d d' : Std.U64},
      ok (none, a, q, d) ≠ ok (some r, a', q', d') := fun e => by have e' := Result.ok_injective e; simp at e'
  by_cases c1 : ps.next_pair >= alloc.vec.Vec.len px.pairs
  · exact absurd (iteP_t c1 h) bad
  replace h := iteP_f c1 h
  by_cases c2 : ps.next_bar >= alloc.vec.Vec.len ps.bars
  · exact absurd (iteP_t c2 h) bad
  replace h := iteP_f c2 h
  obtain ⟨⟨ts, ss⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨bar, h2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases c3 : (ts != bar.step)
  case true => exact absurd (iteB_t c3 h) bad
  replace h := iteB_f c3 h
  cases c4 : (ss != ps.step)
  case true => exact absurd (iteB_t c4 h) bad
  replace h := iteB_f c4 h
  rcases key with ⟨i2, v, v1⟩
  cases c5 : (bar.op != i2)
  case true => exact absurd (iteB_t c5 h) bad
  obtain ⟨blt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h2
  exact ⟨_, List.getElem?_eq_getElem blt, by simpa using c5⟩

/-- An `Add` / `Sub` / `Mul`'s key is an arithmetic barrier's. -/
theorem key_arith {ins : BeamcCore.Opt.ssa.SsaInstr} {key}
    (h : certcheck_mach.path_check.barrier_key ins = ok (some key))
    (na : ¬ BeamcProofs.CertCheck.BarrierRow.IsArith key.1)
    (nm : key.1 ≠ mach_verify.segprod.B_MUL) : BeamcProofs.SsaSym.Ext.addSub ins = false := by
  cases ins
  case Add d l r o =>
    exfalso
    unfold certcheck_mach.path_check.barrier_key at h
    obtain ⟨v, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain rfl := Option.some.inj (Result.ok_injective h)
    refine na (.inl ?_)
    show certcheck_mach.path_check.B_ADD = _
    unfold certcheck_mach.path_check.B_ADD mach_verify.segprod.B_ADD
    rfl
  case Sub d l r o =>
    exfalso
    unfold certcheck_mach.path_check.barrier_key at h
    obtain ⟨v, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain rfl := Option.some.inj (Result.ok_injective h)
    refine na (.inr ?_)
    show certcheck_mach.path_check.B_SUB = _
    unfold certcheck_mach.path_check.B_SUB mach_verify.segprod.B_SUB
    rfl
  case Mul d l r o =>
    exfalso
    unfold certcheck_mach.path_check.barrier_key at h
    obtain ⟨v, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain rfl := Option.some.inj (Result.ok_injective h)
    refine nm ?_
    show certcheck_mach.path_check.B_MUL = _
    unfold certcheck_mach.path_check.B_MUL mach_verify.segprod.B_MUL
    rfl
  all_goals rfl

/-- **The row that pairs a barrier is no `Add` / `Sub` / `Mul`** (`LinkOk.noArith`). -/
theorem pair_notArith {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps1 : certcheck_mach.path_check.P} {key} {w w1 : Std.U64}
    {r : alloc.vec.Vec Std.U32} (h : certcheck_mach.path_check.pair_barrier ar f px ps key w = ok (some r, ar1, ps1, w1))
    {ins : BeamcCore.Opt.ssa.SsaInstr} (hkey : certcheck_mach.path_check.barrier_key ins = ok (some key))
    {bar} (hb : ps.bars.val[ps.next_bar.val]? = some bar)
    (na : ¬ BeamcProofs.CertCheck.BarrierRow.IsArith bar.op)
    (nm : bar.op ≠ mach_verify.segprod.B_MUL) : BeamcProofs.SsaSym.Ext.addSub ins = false := by
  obtain ⟨bar', hb', e⟩ := pair_bar_op h
  rw [hb] at hb'
  cases hb'
  exact key_arith hkey (e ▸ na) (e ▸ nm)

/-- A paired barrier of `IsFunctionArity`: `B_PRIM` with immediate code `2`. -/
def IsFunArity (op : Std.U32) (imm : alloc.vec.Vec Std.U64) : Prop :=
  op = certcheck_mach.path_check.B_PRIM ∧ ∃ h0 : 0 < imm.val.length, UScalar.cast .U32 imm.val[0] = 2#u32

/-- A pair is of its barrier's operation and immediate words. -/
theorem pair_bar_op_imm {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps1 : certcheck_mach.path_check.P} {key} {w w1 : Std.U64} {r : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.pair_barrier ar f px ps key w = ok (some r, ar1, ps1, w1)) :
    ∃ bar, ps.bars.val[ps.next_bar.val]? = some bar ∧ bar.op = key.1 ∧ bar.imm.val = key.2.1.val := by
  unfold certcheck_mach.path_check.pair_barrier at h
  have bad : ∀ {a a' : BeamcCore.Opt.ssa_sym.sym.Arena} {q q' : certcheck_mach.path_check.P} {d d' : Std.U64},
      ok (none, a, q, d) ≠ ok (some r, a', q', d') := fun e => by have e' := Result.ok_injective e; simp at e'
  by_cases c1 : ps.next_pair >= alloc.vec.Vec.len px.pairs
  · exact absurd (iteP_t c1 h) bad
  replace h := iteP_f c1 h
  by_cases c2 : ps.next_bar >= alloc.vec.Vec.len ps.bars
  · exact absurd (iteP_t c2 h) bad
  replace h := iteP_f c2 h
  obtain ⟨⟨ts, ss⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨bar, h2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases c3 : (ts != bar.step)
  case true => exact absurd (iteB_t c3 h) bad
  replace h := iteB_f c3 h
  cases c4 : (ss != ps.step)
  case true => exact absurd (iteB_t c4 h) bad
  replace h := iteB_f c4 h
  rcases key with ⟨i2, v, v1⟩
  cases c5 : (bar.op != i2)
  case true => exact absurd (iteB_t c5 h) bad
  replace h := iteB_f c5 h
  obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases c6 : b
  case true => exact absurd (iteB_t c6 h) bad
  replace h := iteB_f c6 h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases c7 : (alloc.vec.Vec.len bar.args != _)
  case true => exact absurd (iteB_t c7 h) bad
  replace h := iteB_f c7 h
  obtain ⟨⟨b1, ar1', w1'⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases c8 : b1
  · exact absurd (iteB_f c8 h) bad
  replace h := iteB_t c8 h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨blt, hbar⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h2
  have heq : bar.imm.val = v.val := by
    subst c6
    simp only [alloc.vec.partial_eq.PartialEqVec.ne] at hb
    split at hb
    · rename_i lengths
      change bar.imm.val.length = v.val.length at lengths
      have hfalse : ∀ {l : List (Std.U64 × Std.U64)},
          List.anyM (fun p : Std.U64 × Std.U64 =>
            liftFun2 core.cmp.impls.PartialEqU64.ne p.1 p.2) l = ok false →
          ∀ p ∈ l, p.1 = p.2 := by
        intro l hl
        induction l with
        | nil => intro _ hp; cases hp
        | cons hd tl ih =>
          simp only [List.anyM] at hl
          obtain ⟨b0, hb0, hl'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hl
          cases b0 with
          | true => simp [pure] at hl'
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hl'
            have hhd : hd.1 = hd.2 := by
              simp only [liftFun2, core.cmp.impls.PartialEqU64.ne, lift] at hb0
              have := Result.ok_injective hb0
              exact UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using this)
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hhd
            · exact ih hl' p hp'
      have pairs := hfalse hb
      apply List.ext_getElem lengths
      intro i left right
      have member : (bar.imm.val[i], v.val[i]) ∈ bar.imm.val.zip v.val := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [List.length_zip]; omega, by simp⟩
      exact pairs _ member
    · simp at hb
  exact ⟨bar, hbar ▸ List.getElem?_eq_getElem blt, by simpa using c5, heq⟩

/-- `encode.prim_key .IsFunctionArity` starts with code `2`. -/
private theorem prim_key_fun_arity_head {key : alloc.vec.Vec Std.U64}
    (h : encode.prim_key .IsFunctionArity = ok (2#u32, key)) :
    ∃ h0 : 0 < key.val.length, UScalar.cast .U32 key.val[0] = 2#u32 := by
  unfold encode.prim_key at h
  obtain ⟨⟨c, payload⟩, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨k0, hk0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨k1, hk1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hi' : i = UScalar.cast .U64 2#u32 := by
    simp only [lift] at hi
    exact (Result.ok_injective hi).symm
  subst hi'
  have hk0' : k0.val = [UScalar.cast .U64 2#u32] := by
    simpa [alloc.vec.Vec.new] using BeamcProofs.CertCheck.SubstMemo.vec_push_ok hk0
  have hpre : k0.val <+: k1.val := by
    have hloop : ∀ (p : alloc.vec.Vec Std.U8) (acc : alloc.vec.Vec Std.U64) (idx : Std.Usize)
        (res : alloc.vec.Vec Std.U64),
        encode.prim_key_loop p acc idx = ok res → acc.val <+: res.val := by
      intro p acc idx res hlp
      unfold encode.prim_key_loop at hlp
      refine BeamcProofs.Ssa.loop_ind _ (fun x => p.val.length - x.2.val)
        (fun x => acc.val <+: x.1.val) (fun r => acc.val <+: r.val)
        (fun x hx => ?_) (acc, idx) res List.prefix_rfl hlp
      dsimp only
      constructor
      · intro r hr
        unfold encode.prim_key_loop.body at hr
        by_cases hlt : x.2 < alloc.vec.Vec.len p
        · simp only [hlt, ↓reduceIte] at hr
          obtain ⟨_, -, hr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr
          obtain ⟨_, -, hr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr
          obtain ⟨_, -, hr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr
          obtain ⟨_, -, hr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr
          simp at hr
        · simp only [hlt, ↓reduceIte] at hr
          cases Result.ok_injective hr
          exact hx
      · intro y hy
        unfold encode.prim_key_loop.body at hy
        by_cases hlt : x.2 < alloc.vec.Vec.len p
        · simp only [hlt, ↓reduceIte] at hy
          obtain ⟨a, -, hy⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hy
          obtain ⟨b, -, hy⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hy
          obtain ⟨acc1, hpush, hy⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hy
          obtain ⟨i4, hi4, hy⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hy
          cases Result.ok_injective hy
          have hstep : x.1.val <+: acc1.val := by
            rw [BeamcProofs.CertCheck.SubstMemo.vec_push_ok hpush]; exact List.prefix_append _ _
          have hi4v : i4.val = x.2.val + 1 := by
            have hlt' : x.2.val < p.val.length := by simpa [alloc.vec.Vec.len] using hlt
            have hle : x.2.val + (1#usize).val ≤ Usize.max := by
              have h1 : (1#usize).val = 1 := by scalar_tac
              have hp : p.val.length ≤ Usize.max := p.property
              omega
            obtain ⟨j, hj, hv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1 (Usize.add_spec (x := x.2) (y := 1#usize) hle)
            have ej : j = i4 := Result.ok_injective (hj.symm.trans hi4)
            subst ej
            simpa using hv
          refine ⟨hx.trans hstep, ?_⟩
          have hlt' : x.2.val < p.val.length := by simpa [alloc.vec.Vec.len] using hlt
          change p.val.length - i4.val < p.val.length - x.2.val
          omega
        · simp [hlt] at hy
    exact hloop payload k0 0#usize k1 hk1
  obtain ⟨rest, hrest⟩ := hpre
  rw [hk0'] at hrest
  have hpos : 0 < k1.val.length := by rw [← hrest]; simp
  refine ⟨hpos, ?_⟩
  have h0 : k1.val[0]'hpos = UScalar.cast .U64 2#u32 := by
    have : k1.val[0]? = some (UScalar.cast .U64 2#u32) := by rw [← hrest]; rfl
    rw [List.getElem?_eq_getElem hpos] at this
    exact Option.some.inj this
  rw [h0]
  rfl

/-- A key of a barrier that is no `IsFunctionArity` belongs to no `funArityPrim`. -/
theorem key_notFunArity {ins : BeamcCore.Opt.ssa.SsaInstr} {key}
    (h : certcheck_mach.path_check.barrier_key ins = ok (some key))
    (nf : ¬ IsFunArity key.1 key.2.1) : BeamcProofs.SsaSym.Ext.funArityPrim ins = false := by
  cases ins with
  | Prim dsts op args exc =>
    cases op with
    | IsFunctionArity =>
      cases exc with
      | none =>
        exfalso
        unfold certcheck_mach.path_check.barrier_key at h
        simp only at h
        obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases b1 with
        | false => simp at h
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨o, ho, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          cases o with
          | none => simp at h
          | some imm' =>
            simp only [bind_ok] at h
            obtain ⟨v, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            have e := Result.ok_injective h
            simp only [Option.some.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl, -⟩ := e
            unfold certcheck_mach.path_check.prim_query_key at ho
            obtain ⟨⟨code, k⟩, hpk, ho⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ho
            obtain ⟨ro, -, ho⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ho
            cases ro with
            | none => simp at ho
            | some _ =>
              have ek : k = imm' := Option.some.inj (Result.ok_injective ho)
              subst ek
              have hc : code = 2#u32 := by
                unfold encode.prim_key at hpk
                obtain ⟨⟨c, p⟩, hs, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
                obtain ⟨_, -, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
                obtain ⟨_, -, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
                obtain ⟨_, -, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
                have ec := (Prod.mk.inj (Result.ok_injective hpk)).1
                subst ec
                simp only [encode.serialize_prim, BeamcCore.CertCheck.ssa.prim_opcode,
                  BeamcCore.CertCheck.ssa.PRIM_IS_FUNCTION_ARITY, bind_ok] at hs
                exact (Prod.mk.inj (Result.ok_injective hs)).1.symm
              subst hc
              exact nf ⟨rfl, prim_key_fun_arity_head hpk⟩
      | some _ => rfl
    | _ => rfl
  | _ => rfl

/-- **The row that pairs a barrier is no `IsFunctionArity`.** -/
theorem pair_notFunArity {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps1 : certcheck_mach.path_check.P} {key} {w w1 : Std.U64}
    {r : alloc.vec.Vec Std.U32} (h : certcheck_mach.path_check.pair_barrier ar f px ps key w = ok (some r, ar1, ps1, w1))
    {ins : BeamcCore.Opt.ssa.SsaInstr} (hkey : certcheck_mach.path_check.barrier_key ins = ok (some key))
    {bar} (hb : ps.bars.val[ps.next_bar.val]? = some bar)
    (nf : ¬ IsFunArity bar.op bar.imm) : BeamcProofs.SsaSym.Ext.funArityPrim ins = false := by
  obtain ⟨bar', hb', eo, ei⟩ := pair_bar_op_imm h
  rw [hb] at hb'
  cases hb'
  exact key_notFunArity hkey (fun ⟨ho, h0, h2⟩ => nf ⟨eo.trans ho, by rw [ei]; exact h0, by simpa [ei] using h2⟩)

set_option maxHeartbeats 3000000 in
/-- **The src side after a paired barrier's call returned.** `σ0`: the state the machine is paired with, `σ'` itself or,
after an arithmetic call, one a silent run before it (`Lag`). -/
theorem srcPart_barrier_row (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows) {ci : Std.Usize} {c : Nat}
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
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0)
    (S : Statics X Es) (hnames : X.SrcNames Es)
    -- the source at the barrier's row (`barrier_ready`)
    {hpx : pi.val < X.cert.paths.val.length}
    {x' : WSt} {b' : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {bu : Std.Usize} {fr : Std.U32} {z z' : BState}
    {σ1 σ' σ0 : State World} (sil0 : SilTo X σ0 σ')
    (h1 : Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val])) (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x')
    (h2 : RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z)
    (hstep : ContStep (blkBody X.f X.cert.paths.val[pi.val] bu fr (alloc.vec.Vec.len sb.instrs)) z z')
    (hl : z'.2.2.2.2 = none) (hq : z'.2.1.next_pair.val = z.2.1.next_pair.val + 1)
    (hn : z.2.1.next_pair.val = psT.bars.val.length)
    (at1 : SrcAtPos X.linked X.runtime X.code X.f X.base X.m X.entry Es b' z.2.2.2.1.val z.1 z.2.1 σ1)
    (link : ValLinkV z.1 z.1 vn Es) (vin : VnIn z.1 vn)
    (noDead : DeadIsMapGet z.1 z.2.1 psT vn Es)
    (pend : PendVal pw z.1 psT vn Es)
    (ret : ∀ ins key, sb.instrs.val[z.2.2.2.1.val]? = some ins →
      certcheck_mach.path_check.barrier_key ins = ok (some key) →
      (BeamcProofs.CertCheck.BarrierRow.IsArith op ∨ op = mach_verify.segprod.B_MUL ∨
        BeamcProofs.SsaSym.Ext.addSub ins = false) →
      (SrcRet X.runtime X.code X.entry ins σ1 σ' ∧
        -- PW-VAL (`RetWord.pwVal_at`)
        (∀ d r, verifierDestinations ins = [d] →
          (∃ bar, ps'.bars.val[psT.bars.val.length]? = some bar ∧ bar.results.val = [r]) → Pend psT r.val →
          ¬ Pend ps' r.val → ValAt ar r.val d.val → pw.val d.val = σ'.frame.regs (slot X.entry d))) ∨
      ExcRet X psT ps' ar pw ins σ1 σ') :
    ∃ b k arS psS, ∃ (Es : Env) (σp : State World),
      Lag X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS σ0 σp ∧
      SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS ∧
      psS.next_pair.val = ps'.bars.val.length ∧
      σp.currentModule = X.m ∧ σp.frame.point.pc = blockPc X.f X.base b + k ∧
      EnvDenote (absArena arS) Es X.f X.entry psS σp.frame.regs (b, k) ∧
      EnvTyped X.f Es ∧ Es.literal = X.link.literal ∧ X.SrcNames Es ∧
      (ValLinkV arS arS (excVn psT ps' npin vn) Es ∧ VnIn arS (excVn psT ps' npin vn)) ∧
      DeadIsMapGet arS psS ps' (excVn psT ps' npin vn) Es ∧
      PendVal pw arS ps' (excVn psT ps' npin vn) Es ∧
      EpsOk X.linked X.f Es arS psS st2.epoch.val ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach X.f (b, k) ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σp := by
  have h2' : RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z' :=
    { h2 with rows := h2.rows.tail hstep, left := hl }
  have syZ : SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b' z.2.2.2.1.val z.1 z.2.1 :=
    srcSync_row (hpc := hpc) (hpx := hpx) h1 h2
  have syZ' : SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b' z'.2.2.2.1.val z'.1 z'.2.1 :=
    srcSync_row (hpc := hpc) (hpx := hpx) h1 h2'
  have hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
    intro he
    have := h2.blk
    rw [he] at this; simp at this
  obtain ⟨-, hep, ⟨-, pre2⟩, hnb0, -, -⟩ := barrier_epochs R gcG ht (iter_running hi) hs hpc hsg hi hte
  obtain ⟨okZ, preZ, logZ, curZ, -⟩ := src_sync_facts_of hA hs syZ hnb0 (fun _ he => absurd he hne)
  obtain ⟨okZ', preZ', logZ', -⟩ := src_sync_facts_of hA hs syZ' hnb0 (fun _ he => absurd he hne)
  obtain ⟨hlen', res, hbar, hbar', pendR⟩ := tgt_bar_pend R gcG ht hs hpc hsg sf ct hi hte no2 pre2
  have hkn : z.2.2.2.1.val < sb.instrs.val.length := by
    obtain ⟨a, p, w, k, l⟩ := z
    have := (blk_cont hstep).1
    simpa using this
  obtain ⟨arz, ps, w, k, left⟩ := z
  have hleft0 := h2.left
  simp only at hleft0
  subst hleft0
  obtain ⟨-, -, takes, r, ar1, ps1, w1, left1, st1, k1, -, hrow, hleft, -, hk1, rfl⟩ := blk_cont hstep
  simp only at hl
  subst hl
  have hr := row_left_none hleft
  subst hr
  cases takes with
  | true => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
  | false =>
  simp only at hq hn at1 link vin pend ret logZ curZ logZ' okZ' preZ' hkn syZ'
  have hk1v : k1.val = k.val + 1 := by
    have := UScalar.add_equiv k 1#usize
    rw [hk1] at this; simp at this; simpa using this.2.1
  obtain ⟨blk, ins, uses, argsv, ara, hb, hins, huses, hsy, nova, -, hbar_or⟩ :=
    BeamcProofs.SsaSym.Ext.src_row_barrier_or_bifApply hrow (fun e => by rw [e] at hq; omega)
  rcases hbar_or with
    ⟨-, s3, arb, hsym, novb, hbn⟩ |
    ⟨dst, m, fn, bargs, exc, b2, handler, hins_eq, hb2, hop, hexc, -, hcb⟩
  · -- ordinary paired barrier row (`pair_barrier`)
    rcases hbn with ⟨hkind, key, psp, arp, rr, w1p, psq, arc, hkey, hpb, novp, hlen, hexc, hbd, hbA, dst1⟩ |
      ⟨hkind, key, psp, arp, rr, w1p, handler, hkey, hpb, _, hexit, hpbo, hbo_row⟩
    swap
    · exfalso
      rw [h2.hbu, h2.hsb] at hb; cases hb
      obtain ⟨bar0, hb0, -, -, -, -⟩ := pair_barrier_shape hpb
      have hbz : ps.bars.val[ps.next_bar.val]? =
          some { step, op, imm, args, results := res, epoch := st.epoch } := by
        rw [show ps.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbar
      rw [hb0] at hbz; cases hbz
      have hne : handler ≠ ssa_sym.sym.NONE := by
        unfold certcheck_mach.path_check.is_prim_branch_only at hpbo
        split at hpbo
        · exact by simpa [bne_iff_ne, ne_eq] using Result.ok_injective hpbo
        · exact absurd (Result.ok_injective hpbo) (by simp)
      have hmap : ∃ ds pa f0, ins = .Prim ds .MapGetElements pa (some f0) := by
        have hbadB : ∀ {c : Std.U32},
            c ≠ certcheck_mach.path_check.B_PRIM →
            ∀ {imm args}, key = (c, imm, args) →
            certcheck_mach.path_check.is_prim_branch_only key.1 handler = ok true → False := by
          intro c hc imm args hk hb
          subst hk
          unfold certcheck_mach.path_check.is_prim_branch_only at hb
          simp only [hc, ↓reduceIte] at hb
          exact absurd (Result.ok_injective hb) (by simp)
        unfold certcheck_mach.path_check.barrier_key at hkey
        cases ins with
        | Prim ds op' pa fl =>
          dsimp only at hkey
          obtain ⟨b1, hb1, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          cases b1
          · simp at hkey
          · simp only [↓reduceIte] at hkey
            obtain ⟨o, ho, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
            cases o with
            | none => simp at hkey
            | some _ =>
              cases fl with
              | none =>
                exfalso
                have hfx : s3.exit = none := by
                  rcases BeamcProofs.SsaSym.Ext.wrap_ext_prim hsym with ⟨-, -, -, _, -, hmk⟩ | hext
                  · rw [hmk]
                  · obtain ⟨nov1, bd1, -⟩ := okZ'
                    have bdb : (absArena arb).length < NONE := by
                      have hfr := (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpb).trans
                        (BeamcProofs.RouteB.Checker.SrcFrame.gt_prim_bo_row _ hbo_row)
                      have hle := (hfr.2 nov1 (by dsimp only at bd1 ⊢; omega)).length_le
                      dsimp only at bd1 hle
                      omega
                    have hr := BeamcProofs.SsaSym.Ext.ext_realizes hext novb bdb
                    rcases hr.2 with hunsup | hrec
                    · rcases hkind with hk | hk <;>
                        simp [BeamcProofs.SsaSym.Ext.absInstrSym, BeamcProofs.SsaSym.Ext.absKind, hk] at hunsup
                    · exfalso
                      have hno_fall : ∀ {r : BeamcProofs.SsaSym.Ext.Recipe},
                          BeamcProofs.SsaSym.Ext.RecipeR (BeamcProofs.SsaSym.Ext.absArena ara) r
                            (BeamcProofs.SsaSym.Ext.absArena arb) (BeamcProofs.SsaSym.Ext.absInstrSym s3) →
                          (r = .unsupported ∨ ∃ d t, r = .pure d t) → False := by
                        intro r hrr hrk
                        rcases hrk with rfl | ⟨d, t, rfl⟩
                        · simp only [BeamcProofs.SsaSym.Ext.RecipeR] at hrr
                          rcases hkind with hk | hk <;>
                            simp [BeamcProofs.SsaSym.Ext.absInstrSym, BeamcProofs.SsaSym.Ext.absKind, hk] at hrr
                        · simp only [BeamcProofs.SsaSym.Ext.RecipeR] at hrr
                          rcases hkind with hk | hk <;>
                            simp [BeamcProofs.SsaSym.Ext.absInstrSym, BeamcProofs.SsaSym.Ext.absKind, hk] at hrr
                      apply hno_fall hrec
                      unfold BeamcProofs.SsaSym.Ext.extRecipe
                      cases op' with
                      | FloatBox =>
                        dsimp only
                        split
                        · split
                          · exact .inr ⟨_, _, rfl⟩
                          · exact .inl rfl
                        · exact .inl rfl
                      | FloatUnbox =>
                        dsimp only
                        cases ds.val with
                        | nil => exact .inl rfl
                        | cons _ rs =>
                          cases rs with
                          | cons _ _ => exact .inl rfl
                          | nil =>
                            cases pa.val with
                            | nil => exact .inl rfl
                            | cons _ ps' =>
                              cases ps' with
                              | nil => exact .inl rfl
                              | cons _ _ => exact .inl rfl
                      | _ =>
                        unfold BeamcProofs.SsaSym.Ext.baseRecipe
                        dsimp only
                        cases hd : ds.val with
                        | nil => exact .inl rfl
                        | cons d rest =>
                          cases rest with
                          | cons _ _ => exact .inl rfl
                          | nil =>
                            dsimp only
                            split
                            · (try split) <;> first | exact .inr ⟨_, _, rfl⟩ | exact .inl rfl
                            · exact .inl rfl
                rw [hfx] at hexit
                unfold certcheck_mach.path_check.exit_block at hexit
                exact hne (Result.ok_injective hexit).symm
              | some f0 =>
                unfold certcheck_mach.path_check.prim_defs_ok at hb1
                obtain ⟨⟨code, pk⟩, hpk, hb1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb1
                obtain ⟨orow, hrow_ok, hb1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb1
                cases orow with
                | none => exact absurd (Result.ok_injective hb1) (by simp)
                | some r =>
                  have hr := BeamcProofs.SsaSym.Ext.prim_row_ok hrow_ok r rfl
                  have hbo_r : r.branch_only = true := by
                    simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, Std.bind_ok] at hb1
                    by_cases hb : r.branch_only = true
                    · exact hb
                    · simp [hb] at hb1
                  have hcode : code = 11#u32 := by
                    rcases hr.2.2 with ⟨_, _, hf⟩ | ⟨_, _, hf⟩ | ⟨_, _, hf⟩ | ⟨hc, _, _⟩ | ⟨_, _, hf⟩ | ⟨_, _, hf⟩ | ⟨_, _, hf⟩ | ⟨_, _, hf⟩ | ⟨_, _, hf⟩
                    · rw [hf] at hbo_r; cases hbo_r
                    · rw [hf] at hbo_r; cases hbo_r
                    · rw [hf] at hbo_r; cases hbo_r
                    · exact hc
                    · rw [hf] at hbo_r; cases hbo_r
                    · rw [hf] at hbo_r; cases hbo_r
                    · rw [hf] at hbo_r; cases hbo_r
                    · rw [hf] at hbo_r; cases hbo_r
                    · rw [hf] at hbo_r; cases hbo_r
                  unfold BeamcCore.CertCheck.encode.prim_key at hpk
                  obtain ⟨⟨c0, pl⟩, hser, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
                  obtain ⟨_, -, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
                  obtain ⟨_, -, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
                  obtain ⟨_, -, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
                  have hc0 : c0 = 11#u32 := (congrArg Prod.fst (Result.ok_injective hpk)).trans hcode
                  subst hc0
                  have hadm := BeamcProofs.SsaSym.Ext.serialize_prim_admitted hser
                  have hop_eq : op' = .MapGetElements := hadm.2.2.2.1 rfl
                  subst hop_eq
                  exact ⟨ds, pa, f0, rfl⟩
        | Add _ _ _ _ =>
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          exact (hbadB (by unfold certcheck_mach.path_check.B_ADD certcheck_mach.path_check.B_PRIM; decide)
            (Option.some.inj (Result.ok_injective hkey)).symm hpbo).elim
        | Sub _ _ _ _ =>
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          exact (hbadB (by unfold certcheck_mach.path_check.B_SUB certcheck_mach.path_check.B_PRIM; decide)
            (Option.some.inj (Result.ok_injective hkey)).symm hpbo).elim
        | Mul _ _ _ _ =>
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          exact (hbadB (by unfold certcheck_mach.path_check.B_MUL certcheck_mach.path_check.B_PRIM; decide)
            (Option.some.inj (Result.ok_injective hkey)).symm hpbo).elim
        | CallDirect _ _ _ _ =>
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          exact (hbadB (by unfold certcheck_mach.path_check.B_CALL_DIRECT certcheck_mach.path_check.B_PRIM; decide)
            (Option.some.inj (Result.ok_injective hkey)).symm hpbo).elim
        | CallBif _ _ _ _ _ =>
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          exact (hbadB (by unfold certcheck_mach.path_check.B_CALL_BIF certcheck_mach.path_check.B_PRIM; decide)
            (Option.some.inj (Result.ok_injective hkey)).symm hpbo).elim
        | CallApply _ _ _ _ _ =>
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          exact (hbadB (by unfold certcheck_mach.path_check.B_CALL_APPLY certcheck_mach.path_check.B_PRIM; decide)
            (Option.some.inj (Result.ok_injective hkey)).symm hpbo).elim
        | Send _ _ _ _ =>
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          exact (hbadB (by unfold certcheck_mach.path_check.B_SEND certcheck_mach.path_check.B_PRIM; decide)
            (Option.some.inj (Result.ok_injective hkey)).symm hpbo).elim
        | MakeFun _ _ _ =>
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          exact (hbadB (by unfold certcheck_mach.path_check.B_MAKE_FUN certcheck_mach.path_check.B_PRIM; decide)
            (Option.some.inj (Result.ok_injective hkey)).symm hpbo).elim
        | CallFun _ _ _ _ =>
          obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          exact (hbadB (by unfold certcheck_mach.path_check.B_CALL_FUN certcheck_mach.path_check.B_PRIM; decide)
            (Option.some.inj (Result.ok_injective hkey)).symm hpbo).elim
        | _ => simp at hkey
      obtain ⟨ds, pa, f0, rfl⟩ := hmap
      have hna : BeamcProofs.CertCheck.BarrierRow.IsArith op ∨ op = mach_verify.segprod.B_MUL ∨
          BeamcProofs.SsaSym.Ext.addSub (.Prim ds .MapGetElements pa (some f0)) = false := by
        by_cases na : BeamcProofs.CertCheck.BarrierRow.IsArith op
        · exact .inl na
        · by_cases nm : op = mach_verify.segprod.B_MUL
          · exact .inr (.inl nm)
          · exact .inr (.inr (pair_notArith hpb hkey hb0 na nm))
      rcases ret _ key hins hkey hna with ⟨retI, -⟩ | ⟨_, L, -⟩
      · exact retI.noMap ds pa (some f0) rfl
      · obtain ⟨_, _, _, _, hge, hnm⟩ := L.exc
        cases hge
        exact nomatch hnm rfl
    obtain ⟨⟨nd, rfl⟩, novc⟩ := hexc.shape novp
    rw [h2.hbu, h2.hsb] at hb
    cases hb
    have hsb := h2.hsb
    -- the pair
    obtain ⟨bar0, hb0, hrr, henv, hread, hdec⟩ := pair_barrier_shape hpb
    have hbz : ps.bars.val[ps.next_bar.val]? =
        some { step, op, imm, args, results := res, epoch := st.epoch } := by
      rw [show ps.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbar
    rw [hb0] at hbz
    cases hbz
    have hna : BeamcProofs.CertCheck.BarrierRow.IsArith op ∨ op = mach_verify.segprod.B_MUL ∨
        BeamcProofs.SsaSym.Ext.addSub ins = false := by
      by_cases na : BeamcProofs.CertCheck.BarrierRow.IsArith op
      · exact .inl na
      · by_cases nm : op = mach_verify.segprod.B_MUL
        · exact .inr (.inl nm)
        · exact .inr (.inr (pair_notArith hpb hkey hb0 na nm))
    have back := ret ins key hins hkey hna
    have md1 : σ'.currentModule = σ1.currentModule := by
      rcases back with ⟨h, -⟩ | ⟨_, h, -⟩ <;> exact h.md
    have pc1 : σ'.frame.point.pc = σ1.frame.point.pc + 1 := by
      rcases back with ⟨h, -⟩ | ⟨_, h, -⟩ <;> exact h.pc
    have safe1 : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ' := by
      rcases back with ⟨h, -⟩ | ⟨_, h, -⟩ <;> exact h.safe
    simp only at hrr
    subst hrr
    -- the arenas
    obtain ⟨nov1, bd1, fu1⟩ := okZ'
    obtain ⟨kids1, wf1⟩ := fu1 _ (List.prefix_refl _)
    have Fa : Fr arz ara := BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy
    have Fb : Fr ara arb := BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym
    have Fc : Fr arb arc := (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpb).trans
      (BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_next hexc)
    have bdc : (absArena arc).length < NONE ∧ absArena arc <+: absArena ar1 := by
      have bd1' : (absArena ar1).length + 4 < NONE := bd1
      have nov1' : ar1.overflow = false := nov1
      subst hbA
      exact ⟨by omega, List.prefix_refl _⟩
    have pbc := Fc.2 novc bdc.1
    have bdb : (absArena arb).length < NONE := by have := pbc.length_le; omega
    have pc3 : absArena arz <+: absArena arc := (Fa.trans (Fb.trans Fc)).2 novc bdc.1
    have p01 : absArena arz <+: absArena ar1 := pc3.trans bdc.2
    have n01 : arz.nodes.val <+: ar1.nodes.val := BeamcProofs.SsaSym.Ext.ext_prefix p01
    obtain ⟨d1, d2, -, d4⟩ := BeamcProofs.SsaSym.Ext.bar_row_dests hsym novb bdb hkind hkey
    have dlen : (verifierDestinations ins).length = rr.val.length := by
      rw [← d1, List.length_map]; exact hlen
    -- the environment at the next row
    have envN : EnvDenote (absArena ar1) Es X.f X.entry ps1 σ'.frame.regs (b', k.val + 1) := by
      subst hbA
      rw [d1] at hbd
      rcases back with ⟨retI, pwVal⟩ | ⟨vs, L, vals⟩
      swap
      · -- `GetException`: each destination
        rw [L.regs]
        refine BeamcProofs.SsaSym.Ext.envDenote_writes (ps1 := { psp with next_dec := nd }) at1.env p01 hsb hins S.uniq
          dlen L.len d4 ⟨henv, hread⟩ hbd (fun j d r v hd hr hv => ?_)
        have node1 : ar1.nodes.val[r.val]? = some (.Val d) :=
          BeamcProofs.RouteB.Checker.SrcFrame.node_exc_next hexc novc bdc.1 (dst1 j d r (by rw [d1]; exact hd) hr)
        obtain ⟨l3, l3n, l3v⟩ := pendR r (List.mem_of_getElem? hr) preZ' d node1
        obtain ⟨k', ⟨v2, hv2, rfl⟩, hEs, -⟩ := (pend r.val l3).resolve_left fun ⟨j, hj⟩ => by
          have := BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hj
          rw [node1] at this; cases this
        have node := BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hv2
        rw [node1] at node
        simp only [Option.some.injEq, BeamcCore.Opt.ssa_sym.sym.Node.Val.injEq] at node
        subst node
        have hA1 : (absArena ar1)[r.val]? = some (.val d.val) := by
          simp only [absArena, List.getElem?_map, node1]
          rfl
        have hlt := (List.getElem?_eq_some_iff.mp hA1).1
        obtain ⟨y, hy, same, rview⟩ := vals _ hbar' j d r v hd hr hv l3 l3n l3v
        have den : denote (absArena ar1) Es r.val = some y := by
          rw [denote.eq_def, hA1]
          show Es.val d.val = some y
          rw [hEs, hy]
        refine ⟨hlt, by omega, ?_, ?_⟩
        · rw [den]
          exact ⟨fun n => by rw [same n], fun r' => by rw [hnames.2.2]; exact rview r'⟩
        · unfold laneOf
          rw [hA1]
          rfl
      refine BeamcProofs.SsaSym.Ext.envDenote_bar (ps1 := { psp with next_dec := nd }) at1.env p01 hsb hins S.uniq (d2 retI.one retI.noMap) dlen d4 ⟨henv, hread⟩ hbd
        (fun d r hd hr => ?_) (fun hd => retI.none' hd) S.raw retI.one
      have node1 : ar1.nodes.val[r.val]? = some (.Val d) :=
        BeamcProofs.RouteB.Checker.SrcFrame.node_exc_next hexc novc bdc.1 (dst1 0 d r (by rw [d1, hd]; rfl) (by rw [hr]; rfl))
      obtain ⟨l3, l3n, l3v⟩ := pendR r (by rw [hr]; exact List.mem_singleton_self _) preZ' d node1
      obtain ⟨k', ⟨v2, hv2, rfl⟩, hEs, -⟩ := (pend r.val l3).resolve_left fun ⟨j, hj⟩ => by
        have := BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hj
        rw [node1] at this; cases this
      have node := BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hv2
      rw [node1] at node
      simp only [Option.some.injEq, BeamcCore.Opt.ssa_sym.sym.Node.Val.injEq] at node
      subst node
      obtain ⟨v, hregs⟩ := retI.val d hd
      have hA1 : (absArena ar1)[r.val]? = some (.val d.val) := by
        simp only [absArena, List.getElem?_map, node1]
        rfl
      have hlt := (List.getElem?_eq_some_iff.mp hA1).1
      refine ⟨v, hlt, by omega, ?_, ?_, hregs⟩
      · rw [denote.eq_def, hA1]
        show Es.val d.val = some v
        rw [hEs, pwVal d r hd ⟨_, hbar', hr⟩ l3 l3n l3v, hregs]
        simp [BeamcProofs.Spec.FullMachine.RegFile.write]
      · unfold laneOf
        rw [hA1]
        rfl
    -- the call returned, so its result has a value: the value map stays
    have evn : excVn psT ps' npin vn = vn := by
      refine excVn_eq fun x hp hres hvn => ?_
      obtain ⟨bar, hb, r, hrm, rfl⟩ := id hres
      rw [hbar'] at hb
      obtain rfl := Option.some.inj hb
      simp only at hrm
      rcases back with ⟨retI, pwVal⟩ | ⟨vs, L, vals⟩
      swap
      · -- `GetException`: each result has a value
        exfalso
        subst hbA
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hrm
        have jr := (List.getElem?_eq_some_iff.mp hj).1
        have jd : j < (verifierDestinations ins).length := by rw [dlen]; exact jr
        have jv : j < vs.length := by rw [← L.len]; exact jd
        have hd := List.getElem?_eq_getElem jd
        have hv := List.getElem?_eq_getElem jv
        generalize (verifierDestinations ins)[j] = d at hd
        generalize vs[j] = v at hv
        have node1 : ar1.nodes.val[r.val]? = some (.Val d) :=
          BeamcProofs.RouteB.Checker.SrcFrame.node_exc_next hexc novc bdc.1 (dst1 j d r (by rw [d1]; exact hd) hj)
        obtain ⟨l3, l3n, l3v⟩ := pendR r hrm preZ' d node1
        obtain ⟨k', ⟨v2, hv2, rfl⟩, -, hvx⟩ := (pend r.val l3).resolve_left fun ⟨j, hj⟩ => by
          have := BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hj
          rw [node1] at this; cases this
        have node := BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hv2
        rw [node1] at node
        simp only [Option.some.injEq, BeamcCore.Opt.ssa_sym.sym.Node.Val.injEq] at node
        subst node
        obtain ⟨y, hy, -⟩ := vals _ hbar' j d r v hd hj hv l3 l3n l3v
        rw [hy, hvn] at hvx
        simp at hvx
      -- one destination, one result
      obtain ⟨r0, hr0⟩ : ∃ r0, rr.val = [r0] :=
        List.length_eq_one_iff.mp (by have := List.length_pos_of_mem hrm; have := d2 retI.one retI.noMap; omega)
      obtain rfl : r = r0 := by rw [hr0] at hrm; exact List.mem_singleton.mp hrm
      exfalso
      subst hbA
      obtain ⟨d, hd⟩ : ∃ d, verifierDestinations ins = [d] := List.length_eq_one_iff.mp (by rw [dlen, hr0]; rfl)
      have node1 : ar1.nodes.val[r.val]? = some (.Val d) :=
        BeamcProofs.RouteB.Checker.SrcFrame.node_exc_next hexc novc bdc.1 (dst1 0 d r (by rw [d1, hd]; rfl) (by rw [hr0]; rfl))
      obtain ⟨l3, l3n, l3v⟩ := pendR r hrm preZ' d node1
      obtain ⟨k', ⟨v2, hv2, rfl⟩, -, hvx⟩ := (pend r.val l3).resolve_left fun ⟨j, hj⟩ => by
        have := BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hj
        rw [node1] at this; cases this
      have node := BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hv2
      rw [node1] at node
      simp only [Option.some.injEq, BeamcCore.Opt.ssa_sym.sym.Node.Val.injEq] at node
      subst node
      obtain ⟨v, hregs⟩ := retI.val d hd
      rw [pwVal d r hd ⟨_, hbar', hr0⟩ l3 l3n l3v, hregs, hvn] at hvx
      simp [BeamcProofs.Spec.FullMachine.RegFile.write] at hvx
    rw [evn]
    have hps := BeamcProofs.CertCheck.EventBarrier.tgtEvent_barrier_ps hte
    have typed1 := typed_of_accepted hA _ _ _ hs _ _ _ _ syZ'
    have rows' : SrcRows X pi (cutBlock X c) arS0 psS0 wS0 b' k1.val ar1 { ps1 with step := st1 } :=
      srcRows_row (hpc := hpc) (hpx := hpx) h1 h2'
    refine ⟨b', k1.val, ar1, { ps1 with step := st1 }, Es, σ', ⟨sil0, .inr ⟨rows', fun _ => hne, by simp only; omega⟩⟩,
      syZ', by rw [hlen']; simp only; omega,
      md1.trans at1.md, by rw [pc1, at1.pc, hk1v]; omega, by
        rw [hk1v]; exact BeamcProofs.SsaSym.Ext.envDenote_keep envN rfl rfl,
      S.envT, S.literals, hnames, ValLinkV.grow n01 vin link,
      (by
        intro i t v hd hv
        have h0 := DeadIsMapGet.grow n01 vin noDead i t v hd hv
        refine ⟨?_, ?_⟩
        · obtain ⟨bar, hb, hop, himm, hr⟩ := h0.1
          exact ⟨bar, hps.2 bar hb, hop, himm, hr⟩
        · exact h0.2),
      pend.of_push n01 hps.1 hps.2, ?_, by
        rw [hk1v]; exact BeamcProofs.SsaSym.Ext.preach_row hsb hkn at1.reach, safe1⟩
    -- no decision is recorded at a paired row
    have hdec1 : ps1.decided = ps.decided := by
      refine Eq.trans ?_ hdec
      rw [hbd.2]
    refine ⟨(at1.ok.2.2.2.1.prefix p01).dec (BeamcProofs.SsaSym.Ext.NewDec.of_eq hdec1), ?_⟩
    -- the epochs up to the barrier's
    intro s0 lit pol ep hle hlt
    have lg : Log { ps1 with step := st1 } = Log ps := logZ'.trans logZ.symm
    simp only [Prod.mk.injEq] at lg
    have hle' : certcheck_mach.path_check.lit_ep_of ps s0 = ok (some (lit, pol, ep)) := by
      rw [← hle]
      simp only [certcheck_mach.path_check.lit_ep_of, certcheck_mach.path_check.lit_ep_of_loop,
        certcheck_mach.path_check.lit_ep_of_loop.body, lg.2.2.1]
    have ok1 := epochOk_at at1.ok hb0 hle' (by simp only; omega)
    exact EpochOk.lits lg.1 lg.2.1 lg.2.2.1 lg.2.2.2.1 lg.2.2.2.2.1 lg.2.2.2.2.2.1 lg.2.2.2.2.2.2
      (ok1.extend n01 at1.ok.1 kids1 wf1.1 typed1 S.envT)
  · -- `CallBif` paired with `B_CALL_APPLY` (`call_bif_apply_row`)
    subst hins_eq
    rw [h2.hbu, h2.hsb] at hb
    cases hb
    have hsb := h2.hsb
    obtain ⟨ts, ss, b, rr, s, ar3, ar4, -, hb', -, -, -, -, -, hres_eq, hres_len, -, hsym, nov1', hrn,
      hbars1, hdec1, h6v, h7v, henv1, hps1_eq, hnone1⟩ :=
      BeamcProofs.SsaSym.Ext.call_bif_apply_row_next_full hcb
    have hbz : ps.bars.val[ps.next_bar.val]? =
        some { step, op, imm, args, results := res, epoch := st.epoch } := by
      rw [show ps.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbar
    rw [hbz] at hb2 hb'
    cases hb2; cases hb'
    -- `barrier_key (CallBif ...)` is `some key`
    obtain ⟨key, hkey⟩ : ∃ key,
        certcheck_mach.path_check.barrier_key (.CallBif dst m fn bargs exc) = ok (some key) := by
      unfold certcheck_mach.path_check.barrier_key
      simp only [hexc, Std.bind_ok]
      obtain ⟨imm0, himm0⟩ : ∃ v, mach_verify.segprod.bif_imm m fn (handler != ssa_sym.sym.NONE) = ok v := by
        unfold mach_verify.segprod.bif_imm mach_verify.segprod.two
        have hmax : 2 < Usize.max := by
          rcases System.Platform.numBits_eq with h | h <;>
            simp [Usize.max, UScalarTy.numBits, h, Usize.numBits]
        have hlen0 : (alloc.vec.Vec.new Std.U64).val.length < Usize.max := by
          simp only [alloc.vec.Vec.new, List.length_nil]
          exact Nat.lt_trans (by decide : 0 < 2) hmax
        obtain ⟨v1, hv1, hvv1⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).1
          (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Std.U64) (UScalar.cast .U64 m) hlen0)
        have hlen1 : v1.val.length < Usize.max := by
          rw [hvv1]; simp only [alloc.vec.Vec.new, List.nil_append, List.length_singleton]
          exact Nat.lt_trans (by decide : 1 < 2) hmax
        obtain ⟨v2, hv2, hvv2⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).1
          (alloc.vec.Vec.push_spec v1 (UScalar.cast .U64 fn) hlen1)
        cases hb_own : (handler != ssa_sym.sym.NONE)
        · exact ⟨v2, by
            simp only [lift, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
            rw [hv1, Std.bind_ok, hv2, Std.bind_ok]⟩
        · have hlen2 : v2.val.length < Usize.max := by
            rw [hvv2, hvv1]; simp only [alloc.vec.Vec.new, List.nil_append, List.singleton_append,
              List.length_cons, List.length_nil]
            exact hmax
          obtain ⟨v3, hv3, -⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).1
            (alloc.vec.Vec.push_spec v2 1#u64 hlen2)
          exact ⟨v3, by
            simp only [lift, ↓reduceIte, Std.bind_ok]
            rw [hv1, Std.bind_ok, hv2, Std.bind_ok, hv3]⟩
      rw [himm0, Std.bind_ok, BeamcProofs.SsaSym.Ext.clone_valid bargs, Std.bind_ok]
      exact ⟨_, rfl⟩
    have back := ret (.CallBif dst m fn bargs exc) key hins hkey (.inr (.inr rfl))
    have md1 : σ'.currentModule = σ1.currentModule := by
      rcases back with ⟨h, -⟩ | ⟨_, h, -⟩ <;> exact h.md
    have pc1 : σ'.frame.point.pc = σ1.frame.point.pc + 1 := by
      rcases back with ⟨h, -⟩ | ⟨_, h, -⟩ <;> exact h.pc
    have safe1 : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ' := by
      rcases back with ⟨h, -⟩ | ⟨_, h, -⟩ <;> exact h.safe
    -- the arenas
    obtain ⟨nov1, bd1, fu1⟩ := okZ'
    obtain ⟨kids1, wf1⟩ := fu1 _ (List.prefix_refl _)
    have Fa : Fr arz ara := BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy
    have Fcb : Fr ara ar1 := BeamcProofs.RouteB.Checker.SrcFrame.gt_call_bif_apply_row _ hcb
    have p01 : absArena arz <+: absArena ar1 := (Fa.trans Fcb).2 nov1 (by have : (absArena ar1).length + 4 < NONE := bd1; omega)
    have n01 : arz.nodes.val <+: ar1.nodes.val := BeamcProofs.SsaSym.Ext.ext_prefix p01
    -- `instr_sym` on `CallBif dst m fn bargs exc` defines `[dst]`
    have hdefs : s.defs.val.map (·.1) = [dst] := by
      cases exc with
      | none =>
        unfold certcheck_mach.path_check.instr_sym at hsym
        simp only [Std.bind_ok] at hsym
        obtain ⟨defs, hd, he⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsym
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective he)
        unfold alloc.vec.Vec.push at hd
        try dsimp only at hd
        split at hd
        · rw [← Result.ok_injective hd]; simp
        · simp at hd
      | some e =>
        unfold certcheck_mach.path_check.instr_sym at hsym
        simp only [Std.bind_ok] at hsym
        obtain ⟨defs, hd, he⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsym
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective he)
        unfold alloc.vec.Vec.push at hd
        try dsimp only at hd
        split at hd
        · rw [← Result.ok_injective hd]; simp
        · simp at hd
    have hrr_len : rr.val.length = 1 := by
      rw [hres_len, ← List.length_map (·.1), hdefs]; rfl
    obtain ⟨r0, hr0⟩ : ∃ r0, rr.val = [r0] := List.length_eq_one_iff.mp hrr_len
    have hres_eq' : rr.val = res.val := congrArg alloc.vec.Vec.val hres_eq
    have hnode4 : ar4.nodes.val[r0.val]? = some (.Val dst) := by
      unfold certcheck_mach.path_check.results_named at hrn
      simp only [Bool.false_eq_true, ↓reduceIte] at hrn
      exact BeamcProofs.SsaSym.Ext.results_are_dsts_at hrn 0
        (by simp [alloc.vec.Vec.deref, hdefs])
        (by simp [alloc.vec.Vec.deref, hr0])
    have hnode : ar1.nodes.val[r0.val]? = some (.Val dst) := by
      by_cases hnone : handler = ssa_sym.sym.NONE
      · rw [(hnone1 hnone).1]; exact hnode4
      · -- Unfold `call_bif_apply_row` to expose `results_named ar4' ...` and `exc_decide ar4' ... = ok (_, ar1, ...)`
        have hcb' := hcb
        unfold certcheck_mach.path_check.call_bif_apply_row at hcb'
        by_cases h1 : ps.next_pair ≥ (X.cert.paths.val[pi.val]).pairs.len
        · rw [if_pos h1] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg h1] at hcb'
        by_cases h2' : ps.next_bar ≥ ps.bars.len
        · rw [if_pos h2'] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg h2'] at hcb'
        obtain ⟨⟨ts_c, ss_c⟩, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
        obtain ⟨b_c, hb_c, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
        obtain ⟨imm_ok, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
        by_cases h3 : (ts_c != b_c.step) = true
        · rw [if_pos h3] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg h3] at hcb'
        by_cases h4 : (ss_c != ps.step) = true
        · rw [if_pos h4] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg h4] at hcb'
        by_cases h5 : (b_c.op != certcheck_mach.path_check.B_CALL_APPLY) = true
        · rw [if_pos h5] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg h5] at hcb'
        by_cases h6 : imm_ok = true
        swap
        · rw [if_neg h6] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_pos h6] at hcb'
        obtain ⟨i1, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
        by_cases h7 : (b_c.args.len != i1) = true
        · rw [if_pos h7] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg h7] at hcb'
        obtain ⟨i4, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
        obtain ⟨⟨m_want, _⟩, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
        obtain ⟨i5, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
        obtain ⟨⟨f_want, ar2'⟩, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
        change (if ar2'.overflow = true then _ else _) = _ at hcb'
        by_cases hov2 : ar2'.overflow = true
        · rw [if_pos hov2] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg hov2] at hcb'
        obtain ⟨m_got, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
        obtain ⟨f_got, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
        by_cases hm : (m_got != m_want) = true
        · rw [if_pos hm] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg hm] at hcb'
        by_cases hf : (f_got != f_want) = true
        · rw [if_pos hf] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg hf] at hcb'
        obtain ⟨⟨ar3', _, ok1⟩, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
        change (if ok1 = true then _ else _) = _ at hcb'
        by_cases hok1 : ok1 = true
        swap
        · rw [if_neg hok1] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_pos hok1] at hcb'
        obtain ⟨b1_c, hb1_c, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
        obtain ⟨res_b, hres_b, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
        obtain ⟨_, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
        obtain ⟨_, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
        obtain ⟨⟨s_i, ar4'⟩, hsy', hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
        change (if ar4'.overflow = true then _ else _) = _ at hcb'
        by_cases hov4 : ar4'.overflow = true
        · rw [if_pos hov4] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg hov4] at hcb'
        change (if (s_i.defs.len != res_b.len) = true then _ else _) = _ at hcb'
        by_cases hlen' : (s_i.defs.len != res_b.len) = true
        · rw [if_pos hlen'] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg hlen'] at hcb'
        obtain ⟨b_rn, hrn', hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
        by_cases hbrn : b_rn = true
        swap
        · rw [if_neg hbrn] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_pos hbrn] at hcb'
        have hh : (handler != ssa_sym.sym.NONE) = true := by simpa [bne_iff_ne] using hnone
        rw [if_pos hh] at hcb'
        obtain ⟨⟨ex, ar5, ps_e, w_e⟩, hex, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
        change (if ex = certcheck_mach.path_check.EXC_RAISED then _ else _) = _ at hcb'
        by_cases hexr : ex = certcheck_mach.path_check.EXC_RAISED
        · rw [if_pos hexr] at hcb'
          obtain ⟨_, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
          exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg hexr] at hcb'
        by_cases hnv : (ex != BeamcCore.CertCheck.opt_verify.VALID) = true
        · rw [if_pos hnv] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg hnv] at hcb'
        obtain ⟨i10, -, hcb1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
        obtain ⟨i11, -, hcb2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb1
        obtain ⟨⟨_, back⟩, -, hcb3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb2
        have hcb3' := Result.ok_injective hcb3
        simp only [Prod.mk.injEq] at hcb3'
        obtain ⟨-, har5, -, -⟩ := hcb3'
        rw [har5] at hex
        have hdefs' : s_i.defs.val.map (·.1) = [dst] := by
          cases exc with
          | none =>
            unfold certcheck_mach.path_check.instr_sym at hsy'
            simp only [Std.bind_ok] at hsy'
            obtain ⟨defs, hd, he⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsy'
            obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective he)
            unfold alloc.vec.Vec.push at hd; try dsimp only at hd
            split at hd
            · rw [← Result.ok_injective hd]; simp
            · simp at hd
          | some e =>
            unfold certcheck_mach.path_check.instr_sym at hsy'
            simp only [Std.bind_ok] at hsy'
            obtain ⟨defs, hd, he⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsy'
            obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective he)
            unfold alloc.vec.Vec.push at hd; try dsimp only at hd
            split at hd
            · rw [← Result.ok_injective hd]; simp
            · simp at hd
        obtain ⟨hlt_b1, hg_b1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb1_c
        have hb1_eq : ps.bars.val[ps.next_bar.val]? = some b1_c :=
          (List.getElem?_eq_getElem hlt_b1).trans (congrArg some hg_b1.symm)
        rw [hbz] at hb1_eq; cases hb1_eq
        have hres_b_eq : res_b = res := by
          unfold alloc.vec.CloneVec.clone at hres_b
          obtain ⟨sv, hsv, hres_b⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hres_b
          have sp := Slice.clone_spec (clone := liftFun1 core.clone.impls.CloneU32.clone) (s := res.slice) (fun _ _ => rfl)
          rw [hsv] at sp
          have hs' := (Aeneas.Std.WP.spec_ok _).mp sp
          subst hs'; have := Result.ok_injective hres_b; subst this; rfl
        have hres_b_val : res_b.val = [r0] := by
          rw [hres_b_eq, ← hres_eq', hr0]
        subst hbrn
        unfold certcheck_mach.path_check.results_named at hrn'
        simp only [Bool.false_eq_true, ↓reduceIte] at hrn'
        have hnode4' : ar4'.nodes.val[r0.val]? = some (.Val dst) :=
          BeamcProofs.SsaSym.Ext.results_are_dsts_at hrn' 0
            (by simp [alloc.vec.Vec.deref, hdefs'])
            (by simp [alloc.vec.Vec.deref, hres_b_val])
        have p41 : absArena ar4' <+: absArena ar1 :=
          (BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_decide _ hex).2 nov1
            (Nat.lt_of_add_right_lt (show (absArena ar1).length + 4 < _ from bd1))
        exact BeamcProofs.CertCheck.AddSound.prefix_getElem? (BeamcProofs.SsaSym.Ext.ext_prefix p41) hnode4'
    let ps1' : certcheck_mach.path_check.P :=
      { ps1 with next_bar := ps.next_bar, next_pair := ps.next_pair, next_dec := ps.next_dec }
    have hbinds : BeamcProofs.SsaSym.Ext.Binds ps ps1' [dst] [r0] := by
      refine ⟨?_, ?_⟩
      · simpa [ps1', BeamcProofs.SsaSym.Ext.envOf] using henv1 r0 (by rw [hr0]; rfl)
      · dsimp only [ps1']; rw [hps1_eq]
    have hps_read : ps1'.readable = ps.readable := by dsimp only [ps1']; rw [hps1_eq]
    -- the environment at the next row
    have envN : EnvDenote (absArena ar1) Es X.f X.entry ps1 σ'.frame.regs (b', k.val + 1) := by
      have envN' : EnvDenote (absArena ar1) Es X.f X.entry ps1' σ'.frame.regs (b', k.val + 1) := by
        rcases back with ⟨retI, pwVal⟩ | ⟨vs, L, vals⟩
        swap
        · rw [L.regs]
          have hd_eq : verifierDestinations (.CallBif dst m fn bargs exc) = [dst] := rfl
          have hv1 : vs.length = 1 := by rw [← L.len, hd_eq]; rfl
          obtain ⟨v0, hv0⟩ : ∃ v0, vs = [v0] := List.length_eq_one_iff.mp hv1
          refine BeamcProofs.SsaSym.Ext.envDenote_writes
            (ps1 := ps) at1.env p01 hsb hins S.uniq (by rw [hd_eq]; rfl) L.len
            (by intro d n h; unfold BeamcProofs.SsaSym.Ext.baseRecipe at h; cases exc <;> simp at h)
            ⟨rfl, rfl⟩ hbinds (fun j d r v hd hr hv => ?_)
          have hj0 : j = 0 := by
            have := (List.getElem?_eq_some_iff.mp hd).1; rw [hd_eq] at this; simp at this; exact this
          subst hj0
          rw [hd_eq] at hd; simp at hd; subst hd
          simp at hr; subst hr
          rw [hv0] at hv; simp at hv; subst hv
          obtain ⟨l3, l3n, l3v⟩ := pendR r0 (by rw [← hres_eq', hr0]; simp) preZ' dst hnode
          obtain ⟨k', ⟨v2, hv2, rfl⟩, hEs, -⟩ := (pend r0.val l3).resolve_left fun ⟨j, hj⟩ => by
            have := BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hj
            rw [hnode] at this; cases this
          have node := BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hv2
          rw [hnode] at node
          simp only [Option.some.injEq, BeamcCore.Opt.ssa_sym.sym.Node.Val.injEq] at node
          subst node
          have hA1 : (absArena ar1)[r0.val]? = some (.val dst.val) := by
            simp only [absArena, List.getElem?_map, hnode]; rfl
          have hlt := (List.getElem?_eq_some_iff.mp hA1).1
          obtain ⟨y, hy, same, rview⟩ := vals _ hbar' 0 dst r0 v0 (by rw [hd_eq]; rfl)
            (by rw [← hres_eq', hr0]; rfl) (by rw [hv0]; rfl) l3 l3n l3v
          have den : denote (absArena ar1) Es r0.val = some y := by
            rw [denote.eq_def, hA1]; show Es.val dst.val = some y; rw [hEs, hy]
          refine ⟨hlt, by omega, ?_, by unfold laneOf; rw [hA1]; rfl⟩
          rw [den]; exact ⟨fun n => by rw [same n], fun r' => by rw [hnames.2.2]; exact rview r'⟩
        refine BeamcProofs.SsaSym.Ext.envDenote_bar
          (ps1 := ps) at1.env p01 hsb hins S.uniq (by simp [verifierDestinations])
          (by simp [verifierDestinations])
          (by intro d n h; unfold BeamcProofs.SsaSym.Ext.baseRecipe at h; cases exc <;> simp at h)
          ⟨rfl, rfl⟩ hbinds
          (fun d r hd hr => ?_) (fun hd => by simp [verifierDestinations] at hd) S.raw
          (by simp [verifierDestinations])
        simp [verifierDestinations] at hd; subst hd
        simp at hr; subst hr
        obtain ⟨l3, l3n, l3v⟩ := pendR r0 (by rw [← hres_eq', hr0]; simp) preZ' dst hnode
        obtain ⟨k', ⟨v2, hv2, rfl⟩, hEs, -⟩ := (pend r0.val l3).resolve_left fun ⟨j, hj⟩ => by
          have := BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hj
          rw [hnode] at this; cases this
        have node := BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hv2
        rw [hnode] at node
        simp only [Option.some.injEq, BeamcCore.Opt.ssa_sym.sym.Node.Val.injEq] at node
        subst node
        obtain ⟨v, hregs⟩ := retI.val dst rfl
        have hA1 : (absArena ar1)[r0.val]? = some (.val dst.val) := by
          simp only [absArena, List.getElem?_map, hnode]; rfl
        have hlt := (List.getElem?_eq_some_iff.mp hA1).1
        refine ⟨v, hlt, by omega, ?_, by unfold laneOf; rw [hA1]; rfl, hregs⟩
        rw [denote.eq_def, hA1]; show Es.val dst.val = some v
        rw [hEs, pwVal dst r0 rfl ⟨_, hbar', by rw [← hres_eq', hr0]⟩ l3 l3n l3v, hregs]
        simp [BeamcProofs.Spec.FullMachine.RegFile.write]
      exact BeamcProofs.SsaSym.Ext.envDenote_keep envN' rfl rfl
    have evn : excVn psT ps' npin vn = vn := by
      refine excVn_eq fun x hp hres hvn => ?_
      obtain ⟨bar, hb, r, hrm, rfl⟩ := id hres
      rw [hbar'] at hb; obtain rfl := Option.some.inj hb; simp only at hrm
      have hr_eq : r = r0 := by rw [← hres_eq', hr0] at hrm; exact List.mem_singleton.mp hrm
      subst r
      obtain ⟨l3, l3n, l3v⟩ := pendR r0 (by rw [← hres_eq', hr0]; simp) preZ' dst hnode
      obtain ⟨k', ⟨v2, hv2, rfl⟩, -, hvx⟩ := (pend r0.val l3).resolve_left fun ⟨j, hj⟩ => by
        have := BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hj
        rw [hnode] at this; cases this
      have node := BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hv2
      rw [hnode] at node
      simp only [Option.some.injEq, BeamcCore.Opt.ssa_sym.sym.Node.Val.injEq] at node
      subst node
      rcases back with ⟨retI, pwVal⟩ | ⟨vs, L, vals⟩
      · obtain ⟨v, hregs⟩ := retI.val dst rfl
        rw [pwVal dst r0 rfl ⟨_, hbar', by rw [← hres_eq', hr0]⟩ l3 l3n l3v, hregs, hvn] at hvx
        simp [BeamcProofs.Spec.FullMachine.RegFile.write] at hvx
      · have hv1 : vs.length = 1 := by rw [← L.len]; rfl
        obtain ⟨v0, hv0⟩ : ∃ v0, vs = [v0] := List.length_eq_one_iff.mp hv1
        obtain ⟨y, hy, -⟩ := vals _ hbar' 0 dst r0 v0 rfl
          (by rw [← hres_eq', hr0]; rfl) (by rw [hv0]; rfl) l3 l3n l3v
        rw [hy, hvn] at hvx; simp at hvx
    rw [evn]
    have hps := BeamcProofs.CertCheck.EventBarrier.tgtEvent_barrier_ps hte
    have typed1 := typed_of_accepted hA _ _ _ hs _ _ _ _ syZ'
    have rows' : SrcRows X pi (cutBlock X c) arS0 psS0 wS0 b' k1.val ar1 { ps1 with step := st1 } :=
      srcRows_row (hpc := hpc) (hpx := hpx) h1 h2'
    refine ⟨b', k1.val, ar1, { ps1 with step := st1 }, Es, σ',
      ⟨sil0, .inr ⟨rows', fun _ => hne, by simp only; omega⟩⟩,
      syZ', by rw [hlen']; simp only; omega,
      md1.trans at1.md, by rw [pc1, at1.pc, hk1v]; omega,
      by rw [hk1v]; exact BeamcProofs.SsaSym.Ext.envDenote_keep envN rfl rfl,
      S.envT, S.literals, hnames, ValLinkV.grow n01 vin link,
      (by
        intro i t v hd hv
        have h0 := DeadIsMapGet.grow n01 vin noDead i t v hd hv
        refine ⟨?_, ?_⟩
        · obtain ⟨bar, hb, hop, himm, hr⟩ := h0.1
          exact ⟨bar, hps.2 bar hb, hop, himm, hr⟩
        · exact h0.2),
      pend.of_push n01 hps.1 hps.2, ?_,
      by rw [hk1v]; exact BeamcProofs.SsaSym.Ext.preach_row hsb hkn at1.reach, safe1⟩
    refine ⟨(at1.ok.2.2.2.1.prefix p01).dec (BeamcProofs.SsaSym.Ext.NewDec.of_eq hdec1), ?_⟩
    intro s0 lit pol ep hle hlt
    have lg : Log { ps1 with step := st1 } = Log ps := logZ'.trans logZ.symm
    simp only [Prod.mk.injEq] at lg
    have hle' : certcheck_mach.path_check.lit_ep_of ps s0 = ok (some (lit, pol, ep)) := by
      rw [← hle]
      simp only [certcheck_mach.path_check.lit_ep_of, certcheck_mach.path_check.lit_ep_of_loop,
        certcheck_mach.path_check.lit_ep_of_loop.body, lg.2.2.1]
    have ok1 := epochOk_at at1.ok hbz hle' (by simp only; omega)
    exact EpochOk.lits lg.1 lg.2.1 lg.2.2.1 lg.2.2.2.1 lg.2.2.2.2.1 lg.2.2.2.2.2.1 lg.2.2.2.2.2.2
      (ok1.extend n01 at1.ok.1 kids1 wf1.1 typed1 S.envT)

end BeamcProofs.CertCheck.CutWalk
