import BeamcProofs.CertCheck.BarrierReady
import BeamcProofs.CertCheck.BarStepOnce
import BeamcProofs.CertCheck.AliveStep
import BeamcProofs.CertCheck.PairedDisj
import BeamcProofs.CertCheck.PendFreeStart
import BeamcProofs.CertCheck.ExcVn
import BeamcProofs.CertCheck.RetWord
import BeamcProofs.CertCheck.SrcSteps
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
result; or `ExcRet`). That the row binds its own destination's leaf (SRC-ROW-AT-DST) and a `Send`'s destination has its message's
type (SEND-TYPE) are the row's checks (`SrcRowBarrier.BarBinds`).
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
open BeamcProofs.SsaSym.Ext (absArena absNode EnvDenote envOf Log BarBinds)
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
      obtain ⟨_, _, _, w1, ar3, st0', env, rd, ar4, br, bf, trs, al, -, -, hpr, -, -, hw⟩ := ht
      obtain ⟨_, _, crun⟩ := ct
      have c0 : CurRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
          { step := 0#u32, choice := 0#u32 } tr := by
        unfold CurRun
        simpa [BeamcProofs.Ssa.deref_val] using crun
      have no4 : ar4.overflow = false :=
        BeamcProofs.CertCheck.LiveWalk.ovf_of_grows
          (walkRun_grow R gcG (barGrows gcG) ((hw.iter hi).event hte) (.inl rfl)) no2
      refine ⟨⟨e, he, fun b hb hbs => barStep_once sf (WalkRun.iter hw hi) rfl c0 rfl b hb (hbs.trans hes),
        t, hin, rfl⟩, ?_, ?_⟩
      · rintro ⟨e', he', hn, u, hu, hut⟩
        obtain rfl : u = t := UScalar.eq_of_val_eq hut
        rw [BeamcProofs.CertCheck.ResVal.tgtEvent_barRes hte] at he'
        have hbr := BeamcProofs.CertCheck.ResVal.walkRun_barRes hw
        obtain rfl := BeamcProofs.CertCheck.PairedVal.paired_results_disj hpr no4 e (by rw [hbr] at he; exact he)
          e' (by rw [hbr] at he'; exact he') u hin hu
        exact hn _ (by rw [hb1]; exact List.mem_append_right _ (List.mem_singleton_self _)) hes.symm
      · have hval := BeamcProofs.CertCheck.ResVal.resVal_run R gcG (WalkRun.iter hw hi)
          (.inr fun _ h => by cases h)
          (BeamcProofs.CertCheck.PendFreeStart.resVal_start (ps := startP env rd lits bf br trs al) rfl hpr no4)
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
returned value on the row's destination, a `Send`'s message on its own (that the prophecy names it is
`RetWord.pwVal_at`). -/
structure SrcRet (runtime : Runtime World) (code : FullSsa.Program) (entry : List BeamcCore.Opt.ssa.ValId)
    (ins : BeamcCore.Opt.ssa.SsaInstr) (σ σ' : State World) : Prop where
  md : σ'.currentModule = σ.currentModule
  pc : σ'.frame.point.pc = σ.frame.point.pc + 1
  none' : verifierDestinations ins = [] → σ'.frame.regs = σ.frame.regs
  val : ∀ d, verifierDestinations ins = [d] → ∃ v, σ'.frame.regs = σ.frame.regs.write (slot entry d) v ∧
    ∀ dst dest msg reds, ins = .Send dst dest msg reds → σ.frame.regs (slot entry msg) = some v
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
  exc : ∃ d a x, ins = .Prim d .GetException a x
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

/-- An `Add` / `Sub`'s key is an arithmetic barrier's. -/
theorem key_arith {ins : BeamcCore.Opt.ssa.SsaInstr} {key}
    (h : certcheck_mach.path_check.barrier_key ins = ok (some key))
    (na : ¬ BeamcProofs.CertCheck.BarrierRow.IsArith key.1) : BeamcProofs.SsaSym.Ext.addSub ins = false := by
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
  all_goals rfl

/-- **The row that pairs a barrier is no `Add` / `Sub`** (`LinkOk.noArith`). -/
theorem pair_notArith {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps1 : certcheck_mach.path_check.P} {key} {w w1 : Std.U64}
    {r : alloc.vec.Vec Std.U32} (h : certcheck_mach.path_check.pair_barrier ar f px ps key w = ok (some r, ar1, ps1, w1))
    {ins : BeamcCore.Opt.ssa.SsaInstr} (hkey : certcheck_mach.path_check.barrier_key ins = ok (some key))
    {bar} (hb : ps.bars.val[ps.next_bar.val]? = some bar)
    (na : ¬ BeamcProofs.CertCheck.BarrierRow.IsArith bar.op) : BeamcProofs.SsaSym.Ext.addSub ins = false := by
  obtain ⟨bar', hb', e⟩ := pair_bar_op h
  rw [hb] at hb'
  cases hb'
  exact key_arith hkey (e ▸ na)

/-- **The walk stops at no arithmetic barrier.** -/
theorem CutCtx.LinkOk.op {X : CutCtx World} (lk : X.LinkOk) {ci : Std.Usize} (hsg : ci.val < X.segs.val.length)
    {choices : Slice Std.U32} {y : BeamcProofs.RouteB.Checker.Walk.WState} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor} {step op imm args}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val] choices y
      (ar, st, cur, .Barrier step op imm args, false)) : ¬ BeamcProofs.CertCheck.BarrierRow.IsArith op := by
  obtain ⟨stp, imm', args', roots', hs, hk⟩ := BeamcProofs.CertCheck.CutEndLabel.barrierEv_step hi
  exact lk.noArith _ (List.getElem_mem hsg) stp (List.mem_of_getElem? hs) _ _ _ _ hk

set_option maxHeartbeats 3000000 in
theorem pair_results_left_nil {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ss : Std.U32} {seen : alloc.vec.Vec Std.U32} {r}
    {bu k : Std.Usize} (h : certcheck_mach.path_check.pair_results ar f pc ss seen = ok r)
    (hrow : certcheck_mach.path_check.src_row_at f pc ss = ok (some (bu, k, true)))
    {vs : alloc.vec.Vec Std.U32} (hv : r.1 = core.result.Result.Ok (some vs)) :
    vs.val = [] := by
  unfold certcheck_mach.path_check.pair_results at h
  peel_bind h as o with ho
  rw [hrow] at ho
  have := Result.ok_injective ho
  subst this
  peel_bind h as sb
  peel_bind h as row
  peel_bind h as send
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · ok_inj h; subst h; simp at hv
  · peel_bind h as o1
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · ok_inj h; subst h; simp at hv
    · rw [if_pos rfl] at h
      ok_inj h; subst h; simp only [core.result.Result.Ok.injEq, Option.some.injEq] at hv
      subst hv; simp [alloc.vec.Vec.new]

set_option maxHeartbeats 2000000 in
theorem paired_results_from_left {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {px : BeamcCore.Opt.certfmt.PathExt}
    {rd : Slice Bool} {out : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)}
    (h : certcheck_mach.path_check.paired_results ar f pc px rd = ok (some out, ar')) :
    ∀ e ∈ out.val, ∃ (i : Nat) (p : Std.U32 × Std.U32) (x : Std.Usize × Std.Usize × Bool),
      px.pairs.val[i]? = some p ∧ e.1 = p.1 ∧ certcheck_mach.path_check.src_row_at f pc p.2 = ok (some x) ∧
        (x.2.2 = true → e.2.val = []) := by
  unfold certcheck_mach.path_check.paired_results at h
  peel_bind h as seen0 with hsn
  peel_bind h as ⟨ar1, out1, ok1⟩ with hl
  have inv : ∀ e ∈ out1.val, ∃ (i : Nat) (p : Std.U32 × Std.U32) (x : Std.Usize × Std.Usize × Bool),
      px.pairs.val[i]? = some p ∧ e.1 = p.1 ∧
        certcheck_mach.path_check.src_row_at f pc p.2 = ok (some x) ∧
        (x.2.2 = true → e.2.val = []) := by
    unfold certcheck_mach.path_check.paired_results_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun s => ∀ e ∈ s.2.1.val, ∃ (i : Nat) (p : Std.U32 × Std.U32) (x : Std.Usize × Std.Usize × Bool),
        px.pairs.val[i]? = some p ∧ e.1 = p.1 ∧
          certcheck_mach.path_check.src_row_at f pc p.2 = ok (some x) ∧
          (x.2.2 = true → e.2.val = []))
      (fun s => ∀ e ∈ s.2.1.val, ∃ (i : Nat) (p : Std.U32 × Std.U32) (x : Std.Usize × Std.Usize × Bool),
        px.pairs.val[i]? = some p ∧ e.1 = p.1 ∧
          certcheck_mach.path_check.src_row_at f pc p.2 = ok (some x) ∧
          (x.2.2 = true → e.2.val = []))
      ?_ ?_ _ _ (fun e he => by simp [alloc.vec.Vec.new] at he) hl
    · rintro ⟨a, ou, sn, k1, i⟩ x' hou step
      unfold certcheck_mach.path_check.paired_results_loop.body at step
      dsimp only at step
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · rw [ite_eq_iff] at step
        rcases step with ⟨-, step⟩ | ⟨-, step⟩
        · peel_bind step as ⟨ts, ss⟩ with hq
          obtain ⟨hlt, eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hq
          peel_bind step as ⟨r, a1, sn1⟩ with hp
          change (Std.bind _ _) = _ at step
          peel_bind step as ⟨a2, ou1, ok2, sn2⟩ with hm
          peel_bind step as i2
          ok_inj step; subst step
          have row := @BeamcProofs.CertCheck.CutWalk.pair_results_row _ _ _ _ _ _ hp
          simp only at row
          rcases r with o | _
          · change (Std.bind _ _) = _ at hm
            peel_bind hm as v with hpush
            ok_inj hm
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
            rcases o with _ | vs
            · ok_inj hpush; subst hpush
              exact hou
            · obtain ⟨⟨bu, kk, lf⟩, hx⟩ := row (vs := vs) rfl
              rw [BeamcProofs.Ssa.push_ok _ _ _ hpush]
              intro e he
              rcases List.mem_append.mp he with he | he
              · exact hou e he
              · simp only [List.mem_singleton] at he
                subst he
                refine ⟨i.val, (ts, ss), (bu, kk, lf), by rw [List.getElem?_eq_getElem hlt, ← eq], rfl, hx, fun hlf => ?_⟩
                subst hlf
                exact pair_results_left_nil hp hx rfl
          · ok_inj hm
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
            exact hou
        · simp at step
      · simp at step
    · rintro ⟨a, ou, sn, k1, i⟩ y hou step
      unfold certcheck_mach.path_check.paired_results_loop.body at step
      dsimp only at step
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · rw [ite_eq_iff] at step
        rcases step with ⟨-, step⟩ | ⟨-, step⟩
        · peel_bind step as ⟨ts, ss⟩
          peel_bind step as ⟨r, a1, sn1⟩
          change (Std.bind _ _) = _ at step
          peel_bind step as ⟨a2, ou1, ok2, sn2⟩
          peel_bind step as i2
          simp at step
        · ok_inj step; subst step; exact hou
      · ok_inj step; subst step; exact hou
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · ok_inj h
    simp only [Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact inv
  · ok_inj h; simp at h

theorem walkRun_append_mstep {s : opt_verify.seg.Segment} {ch : Slice Std.U32}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    {a b : BeamcProofs.CertCheck.WalkRecord.RState}
    (h : Relation.ReflTransGen (BeamcProofs.CertCheck.WalkRecord.MStep s ch) a b)
    {n : Nat} (w : WalkRun s ch x0 ps0 n a.1 a.2) :
    ∃ n', WalkRun s ch x0 ps0 n' b.1 b.2 := by
  induction h with
  | refl => exact ⟨n, w⟩
  | @tail u v _ hs ih =>
    obtain ⟨nu, wu⟩ := ih
    cases hs with
    | iter hi => exact ⟨nu + 1, wu.iter hi⟩
    | event hte => exact ⟨nu, wu.event hte⟩

theorem bars_pairwise_lt {s : opt_verify.seg.Segment}
    (sf : BeamcProofs.CertCheck.BarStepOnce.SegFwd s) {ch : Slice Std.U32}
    {tr : List (Nat × Nat)} {x0 : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps0 : certcheck_mach.path_check.P} {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps : certcheck_mach.path_check.P}
    (w : WalkRun s ch x0 ps0 n y ps) (h0 : x0.2.2.2.2 = true) (c0 : CurRun s ch x0.2.2.1 tr)
    (hb0 : ps0.bars.val = []) :
    ps.bars.val.Pairwise (fun a b => a.step.val < b.step.val) := by
  induction w with
  | refl => rw [hb0]; exact .nil
  | iter _ _ ih => exact ih
  | @event n' ar st cur ev ps' ar2 st2 ps1 cur2 w' hte ih =>
    have B := BeamcProofs.CertCheck.BarStepOnce.barsBelow_walk sf w' h0 c0 hb0
    cases ev with
    | Barrier step op imm args =>
      obtain ⟨_, _, _, _, -, -, -, hbars⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish hte
      have heq_step : cur.step = step := by
        have I := BeamcProofs.CertCheck.CutEndLabel.runInv_walk w' h0 c0
        rcases I.2 rfl with ⟨_, h, -⟩ | ⟨hm, -⟩ | ⟨_, _, _, _, h, _, -⟩ | ⟨_, h, -⟩
        · cases h
        · rcases hm with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> cases h
        · simp only [certcheck_mach.Ev.Barrier.injEq] at h; exact h.1.symm
        · cases h
      rw [hbars]
      refine List.pairwise_append.mpr ⟨ih, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb
      subst hb
      have hlt := B.1 (fun _ _ he => by cases he) a ha
      simpa [heq_step] using hlt
    | Branch _ _ _ =>
      unfold certcheck_mach.path_check.tgt_event at hte
      dsimp only at hte
      peel_bind hte
      peel_bind hte
      ok_inj hte
      obtain ⟨-, -, -, rfl, -⟩ := hte
      exact ih
    | Fails _ _ _ =>
      unfold certcheck_mach.path_check.tgt_event at hte
      dsimp only at hte
      peel_bind hte
      peel_bind hte
      rw [ite_eq_iff] at hte
      rcases hte with ⟨-, hte⟩ | ⟨-, hte⟩
      · ok_inj hte
        exact absurd hte.1.1 (by unfold certcheck.CC_END opt_verify.VALID; decide)
      · ok_inj hte
        obtain ⟨-, -, -, rfl, -⟩ := hte
        exact ih
    | Gc _ =>
      unfold certcheck_mach.path_check.tgt_event at hte
      dsimp only at hte
      iterate 9 peel_bind hte
      ok_inj hte
      obtain ⟨-, -, -, rfl, -⟩ := hte
      exact ih
    | End _ _ =>
      unfold certcheck_mach.path_check.tgt_event at hte; simp at hte
    | Bad _ =>
      simp only [certcheck_mach.path_check.tgt_event] at hte
      ok_inj hte
      obtain ⟨-, -, -, rfl, -⟩ := hte
      exact ih

set_option maxHeartbeats 2000000 in
theorem src_row_at_left {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ss : Std.U32} {BI S k : Nat}
    (cS : Cnt f pc BI S) {i arm fr0 : Std.U32} {sb : BeamcCore.Opt.ssa.SsaBlock}
    (h1 : pc.f_blocks.val[BI]? = some i) (h2 : f.blocks.val[i.val]? = some sb)
    (h3 : pc.f_arms.val[BI]? = some arm) (h4 : opt_verify.cut.failure_row sb arm = ok fr0)
    (hss : ss.val = S + k) (hk : k < sb.instrs.val.length)
    (hfr_ne : fr0 ≠ ssa_sym.sym.NONE) (hfr_k : k = fr0.val)
    {o : Option (Std.Usize × Std.Usize × Bool)} (h : certcheck_mach.path_check.src_row_at f pc ss = ok o) :
    ∃ b' k', o = some (b', k', true) := by
  have cS_before : ∀ {bj s' : Nat}, Cnt f pc bj s' → ∀ bi < bj,
      ∃ i sb arm fr, pc.f_blocks.val[bi]? = some i ∧ f.blocks.val[i.val]? = some sb ∧
        pc.f_arms.val[bi]? = some arm ∧ opt_verify.cut.failure_row sb arm = ok fr := by
    intro bj s' hc
    induction hc with
    | zero => intro bi hb; omega
    | @next bj' t i' arm' fr' sb' c' q1' q2' q3' q4' ih =>
      intro bi hb
      rcases Nat.lt_or_ge bi bj' with lt | ge
      · exact ih bi lt
      · obtain rfl : bi = bj' := by omega
        exact ⟨i', sb', arm', fr', q1', q2', q3', q4'⟩
  have all : ∀ bi ≤ BI, ∃ i sb arm fr, pc.f_blocks.val[bi]? = some i ∧ f.blocks.val[i.val]? = some sb ∧
      pc.f_arms.val[bi]? = some arm ∧ opt_verify.cut.failure_row sb arm = ok fr := by
    intro bi hb
    rcases Nat.lt_or_ge bi BI with lt | ge
    · exact cS_before cS bi lt
    · obtain rfl : bi = BI := by omega
      exact ⟨i, sb, arm, fr0, h1, h2, h3, h4⟩
  have bss : ss.val < 4294967296 := by scalar_tac
  unfold certcheck_mach.path_check.src_row_at at h
  peel_bind h as ⟨out, bad⟩ with hl
  have post : bad = false ∧ ∃ b' k', out = some (b', k', true) := by
    unfold certcheck_mach.path_check.src_row_at_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun x => x.2.2.1 = false ∧ ((x.2.1 = none ∧ x.2.2.2.val ≤ BI ∧ Cnt f pc x.2.2.2.val x.1.val) ∨
        ∃ b' k', x.2.1 = some (b', k', true)))
      (fun y => y.2 = false ∧ ∃ b' k', y.1 = some (b', k', true)) ?_ ?_ _ _
      ⟨rfl, .inl ⟨rfl, by simp, by first | exact Cnt.zero | simpa using (Cnt.zero (f := f) (pc := pc))⟩⟩ hl
    · rintro ⟨st, ou, bd, bi⟩ ⟨st', ou', bd', bi'⟩ ⟨hbd, inv⟩ step
      unfold certcheck_mach.path_check.src_row_at_loop.body at step
      dsimp only at step hbd inv ⊢
      subst hbd
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      swap
      · simp at step
      rw [ite_eq_iff] at step
      rcases step with ⟨hou, step⟩ | ⟨-, step⟩
      swap
      · simp at step
      rw [ite_eq_iff] at step
      rcases step with ⟨hbad, -⟩ | ⟨-, step⟩
      · cases hbad
      obtain ⟨rfl, hle, c⟩ : ou = none ∧ bi.val ≤ BI ∧ Cnt f pc bi.val st.val := by
        rcases inv with inv | ⟨_, _, rfl⟩
        · exact inv
        · simp [core.option.Option.is_none] at hou
      obtain ⟨i0, sb0, arm0, fr, q1, q2, q3, q4⟩ := all bi.val hle
      peel_bind step as i1 with hi1
      obtain ⟨l1, e1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi1
      obtain rfl : i1 = i0 := by
        rw [List.getElem?_eq_getElem l1, ← e1] at q1
        exact Option.some.inj q1
      peel_bind step as b1 with hb1
      have hb1v := BeamcProofs.SsaSym.Ext.cast_usize_val hb1
      peel_bind step as ⟨s1, o1, d1⟩ with hm
      peel_bind step as bi1 with hbi1
      have hbi1v := BeamcProofs.CertCheck.RegRoles.add1 hbi1
      ok_inj step
      obtain ⟨es, eo, ed, eb⟩ := step
      rw [← es, ← eo, ← ed, ← eb]
      clear es eo ed eb
      rw [ite_eq_iff] at hm
      rcases hm with ⟨g, -⟩ | ⟨-, hm⟩
      · exfalso
        have g' : f.blocks.val.length ≤ b1.val := g
        have := (List.getElem?_eq_some_iff.mp q2).1
        omega
      rw [ite_eq_iff] at hm
      rcases hm with ⟨g, -⟩ | ⟨-, hm⟩
      · exfalso
        have g' : pc.f_arms.val.length ≤ bi.val := g
        have := (List.getElem?_eq_some_iff.mp q3).1
        omega
      peel_bind hm as sb1 with hsb'
      obtain ⟨l2, e2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb'
      obtain rfl : sb1 = sb0 := by
        rw [← hb1v, List.getElem?_eq_getElem l2, ← e2] at q2
        exact Option.some.inj q2
      peel_bind hm as arm1 with harm'
      obtain ⟨l3, e3⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ harm'
      obtain rfl : arm1 = arm0 := by
        rw [List.getElem?_eq_getElem l3, ← e3] at q3
        exact Option.some.inj q3
      peel_bind hm as fr' with hfr
      obtain rfl : fr = fr' := Result.ok_injective (q4.symm.trans hfr)
      peel_bind hm as n with hn
      peel_bind hm as out2 with ho
      peel_bind hm as i5 with hi5
      peel_bind hm as st2 with hst2
      peel_bind hm as st3 with hst3
      have e := Result.ok_injective hm
      simp only [Prod.mk.injEq] at e
      rw [← e.1, ← e.2.1, ← e.2.2]
      clear e hm
      refine ⟨rfl, ?_⟩
      have hnv : (fr = ssa_sym.sym.NONE ∧ n.val = sb1.instrs.val.length ∧
            width sb1 fr = sb1.instrs.val.length + 1) ∨
          (fr ≠ ssa_sym.sym.NONE ∧ n.val = fr.val + 1 ∧ width sb1 fr = fr.val + 1) := by
        rw [ite_eq_iff] at hn
        rcases hn with ⟨c, hn⟩ | ⟨c, hn⟩
        · have c' : fr ≠ ssa_sym.sym.NONE := by simpa using c
          peel_bind hn as j with hj
          exact .inr ⟨c', by rw [BeamcProofs.CertCheck.RegRoles.add1 hn, BeamcProofs.SsaSym.Ext.cast_usize_val hj], if_neg c'⟩
        · have c' : fr = ssa_sym.sym.NONE := Classical.byContradiction fun g => c (by simpa using g)
          exact .inl ⟨c', congrArg UScalar.val (Result.ok_injective hn).symm, if_pos c'⟩
      have bst : st.val < 4294967296 := by scalar_tac
      by_cases hlt : bi.val < BI
      · left
        have c' : Cnt f pc (bi.val + 1) (st.val + width sb1 fr) := .next c q1 q2 q3 q4
        have m := cS.mono c' (by omega)
        have ho' : out2 = none := by
          rw [ite_eq_iff] at ho
          rcases ho with ⟨c1, ho⟩ | ⟨-, ho⟩
          · peel_bind ho as j with hj
            peel_bind ho as j1 with hj1
            rw [ite_eq_iff] at ho
            rcases ho with ⟨c2, ho⟩ | ⟨-, ho⟩
            · exfalso
              have a := BeamcProofs.SsaSym.Ext.cast_usize_val hj1
              have b := BeamcProofs.CertCheck.RegRoles.sub32 hj
              have c2' : j1.val < n.val := c2
              have c1' : st.val ≤ ss.val := c1
              rcases hnv with ⟨-, a1, b1⟩ | ⟨-, a1, b1⟩ <;> omega
            · exact (Result.ok_injective ho).symm
          · exact (Result.ok_injective ho).symm
        have s2 : st2.val = min 4294967295 (st.val + i5.val) := by
          rw [← Result.ok_injective hst2]; exact BeamcProofs.CertCheck.CutWalk.sat_val _ _
        have s3 : (fr = ssa_sym.sym.NONE ∧ st3.val = min 4294967295 (st2.val + 1)) ∨
            (fr ≠ ssa_sym.sym.NONE ∧ st3.val = st2.val) := by
          rw [ite_eq_iff] at hst3
          rcases hst3 with ⟨c, h⟩ | ⟨c, h⟩
          · exact .inr ⟨by simpa using c, congrArg UScalar.val (Result.ok_injective h).symm⟩
          · refine .inl ⟨Classical.byContradiction fun g => c (by simpa using g), ?_⟩
            have one : (1#u32 : Std.U32).val = 1 := by first | rfl | simp
            have := BeamcProofs.CertCheck.CutWalk.sat_val st2 1#u32
            rw [one] at this
            rw [← Result.ok_injective h]; exact this
        have n32 : n.val < 4294967296 := by
          rcases hnv with ⟨-, a, b⟩ | ⟨-, a, b⟩ <;> omega
        have i5v := BeamcProofs.CertCheck.CutWalk.usize_u32 hi5 n32
        have e3 : st3.val = st.val + width sb1 fr := by
          rcases hnv with ⟨g, a, b⟩ | ⟨g, a, b⟩ <;> rcases s3 with ⟨g', s3⟩ | ⟨g', s3⟩
          · omega
          · exact absurd g g'
          · exact absurd g' g
          · omega
        refine ⟨ho', by omega, ?_⟩
        rw [hbi1v, e3]
        exact c'
      · right
        obtain rfl : BI = bi.val := by omega
        have es := cS.det c
        obtain rfl := Option.some.inj (h1.symm.trans q1)
        obtain rfl := Option.some.inj (h2.symm.trans q2)
        obtain rfl := Option.some.inj (h3.symm.trans q3)
        obtain rfl := Result.ok_injective (h4.symm.trans q4)
        have kn : k < n.val := by
          rcases hnv with ⟨g, -, -⟩ | ⟨-, a, -⟩
          · exact absurd g hfr_ne
          · omega
        rw [ite_eq_iff] at ho
        rcases ho with ⟨-, ho⟩ | ⟨c1, -⟩
        swap
        · exact (c1 (show st.val ≤ ss.val by omega)).elim
        peel_bind ho as j with hj
        have b := BeamcProofs.CertCheck.RegRoles.sub32 hj
        peel_bind ho as j1 with hj1
        have a := BeamcProofs.SsaSym.Ext.cast_usize_val hj1
        rw [ite_eq_iff] at ho
        rcases ho with ⟨-, ho⟩ | ⟨c2, -⟩
        swap
        · exact (c2 (show j1.val < n.val by omega)).elim
        peel_bind ho as k1 with hk1
        have a1 := BeamcProofs.SsaSym.Ext.cast_usize_val hk1
        peel_bind ho as i7 with hi7
        have hfr0_lt : fr0.val < 4294967296 := by scalar_tac
        have hk1_eq : k1.val = fr0.val := by omega
        have a7 : i7.val = k1.val := by
          have := Result.ok_injective hi7
          rw [← this]
          exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp [UScalar.max, UScalarTy.numBits]; omega)
        have heq7 : i7 = fr0 := UScalar.eq_of_val_eq (by omega)
        have ho_eq := (Result.ok_injective ho).symm
        rw [heq7] at ho_eq
        exact ⟨b1, k1, by simpa using ho_eq⟩
    · rintro ⟨st, ou, bd, bi⟩ ⟨o1, d1⟩ ⟨hbd, inv⟩ step
      unfold certcheck_mach.path_check.src_row_at_loop.body at step
      dsimp only at step hbd inv ⊢
      subst hbd
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨g, step⟩
      · rw [ite_eq_iff] at step
        rcases step with ⟨-, step⟩ | ⟨g, step⟩
        · rw [ite_eq_iff] at step
          rcases step with ⟨hbad, -⟩ | ⟨-, step⟩
          · cases hbad
          · peel_bind step as i1
            peel_bind step as b1
            peel_bind step as ⟨s1, o1', d1'⟩
            peel_bind step as bi1
            simp at step
        · ok_inj step
          obtain ⟨rfl, rfl⟩ := step
          refine ⟨rfl, ?_⟩
          rcases inv with ⟨rfl, -⟩ | h'
          · simp [core.option.Option.is_none] at g
          · exact h'
      · rcases inv with ⟨-, hle, -⟩ | h'
        · exfalso
          have hg' : pc.f_blocks.val.length ≤ bi.val := Nat.le_of_not_lt g
          have := (List.getElem?_eq_some_iff.mp h1).1; omega
        · ok_inj step
          obtain ⟨rfl, rfl⟩ := step
          exact ⟨rfl, h'⟩
  change (if bad = true then _ else _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨hbad, -⟩ | ⟨-, h⟩
  · exact absurd (hbad ▸ post.1) (by decide)
  · rw [← Result.ok_injective h]; exact post.2

variable {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
  {pc : BeamcCore.Opt.opt_verify.cut.PathCert}


private theorem pair_results_send_none {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ss : Std.U32} {seen : alloc.vec.Vec Std.U32} {r}
    {bu k : Std.Usize} {lf : Bool} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {a b c : BeamcCore.Opt.ssa.ValId} {d : Bool}
    (h : certcheck_mach.path_check.pair_results ar f pc ss seen = ok r)
    (hrow : certcheck_mach.path_check.src_row_at f pc ss = ok (some (bu, k, lf)))
    (hsb : f.blocks.val[bu.val]? = some sb)
    (hins : sb.instrs.val[k.val]? = some (.Send a b c d))
    {vs : alloc.vec.Vec Std.U32} (hv : r.1 = core.result.Result.Ok (some vs)) :
    False := by
  unfold certcheck_mach.path_check.pair_results at h
  peel_bind h as o with ho
  rw [hrow] at ho
  have := Result.ok_injective ho
  subst this
  peel_bind h as sb' with hsb'
  obtain ⟨_, hsb_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb'
  have hsb_eq' : sb' = sb := Option.some.inj ((by rw [hsb_eq] : f.blocks.val[bu.val]? = some sb').symm.trans hsb)
  subst sb'
  peel_bind h as row with hrow'
  obtain ⟨_, hrow_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hrow'
  have hrow_eq' : row = .Send a b c d :=
    Option.some.inj ((by rw [hrow_eq] : sb.instrs.val[k.val]? = some row).symm.trans hins)
  subst row
  peel_bind h as send with hsend
  simp only [Result.ok.injEq] at hsend
  subst hsend
  rw [if_pos rfl] at h
  ok_inj h; subst h; simp at hv

private theorem paired_results_not_send {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {px : BeamcCore.Opt.certfmt.PathExt}
    {rd : Slice Bool} {out : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)}
    (h : certcheck_mach.path_check.paired_results ar f pc px rd = ok (some out, ar')) :
    ∀ e ∈ out.val, ∃ (i : Nat) (p : Std.U32 × Std.U32) (bu k : Std.Usize) (lf : Bool),
      px.pairs.val[i]? = some p ∧ e.1 = p.1 ∧
      certcheck_mach.path_check.src_row_at f pc p.2 = ok (some (bu, k, lf)) ∧
      ∀ (sb : BeamcCore.Opt.ssa.SsaBlock) (a b c : BeamcCore.Opt.ssa.ValId) (d : Bool),
        f.blocks.val[bu.val]? = some sb → sb.instrs.val[k.val]? = some (.Send a b c d) → False := by
  unfold certcheck_mach.path_check.paired_results at h
  peel_bind h as seen0 with hsn
  peel_bind h as ⟨ar1, out1, ok1⟩ with hl
  have inv : ∀ e ∈ out1.val, ∃ (i : Nat) (p : Std.U32 × Std.U32) (bu k : Std.Usize) (lf : Bool),
      px.pairs.val[i]? = some p ∧ e.1 = p.1 ∧
      certcheck_mach.path_check.src_row_at f pc p.2 = ok (some (bu, k, lf)) ∧
      ∀ (sb : BeamcCore.Opt.ssa.SsaBlock) (a b c : BeamcCore.Opt.ssa.ValId) (d : Bool),
        f.blocks.val[bu.val]? = some sb → sb.instrs.val[k.val]? = some (.Send a b c d) → False := by
    unfold certcheck_mach.path_check.paired_results_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun s => ∀ e ∈ s.2.1.val, ∃ (i : Nat) (p : Std.U32 × Std.U32) (bu k : Std.Usize) (lf : Bool),
        px.pairs.val[i]? = some p ∧ e.1 = p.1 ∧
        certcheck_mach.path_check.src_row_at f pc p.2 = ok (some (bu, k, lf)) ∧
        ∀ (sb : BeamcCore.Opt.ssa.SsaBlock) (a b c : BeamcCore.Opt.ssa.ValId) (d : Bool),
          f.blocks.val[bu.val]? = some sb → sb.instrs.val[k.val]? = some (.Send a b c d) → False)
      (fun s => ∀ e ∈ s.2.1.val, ∃ (i : Nat) (p : Std.U32 × Std.U32) (bu k : Std.Usize) (lf : Bool),
        px.pairs.val[i]? = some p ∧ e.1 = p.1 ∧
        certcheck_mach.path_check.src_row_at f pc p.2 = ok (some (bu, k, lf)) ∧
        ∀ (sb : BeamcCore.Opt.ssa.SsaBlock) (a b c : BeamcCore.Opt.ssa.ValId) (d : Bool),
          f.blocks.val[bu.val]? = some sb → sb.instrs.val[k.val]? = some (.Send a b c d) → False)
      ?_ ?_ _ _ (fun e he => by simp [alloc.vec.Vec.new] at he) hl
    · rintro ⟨a, ou, sn, k1, i⟩ x' hou step
      unfold certcheck_mach.path_check.paired_results_loop.body at step
      dsimp only at step
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · rw [ite_eq_iff] at step
        rcases step with ⟨-, step⟩ | ⟨-, step⟩
        · peel_bind step as ⟨ts, ss⟩ with hq
          obtain ⟨hlt, eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hq
          peel_bind step as ⟨r, a1, sn1⟩ with hp
          change (Std.bind _ _) = _ at step
          peel_bind step as ⟨a2, ou1, ok2, sn2⟩ with hm
          peel_bind step as i2
          ok_inj step; subst step
          have row := @BeamcProofs.CertCheck.CutWalk.pair_results_row _ _ _ _ _ _ hp
          simp only at row
          rcases r with o | _
          · change (Std.bind _ _) = _ at hm
            peel_bind hm as v with hpush
            ok_inj hm
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
            rcases o with _ | vs
            · ok_inj hpush; subst hpush; exact hou
            · obtain ⟨⟨bu, kk, lf⟩, hx⟩ := row (vs := vs) rfl
              rw [BeamcProofs.Ssa.push_ok _ _ _ hpush]
              intro e he
              rcases List.mem_append.mp he with he | he
              · exact hou e he
              · simp only [List.mem_singleton] at he; subst he
                refine ⟨i.val, (ts, ss), bu, kk, lf,
                  by rw [List.getElem?_eq_getElem hlt, ← eq], rfl, hx,
                  fun sb a' b' c' d' hsb' hins' => pair_results_send_none hp hx hsb' hins' rfl⟩
          · ok_inj hm
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
            exact hou
        · simp at step
      · simp at step
    · rintro ⟨a, ou, sn, k1, i⟩ y hou step
      unfold certcheck_mach.path_check.paired_results_loop.body at step
      dsimp only at step
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · rw [ite_eq_iff] at step
        rcases step with ⟨-, step⟩ | ⟨-, step⟩
        · peel_bind step as ⟨ts, ss⟩
          peel_bind step as ⟨r, a1, sn1⟩
          change (Std.bind _ _) = _ at step
          peel_bind step as ⟨a2, ou1, ok2, sn2⟩
          peel_bind step as i2
          simp at step
        · ok_inj step; subst step; exact hou
      · ok_inj step; subst step; exact hou
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · ok_inj h
    simp only [Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact inv
  · ok_inj h; simp at h

/-- **The src side after a paired barrier's call returned** (`na`: no arithmetic call, `LinkOk.op`). -/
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
    (no2 : ar2.overflow = false) (na : ¬ BeamcProofs.CertCheck.BarrierRow.IsArith op)
    {Es : Env} {pw : Rets} {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {npin : Nat → Option (BitVec 64)}
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0)
    (S : Statics X Es) (hnames : X.SrcNames Es)
    -- the source at the barrier's row (`barrier_ready`)
    {hpx : pi.val < X.cert.paths.val.length}
    {x' : WSt} {b' : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {bu : Std.Usize} {fr : Std.U32} {z z' : BState}
    {σ1 σ' : State World}
    (h1 : Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val])) (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x')
    (h2 : RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z)
    (hstep : ContStep (blkBody X.f X.cert.paths.val[pi.val] bu fr (alloc.vec.Vec.len sb.instrs)) z z')
    (hl : z'.2.2.2.2 = none) (hq : z'.2.1.next_pair.val = z.2.1.next_pair.val + 1)
    (hn : z.2.1.next_pair.val = psT.bars.val.length)
    (at1 : SrcAtPos X.linked X.runtime X.code X.f X.base X.m X.entry Es b' z.2.2.2.1.val z.1 z.2.1 σ1)
    (link : ValLinkV z.1 z.1 vn Es) (vin : VnIn z.1 vn) (pend : PendVal pw z.1 psT vn Es)
    (ret : ∀ ins key, sb.instrs.val[z.2.2.2.1.val]? = some ins →
      certcheck_mach.path_check.barrier_key ins = ok (some key) → BeamcProofs.SsaSym.Ext.addSub ins = false →
      (SrcRet X.runtime X.code X.entry ins σ1 σ' ∧
        -- PW-VAL (`RetWord.pwVal_at`)
        (∀ d r, (∀ a b c e, ins ≠ .Send a b c e) → verifierDestinations ins = [d] →
          (∃ bar, ps'.bars.val[psT.bars.val.length]? = some bar ∧ bar.results.val = [r]) → Pend psT r.val →
          ¬ Pend ps' r.val → ValAt ar r.val d.val → pw.val d.val = σ'.frame.regs (slot X.entry d))) ∨
      ExcRet X psT ps' ar pw ins σ1 σ') :
    ∃ b k arS psS, ∃ (Es : Env),
      SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS ∧
      psS.next_pair.val = ps'.bars.val.length ∧
      σ'.currentModule = X.m ∧ σ'.frame.point.pc = blockPc X.f X.base b + k ∧
      EnvDenote (absArena arS) Es X.f X.entry psS σ'.frame.regs (b, k) ∧
      EnvTyped X.f Es ∧ Es.literal = X.link.literal ∧ X.SrcNames Es ∧
      (ValLinkV arS arS (excVn psT ps' npin vn) Es ∧ VnIn arS (excVn psT ps' npin vn)) ∧
      PendVal pw arS ps' (excVn psT ps' npin vn) Es ∧
      EpsOk X.linked X.f Es arS psS st2.epoch.val ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach X.f (b, k) ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ' := by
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
  obtain ⟨blk, ins, uses, argsv, ara, hb, hins, huses, hsy, nova, -, -, s3, arb, hsym, novb, hbn⟩ :=
    BeamcProofs.SsaSym.Ext.src_row_barrier hrow (fun e => by rw [e] at hq; omega)
  rcases hbn with ⟨hkind, key, psp, arp, rr, w1p, psq, arc, hkey, hpb, novp, hlen, hexc, hbind⟩ |
    ⟨⟨ds, pa, e, eins⟩, -, key, psp, arp, rr, w1p, psq, arc, _, hkey, hpb, -⟩
  swap
  · exfalso
    rw [h2.hbu, h2.hsb] at hb; cases hb
    obtain ⟨bar0, hb0, -, -, -, -⟩ := pair_barrier_shape hpb
    have hbz : ps.bars.val[ps.next_bar.val]? =
        some { step, op, imm, args, results := res, epoch := st.epoch } := by
      rw [show ps.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbar
    rw [hb0] at hbz; cases hbz
    rcases ret ins key hins hkey (pair_notArith hpb hkey hb0 na) with ⟨retI, -⟩ | ⟨_, L, -⟩
    · exact retI.noMap ds pa (some e) eins
    · obtain ⟨_, _, _, hge⟩ := L.exc
      rw [eins] at hge; cases hge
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
  have hna := pair_notArith hpb hkey hb0 na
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
    cases hbind with
    | results _ _ e => subst e; exact ⟨by omega, List.prefix_refl _⟩
    | send _ hv _ _ _ _ =>
      have p : absArena arc <+: absArena ar1 :=
        (BeamcProofs.RouteB.Checker.Rule6Args.gt_src_val _ hv).2 nov1'
          (show (absArena ar1).length < NONE by omega)
      exact ⟨by have := p.length_le; omega, p⟩
  have pbc := Fc.2 novc bdc.1
  have bdb : (absArena arb).length < NONE := by have := pbc.length_le; omega
  have pc3 : absArena arz <+: absArena arc := (Fa.trans (Fb.trans Fc)).2 novc bdc.1
  have p01 : absArena arz <+: absArena ar1 := pc3.trans bdc.2
  have n01 : arz.nodes.val <+: ar1.nodes.val := BeamcProofs.SsaSym.Ext.ext_prefix p01
  obtain ⟨d1, d2, -, d4⟩ := BeamcProofs.SsaSym.Ext.bar_row_dests hsym novb bdb hkind hkey hna
  have dlen : (verifierDestinations ins).length = rr.val.length := by
    rw [← d1, List.length_map]; exact hlen
  -- the environment at the next row
  have envN : EnvDenote (absArena ar1) Es X.f X.entry ps1 σ'.frame.regs (b', k.val + 1) := by
    rcases back with ⟨retI, pwVal⟩ | ⟨vs, L, vals⟩
    swap
    · -- `GetException`: each destination
      obtain ⟨_, _, _, eins⟩ := L.exc
      cases hbind with
      | send h => rw [eins] at h; cases h
      | results ns hbd e dst1 =>
        subst e
        rw [d1] at hbd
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
    cases hbind with
    | results ns hbd e dst1 =>
      subst e
      rw [d1] at hbd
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
      obtain ⟨v, hregs, -⟩ := retI.val d hd
      have hA1 : (absArena ar1)[r.val]? = some (.val d.val) := by
        simp only [absArena, List.getElem?_map, node1]
        rfl
      have hlt := (List.getElem?_eq_some_iff.mp hA1).1
      refine ⟨v, hlt, by omega, ?_, ?_, hregs⟩
      · rw [denote.eq_def, hA1]
        show Es.val d.val = some v
        rw [hEs, pwVal d r ns hd ⟨_, hbar', hr⟩ l3 l3n l3v, hregs]
        simp [BeamcProofs.Spec.FullMachine.RegFile.write]
      · unfold laneOf
        rw [hA1]
        rfl
    | @send dst dest msg reds v hins' hv novv ne upd hps sendT =>
      subst hins'
      obtain ⟨x, hregs, hx⟩ := retI.val dst rfl
      rw [hregs]
      have dom := BeamcProofs.SsaSym.Ext.row_scoped S.pscope at1.reach hsb hins huses msg
        (by simp [BeamcProofs.SsaSym.Ext.symOperands,
          BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands])
      exact BeamcProofs.SsaSym.Ext.envDenote_send (ps1 := { psp with next_dec := nd }) at1.env pc3 hsb hins S.uniq S.dsafe dom ⟨henv, hread⟩ hv
        nov1 (by omega) ne upd hps
        sendT (hx dst dest msg reds rfl) S.raw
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
      obtain ⟨_, _, _, eins⟩ := L.exc
      cases hbind with
      | send h => rw [eins] at h; cases h
      | results ns hbd e dst1 =>
        exfalso
        subst e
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
    cases hbind with
    | send hins' _ _ _ _ _ =>
      exfalso
      obtain ⟨vals, ar1, resS, nwS, prevS, hvS, l1S, g1S, -, -, -, hb1S⟩ :=
        BeamcProofs.CertCheck.AliveStep.barrier_alive gcG.2 hte
      have hresBS : bar0.results = resS := by
        rw [hb1S, List.getElem?_append_right (Nat.le_refl _)] at hbar'
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hbar'
        rw [← hbar']
      have hstepBS : bar0.step = step := by
        rw [hb1S, List.getElem?_append_right (Nat.le_refl _)] at hbar'
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hbar'
        rw [← hbar']
      have hrmS : r ∈ resS.val := by rw [← hresBS, hr0]; simp
      have no1S : ar1.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g1S no2
      have ht_copy := ht
      unfold TgtAt at ht
      obtain ⟨_, _, _, w1S, ar3tS, st0S, envS, rdS, ar4S, brS, bfS, trs0S, al0S, -, -, hprS, -, -, hwS⟩ := ht
      have hbrS := BeamcProofs.CertCheck.ResVal.walkRun_barRes hwS
      have hbr1S : psT.bar_res = brS := by simpa [startP] using hbrS
      rcases l1S.2.2.2 r hrmS with hinS | hnewS
      · rcases hvS with h0S | ⟨eS, heS, hesS, rfl⟩
        · rw [h0S] at hinS; cases hinS
        have heS' : eS ∈ brS.val := by rw [← hbr1S]; exact heS
        obtain ⟨j', p', bu', kk', lf', hp', hep', hx', hns'⟩ := paired_results_not_send hprS eS heS'
        obtain ⟨_, _, arET, stET, curET, stpET, eET, psET, runT, hlogT, -, -, -⟩ :=
          tgt_rest R ht_copy (iter_running hi) hs
        obtain ⟨nET, wET⟩ := walkRun_append_mstep runT hwS
        obtain ⟨_, _, crun⟩ := ct
        have cr0 : CurRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
            { step := 0#u32, choice := 0#u32 } tr := by
          unfold CurRun; simpa [BeamcProofs.Ssa.deref_val] using crun
        have hpwET : psET.bars.val.Pairwise (fun a b => a.step.val < b.step.val) :=
          bars_pairwise_lt sf wET rfl cr0 rfl
        have hpwS : psS0.bars.val.Pairwise (fun a b => a.step.val < b.step.val) := by
          rw [show psS0.bars = psET.bars from congrArg (·.1) hlogT]; exact hpwET
        have hnodup : (psS0.bars.val.map (·.step)).Nodup := by
          refine List.Nodup.map_on ?_ hpwS.nodup
          intro a ha b hb hab
          have := List.pairwise_iff_getElem.mp hpwS
          by_contra hne_ab
          rcases List.getElem_of_mem ha with ⟨ia, hia, rfl⟩
          rcases List.getElem_of_mem hb with ⟨ib, hib, rfl⟩
          rcases Nat.lt_trichotomy ia ib with lt | eq | gt
          · exact absurd (congrArg UScalar.val hab) (Nat.ne_of_lt (this ia ib hia hib lt))
          · subst eq; exact hne_ab rfl
          · exact absurd (congrArg UScalar.val hab.symm) (Nat.ne_of_lt (this ib ia hib hia gt))
        obtain ⟨_, _, arS0', psS0', wS0', fo, arE, psE, wE, hs', hwalk, hbad, hall⟩ :=
          src_walk_of_accepted hA
        obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs' hs
        have nbE : ∀ e', fo ≠ .Bad e' := by
          intro e' he'; have := hbad e' he'; subst this; exact src_walk_nv hwalk he'
        have ⟨_, hpairE⟩ := hall nbE
        obtain ⟨biE, gE, chE, lastE⟩ := src_walk_trace hwalk nbE hne
        obtain ⟨s0, _, _⟩ := srcStart_zero hs
        have c0 : Cnt X.f X.cert.cut.paths.val[pi.val] (0#usize : Std.Usize).val psS0.step.val := by
          rw [s0]; first | exact Cnt.zero | simpa using (Cnt.zero (f := X.f) (pc := X.cert.cut.paths.val[pi.val]))
        have paired0 : Paired X.cert.paths.val[pi.val] psS0 :=
          ⟨by omega, fun idx hidx => by omega⟩
        obtain ⟨cZ, pz⟩ := walk_count h1 nbE c0 paired0 (rtg_to_last h1 chE lastE) h2.going
        have hpairZ_eq : z.2.1.next_pair.val = psT.bars.val.length := by
          have e1 := pz.1; have e2 := curZ; omega
        have hlt_j : j' < psE.next_pair.val := by
          rw [hpairE]; exact (List.getElem?_eq_some_iff.mp hp').1
        have hpairE_inv : ∀ idx < psE.next_pair.val, ∃ q b,
            (X.cert.paths.val[pi.val]).pairs.val[idx]? = some q ∧ psE.bars.val[idx]? = some b ∧ q.1 = b.step := by
          cases hg : gE with
          | true =>
            intro idx hidx
            obtain ⟨q, b, hq, hb, hqb, -⟩ := (walk_count chE nbE c0 paired0 .refl hg).2.2 idx hidx
            exact ⟨q, b, hq, hb, hqb⟩
          | false =>
            subst hg
            have hne_end : (arS0, psS0, wS0, .Bad certcheck.CC_END, (0#usize : Std.Usize), true) ≠
                (arE, psE, wE, fo, biE, false) := by intro heq; cases heq
            rcases Relation.ReflTransGen.cases_tail chE with hrefl | ⟨xPrev, chPrev, stepLast⟩
            · exact absurd hrefl.symm hne_end
            · have gu : xPrev.2.2.2.2.2 = true := (walk_cont stepLast).1
              have hpPrev := (walk_count chPrev nbE c0 paired0 (.single stepLast) gu).2
              cases fo with
              | Edge tE aE =>
                intro idx hidx
                obtain ⟨q, b, hq, hb, hqb, -⟩ := (edge_paired stepLast nbE rfl hpPrev).2 idx hidx
                exact ⟨q, b, hq, hb, hqb⟩
              | Exit tsE =>
                obtain ⟨arP, psP, wP, outP, biP, gP⟩ := xPrev
                obtain ⟨-, -, o, more, ar1', ps1', w1', bi1', hblk', -, heq'⟩ := walk_cont stepLast
                simp only [Prod.mk.injEq] at heq'
                obtain ⟨_, heqE, _, heqO, _, _⟩ := heq'
                subst heqE; subst heqO
                obtain ⟨bu'', ps2', ⟨_, arm', sb'', fr', _, arR', psR', wR', left', k1', _, _, hsb'', _, _, chR', _, tl'⟩, after'⟩ :=
                  src_block_spec hblk' nbE
                have nbR' : ∀ e', left' ≠ some (.Bad e') := by
                  intro e' he'
                  rcases tl' with ⟨hl', -⟩ | ⟨hl', -⟩
                  · rw [he'] at hl'; exact nbE e' (Option.some.inj hl').symm
                  · rw [he'] at hl'; cases hl'
                obtain ⟨-, -, -, r4'⟩ := rows_count chR' rfl nbR'
                have hpR' := r4' hpPrev
                rcases after' with ⟨_, _, h', -⟩ | ⟨_, h', rfl⟩
                · cases h'
                · rcases tl' with ⟨_, -, rfl, -⟩ | ⟨_, -, ps3', st3', ⟨_, -, ht'⟩, _, rfl⟩
                  · intro idx hidx
                    obtain ⟨q, b, hq, hb, hqb, -⟩ := hpR'.2 idx hidx
                    exact ⟨q, b, hq, hb, hqb⟩
                  · rcases BeamcProofs.SsaSym.Ext.src_term_pair ht' hsb'' nbE with kp' | ⟨-, -, -, ⟨_, h'⟩, -⟩
                    · intro idx hidx
                      have hp3 : Paired (X.cert.paths.val[pi.val]) ps3' :=
                        hpR'.keep (congrArg (·.2.2.1.1.1) kp') (congrArg (·.1) kp') (congrArg (·.2.1) kp')
                      obtain ⟨q, b, hq, hb, hqb, -⟩ := hp3.2 idx hidx
                      exact ⟨q, b, hq, hb, hqb⟩
                    · cases h'
              | Bad eE => exact absurd rfl (nbE eE)
        have hbarZ_eq : psE.bars = psS0.bars :=
          congrArg (·.1) (walk_cursors chE nbE).log
        have hstep_eq : (psS0.bars.val[j']?).map (·.step) = some bar0.step := by
          obtain ⟨q', b', hq', hb', hqb'⟩ := hpairE_inv j' hlt_j
          rw [hp'] at hq'; obtain rfl := Option.some.inj hq'
          rw [hbarZ_eq] at hb'
          simp [hb', hqb'.symm.trans (hep'.symm.trans (hesS.trans hstepBS.symm))]
        have hj_eq : j' = psT.bars.val.length := by
          by_contra hne_j
          rcases Option.map_eq_some_iff.mp hstep_eq with ⟨b1, hb1', hbs1⟩
          have hlen1 := (List.getElem?_eq_some_iff.mp hb1').1
          have hlen2 := (List.getElem?_eq_some_iff.mp hbar).1
          have := List.nodup_iff_injective_getElem.mp hnodup
          have heq_idx : (⟨j', by simp [hlen1]⟩ : Fin (psS0.bars.val.map (·.step)).length) =
              ⟨psT.bars.val.length, by simp [hlen2]⟩ := by
            apply this
            simp only [List.getElem_map]
            rw [(List.getElem?_eq_some_iff.mp hb1').2, (List.getElem?_eq_some_iff.mp hbar).2]
            exact hbs1
          exact hne_j (congrArg Fin.val heq_idx)
        have hj_z : j' = ps.next_pair.val := hj_eq.trans (by simpa [curZ] using hpairZ_eq.symm)
        obtain ⟨barz, -, hpz, -⟩ := pair_barrier_pairs hpb
        rw [hj_z, hpz] at hp'
        obtain rfl := Option.some.inj hp'
        obtain ⟨armZ, harmZ, hfrZ⟩ := h2.harm
        obtain ⟨biZ, hbiZ, hbuZ⟩ := Option.map_eq_some_iff.mp h2.blk
        obtain ⟨r1Z, -, -, -⟩ := rows_count h2.rows rfl (by intro e'; rw [h2.left]; simp)
        simp only at r1Z
        have hss_eq : ps.step.val = x'.2.1.step.val + k.val := by omega
        obtain ⟨b'', k'', hleft_eq⟩ := src_row_at_left cZ hbiZ
          (by rw [hbuZ]; exact h2.hsb) harmZ hfrZ hss_eq
          (by rw [← h2.hbu]; exact (List.getElem?_eq_some_iff.mp (by rw [h2.hbu]; exact hsb)).1)
          h2.hbu hsb.symm hx'
        obtain ⟨rfl, rfl⟩ := Option.some.inj (hleft_eq.symm.trans hx')
        exact hns' sb _ _ _ _ (by rw [hbuZ]; exact hsb) (by rw [hins, hins'])
      · obtain ⟨hge, -⟩ := hnewS no1S
        have no4S : ar4S.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows
          (walkRun_grow R gcG (barGrows gcG) ((hwS.iter hi).event hte) (.inl rfl)) no2
        have resVS : BeamcProofs.CertCheck.ResVal.ResVal psT ar :=
          BeamcProofs.CertCheck.ResVal.resVal_run R gcG (hwS.iter hi) (.inr fun _ h => by cases h)
            (BeamcProofs.CertCheck.PendFreeStart.resVal_start (ps := startP envS rdS lits bfS brS trs0S al0S) rfl hprS no4S)
        obtain ⟨e', he', -, u, hu, hur⟩ := hp
        have hltS : u.val < ar.nodes.val.length := by
          rcases resVS e' he' u hu with ⟨k0, hk0⟩ | ⟨j0, hj0⟩
          · exact (List.getElem?_eq_some_iff.mp hk0).1
          · exact (List.getElem?_eq_some_iff.mp hj0).1
        omega
    | results ns hbd e dst1 =>
      exfalso
      subst e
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
      obtain ⟨v, hregs, -⟩ := retI.val d hd
      rw [pwVal d r ns hd ⟨_, hbar', hr0⟩ l3 l3n l3v, hregs, hvn] at hvx
      simp [BeamcProofs.Spec.FullMachine.RegFile.write] at hvx
  rw [evn]
  have hps := BeamcProofs.CertCheck.EventBarrier.tgtEvent_barrier_ps hte
  have typed1 := typed_of_accepted hA _ _ _ hs _ _ _ _ syZ'
  refine ⟨b', k1.val, ar1, { ps1 with step := st1 }, Es, syZ', by rw [hlen']; simp only; omega,
    md1.trans at1.md, by rw [pc1, at1.pc, hk1v]; omega, by
      rw [hk1v]; exact BeamcProofs.SsaSym.Ext.envDenote_keep envN rfl rfl,
    S.envT, S.literals, hnames, ValLinkV.grow n01 vin link, pend.of_push n01 hps.1 hps.2, ?_, by
      rw [hk1v]; exact BeamcProofs.SsaSym.Ext.preach_row hsb hkn at1.reach, safe1⟩
  -- no decision is recorded at a paired row
  have hdec1 : ps1.decided = ps.decided := by
    refine Eq.trans ?_ hdec
    cases hbind with
    | results _ hbd _ => rw [hbd.2]
    | send _ _ _ _ _ hps => rw [hps]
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
  exact EpochOk.lits lg.2.1 lg.2.2.1 lg.2.2.2.1 lg.2.2.2.2.1 lg.2.2.2.2.2
    (ok1.extend n01 at1.ok.1 kids1 wf1.1 typed1 S.envT)

end BeamcProofs.CertCheck.CutWalk
