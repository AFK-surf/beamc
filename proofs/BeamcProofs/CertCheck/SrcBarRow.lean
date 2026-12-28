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
    (link : ValLinkV z.1 z.1 vn Es) (vin : VnIn z.1 vn)
    (noDead : DeadIsMapGet z.1 z.2.1 psT vn Es)
    (pend : PendVal pw z.1 psT vn Es)
    (ret : ∀ ins key, sb.instrs.val[z.2.2.2.1.val]? = some ins →
      certcheck_mach.path_check.barrier_key ins = ok (some key) → BeamcProofs.SsaSym.Ext.addSub ins = false →
      (SrcRet X.runtime X.code X.entry ins σ1 σ' ∧
        -- PW-VAL (`RetWord.pwVal_at`)
        (∀ d r, (∀ a b c e, ins ≠ .Send a b c e) → verifierDestinations ins = [d] →
          (∃ bar, ps'.bars.val[psT.bars.val.length]? = some bar ∧ bar.results.val = [r]) → Pend psT r.val →
          ¬ Pend ps' r.val → ValAt ar r.val d.val → pw.val d.val = σ'.frame.regs (slot X.entry d)) ∧
        -- a `Send`'s row is not in `bar_res`, so its result is never pending
        ((∃ a b c e, ins = .Send a b c e) → ∀ bar r, ps'.bars.val[psT.bars.val.length]? = some bar →
          bar.results.val = [r] → ¬ Pend psT r.val)) ∨
      ExcRet X psT ps' ar pw ins σ1 σ') :
    ∃ b k arS psS, ∃ (Es : Env),
      SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS ∧
      psS.next_pair.val = ps'.bars.val.length ∧
      σ'.currentModule = X.m ∧ σ'.frame.point.pc = blockPc X.f X.base b + k ∧
      EnvDenote (absArena arS) Es X.f X.entry psS σ'.frame.regs (b, k) ∧
      EnvTyped X.f Es ∧ Es.literal = X.link.literal ∧ X.SrcNames Es ∧
      (ValLinkV arS arS (excVn psT ps' npin vn) Es ∧ VnIn arS (excVn psT ps' npin vn)) ∧
      DeadIsMapGet arS psS ps' (excVn psT ps' npin vn) Es ∧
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
    ⟨⟨ds, pa, e, eins⟩, -, key, psp, arp, rr, w1p, psq, arc, _, hkey, hpb, -, -, -, -, -, -, -, -, -⟩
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
    · obtain ⟨_, _, _, _, hge, hnm⟩ := L.exc
      rw [eins] at hge; cases hge
      cases hnm rfl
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
    rcases back with ⟨retI, pwVal, -⟩ | ⟨vs, L, vals⟩
    swap
    · -- `GetException` / map primitive: each destination
      obtain ⟨_, _, _, _, eins, -⟩ := L.exc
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
    rcases back with ⟨retI, pwVal, sendW⟩ | ⟨vs, L, vals⟩
    swap
    · -- `GetException` / map primitive: each result has a value
      obtain ⟨_, _, _, _, eins, -⟩ := L.exc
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
    | send hins' _ _ _ _ _ => exact absurd hp (sendW ⟨_, _, _, _, hins'⟩ _ r hbar' hr0)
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
    S.envT, S.literals, hnames, ValLinkV.grow n01 vin link,
    (by
      intro i t v hd hv
      have h0 := DeadIsMapGet.grow n01 vin noDead i t v hd hv
      refine ⟨?_, ?_⟩
      · obtain ⟨bar, hb, hop, himm, hr⟩ := h0.1
        exact ⟨bar, hps.2 bar hb, hop, himm, hr⟩
      · intro u hu
        have h1 := h0.2 u hu
        cases hbind with
        | @send dst dest msg reds v hins' hv novv ne upd hps sendT =>
          refine ⟨?_, ?_⟩
          · intro hget
            change (BeamcProofs.SsaSym.Ext.envOf ps1)[u.val]? = some i at hget
            rw [upd] at hget
            by_cases heq : u.val = dst.val
            · rw [heq] at hget
              have hlt : dst.val < (BeamcProofs.SsaSym.Ext.envOf { psp with next_dec := nd }).length := by
                by_contra hge
                rw [List.getElem?_eq_none (by simp [List.length_set]; omega)] at hget
                cases hget
              rw [List.getElem?_set_self (by omega)] at hget
              have hvi : v.val = i := Option.some.inj hget
              subst hins'
              rcases back with ⟨retI, pwVal, sendW⟩ | ⟨vs, L, vals⟩
              swap
              · obtain ⟨_, _, _, _, eins, -⟩ := L.exc; cases eins
              obtain ⟨x, hregs, hx⟩ := retI.val dst rfl
              have dom := BeamcProofs.SsaSym.Ext.row_scoped S.pscope at1.reach hsb hins huses msg
                (by simp [BeamcProofs.SsaSym.Ext.symOperands,
                  BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands])
              have hne_none : v.val ≠ BeamcProofs.SsaSym.NONE := fun h => ne (UScalar.eq_of_val_eq (by
                have h' : v.val = BeamcProofs.SsaSym.NONE := h
                simpa [BeamcProofs.SsaSym.NONE, BeamcCore.CertCheck.ssa_sym.sym.NONE, U32.rMax] using h'))
              obtain ⟨-, -, hden⟩ := BeamcProofs.SsaSym.Ext.src_val_regis hv nov1 (by omega)
                (BeamcProofs.SsaSym.Ext.envDenote_keep (BeamcProofs.SsaSym.Ext.envDenote_prefix at1.env pc3)
                  henv hread) dom hne_none S.raw
              rw [hvi] at hden
              obtain ⟨y, hy⟩ := hden.some (hx dst dest msg reds rfl)
              exact BeamcProofs.CertCheck.CutWalk.deadRaw_not_denote hd hy
            · rw [List.getElem?_set_ne (Ne.symm heq)] at hget
              have : (BeamcProofs.SsaSym.Ext.envOf { psp with next_dec := nd })[u.val]? =
                  (BeamcProofs.SsaSym.Ext.envOf ps)[u.val]? := by
                rw [show BeamcProofs.SsaSym.Ext.envOf { psp with next_dec := nd } =
                  BeamcProofs.SsaSym.Ext.envOf psp from rfl, henv]
              exact h1.1 (this ▸ hget)
          · intro hr
            change ps1.readable.val[u.val]? = some true at hr
            rw [hps] at hr
            exact h1.2 (hread ▸ hr)
        | @results ns hbd e dst1 =>
          have hfold : ∀ (l : List (BeamcCore.Opt.ssa.ValId × Std.U32)) (en : List Nat) (w y : Nat),
              (l.foldl (fun en p => en.set p.1.val p.2.val) en)[w]? = some y →
              en[w]? = some y ∨ ∃ p ∈ l, p.1.val = w ∧ p.2.val = y := by
            intro l
            induction l with
            | nil => intro en w y h; exact .inl h
            | cons p l ih =>
              intro en w y h
              rcases ih (en.set p.1.val p.2.val) w y h with h1' | ⟨q, hq, hq1, hq2⟩
              · by_cases heq : w = p.1.val
                · subst heq
                  by_cases hlt : p.1.val < en.length
                  · rw [List.getElem?_set_self hlt] at h1'
                    exact .inr ⟨p, List.mem_cons_self, rfl, Option.some.inj h1'⟩
                  · rw [List.getElem?_eq_none (by simp [List.length_set]; omega)] at h1'
                    cases h1'
                · rw [List.getElem?_set_ne (Ne.symm heq)] at h1'
                  exact .inl h1'
              · exact .inr ⟨q, List.mem_cons_of_mem _ hq, hq1, hq2⟩
          refine ⟨?_, ?_⟩
          · intro hget
            change (BeamcProofs.SsaSym.Ext.envOf ps1)[u.val]? = some i at hget
            rw [hbd.1] at hget
            rcases hfold _ _ _ _ hget with h_old | ⟨⟨d, r⟩, hmem, hd_eq, hr_eq⟩
            · have : (BeamcProofs.SsaSym.Ext.envOf { psp with next_dec := nd })[u.val]? =
                  (BeamcProofs.SsaSym.Ext.envOf ps)[u.val]? := by
                rw [show BeamcProofs.SsaSym.Ext.envOf { psp with next_dec := nd } =
                  BeamcProofs.SsaSym.Ext.envOf psp from rfl, henv]
              exact h1.1 (this ▸ h_old)
            · obtain ⟨j, hj, heqj⟩ := List.getElem_of_mem hmem
              have hj_l : j < (s3.defs.val.map (·.1)).length ∧ j < rr.val.length := by
                rw [List.length_zip] at hj; omega
              simp only [List.getElem_zip, Prod.mk.injEq] at heqj
              obtain ⟨rfl, rfl⟩ := heqj
              have hdj : (s3.defs.val.map (·.1))[j]? = some (s3.defs.val.map (·.1))[j] :=
                List.getElem?_eq_getElem hj_l.1
              have hrj : rr.val[j]? = some rr.val[j] :=
                List.getElem?_eq_getElem hj_l.2
              set d := (s3.defs.val.map (·.1))[j]
              set r := rr.val[j]
              have hrm : r ∈ rr.val := List.mem_of_getElem? hrj
              have hd_ver : (verifierDestinations ins)[j]? = some d := by rw [← d1]; exact hdj
              subst e
              have node1 : ar1.nodes.val[r.val]? = some (.Val d) :=
                BeamcProofs.RouteB.Checker.SrcFrame.node_exc_next hexc novc bdc.1 (dst1 j d r (by rw [d1]; exact hd_ver) hrj)
              obtain ⟨l3, l3n, l3v⟩ := pendR r hrm preZ' d node1
              rw [← hr_eq] at hd
              rcases back with ⟨retI, pwVal, sendW⟩ | ⟨vs, L, vals⟩
              · obtain ⟨r0, hr0⟩ : ∃ r0, rr.val = [r0] :=
                  List.length_eq_one_iff.mp (by have := List.length_pos_of_mem hrm; have := d2 retI.one retI.noMap; omega)
                obtain rfl : r = r0 := by rw [hr0] at hrm; exact List.mem_singleton.mp hrm
                obtain ⟨d0, hd0⟩ : ∃ d0, verifierDestinations ins = [d0] :=
                  List.length_eq_one_iff.mp (by rw [dlen, hr0]; rfl)
                obtain rfl : d = d0 := by
                  rw [hd0] at hd_ver
                  cases j with
                  | zero => exact (Option.some.inj hd_ver).symm
                  | succ j => simp at hd_ver
                obtain ⟨v', hregs, -⟩ := retI.val d hd0
                obtain ⟨k', ⟨v2, hv2, rfl⟩, hEs, -⟩ := (pend r.val l3).resolve_left fun ⟨j', hj'⟩ => by
                  have := BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hj'
                  rw [node1] at this; cases this
                have node := BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hv2
                rw [node1] at node
                simp only [Option.some.injEq, BeamcCore.Opt.ssa_sym.sym.Node.Val.injEq] at node
                subst node
                have hA1 : (absArena ar1)[r.val]? = some (.val d.val) := by
                  simp only [absArena, List.getElem?_map, node1]; rfl
                exact BeamcProofs.CertCheck.CutWalk.deadRaw_not_denote hd (by
                  rw [denote.eq_def, hA1]; show Es.val d.val = some v'
                  rw [hEs, pwVal d r ns hd0 ⟨_, hbar', hr0⟩ l3 l3n l3v, hregs]
                  simp [BeamcProofs.Spec.FullMachine.RegFile.write])
              · have jv : j < vs.length := by
                  rw [← L.len]; exact (List.getElem?_eq_some_iff.mp hd_ver).1
                have hv' := List.getElem?_eq_getElem jv
                obtain ⟨y, hy, -, -⟩ := vals _ hbar' j d r (vs[j]'jv) hd_ver hrj hv' l3 l3n l3v
                obtain ⟨k', ⟨v2, hv2, rfl⟩, hEs, -⟩ := (pend r.val l3).resolve_left fun ⟨j', hj'⟩ => by
                  have := BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hj'
                  rw [node1] at this; cases this
                have node := BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hv2
                rw [node1] at node
                simp only [Option.some.injEq, BeamcCore.Opt.ssa_sym.sym.Node.Val.injEq] at node
                subst node
                have hA1 : (absArena ar1)[r.val]? = some (.val d.val) := by
                  simp only [absArena, List.getElem?_map, node1]; rfl
                exact BeamcProofs.CertCheck.CutWalk.deadRaw_not_denote hd (by
                  rw [denote.eq_def, hA1]; show Es.val d.val = some y; rw [hEs, hy])
          · intro hr
            change ps1.readable.val[u.val]? = some true at hr
            rw [hbd.2] at hr
            exact h1.2 (hread ▸ hr)),
    pend.of_push n01 hps.1 hps.2, ?_, by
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
