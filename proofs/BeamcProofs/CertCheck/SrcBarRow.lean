import BeamcProofs.CertCheck.BarResults
import BeamcProofs.CertCheck.BarrierReady
import BeamcProofs.SsaSym.SrcBarDenote

/-!
# The src side of a paired barrier (EVENT-STEP; LV)

`srcPart_barrier_row`: the source is at the row the target's barrier is paired with (`barrier_ready`); when
the call has returned (`SrcRet`: the value on the row's destination, the machine at the next row), the src
side of the walk's invariant (`SrcPart`) holds at the next row, for the record after the barrier. The
row's destination is bound to the barrier's result, the leaf of that very value (`tgt_bar_leaves`), which
has meant the returned value since the path's start (`PendVal`), so the valuation does not change.

Named premises besides `barrier_ready`'s: `numb` (**CUT-PAIR-ROW**: the checker's `src_row_at` finds the row
the walk numbers so; false for the checker before `src_row_at` counts a block left at its failure row as
the walk does), `ret` (`SrcRet`, from the call's contract: `ResumeOk`, or the runtime row's result), `sendT`
(a `Send`'s destination has its message's type), `typed` (**SRC-TYPED**).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.CertCheck.WalkRecord
open BeamcProofs.CertCheck.PairedVal (Keyed)
open BeamcProofs.CertCheck.PendPin (Pend PendVal Rets)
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
  have e : v[i]? = v.val[i.val]? := rfl
  rw [e, List.getElem?_eq_getElem h]

/-- **A consumed pair**: its barrier, the results handed over, and the environment kept. -/
theorem pair_barrier_shape {f : BeamcCore.Opt.ssa.SsaFunction} {px : certfmt.PathExt}
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps1 : certcheck_mach.path_check.P} {key} {w w1 : Std.U64} {r : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.pair_barrier ar f px ps key w = ok (some r, ar1, ps1, w1)) :
    ∃ bar, ps.bars.val[ps.next_bar.val]? = some bar ∧ r = bar.results ∧ envOf ps1 = envOf ps ∧
      ps1.readable = ps.readable := by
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
  cases c7 : (alloc.vec.Vec.len bar.args != alloc.vec.Vec.len v1)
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
  refine ⟨bar, by rw [List.getElem?_eq_getElem l2, ← e2], ?_, rfl, rfl⟩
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

/-- `heap_reg`'s read after the tgt walk keeps an overflow. -/
theorem heapRead_grows {heapReg : Std.U32} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {x : Std.U32}
    (h : (if heapReg = ssa_sym.sym.NONE then Result.ok (ar, st, ssa_sym.sym.NONE)
      else do
        let (i8, ar8, st5) ← certcheck_mach.reg_get ar st heapReg
        Result.ok (ar8, st5, i8)) = Result.ok (ar', st', x)) :
    BeamcProofs.CertCheck.AddSound.Grows ar ar' := by
  split at h
  · simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact BeamcProofs.CertCheck.AddSound.grows_refl _
  · peel_bind h as ⟨i9, ar9, st9⟩ with hr
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    exact (BeamcProofs.CertCheck.Rebuild.reg_get_holds hr).1.1

set_option maxHeartbeats 1000000 in
/-- **The barrier's results are the leaves of the row it is paired with**, pending until the walk passes
it: for the barrier the walk of `TgtAt` stops at, in the arena the src walk starts from. -/
theorem tgt_bar_leaves (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows) {X : CutCtx World}
    {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) (nov : arS0.overflow = false)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
    (hsg : ci.val < X.segs.val.length) (sf : SegFwd X.segs.val[ci.val])
    {tr : List (Nat × Nat)} (ct : PathTrace X pi ci tr)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) :
    psS0.next_pair.val = 0 ∧ psS0.next_bar.val = 0 ∧ psS0.step.val = 0 ∧
    ps'.bars.val.length = psT.bars.val.length + 1 ∧
    ∃ res : alloc.vec.Vec Std.U32, psS0.bars.val[psT.bars.val.length]? =
        some { step, op, imm, args, results := res, epoch := st.epoch } ∧
      ∀ {q : certcheck_mach.path_check.P}, PairsMatch X.cert.paths.val[pi.val] q → q.bars = psS0.bars →
        (X.cert.paths.val[pi.val]).pairs.val.length ≤ q.next_pair.val →
        ∀ {ss : Std.U32} {b k : Std.Usize} {sb ins},
          (X.cert.paths.val[pi.val]).pairs.val[psT.bars.val.length]? = some (step, ss) →
          certcheck_mach.path_check.src_row_at X.f X.cert.cut.paths.val[pi.val] ss = ok (some (b, k)) →
          X.f.blocks.val[b.val]? = some sb → sb.instrs.val[k.val]? = some ins → Keyed ins →
          (verifierDestinations ins).length = res.val.length →
          ∀ (j : Nat) t, res.val[j]? = some t → ∃ v, (verifierDestinations ins)[j]? = some v ∧
            arS0.nodes.val[t.val]? = some (.Val v) ∧ Pend psT t.val := by
  have hy := iter_running hi
  unfold TgtAt at ht
  obtain ⟨-, -, -, w1, ar3, st0', env, rd, ar4, br, bf, trs, al, hsr, hal, hpr, htr, hbf, hw⟩ := ht
  obtain ⟨-, -, -, w1', ar3', st', env', rd', lits', ar4', br', bf', tr', ar5, st3, ps, cur',
    tend, mem, ar6, st4, heap, st5, heap0, st0, st6, room, al', hsr', hal', hpr', htr', hbf', hloop, hmem, hh1,
    hst0, hh2, hrm, rfl, rfl⟩ := hs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := startRun_det hsr' hsr
  obtain rfl := AliveRun.det hal hal'
  rw [hpr] at hpr'
  simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hpr'
  obtain ⟨rfl, rfl⟩ := hpr'
  rw [htr] at htr'; obtain rfl := Result.ok_injective htr'
  rw [hbf] at hbf'; obtain rfl := Result.ok_injective hbf'
  obtain ⟨n, stp, e, -, hw2⟩ := path_loop1_walk hloop
  obtain ⟨-, -, knp⟩ := WalkRun.keep hw2
  have knb := WalkRun.nextBar hw2
  have kst := WalkRun.srcStep hw2
  obtain ⟨_, _, crun⟩ := ct
  have c0 : CurRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
      { step := 0#u32, choice := 0#u32 } tr := by
    unfold CurRun
    simpa [BeamcProofs.Ssa.deref_val] using crun
  obtain ⟨res, hb1, hres⟩ := barrier_results hte
  -- the rest of the walk only adds barriers
  have hz : Relation.ReflTransGen (MStep X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)) (y, psT)
      ((ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true), ps') :=
    (Relation.ReflTransGen.single (.iter hi)).tail (.event hte)
  have rest := rtg_rest ((rtg_of_walkRun hw).trans hz) (rtg_of_walkRun hw2) end_stuck
  obtain ⟨C, hC⟩ := bars_grow R rest
  simp only at hC
  have hbar : ps.bars.val[psT.bars.val.length]? =
      some { step, op, imm, args, results := res, epoch := st.epoch } := by
    rw [hC, hb1, List.append_assoc, List.getElem?_append_right le_rfl]
    simp
  have hbr : psT.bar_res = br := BeamcProofs.CertCheck.ResVal.walkRun_barRes hw
  refine ⟨by simp only; rw [knp]; rfl, by simp only; rw [knb]; rfl, by simp only; rw [kst]; rfl,
    by rw [hb1]; simp, res, hbar, ?_⟩
  intro q m hq all ss b k sb ins hp hrow hsb hins hk len j t hj
  have g5 := walkRun_grow R gcG (barGrows gcG) hw2 (.inr (fun k hk => by cases hk))
  have g6 := heapRead_grows hh1
  have g : BeamcProofs.CertCheck.AddSound.Grows ar4 arS0 :=
    ⟨g5.1.trans g6.1, fun h => g6.2 (g5.2 h)⟩
  have nd : (q.bars.val.map (·.step)).Nodup := by
    rw [hq]; exact bars_nodup R sf hw2 rfl c0 rfl
  have hbq : q.bars.val[psT.bars.val.length]? =
      some { step, op, imm, args, results := res, epoch := st.epoch } := by rw [hq]; exact hbar
  rw [hbr] at hres
  obtain ⟨lv, e, he, he1, he2⟩ := bar_row_leaves hpr g m all nd hbq hres hp hrow hsb hins hk len
  obtain ⟨v, h1, h2⟩ := lv.2 j t hj
  refine ⟨v, h1, h2.resolve_left (by rw [nov]; simp), e, by rw [hbr]; exact he, ?_, t, ?_, rfl⟩
  · intro b' hb' hbs
    exact barStep_once sf (WalkRun.iter hw hi) rfl c0 rfl b' hb' (hbs.trans he1)
  · rw [← he2]; exact List.mem_of_getElem? hj

/-! ## The src walk's position -/

variable {X : CutCtx World} {pi : Std.Usize} {b0 : Nat}

/-- A row the walk has reached is a sync point. -/
theorem srcSync_row {hpc : pi.val < X.cert.cut.paths.val.length} {hpx : pi.val < X.cert.paths.val.length}
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    {x' : WSt} {b' : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {bu : Std.Usize} {fr : Std.U32} {z : BState}
    (h1 : Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val])) (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x')
    (h2 : RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z) :
    SrcSync X pi b0 arS0 psS0 wS0 b' z.2.2.2.1.val z.1 z.2.1 := by
  obtain ⟨a, p, w, o, bi, g⟩ := x'
  obtain ⟨a1, p1, ww, k, l⟩ := z
  obtain ⟨hg, hblk, hbu, hsb, ⟨arm, harm, hfr⟩, hrows, hl⟩ := h2
  simp only at hg hl
  subst hg hl
  exact ⟨hpc, hpx, .inr ⟨a, p, w, o, bi, h1, hblk, .inr ⟨ww, k, sb, arm, fr, bu, hbu, hsb, harm, hfr, hrows, rfl⟩⟩⟩

/-- **How the source lands after the call of row `ins`** (CALLPOST's src half): at the next row, with the
returned value on the row's destination: the value the run's prophecy `pw` names, a `Send`'s message. -/
structure SrcRet (runtime : Runtime World) (code : Program) (entry : List BeamcCore.Opt.ssa.ValId)
    (pw : Rets) (ins : BeamcCore.Opt.ssa.SsaInstr) (σ σ' : State World) : Prop where
  md : σ'.currentModule = σ.currentModule
  pc : σ'.frame.point.pc = σ.frame.point.pc + 1
  none' : verifierDestinations ins = [] → σ'.frame.regs = σ.frame.regs
  val : ∀ d, verifierDestinations ins = [d] → ∃ v, σ'.frame.regs = σ.frame.regs.write (slot entry d) v ∧
    ((∀ a b c e, ins ≠ .Send a b c e) → pw.val d.val = some v) ∧
    ∀ dst dest msg reds, ins = .Send dst dest msg reds → σ.frame.regs (slot entry msg) = some v
  safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) σ'

/-- `Ok` at a barrier's row covers the barrier's epoch. -/
theorem epochOk_at {S : Nat → Prop} {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env}
    {a : BeamcCore.Opt.ssa_sym.sym.Arena} {q : certcheck_mach.path_check.P} (h : Ok S f V a q)
    {bar : certcheck_mach.path_check.Bar} (hb : q.bars.val[q.next_bar.val]? = some bar)
    {s0 lit : Std.U32} {pol : Bool} {ep : Std.U32}
    (hl : certcheck_mach.path_check.lit_ep_of q s0 = ok (some (lit, pol, ep)))
    (le : ep.val ≤ bar.epoch.val) : EpochOk S f V a q ep := by
  refine h.2.2 s0 lit pol ep hl ?_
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

set_option maxHeartbeats 4000000 in
/-- **The src side after a paired barrier's call returned.** -/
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
    (hep : st2.epoch.val = st.epoch.val + 1)
    {Es : Env} {pw : Rets} {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0)
    (fin : ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
      fo arE psE wE, certcheck_mach.path_check.src_walk arS0 X.f X.cert ci X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val] psS0 wS0 = ok (fo, arE, psE, wE) → ArOK arE)
    (typed : ∀ b k arS psS, SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS →
      BeamcProofs.SsaSym.TypedOps X.f (absArena arS))
    (numb : ∀ ss b k, SrcRow X.f X.cert.cut.paths.val[pi.val] ss.val b k → ∃ bu ku : Std.Usize,
      certcheck_mach.path_check.src_row_at X.f X.cert.cut.paths.val[pi.val] ss = ok (some (bu, ku)) ∧
        bu.val = b ∧ ku.val = k)
    (sendT : ∀ (b : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) dst dest msg reds, X.f.blocks.val[b]? = some sb →
      BeamcCore.Opt.ssa.SsaInstr.Send dst dest msg reds ∈ sb.instrs.val →
      (valType X.f msg).map valTypeCode = (valType X.f dst).map valTypeCode)
    (S : Statics X Es)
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
    (ret : ∀ ins, sb.instrs.val[z.2.2.2.1.val]? = some ins →
      SrcRet X.runtime X.code X.entry pw ins σ1 σ') :
    ∃ b k arS psS, ∃ (Es : Env),
      SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS ∧
      psS.next_pair.val = ps'.bars.val.length ∧
      σ'.currentModule = X.m ∧ σ'.frame.point.pc = blockPc X.f X.base b + k ∧
      EnvDenote (absArena arS) Es X.f X.entry psS σ'.frame.regs (b, k) ∧
      EnvTyped X.f Es ∧ Es.literal = X.link.literal ∧ Es.names = X.names.names ∧
      (ValLinkV arS arS vn Es ∧ VnIn arS vn) ∧
      PendVal pw arS ps' vn Es ∧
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
  have hnb0 := (barrier_epochs R gcG ht (iter_running hi) hs hpc hsg hi hte).2.2.2.1
  obtain ⟨okZ, preZ, logZ, curZ, nov0⟩ := src_sync_facts_of hA hs syZ hnb0 (fun _ he => absurd he hne) fin
  obtain ⟨okZ', -, logZ', curZ', -⟩ := src_sync_facts_of hA hs syZ' hnb0 (fun _ he => absurd he hne) fin
  obtain ⟨np0, nb0, sp0, hlen', res, hbar, leaves⟩ := tgt_bar_leaves R gcG ht hs nov0 hpc hpx hsg sf ct hi hte
  -- the whole src walk
  obtain ⟨-, -, arS0', psS0', wS0', fo, arE, psE, wE, hs', hwalk, hbad, hall⟩ := src_walk_of_accepted hA
  obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs hs'
  have nb : ∀ e, fo ≠ .Bad e := by
    intro e he
    have := hbad e he
    subst this
    exact src_walk_nv hwalk he
  obtain ⟨-, hpairs⟩ := hall nb
  obtain ⟨biE, gE, chE, -⟩ := src_walk_trace hwalk nb hne
  have mE : PairsMatch X.cert.paths.val[pi.val] psE :=
    walk_match chE nb ⟨by simp only; rw [np0, nb0], fun j hj => by simp only at hj; omega⟩
  have bE : psE.bars = psS0.bars := congrArg (·.1) (walk_cursors chE nb).1
  have hall' : (X.cert.paths.val[pi.val]).pairs.val.length ≤ psE.next_pair.val := by
    rw [hpairs]; exact le_of_eq rfl
  -- the step number of the row
  have hkn : z.2.2.2.1.val < sb.instrs.val.length := by
    obtain ⟨a, p, w, k, l⟩ := z
    have := (blk_cont hstep).1
    simpa using this
  have srow := srcRow_of_rowAt h2 (walk_count h1 (by
    show StepAt _ _ (0#usize : Std.Usize).val psS0.step.val
    rw [sp0]; exact .zero) h2.going) hkn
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
  simp only at hq hn at1 link vin pend ret logZ curZ logZ' curZ' okZ okZ' preZ srow hkn syZ' syZ
  have hk1v : k1.val = k.val + 1 := by
    have := UScalar.add_equiv k 1#usize
    rw [hk1] at this; simp at this; simpa using this.2.1
  obtain ⟨blk, ins, uses, argsv, ara, hb, hins, huses, hsy, nova, -, -, s3, arb, hsym, novb, hkind, key, psp, arc,
    rr, hkey, hpb, novc, hlen, hbind⟩ := BeamcProofs.SsaSym.Ext.src_row_barrier hrow
      (fun e => by rw [e] at hq; omega)
  rw [h2.hbu, h2.hsb] at hb
  cases hb
  have retI := ret ins hins
  have hsb := h2.hsb
  -- the pair
  obtain ⟨ts, bar0, hp, hb0, hts⟩ := pair_barrier_match hpb
  obtain ⟨bar1, hb1, hrr, henv, hread⟩ := pair_barrier_shape hpb
  rw [hb0] at hb1; cases hb1
  have hbz : ps.bars.val[ps.next_bar.val]? =
      some { step, op, imm, args, results := res, epoch := st.epoch } := by
    rw [show ps.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbar
  rw [hb0] at hbz
  cases hbz
  simp only at hts hrr
  subst hts hrr
  rw [hn] at hp
  obtain ⟨bu', ku, hat, hbu', hku⟩ := numb _ _ _ srow
  -- the arenas
  obtain ⟨nov1, bd1, fu1⟩ := okZ'
  obtain ⟨kids1, wf1⟩ := fu1 _ (List.prefix_refl _)
  have Fa : Fr arz ara := BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy
  have Fb : Fr ara arb := BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym
  have Fc : Fr arb arc := BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpb
  have bdc : (absArena arc).length < NONE ∧ absArena arc <+: absArena ar1 := by
    cases hbind with
    | results _ _ e => subst e; exact ⟨by omega, List.prefix_refl _⟩
    | send _ hv _ _ _ _ =>
      have p := (gt_src_val _ hv).2 nov1 (by omega)
      exact ⟨by have := p.length_le; omega, p⟩
  have pbc := Fc.2 novc bdc.1
  have bdb : (absArena arb).length < NONE := by have := pbc.length_le; omega
  have pc3 : absArena arz <+: absArena arc := (Fa.trans (Fb.trans Fc)).2 novc bdc.1
  have p01 : absArena arz <+: absArena ar1 := pc3.trans bdc.2
  have n01 : arz.nodes.val <+: ar1.nodes.val := BeamcProofs.SsaSym.Ext.ext_prefix p01
  obtain ⟨d1, d2, -, d4⟩ := BeamcProofs.SsaSym.Ext.bar_row_dests hsym novb bdb hkind hkey
  have dlen : (verifierDestinations ins).length = res.val.length := by
    rw [← d1, List.length_map]; exact hlen
  -- the environment at the next row
  have envN : EnvDenote (absArena ar1) Es X.f X.entry ps1 σ'.frame.regs (b', k.val + 1) := by
    cases hbind with
    | results ns hbd e =>
      subst e
      rw [d1] at hbd
      refine BeamcProofs.SsaSym.Ext.envDenote_bar at1.env p01 hsb hins S.uniq d2 dlen d4 ⟨henv, hread⟩ hbd
        (fun d r hd hr => ?_) (fun hd => retI.none' hd)
      obtain ⟨v', l1, l2, l3⟩ := leaves mE bE hall' hp hat (by rw [hbu']; exact hsb)
        (by rw [hku]; exact hins) ⟨ns, key, hkey⟩ dlen 0 r (by rw [hr]; rfl)
      rw [hd] at l1
      simp only [List.getElem?_cons_zero, Option.some.injEq] at l1
      subst l1
      have node : arz.nodes.val[r.val]? = some (.Val d) :=
        BeamcProofs.CertCheck.AddSound.prefix_getElem? preZ l2
      obtain ⟨k', ⟨v2, hv2, rfl⟩, hEs, -⟩ := pend r.val l3
      rw [node] at hv2
      simp only [Option.some.injEq, BeamcCore.Opt.ssa_sym.sym.Node.Val.injEq] at hv2
      subst hv2
      obtain ⟨v, hregs, hpw, -⟩ := retI.val d hd
      have hA1 : (absArena ar1)[r.val]? = some (.val d.val) := by
        simp only [absArena, List.getElem?_map, BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 node]
        rfl
      have hlt := (List.getElem?_eq_some_iff.mp hA1).1
      refine ⟨v, hlt, by omega, ?_, ?_, hregs⟩
      · rw [denote.eq_def, hA1]
        show Es.val d.val = some v
        rw [hEs]; exact hpw ns
      · unfold laneOf
        rw [hA1]
        rfl
    | @send dst dest msg reds v hins' hv novv ne upd hps =>
      subst hins'
      obtain ⟨x, hregs, -, hx⟩ := retI.val dst rfl
      rw [hregs]
      have dom := BeamcProofs.SsaSym.Ext.row_scoped S.pscope at1.reach hsb hins huses msg
        (by simp [BeamcProofs.SsaSym.symOperands])
      exact BeamcProofs.SsaSym.Ext.envDenote_send at1.env pc3 hsb hins S.uniq S.dsafe dom ⟨henv, hread⟩ hv
        nov1 (by omega) ne upd hps
        (sendT b' sb dst dest msg reds hsb (List.mem_of_getElem? hins)) (hx dst dest msg reds rfl)
  have hps := BeamcProofs.CertCheck.EventBarrier.tgtEvent_barrier_ps hte
  have typed1 := typed _ _ _ _ syZ'
  refine ⟨b', k1.val, ar1, { ps1 with step := st1 }, Es, syZ', by rw [hlen']; simp only; omega,
    retI.md.trans at1.md, by rw [retI.pc, at1.pc, hk1v]; omega, by
      rw [hk1v]; exact BeamcProofs.SsaSym.Ext.envDenote_keep envN rfl rfl,
    S.envT, S.literals, S.hnames, ValLinkV.grow n01 vin link, pend.of_push n01 hps.1 hps.2, ?_, by
      rw [hk1v]; exact BeamcProofs.SsaSym.Ext.preach_row hsb hkn at1.reach, retI.safe⟩
  -- the epochs up to the barrier's
  intro s0 lit pol ep hle hlt
  have lg : Log { ps1 with step := st1 } = Log ps := logZ'.trans logZ.symm
  simp only [Prod.mk.injEq] at lg
  have hle' : certcheck_mach.path_check.lit_ep_of ps s0 = ok (some (lit, pol, ep)) := by
    rw [← hle]
    simp only [certcheck_mach.path_check.lit_ep_of, certcheck_mach.path_check.lit_ep_of_loop,
      certcheck_mach.path_check.lit_ep_of_loop.body, lg.2.2.1]
  have ok1 := epochOk_at at1.ok hb0 hle' (by simp only; omega)
  exact EpochOk.lits lg.2.1 lg.2.2.1 lg.2.2.2.1 lg.2.2.2.2
    (ok1.extend n01 at1.ok.1 kids1 wf1 typed1 S.envT)

end BeamcProofs.CertCheck.CutWalk
