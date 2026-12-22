import BeamcProofs.CertCheck.AliveStep
import BeamcProofs.CertCheck.BarResPin
import BeamcProofs.CertCheck.BarrierSorted
import BeamcProofs.CertCheck.CutInv0
import BeamcProofs.CertCheck.StartInv
import BeamcProofs.CertCheck.ValUniq
import BeamcProofs.RouteB.Checker.WalkStateAt

/-! # The words a path's calls return (LV, BAR-RES-REPR `pwRet`)

The run's prophecy `pw` (`PendPin.PathRets`) names, for each source value a call of the path defines, the word
the call returns and the value it represents. Here it is read off the run itself (`pwOf`), from the machine
reads `R` and the source values `V` at every walk index:

* `BarAt … j k x st2`: the barrier event at walk index `j` passes the pending result `x`, the leaf of the value
  `k`; `st2` is the walk's state after it.
* **`BarAt.det`**: one value is passed at one index only. The target walk is a function of its inputs
  (`walkRun_det`), its arena only grows and its pending results only shrink (`run_between`), and a value has one
  leaf (`ValUniq`).
* **`BarAt.one`**: one register holds it there: no register did before the event (`PendFree`), and the
  barrier's write loop binds its distinct results in order.
* so `pwOf` is the register's word (`pwOf_word`: **`pwRet_of`**, `BarResPin.resPin_of`'s premise) and the
  source's value (`pwOf_val`: `SrcBarRow.SrcRet.val`'s), and it names a word for every value
  (`pairedWords_pwOf`: `StartInv.PairedWords`). -/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.RetWord

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.WalkStateAt (iter_grow good_of_event)
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.PendPin
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.FinishBarrierRun
open BeamcProofs.CertCheck.FinishBarrier (WritesReg)
open BeamcProofs.CertCheck.Walk (Grow grow_trans Facts ValUniq)
open BeamcProofs.CertCheck.SubstState (Below)
open BeamcProofs.Spec (FullVal)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot)

/-- Some machine reads (the walk's growth does not depend on them). -/
private def reads0 : Reads := ⟨fun _ => 0, fun _ => 0, none, none, none⟩

/-! ## The target walk is a function -/

/-- **An accepted event keeps the barriers already passed.** -/
theorem tgtEvent_barsUp {ar ar2 : Arena} {seg : opt_verify.seg.Segment} {st st2 : certcheck_mach.MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    ∀ b ∈ ps.bars.val, b ∈ ps1.bars.val := by
  cases ev with
  | Barrier step op imm args =>
    exact (BeamcProofs.CertCheck.EventBarrier.tgtEvent_barrier_ps h).2
  | Branch step cond taken =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h
    peel_bind h as l
    peel_bind h as v
    ok_inj h; obtain ⟨-, -, -, rfl, -⟩ := h; exact fun _ hb => hb
  | Fails step fails failed =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h
    peel_bind h as l
    peel_bind h as v
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> (ok_inj h; obtain ⟨-, -, -, rfl, -⟩ := h; exact fun _ hb => hb)
  | Gc k =>
    obtain ⟨-, -, -, -, -, -, -, hb, -⟩ := BeamcProofs.CertCheck.AliveStep.gc_alive h
    exact fun _ hm => by rw [hb]; exact hm
  | End _ e =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h; ok_inj h; obtain ⟨-, -, -, rfl, -⟩ := h; exact fun _ hb => hb
  | Bad x =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h; ok_inj h; obtain ⟨-, -, -, rfl, -⟩ := h; exact fun _ hb => hb

/-- **One iteration has one result.** -/
theorem iter_det {s : opt_verify.seg.Segment} {ch : Slice Std.U32} {y z z' : WState}
    (h : Iter s ch y z) (h' : Iter s ch y z') : z' = z := by
  unfold Iter at h h'
  rw [h] at h'
  simp only [Result.ok.injEq, ControlFlow.cont.injEq] at h'
  exact h'.symm

/-- **One running walk state at an index.** -/
theorem walkRun_det {s : opt_verify.seg.Segment} {ch : Slice Std.U32} {x0 : WState}
    {ps0 : certcheck_mach.path_check.P} (h0 : x0.2.2.2.2 = true) :
    ∀ (n : Nat) (y y' : WState) (ps ps' : certcheck_mach.path_check.P), WalkRun s ch x0 ps0 n y ps →
      WalkRun s ch x0 ps0 n y' ps' → y.2.2.2.2 = true → y'.2.2.2.2 = true → y' = y ∧ ps' = ps := by
  intro n
  induction n with
  | zero =>
    intro y y' ps ps' h h' _ _
    obtain ⟨rfl, rfl⟩ := WalkRun.zero h h0
    exact WalkRun.zero h' h0
  | succ n ih =>
    intro y y' ps ps' h h' hy hy'
    rcases WalkRun.succ_inv h0 h with ⟨z, hz, hi⟩ |
        ⟨z, ar, st, cur, ev, q, hz, hi, ar2, st2, cur2, ht, rfl⟩ <;>
      rcases WalkRun.succ_inv h0 h' with ⟨z', hz', hi'⟩ |
        ⟨z', ar', st', cur', ev', q', hz', hi', ar2', st2', cur2', ht', rfl⟩ <;>
      obtain ⟨rfl, rfl⟩ := ih _ _ _ _ hz hz' (iter_running hi) (iter_running hi')
    · exact ⟨iter_det hi hi', rfl⟩
    · rw [iter_det hi' hi] at hy; cases hy
    · rw [iter_det hi hi'] at hy'; cases hy'
    · have e := iter_det hi hi'
      simp only [Prod.mk.injEq, and_true] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      rw [ht] at ht'
      simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at ht'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ht'
      exact ⟨rfl, rfl⟩

/-- **Every earlier index of a walk has a running state**, the arena only grows from it, and what is pending
later was pending there. -/
theorem run_between {s : opt_verify.seg.Segment} {ch : Slice Std.U32} {x0 : WState}
    {ps0 : certcheck_mach.path_check.P} (h0 : x0.2.2.2.2 = true) :
    ∀ (n : Nat) (z : WState) (ps : certcheck_mach.path_check.P), WalkRun s ch x0 ps0 n z ps →
      z.2.2.2.2 = true → ∀ i ≤ n, ∃ y q, WalkRun s ch x0 ps0 i y q ∧ y.2.2.2.2 = true ∧
        Grow (y.1, y.2.1) (z.1, z.2.1) ∧ ∀ x, Pend ps x → Pend q x := by
  intro n
  induction n with
  | zero =>
    intro z ps w hz i hi
    obtain rfl : i = 0 := by omega
    exact ⟨z, ps, w, hz, ⟨List.prefix_refl _, id⟩, fun _ h => h⟩
  | succ n ih =>
    intro z ps w hz i hi
    rcases Nat.lt_or_ge n i with h | h
    · obtain rfl : i = n + 1 := by omega
      exact ⟨z, ps, w, hz, ⟨List.prefix_refl _, id⟩, fun _ h => h⟩
    · rcases WalkRun.succ_inv h0 w with ⟨y, hw, hit⟩ |
        ⟨y, ar, st, cur, ev, q, hw, hit, ar2, st2, cur2, ht, rfl⟩
      · obtain ⟨y1, q1, w1, r1, g1, p1⟩ := ih _ _ hw (iter_running hit) i h
        exact ⟨y1, q1, w1, r1, grow_trans g1 (iter_grow hit fun hf => by rw [hz] at hf; cases hf), p1⟩
      · obtain ⟨y1, q1, w1, r1, g1, p1⟩ := ih _ _ hw (iter_running hit) i h
        refine ⟨y1, q1, w1, r1, grow_trans (grow_trans g1 (iter_grow hit (good_of_event ht)))
          (tgt_event_grow (barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows) ht), fun x hx => p1 x ?_⟩
        exact Pend.of_push (BeamcProofs.CertCheck.ResVal.tgtEvent_barRes ht) (tgtEvent_barsUp ht) hx

variable {World : Type}

/-- **Two walk states of one path run are states of one walk.** -/
theorem tgtAt_same {X : CutCtx World} {pi ci : Std.Usize} {ar0 : Arena} {w0 : Std.U64} {j j' : Nat}
    {y y' : WState} {ps ps' : certcheck_mach.path_check.P} {lits lits' : certcheck_word.Lits}
    (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length)
    (h : TgtAt X pi ci ar0 w0 j y ps lits) (h' : TgtAt X pi ci ar0 w0 j' y' ps' lits') :
    ∃ x0 ps0, x0.2.2.2.2 = true ∧
      WalkRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) x0 ps0 j y ps ∧
      WalkRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) x0 ps0 j' y' ps' := by
  unfold TgtAt at h h'
  obtain ⟨_, _, _, w1, ar3, st, env, rd, ar4, br, bf, tr, al, hsr, hal, hpr, htr, hbf, hw⟩ := h
  obtain ⟨_, _, _, w1', ar3', st', env', rd', ar4', br', bf', tr', al', hsr', hal', hpr', htr', hbf', hw'⟩ := h'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, hl⟩ := startRun_det hsr hsr'
  obtain rfl := AliveRun.det hal hal'
  rw [hpr] at hpr'
  simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hpr'
  obtain ⟨rfl, rfl⟩ := hpr'
  rw [htr] at htr'; obtain rfl := Result.ok_injective htr'
  rw [hbf] at hbf'; obtain rfl := Result.ok_injective hbf'
  rw [hl] at hw'
  exact ⟨_, _, rfl, hw, hw'⟩

/-! ## The barrier that passes a value -/

/-- **The barrier event at walk index `j` passes the pending result `x`**, the leaf of the value `k`, and
leaves the walk's state `st2`. The arena after it has the checker's facts and one leaf per value; before it no
register held `x`. -/
def BarAt (X : CutCtx World) (pi ci : Std.Usize) (ar0 : Arena) (w0 : Std.U64) (j k x : Nat)
    (st2 : certcheck_mach.MState) : Prop :=
  ∃ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length)
    (y : WState) (psT ps' : certcheck_mach.path_check.P) (lits : certcheck_word.Lits)
    (ar ar2 : Arena) (st : certcheck_mach.MState) (cur cur2 : certcheck_mach.Cursor) (step : Std.U32) (op : _)
    (imm : _) (args : _),
    TgtAt X pi ci ar0 w0 j y psT lits ∧ y.2.2.2.2 = true ∧
    Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false) ∧
    certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) ∧
    (Pend psT x ∧ ¬ Pend ps' x ∧ ValAt ar x k) ∧
    (Facts ar2 ∧ ValUniq ar2) ∧ Below (ar, st) ∧ ∀ r, ¬ RegHolds st r x

/-- **A value is passed once**: at one walk index, by one leaf, into one state. -/
theorem BarAt.det {X : CutCtx World} {pi ci : Std.Usize} {ar0 : Arena} {w0 : Std.U64} {j j' k x x' : Nat}
    {st2 st2' : certcheck_mach.MState} (h : BarAt X pi ci ar0 w0 j k x st2)
    (h' : BarAt X pi ci ar0 w0 j' k x' st2') : j' = j ∧ x' = x ∧ st2' = st2 := by
  -- not earlier than another
  have key : ∀ {j j' x x' : Nat} {st2 st2' : certcheck_mach.MState}, BarAt X pi ci ar0 w0 j k x st2 →
      BarAt X pi ci ar0 w0 j' k x' st2' → ¬ j < j' := by
    rintro j j' x x' st2 st2'
      ⟨hpc, hs, y, psT, ps1, lits, ar, ar2, st, cur, cur2, step, op, imm, args, ht, hy, hi, hte, ⟨hp, hnp, hv⟩,
        -, -, -⟩
      ⟨_, _, y', psT', ps1', lits', ar', ar2', st', cur', cur2', step', op', imm', args', ht', hy', hi', hte',
        ⟨hp', -, hv'⟩, ⟨-, uq⟩, -, -⟩ hlt
    obtain ⟨x0, ps0, h0, w, w'⟩ := tgtAt_same hpc hs ht ht'
    obtain ⟨z, q, wz, rz, gz, pz⟩ := run_between h0 j' y' psT' w' hy' (j + 1) hlt
    obtain ⟨rfl, rfl⟩ := walkRun_det h0 (j + 1) _ _ _ _ ((w.iter hi).event hte) wz rfl rz
    have g1 : Grow (ar, st) (ar2, st2) :=
      tgt_event_grow (barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows) hte
    have g2 : Grow (y'.1, y'.2.1) (ar', st') := iter_grow hi' (good_of_event hte')
    have g3 : Grow (ar', st') (ar2', st2') :=
      tgt_event_grow (barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows) hte'
    obtain ⟨v, hv1, hk⟩ := hv.mono (((g1.1.trans gz.1).trans g2.1).trans g3.1)
    obtain ⟨v', hv1', hk'⟩ := hv'.mono g3.1
    obtain rfl : v' = v := UScalar.eq_of_val_eq (hk'.trans hk.symm)
    obtain rfl := uq _ _ _ hv1 hv1'
    exact hnp (pz _ hp')
  obtain rfl : j' = j := by
    have := key h h'
    have := key h' h
    omega
  obtain ⟨hpc, hs, y, psT, ps1, lits, ar, ar2, st, cur, cur2, step, op, imm, args, ht, hy, hi, hte, ⟨hp, hnp, hv⟩,
    ⟨-, uq⟩, -, -⟩ := h
  obtain ⟨_, _, y', psT', ps1', lits', ar', ar2', st', cur', cur2', step', op', imm', args', ht', hy', hi', hte',
    ⟨hp', -, hv'⟩, -, -, -⟩ := h'
  obtain ⟨x0, ps0, h0, w, w'⟩ := tgtAt_same hpc hs ht ht'
  obtain ⟨rfl, rfl⟩ := walkRun_det h0 _ _ _ _ _ w w' hy hy'
  have e := iter_det hi hi'
  simp only [Prod.mk.injEq, and_true, certcheck_mach.Ev.Barrier.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  rw [hte] at hte'
  simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at hte'
  obtain ⟨rfl, rfl, -, -⟩ := hte'
  have g1 : Grow (ar', st') (ar2, st2) :=
    tgt_event_grow (barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows) hte
  obtain ⟨v, hv1, hk⟩ := hv.mono g1.1
  obtain ⟨v', hv1', hk'⟩ := hv'.mono g1.1
  obtain rfl : v' = v := UScalar.eq_of_val_eq (hk'.trans hk.symm)
  exact ⟨rfl, uq _ _ _ hv1' hv1, rfl⟩

/-- **A register holding, after a collecting barrier, a node it did not hold before was written with it**
(`BarResPin.written_new` for an old node, a paired result). -/
theorem written_old (R : Reads) {s : opt_verify.seg.Segment} {ar1 ar' : Arena} {st st' : certcheck_mach.MState}
    {step : Std.U32} {results terms : Slice Std.U32} {stp : opt_verify.seg.SymStep}
    {ws : alloc.vec.Vec SegWrite} {c : alloc.vec.Vec (Std.U32 × Std.U8 × Std.U32)} {arA : Arena}
    {stA st2 st3 : certcheck_mach.MState} {v : alloc.vec.Vec Std.U32}
    (run : FinishRun s ar1 st step results terms ar' st' stp ws c arA stA st2 v st3)
    (no' : ar'.overflow = false) (ba : Below (ar1, st)) {r : Nat} {y : Std.U32}
    (hold : ¬ RegHolds st r y.val) (hy1 : y.val < ar1.nodes.val.length) (hr : RegHolds st' r y.val) :
    ∃ j, ∃ (hj : j < ws.val.length), WritesReg ws.val j r ∧ ws.val[j].val = y := by
  obtain ⟨-, hg, hst2, -, wi, ⟨v1, -, est'⟩, -, -, -, -, -⟩ := run
  obtain ⟨fgA, -, -, -, -, hregs⟩ := wi
  have noA : arA.overflow = false := by
    cases ho : arA.overflow with
    | false => rfl
    | true => rw [fgA.2.1 ho] at no'; cases no'
  have h1A : ar1.nodes.val.length ≤ arA.nodes.val.length :=
    (BeamcProofs.CertCheck.ApplyGcSpec.barrierGc_grow R hg).1.length_le
  have hr3 : RegHolds st3 r y.val := by
    obtain ⟨e, he, h1, h2⟩ := hr
    exact ⟨e, by rw [est'] at he; exact he, h1, h2⟩
  rcases hregs r y.val hr3 with ⟨ho, -⟩ | ⟨j, -, hjl, hw, ⟨-, hyv⟩ | ⟨-, hyv⟩⟩
  · exfalso
    obtain ⟨ie, ve, -, -, est2⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hst2
    have holdA : RegHolds stA r y.val := by
      obtain ⟨e, he, h1, h2⟩ := ho
      exact ⟨e, by rw [est2] at he; exact he, h1, h2⟩
    rcases BeamcProofs.CertCheck.BarResPin.barrierGc_regsFrom R hg ba noA r y.val holdA with h0 | h0
    · exact hold h0
    · omega
  · exact ⟨j, hjl, hw, UScalar.eq_of_val_eq hyv.symm⟩
  · exfalso
    rcases hyv with hyv | hyv
    · omega
    · rw [no'] at hyv; cases hyv

set_option maxHeartbeats 1000000 in
/-- **One register holds the returned word** after the barrier that passes its value. -/
theorem BarAt.one {X : CutCtx World} {pi ci : Std.Usize} {ar0 : Arena} {w0 : Std.U64} {j k x : Nat}
    {st2 : certcheck_mach.MState} (h : BarAt X pi ci ar0 w0 j k x st2) {r r' : Nat}
    (hr : RegHolds st2 r x) (hr' : RegHolds st2 r' x) : r = r' := by
  obtain ⟨hpc, hs, y, psT, ps1, lits, ar, ar2, st, cur, cur2, step, op, imm, args, ht, hy, hi, hte,
    ⟨hp, -, v, hv, -⟩, ⟨fa, -⟩, ba, hold⟩ := h
  have g0 : Grow (y.1, y.2.1) (ar, st) := iter_grow hi (good_of_event hte)
  have g1 : Grow (ar, st) (ar2, st2) :=
    tgt_event_grow (barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows) hte
  have no2 : ar2.overflow = false := fa.2.2.1
  obtain ⟨vals, ar1, res, terms, hvals, l1, -, hfin, _, _, nres, _, -, -, -, -, -, hl, -⟩ :=
    BeamcProofs.CertCheck.EventBarrier.barParts_of hte
  obtain ⟨stp, ws, c, arA, stA, stN, vt, st3, run⟩ := finish_barrier_spec1 hfin
    (fun _ _ _ _ _ _ hg => BeamcProofs.CertCheck.BarrierSorted.barrierGc_sorted reads0 hg ba.1)
  have gF : Grow (ar1, st) (ar2, st2) :=
    finishBarrier_grow BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows.2 hfin
  have no1 : ar1.overflow = false := by
    cases ho : ar1.overflow with
    | false => rfl
    | true => rw [gF.2 ho] at no2; cases no2
  have ba1 : Below (ar1, st) :=
    ⟨ba.1, fun r x hr => lt_of_lt_of_le (ba.2.1 r x hr) l1.1.length_le,
      ba.2.2.imp id fun hf => lt_of_lt_of_le hf l1.1.length_le⟩
  have hx : x < ar.nodes.val.length := (List.getElem?_eq_some_iff.mp hv).1
  have hx1 : x < ar1.nodes.val.length := lt_of_lt_of_le hx l1.1.length_le
  have hsm : ar2.nodes.val.length ≤ 4294967295 := fa.2.2.2.1
  have hsm1 : ar1.nodes.val.length ≤ 4294967295 := gF.1.length_le.trans hsm
  -- the event's paired values are distinct
  have nd : vals.val.Nodup := by
    unfold TgtAt at ht
    obtain ⟨_, _, _, w1, ar3, st0, env, rd, ar4, br, bf, tr, al, -, -, hpr, -, -, hw⟩ := ht
    obtain ⟨z, q, wz, rz, gz, -⟩ := run_between rfl j y psT hw hy 0 (Nat.zero_le _)
    obtain ⟨rfl, rfl⟩ := WalkRun.zero wz rfl
    have no4 : ar4.overflow = false := by
      cases ho : ar4.overflow with
      | false => rfl
      | true => rw [g1.2 (g0.2 (gz.2 ho))] at no2; cases no2
    exact BeamcProofs.CertCheck.BarResNew.vals_nodup hw hpr no4 hvals
  have ndR : ∀ m1 m2 (h1 : m1 < (alloc.vec.Vec.deref res).val.length)
      (h2 : m2 < (alloc.vec.Vec.deref res).val.length),
      (alloc.vec.Vec.deref res).val[m1] = (alloc.vec.Vec.deref res).val[m2] →
      (alloc.vec.Vec.deref res).val[m1].val = x → m1 = m2 := by
    simp only [BeamcProofs.Ssa.deref_val]
    intro m1 m2 h1 h2 he hm
    rcases BeamcProofs.CertCheck.TgtBarrier.loop1_shape hl with heq | hnew
    · have nd' : res.val.Nodup := heq ▸ nd
      exact (List.Nodup.getElem_inj_iff nd').mp he
    · exfalso
      have := (hnew.1 _ (List.getElem_mem h1) no1).1
      omega
  obtain ⟨e, he, -, hex⟩ := id hr
  obtain rfl := hex
  obtain ⟨j1, hj1, hw1, hv1⟩ := written_old reads0 run no2 ba1 (hold r) hx1 hr
  obtain ⟨j2, hj2, hw2, hv2⟩ := written_old reads0 run no2 ba1 (hold r') hx1 hr'
  obtain ⟨m, mono⟩ := run.2.2.2.2.2.2.2.2.2.2
  have hnn : ws.val[j1].val ≠ ssa_sym.sym.NONE := by
    intro hn
    rw [hv1] at hn
    have : e.2.val = 4294967295 := by rw [hn]; exact BeamcProofs.CertCheck.Coh.none_val
    omega
  have hj := mono.inj (P := fun t => t.val = e.2.val) ndR hj1 hj2 hnn
    (by show ws.val[j1].val.val = e.2.val; rw [hv1]) (by rw [hv1, hv2])
  subst hj
  obtain ⟨_, r1, hl1, hr1⟩ := hw1
  obtain ⟨_, r2, hl2, hr2⟩ := hw2
  rw [hl1] at hl2
  cases hl2
  rw [← hr1, ← hr2]

/-! ## The prophecy -/

/-- `BarAt` for a value: its index, its leaf and the state after. -/
abbrev BarAtP (X : CutCtx World) (ci pi : Std.Usize) (ar0 : Arena) (w0 : Std.U64) (k : Nat)
    (p : Nat × Nat × certcheck_mach.MState) : Prop :=
  BarAt X pi ci ar0 w0 p.1 k p.2.1 p.2.2

open Classical in
/-- **What the calls of a path's run return**, read off the run: for a value the walk passes at index `j`, the
word of the register holding it at `j + 1` (`R`: the machine's reads at every index) and the source's value of
it there (`V`). For any other value nothing is asked: a word and no value. `ci`: the cut the paths start at. -/
noncomputable def pwOf (X : CutCtx World) (R : Nat → Reads) (V : Nat → Nat → Option FullVal)
    (ci pi : Std.Usize) : PathRets := fun ar0 w0 k =>
  if h : ∃ p, BarAtP X ci pi ar0 w0 k p then
    some (if hr : ∃ r, RegHolds h.choose.2.2 r h.choose.2.1 then (R (h.choose.1 + 1)).reg hr.choose else 0,
      V (h.choose.1 + 1) k)
  else some (0, none)

/-- **The prophecy has a word for every value** (`StartInv.PairedWords`). -/
theorem pwOf_some (X : CutCtx World) (R : Nat → Reads) (V : Nat → Nat → Option FullVal) (ci pi : Std.Usize)
    (ar0 : Arena) (w0 : Std.U64) (k : Nat) : ∃ w, (pwOf X R V ci pi ar0 w0).word k = some w := by
  unfold Rets.word pwOf
  split <;> exact ⟨_, rfl⟩

theorem pairedWords_pwOf (X : CutCtx World) (R : Nat → Reads) (V : Nat → Nat → Option FullVal) (ci : Std.Usize)
    (c : Nat) : BeamcProofs.CertCheck.CutWalk.PairedWords X c (pwOf X R V ci) :=
  fun pi _ ar0 w0 _ _ _ _ _ _ _ k _ _ => pwOf_some X R V ci pi ar0 w0 k.val

/-- **The prophecy word is the returned one**: the word, after the call, of the register holding the value. -/
theorem pwOf_word {X : CutCtx World} {R : Nat → Reads} {V : Nat → Nat → Option FullVal} {pi ci : Std.Usize}
    {ar0 : Arena} {w0 : Std.U64} {j k x : Nat} {st2 : certcheck_mach.MState}
    (h : BarAt X pi ci ar0 w0 j k x st2) {r : Nat} (hr : RegHolds st2 r x) :
    (pwOf X R V ci pi ar0 w0).word k = some ((R (j + 1)).reg r) := by
  have hex : ∃ p, BarAtP X ci pi ar0 w0 k p := ⟨(j, x, st2), h⟩
  obtain ⟨e1, e2, e3⟩ := h.det hex.choose_spec
  have hr' : ∃ r, RegHolds hex.choose.2.2 r hex.choose.2.1 := ⟨r, by rw [e2, e3]; exact hr⟩
  have key : ∀ (a : Nat) (s : certcheck_mach.MState) (q : ∃ r, RegHolds s r a), a = x → s = st2 →
      q.choose = r := by
    rintro _ _ q rfl rfl
    exact h.one q.choose_spec hr
  unfold Rets.word pwOf
  rw [dif_pos hex, dif_pos hr', key _ _ hr' e2 e3, e1]
  rfl

/-- **The prophecy value is the source's after the call.** -/
theorem pwOf_val {X : CutCtx World} {R : Nat → Reads} {V : Nat → Nat → Option FullVal} {pi ci : Std.Usize}
    {ar0 : Arena} {w0 : Std.U64} {j k x : Nat} {st2 : certcheck_mach.MState}
    (h : BarAt X pi ci ar0 w0 j k x st2) : (pwOf X R V ci pi ar0 w0).val k = V (j + 1) k := by
  have hex : ∃ p, BarAtP X ci pi ar0 w0 k p := ⟨(j, x, st2), h⟩
  obtain ⟨e1, -, -⟩ := h.det hex.choose_spec
  unfold Rets.val pwOf
  rw [dif_pos hex, e1]
  rfl

/-! ## At the event -/

/-- A register's node is not pending where `PendFree` holds, if it is a value's leaf. -/
theorem not_pend_of_reg {ps : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} {ar : Arena}
    {st : certcheck_mach.MState} (pf : PendFree ps lits (ar, st)) (fa : Facts ar) {r x k : Nat}
    (hr : RegHolds st r x) (hv : ValAt ar x k) : ¬ Pend ps x := by
  obtain ⟨v, hn, -⟩ := hv
  obtain ⟨e, he, -, hx⟩ := hr
  have hval : ((wArena ar)[x]?.any isValueNode) = true := by
    rw [BeamcProofs.CertCheck.SegStep.wArena_plain hn (by simp [decodeLeaf])]
    simp [ofExtracted, isValueNode]
  exact BeamcProofs.CertCheck.PendFree.reachL_here (pf.1 x (.inl (.inl ⟨e, he, hx⟩))) fa.2.2.1 fa.2.2.2.1 fa.1 x
    Relation.ReflTransGen.refl hval

/-- **The barrier event passes the pending results its registers hold.** -/
theorem barAt_of {X : CutCtx World} {pi ci : Std.Usize} {ar0 : Arena} {w0 : Std.U64} {j : Nat}
    (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length)
    {y : WState} {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} {ar ar2 : Arena}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op imm args}
    (ht : TgtAt X pi ci ar0 w0 j y psT lits)
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (fa : Facts ar2) (uq : ValUniq ar2) (ba : Below (ar, st))
    (pf : PendFree psT psT.lits (ar, st)) (pf' : PendFree ps' ps'.lits (ar2, st2))
    {x k r : Nat} (hp : Pend psT x) (hv : ValAt ar x k) (hr : RegHolds st2 r x) :
    BarAt X pi ci ar0 w0 j k x st2 := by
  have g1 : Grow (ar, st) (ar2, st2) :=
    tgt_event_grow (barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows) hte
  have fa0 : Facts ar := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2)) g1 fa
  exact ⟨hpc, hs, y, psT, ps', lits, ar, ar2, st, cur, cur2, step, op, imm, args, ht, iter_running hi, hi, hte,
    ⟨hp, not_pend_of_reg pf' fa hr (hv.mono g1.1), hv⟩, ⟨fa, uq⟩, ba,
    fun r' hr' => not_pend_of_reg pf fa0 hr' hv hp⟩

/-- **PW-VAL** (`srcPart_barrier`'s `pwVal`): the prophecy names, for a value the barrier at index `j` passes,
the source's value of it after the call (`V (j + 1)`: the source's registers there), register or not. -/
theorem pwVal_of {X : CutCtx World} {R : Nat → Reads} {V : Nat → Nat → Option FullVal} {pi ci : Std.Usize}
    {ar0 : Arena} {w0 : Std.U64} {j : Nat}
    (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length)
    {y : WState} {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} {ar ar2 : Arena}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op imm args}
    (ht : TgtAt X pi ci ar0 w0 j y psT lits)
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (fa : Facts ar2) (uq : ValUniq ar2) (ba : Below (ar, st)) (pf : PendFree psT psT.lits (ar, st))
    {regs : BeamcProofs.Spec.FullMachine.RegFile} (hV : ∀ d : BeamcCore.Opt.ssa.ValId, V (j + 1) d.val = regs (slot X.entry d)) :
    ∀ (d : BeamcCore.Opt.ssa.ValId) x, Pend psT x → ¬ Pend ps' x → ValAt ar x d.val →
      (pwOf X R V ci pi ar0 w0).val d.val = regs (slot X.entry d) := by
  intro d x hp hnp hv
  have g1 : Grow (ar, st) (ar2, st2) :=
    tgt_event_grow (barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows) hte
  have fa0 : Facts ar := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2)) g1 fa
  have h : BarAt X pi ci ar0 w0 j d.val x st2 :=
    ⟨hpc, hs, y, psT, ps', lits, ar, ar2, st, cur, cur2, step, op, imm, args, ht, iter_running hi, hi, hte,
      ⟨hp, hnp, hv⟩, ⟨fa, uq⟩, ba, fun r' hr' => not_pend_of_reg pf fa0 hr' hv hp⟩
  rw [pwOf_val h, hV]

/-- **`pwRet`** (`BarResPin.resPin_of`'s premise) for the run's own prophecy: a register holding a pending
result after the barrier at index `j` holds the word the prophecy names. -/
theorem pwRet_of {X : CutCtx World} {R : Nat → Reads} {V : Nat → Nat → Option FullVal} {pi ci : Std.Usize}
    {ar0 : Arena} {w0 : Std.U64} {j : Nat}
    (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length)
    {y : WState} {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} {ar ar2 : Arena}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op imm args}
    (ht : TgtAt X pi ci ar0 w0 j y psT lits)
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (fa : Facts ar2) (uq : ValUniq ar2) (ba : Below (ar, st))
    (pf : PendFree psT psT.lits (ar, st)) (pf' : PendFree ps' ps'.lits (ar2, st2)) :
    ∀ r x k w, RegHolds st2 r x → Pend psT x → ValAt ar x k →
      (pwOf X R V ci pi ar0 w0).word k = some w → (R (j + 1)).reg r = w := by
  intro r x k w hr hp hv hw
  rw [pwOf_word (barAt_of hpc hs ht hi hte fa uq ba pf pf' hp hv hr) hr] at hw
  exact Option.some.inj hw

/-- **`retRepr`** (`EventBarrier.pairRepr_of_pend`'s premise, for the results registers hold), from one fact of
the call's row (`row`): the returned word represents, in its value's lane, the value the source has for it
after the call. -/
theorem retRepr_of {X : CutCtx World} {R : Nat → Reads} {V : Nat → Nat → Option FullVal} {pi ci : Std.Usize}
    {ar0 : Arena} {w0 : Std.U64} {j : Nat}
    (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length)
    {y : WState} {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} {ar ar2 : Arena}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op imm args}
    (ht : TgtAt X pi ci ar0 w0 j y psT lits)
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (fa : Facts ar2) (uq : ValUniq ar2) (ba : Below (ar, st))
    (pf : PendFree psT psT.lits (ar, st)) (pf' : PendFree ps' ps'.lits (ar2, st2))
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {Es : BeamcProofs.SsaSym.Env}
    (pv : PendVal (pwOf X R V ci pi ar0 w0) ar psT vn Es) {hv' : BeamcProofs.Sim.HeapView}
    (row : ∀ r x k, RegHolds st2 r x → Pend psT x → ValAt ar x k →
      ∃ v, V (j + 1) k = some v ∧ BeamcProofs.Sim.LaneRepr hv' (BeamcProofs.SsaSym.valLane v) ((R (j + 1)).reg r) v) :
    ∀ r x, RegHolds st2 r x → Pend psT x →
      ∃ t v, vn x = some (t, v) ∧ BeamcProofs.Sim.LaneRepr hv' t ((R (j + 1)).reg r) v := by
  intro r x hr hp
  obtain ⟨k, hv, -, hvn⟩ := pv x hp
  obtain ⟨v, hV, hrep⟩ := row r x k hr hp hv
  have h := barAt_of hpc hs ht hi hte fa uq ba pf pf' hp hv hr
  rw [pwOf_val h, hV] at hvn
  exact ⟨_, v, hvn, hrep⟩

end BeamcProofs.CertCheck.RetWord
