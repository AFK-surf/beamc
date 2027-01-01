import BeamcProofs.CertCheck.AliveStep
import BeamcProofs.CertCheck.BootShape
import BeamcProofs.Sim.FullReprFacts
import BeamcProofs.CertCheck.BarResPin
import BeamcProofs.CertCheck.BarrierSorted
import BeamcProofs.CertCheck.CutInv0
import BeamcProofs.CertCheck.StartInv
import BeamcProofs.CertCheck.ValUniq
import BeamcProofs.RouteB.Checker.WalkStateAt

/-! # The words a path's calls return (LV, BAR-RES-REPR `pwRet`)

The run's prophecy `pw` (`PendPin.PathRets`) names, for each source value a call of the path defines, the word
the call returns and the value it represents. Here it is read off the target's run alone (`pwOf`), from the
machine's reads `R` and heap view `H` at every walk index (`R ar0 w0 n`: as this
path's walk sees the machine there, `CutInv.seen`: past a tail resolver's `Float` the return register has moved;
at `n = j + 1` both are of the state where the call has returned into this frame, not of the callee's `Ret`).
That the `n`-th boundary of a traversal is one machine state is **ATRAV-ONE** (RULES). Nothing of the source is in it:
the prophecy is fixed before the simulation, whose source state is any that the invariant relates (reviewer B,
12-22: a prophecy of the source's own registers could not be one for every such state).

* `BarAt … j k x st2`: the barrier event at walk index `j` passes the pending result `x`, the leaf of the value
  `k`; `st2` is the walk's state after it.
* **`BarAt.det`**: one value is passed at one index only. The target walk is a function of its inputs
  (`walkRun_det`), its arena only grows and its pending results only shrink (`run_between`), and a value has one
  leaf (`ValUniq`).
* **`BarAt.one`**: one place (a register, a `ctx` word: `BarPlace`) holds it there: what the state named before the
  event reaches no pending value (`PendFree`), and the barrier's write loop binds its distinct results in order.
* so `pwOf` is that place's word (`pwOf_word`: **`pwRet_of`**, `BarResPin.resPin_of`'s premise), and it names a
  word for every value (`pairedWords_pwOf`: `StartInv.PairedWords`);
* its value is the one that word represents in the lane of the value's type (`retVal`), and a word represents one
  value at most (`laneRepr_functional`). So it is of the value's type (**`retsTyped_pwOf`**, RETS-TYPED), and it
  is the source's value whenever the returned word represents that (**`pwVal_at`**, PW-VAL). -/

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
open BeamcProofs.CertCheck.BarPlace (Place Has WritesP written_ctx)
open BeamcProofs.CertCheck.LiveWalk (Cov)
open BeamcProofs.CertCheck.Live (StateNode)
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
  obtain ⟨_, _, _, w1, ar3, st, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, hsr, hal, hpr, htr, hsm, hbf, hsp, hasp, hw⟩ := h
  obtain ⟨_, _, _, w1', ar3', st', stM', env', rd', ar4', br', bf', tr', sp', ar4s', st2s', ps0', al', hsr', hal', hpr', htr', hsm', hbf', hsp', hasp', hw'⟩ := h'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, hl⟩ := startRun_det hsr hsr'
  obtain rfl := AliveRun.det hal hal'
  rw [hpr] at hpr'
  simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hpr'
  obtain ⟨rfl, rfl⟩ := hpr'
  rw [htr] at htr'; obtain rfl := Result.ok_injective htr'
  rw [hsm] at hsm'; obtain rfl := Result.ok_injective hsm'
  rw [hbf] at hbf'; obtain rfl := Result.ok_injective hbf'
  rw [hsp] at hsp'; obtain rfl := Result.ok_injective hsp'
  rw [hl] at hasp'
  rw [hasp] at hasp'
  have easp := Result.ok_injective hasp'
  simp only [Prod.mk.injEq] at easp
  obtain ⟨rfl, rfl, rfl⟩ := easp
  exact ⟨_, _, rfl, hw, hw'⟩

/-! ## The barrier that passes a value -/

/-- **The barrier event at walk index `j` passes the pending result `x`**, the leaf of the value `k`, and
leaves the walk's state `st2`, in the arena `ar2`. That arena has the checker's facts and one leaf per value; before
the event no register held `x`, and nothing the state named reached it. -/
def BarAt (X : CutCtx World) (pi ci : Std.Usize) (ar0 : Arena) (w0 : Std.U64) (j k x : Nat)
    (st2 : certcheck_mach.MState) (ar2 : Arena) : Prop :=
  ∃ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length)
    (y : WState) (psT ps' : certcheck_mach.path_check.P) (lits : certcheck_word.Lits)
    (ar : Arena) (st : certcheck_mach.MState) (cur cur2 : certcheck_mach.Cursor) (step : Std.U32) (op : _)
    (imm : _) (args : _),
    TgtAt X pi ci ar0 w0 j y psT lits ∧ y.2.2.2.2 = true ∧
    Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false) ∧
    certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) ∧
    (Pend psT x ∧ ¬ Pend ps' x ∧ ValAt ar x k) ∧
    (Facts ar2 ∧ ValUniq ar2) ∧ Below (ar, st) ∧ (∀ r, ¬ RegHolds st r x) ∧ ∃ L : Nat → Prop, Cov L ar st ∧ ¬ L x

/-- **A value is passed once**: at one walk index, by one leaf, into one state. -/
theorem BarAt.det {X : CutCtx World} {pi ci : Std.Usize} {ar0 : Arena} {w0 : Std.U64} {j j' k x x' : Nat}
    {st2 st2' : certcheck_mach.MState} {ar2 ar2' : Arena} (h : BarAt X pi ci ar0 w0 j k x st2 ar2)
    (h' : BarAt X pi ci ar0 w0 j' k x' st2' ar2') : j' = j ∧ x' = x ∧ st2' = st2 ∧ ar2' = ar2 := by
  -- not earlier than another
  have key : ∀ {j j' x x' : Nat} {st2 st2' : certcheck_mach.MState} {ar2 ar2' : Arena},
      BarAt X pi ci ar0 w0 j k x st2 ar2 → BarAt X pi ci ar0 w0 j' k x' st2' ar2' → ¬ j < j' := by
    rintro j j' x x' st2 st2' ar2 ar2'
      ⟨hpc, hs, y, psT, ps1, lits, ar, st, cur, cur2, step, op, imm, args, ht, hy, hi, hte, ⟨hp, hnp, hv⟩,
        -, -, -⟩
      ⟨_, _, y', psT', ps1', lits', ar', st', cur', cur2', step', op', imm', args', ht', hy', hi', hte',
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
  obtain ⟨hpc, hs, y, psT, ps1, lits, ar, st, cur, cur2, step, op, imm, args, ht, hy, hi, hte, ⟨hp, hnp, hv⟩,
    ⟨-, uq⟩, -, -⟩ := h
  obtain ⟨_, _, y', psT', ps1', lits', ar', st', cur', cur2', step', op', imm', args', ht', hy', hi', hte',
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
  exact ⟨rfl, uq _ _ _ hv1' hv1, rfl, rfl⟩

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
  obtain ⟨fgA, -, -, -, hregs⟩ := wi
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
    obtain ⟨Tnk, -, -, hst2'⟩ := hst2
    obtain ⟨ie, ve, -, -, est2⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hst2'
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

/-- **`written_old` at any place**, for a value's leaf that nothing the state named reaches (`cov`): a word the barrier
carries is one the state had. -/
theorem placed_old (R : Reads) {s : opt_verify.seg.Segment} {ar1 ar' : Arena} {st st' : certcheck_mach.MState}
    {step : Std.U32} {results terms : Slice Std.U32} {stp : opt_verify.seg.SymStep}
    {ws : alloc.vec.Vec SegWrite} {c : alloc.vec.Vec (Std.U32 × Std.U8 × Std.U32)} {arA : Arena}
    {stA st2 st3 : certcheck_mach.MState} {v : alloc.vec.Vec Std.U32}
    (run : FinishRun s ar1 st step results terms ar' st' stp ws c arA stA st2 v st3)
    (fa : Facts ar') (ba : Below (ar1, st)) {y k : Std.U32}
    (hold : ∀ r, ¬ RegHolds st r y.val) {L : Nat → Prop} (cov : Cov L ar1 st) (hL : ¬ L y.val)
    (hn : ar1.nodes.val[y.val]? = some (.Val k)) {A : WArena} {p : Place} (hr : Has A st' p y.val) :
    ∃ j, ∃ (hj : j < ws.val.length), WritesP A ws.val j p ∧ ws.val[j].val = y := by
  have no' : ar'.overflow = false := fa.2.2.1
  cases p with
  | reg r => exact written_old R run no' ba (hold r) (List.getElem?_eq_some_iff.mp hn).1 hr
  | ctx off =>
    have hg := run.2.1
    have gA : Grow (arA, stA) (ar', st') := by
      obtain ⟨-, -, -, -, ⟨fgA, -⟩, -⟩ := run
      exact ⟨fgA.1, fgA.2.1⟩
    -- what an arena before this one reaches from a covered node is not `y`
    have key : ∀ {arB : Arena} {stB : certcheck_mach.MState}, Grow (arB, stB) (ar', st') →
        ar1.nodes.val <+: arB.nodes.val → ∀ z, BeamcProofs.CertCheck.LiveWalk.RL L arB z → z ≠ y.val := by
      rintro arB stB g pre z hz rfl
      have fB : Facts arB := BeamcProofs.CertCheck.Walk.facts_back' g fa
      have hval : ((wArena arB)[y.val]?.any isValueNode) = true := by
        rw [BeamcProofs.CertCheck.SegStep.wArena_plain (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hn)
          (by simp [decodeLeaf])]
        simp [ofExtracted, isValueNode]
      exact hL (BeamcProofs.CertCheck.PendFree.reachL_here hz fB.2.2.1 fB.2.2.2.1 fB.1 y.val
        Relation.ReflTransGen.refl hval)
    have nc : ∀ e ∈ c.val, e.2.2.val ≠ y.val := by
      intro e he
      rcases BeamcProofs.CertCheck.BarResPin.barrierGc_cases R hg with ⟨_, _, arB, stB, out⟩ | ⟨hc0, h1, h2⟩
      · obtain ⟨vv, T, G, Z, Mv, Pa, C, -, -, ch, -, -, hcar, fgB, -, -, -, -, -, -, base⟩ := out
        have gB : Grow (arB, stB) (ar', st') := grow_trans (b := (arA, stA)) ⟨fgB.1, fgB.2.1⟩ gA
        have faB := BeamcProofs.CertCheck.Walk.facts_back' gB fa
        have noB : arB.overflow = false := faB.2.2.1
        have hblB : arB.nodes.val.length ≤ 4294967295 := faB.2.2.2.1
        have pre : ar1.nodes.val <+: arB.nodes.val := ch.1.1.1
        rcases hcar rfl e he with ⟨-, -, hwr, -⟩ | ⟨-, -, ⟨r, -, -, hn'⟩, -⟩ | ⟨hen, -⟩ | ⟨-, -, -, -, hfr⟩
        · obtain ⟨e', he', heq, -⟩ := hwr noB
          rw [← heq]
          exact key gB pre _ ((base.1 L (fun _ => ba) cov).2 _ (.inl (.inr (.inl ⟨e', he', .inr rfl⟩))))
        · intro hey
          have h3 := hn' noB
          rw [hey, BeamcProofs.CertCheck.SegStep.wArena_plain
            (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hn) (by simp [decodeLeaf])] at h3
          simp [ofExtracted] at h3
        · cases hen
        · intro hey
          have noA : arA.overflow = false := (BeamcProofs.CertCheck.Walk.facts_back' gA fa).2.2.1
          obtain ⟨-, -, f, hf⟩ := hfr noA
          rw [hey, BeamcProofs.CertCheck.AddSound.prefix_getElem? (pre.trans fgB.1) hn] at hf
          cases hf
      · have g1 : Grow (ar1, st) (ar', st') := by rw [← h1, ← h2]; exact gA
        exact key g1 (List.prefix_refl _) _ (cov _ (.inl (.inr (.inl ⟨e, hc0 e he, .inr rfl⟩))))
    obtain ⟨j, hj, hw, hv⟩ := written_ctx run nc hr
    exact ⟨j, hj, hw, UScalar.eq_of_val_eq hv⟩

set_option maxHeartbeats 1000000 in
/-- **One place holds the returned word** after the barrier that passes its value. -/
theorem BarAt.one {X : CutCtx World} {pi ci : Std.Usize} {ar0 : Arena} {w0 : Std.U64} {j k x : Nat}
    {st2 : certcheck_mach.MState} {ar2 : Arena} (h : BarAt X pi ci ar0 w0 j k x st2 ar2) {r r' : Place}
    (hr : Has (wArena ar2) st2 r x) (hr' : Has (wArena ar2) st2 r' x) : r = r' := by
  obtain ⟨hpc, hs, y, psT, ps1, lits, ar, st, cur, cur2, step, op, imm, args, ht, hy, hi, hte,
    ⟨hp, -, v, hv, -⟩, ⟨fa, -⟩, ba, hold, L, cov, hL⟩ := h
  have g0 : Grow (y.1, y.2.1) (ar, st) := iter_grow hi (good_of_event hte)
  have g1 : Grow (ar, st) (ar2, st2) :=
    tgt_event_grow (barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows) hte
  have no2 : ar2.overflow = false := fa.2.2.1
  obtain ⟨vals, ar1, res, terms, arB, stB, psMid, psAsp, ⟨hvals, l1, -, hfin, _, _, nres, _, _, -, -, -, -, hl, -⟩, -, hasp⟩ :=
    BeamcProofs.CertCheck.EventBarrier.barParts_of hte
  obtain ⟨hpreB2, hovB2, ⟨_, _, _, hst2A⟩, -⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
  obtain ⟨st1, hfin, cs, rfl⟩ := hfin
  have hregsB : st1.regs = st1.regs := rfl
  obtain ⟨stp, ws, c, arA, stA, stN, vt, st3, run⟩ := finish_barrier_spec1 hfin
    (fun _ _ _ _ _ _ hg => BeamcProofs.CertCheck.BarrierSorted.barrierGc_sorted reads0 hg ba.1)
  have gF : Grow (ar1, st) (arB, st1) :=
    finishBarrier_grow BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows.2 hfin
  have gB2 : Grow (arB, { st1 with ctx_slots := cs }) (ar2, st2) := ⟨hpreB2, hovB2⟩
  have noB : arB.overflow = false := by
    cases ho : arB.overflow with
    | false => rfl
    | true => rw [gB2.2 ho] at no2; cases no2
  have no1 : ar1.overflow = false := by
    cases ho : ar1.overflow with
    | false => rfl
    | true => rw [gF.2 ho] at noB; cases noB
  have ba1 : Below (ar1, st) :=
    ⟨ba.1, fun r x hr => lt_of_lt_of_le (ba.2.1 r x hr) l1.1.length_le,
      ba.2.2.imp id fun hf => lt_of_lt_of_le hf l1.1.length_le⟩
  have hx : x < ar.nodes.val.length := (List.getElem?_eq_some_iff.mp hv).1
  have hx1 : x < ar1.nodes.val.length := lt_of_lt_of_le hx l1.1.length_le
  have hsm : ar2.nodes.val.length ≤ 4294967295 := fa.2.2.2.1
  have hsmB : arB.nodes.val.length ≤ 4294967295 := gB2.1.length_le.trans hsm
  have hsm1 : ar1.nodes.val.length ≤ 4294967295 := gF.1.length_le.trans hsmB
  -- the event's paired values are distinct
  have nd : vals.val.Nodup := by
    unfold TgtAt at ht
    obtain ⟨_, _, _, w1, ar3, st0, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, -, -, hpr, -, hsm, -, -, hasp, hw⟩ := ht
    obtain ⟨p4s, o4s, -, ⟨ws0, hps0⟩⟩ := apply_src_projs_fields hasp
    obtain ⟨z, q, wz, rz, gz, -⟩ := run_between rfl j y psT hw hy 0 (Nat.zero_le _)
    obtain ⟨rfl, rfl⟩ := WalkRun.zero wz rfl
    have no4 : ar4.overflow = false := by
      cases ho : ar4.overflow with
      | false => rfl
      | true => rw [g1.2 (g0.2 (gz.2 (o4s ho)))] at no2; cases no2
    rcases hvals with h0 | ⟨e, he, -, rfl⟩
    · rw [h0]; exact List.nodup_nil
    · rw [BeamcProofs.CertCheck.ResVal.walkRun_barRes hw, hps0] at he
      exact BeamcProofs.CertCheck.PairedVal.paired_results_nodup hpr no4 e he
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
  obtain ⟨u, rfl⟩ : ∃ u : Std.U32, u.val = x := by
    cases r with
    | reg r => obtain ⟨e, -, -, hex⟩ := hr; exact ⟨_, hex⟩
    | ctx off => obtain ⟨e, -, -, hex⟩ := hr; exact ⟨_, hex⟩
  have cov1 : Cov L ar1 st := cov.mono ⟨l1.1, l1.2.1⟩
  have hv' := BeamcProofs.CertCheck.AddSound.prefix_getElem? l1.1 hv
  have faB : Facts arB := BeamcProofs.CertCheck.Walk.facts_back' (a := (arB, st1)) (b := (ar2, st2)) gB2 fa
  have hst2_regs : st2.regs = st1.regs := by rw [hst2A]
  have hst2_mem : st2.mem = st1.mem := by rw [hst2A]
  have hrB : Has (wArena ar2) st1 r u.val := by
    cases r with
    | reg rr =>
      obtain ⟨e, he, h1, h2⟩ := hr
      exact ⟨e, by rwa [← hst2_regs], h1, h2⟩
    | ctx off =>
      obtain ⟨e, he, h1, h2⟩ := hr
      exact ⟨e, by rwa [← hst2_mem], h1, h2⟩
  have hrB' : Has (wArena ar2) st1 r' u.val := by
    cases r' with
    | reg rr =>
      obtain ⟨e, he, h1, h2⟩ := hr'
      exact ⟨e, by rwa [← hst2_regs], h1, h2⟩
    | ctx off =>
      obtain ⟨e, he, h1, h2⟩ := hr'
      exact ⟨e, by rwa [← hst2_mem], h1, h2⟩
  obtain ⟨j1, hj1, hw1, hv1⟩ := placed_old reads0 run faB ba1 hold cov1 hL hv' hrB
  obtain ⟨j2, hj2, hw2, hv2⟩ := placed_old reads0 run faB ba1 hold cov1 hL hv' hrB'
  obtain ⟨m, mono⟩ := run.2.2.2.2.2.2.2.2.2.2.1
  have hnn : ws.val[j1].val ≠ ssa_sym.sym.NONE := by
    intro hn
    rw [hv1] at hn
    have : u.val = 4294967295 := by rw [hn]; exact BeamcProofs.CertCheck.Coh.none_val
    omega
  have hj := mono.inj (P := fun t => t.val = u.val) ndR hj1 hj2 hnn
    (by show ws.val[j1].val.val = u.val; rw [hv1]) (by rw [hv1, hv2])
  subst hj
  exact hw1.inj hw2

/-! ## The prophecy -/

/-- **A word represents one value at most**, in any lane. -/
theorem laneRepr_functional {h : BeamcProofs.Sim.HeapView} {t : BeamcCore.Opt.ssa.ValType} {w : BitVec 64}
    {v v' : FullVal} (r : BeamcProofs.Sim.LaneRepr h t w v) (r' : BeamcProofs.Sim.LaneRepr h t w v') : v = v' := by
  cases t with
  | Term => exact BeamcProofs.Sim.FullRepr.functional r r'
  | I64 => exact (show v = _ from r).trans (show v' = _ from r').symm
  | F64 => exact (show v = _ from r).trans (show v' = _ from r').symm
  | Bool =>
    rcases r with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases r' with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
    · rfl
    · rw [h1] at h2; exact absurd h2 (by decide)
    · rw [h1] at h2; exact absurd h2 (by decide)
    · rfl
  | RawHeapPtr => exact r.elim

open Classical in
/-- The value the word `w` represents in the lane of the SSA value `k`'s type, if any. -/
noncomputable def retVal (f : BeamcCore.Opt.ssa.SsaFunction) (h : BeamcProofs.Sim.HeapView) (w : BitVec 64)
    (k : Nat) : Option FullVal :=
  if e : ∃ v t, f.val_types.val[k]? = some t ∧ BeamcProofs.Sim.LaneRepr h t w v then some e.choose else none

theorem retVal_eq {f : BeamcCore.Opt.ssa.SsaFunction} {h : BeamcProofs.Sim.HeapView} {w : BitVec 64} {k : Nat}
    {t : BeamcCore.Opt.ssa.ValType} {v : FullVal} (ht : f.val_types.val[k]? = some t)
    (hr : BeamcProofs.Sim.LaneRepr h t w v) : retVal f h w k = some v := by
  have e : ∃ v t, f.val_types.val[k]? = some t ∧ BeamcProofs.Sim.LaneRepr h t w v := ⟨v, t, ht, hr⟩
  obtain ⟨t', ht', hr'⟩ := e.choose_spec
  obtain rfl : t = t' := Option.some.inj (ht.symm.trans ht')
  unfold retVal
  rw [dif_pos e]
  exact congrArg some (laneRepr_functional hr' hr)

theorem retVal_typed {f : BeamcCore.Opt.ssa.SsaFunction} {h : BeamcProofs.Sim.HeapView} {w : BitVec 64} {k : Nat}
    {t : BeamcCore.Opt.ssa.ValType} {v : FullVal} (hv : retVal f h w k = some v)
    (ht : f.val_types.val[k]? = some t) : BeamcProofs.SsaSym.LaneValue t v := by
  unfold retVal at hv
  split at hv
  · rename_i e
    obtain ⟨t', ht', hr'⟩ := e.choose_spec
    obtain rfl : t = t' := Option.some.inj (ht.symm.trans ht')
    rw [Option.some.inj hv] at hr'
    exact BeamcProofs.CertCheck.BootShape.laneValue_of_laneRepr hr'
  · cases hv

/-- The barrier that passes the value `k`, with a place holding its leaf after it: the walk index, the leaf,
the state and the arena after, the place. -/
abbrev BarHeld (X : CutCtx World) (ci pi : Std.Usize) (ar0 : Arena) (w0 : Std.U64) (k : Nat)
    (p : Nat × Nat × certcheck_mach.MState × Arena × Place) : Prop :=
  BarAt X pi ci ar0 w0 p.1 k p.2.1 p.2.2.1 p.2.2.2.1 ∧ Has (wArena p.2.2.2.1) p.2.2.1 p.2.2.2.2 p.2.1

/-- The word at a place in the reads `R`, `ctx` being where the machine's `ctx` register points. -/
def wordAt (X : CutCtx World) (R : Reads) (p : Place) : BitVec 64 := p.word (R.reg X.arch.ctxReg) R

open Classical in
/-- **What the calls of a path's run return**, read off the target's run: for a value the walk passes at index
`j`, the word of the place holding it at `j + 1` (`R`: the machine's reads at every index of this
path's walk, as the walk sees them, `CutInv.seen`: the walk's state there is one, `walkRun_det`) and the value that
word represents in the heap there (`H`). For any other value nothing is asked: a word and no value. `ci`: the
cut the paths start at. -/
noncomputable def pwOf (X : CutCtx World) (R : Arena → Std.U64 → Nat → Reads) (H : Nat → BeamcProofs.Sim.HeapView)
    (ci pi : Std.Usize) : PathRets := fun ar0 w0 k =>
  if h : ∃ p, BarHeld X ci pi ar0 w0 k p then
    some (wordAt X (R ar0 w0 (h.choose.1 + 1)) h.choose.2.2.2.2,
      retVal X.f (H (h.choose.1 + 1)) (wordAt X (R ar0 w0 (h.choose.1 + 1)) h.choose.2.2.2.2) k)
  else some (0, none)

/-- **The prophecy has a word for every value** (`StartInv.PairedWords`). -/
theorem pwOf_some (X : CutCtx World) (R : Arena → Std.U64 → Nat → Reads) (H : Nat → BeamcProofs.Sim.HeapView) (ci pi : Std.Usize)
    (ar0 : Arena) (w0 : Std.U64) (k : Nat) : ∃ w, (pwOf X R H ci pi ar0 w0).word k = some w := by
  unfold Rets.word pwOf
  split <;> exact ⟨_, rfl⟩

theorem pairedWords_pwOf (X : CutCtx World) (R : Arena → Std.U64 → Nat → Reads) (H : Nat → BeamcProofs.Sim.HeapView)
    (ci : Std.Usize) (c : Nat) : BeamcProofs.CertCheck.CutWalk.PairedWords X c (pwOf X R H ci) :=
  fun pi _ ar0 w0 _ _ _ _ _ _ _ k _ _ => pwOf_some X R H ci pi ar0 w0 k.val

/-- **RETS-TYPED**: a value the prophecy names is of its SSA value's type. -/
theorem retsTyped_pwOf (X : CutCtx World) (R : Arena → Std.U64 → Nat → Reads) (H : Nat → BeamcProofs.Sim.HeapView)
    (ci pi : Std.Usize) (ar0 : Arena) (w0 : Std.U64) :
    BeamcProofs.CertCheck.PendFreeStart.RetsTyped X.f (pwOf X R H ci pi ar0 w0) := by
  intro k t x ht hx
  unfold Rets.val pwOf at hx
  split at hx
  · exact retVal_typed (by simpa using hx) ht
  · simp at hx

/-- **The prophecy at a value the barrier at `j` passes**, held at the place `p` after it. -/
theorem pwOf_at {X : CutCtx World} {R : Arena → Std.U64 → Nat → Reads} {H : Nat → BeamcProofs.Sim.HeapView} {pi ci : Std.Usize}
    {ar0 : Arena} {w0 : Std.U64} {j k x : Nat} {st2 : certcheck_mach.MState} {ar2 : Arena}
    (h : BarAt X pi ci ar0 w0 j k x st2 ar2) {p : Place} (hr : Has (wArena ar2) st2 p x) :
    pwOf X R H ci pi ar0 w0 k =
      some (wordAt X (R ar0 w0 (j + 1)) p, retVal X.f (H (j + 1)) (wordAt X (R ar0 w0 (j + 1)) p) k) := by
  have hex : ∃ p, BarHeld X ci pi ar0 w0 k p := ⟨(j, x, st2, ar2, p), h, hr⟩
  obtain ⟨hb, hr'⟩ := hex.choose_spec
  obtain ⟨e1, e2, e3, e4⟩ := h.det hb
  rw [e2, e3, e4] at hr'
  have er := h.one hr' hr
  unfold pwOf
  rw [dif_pos hex, e1, er]

/-- `pwOf_at` at a register. -/
theorem pwOf_eq {X : CutCtx World} {R : Arena → Std.U64 → Nat → Reads} {H : Nat → BeamcProofs.Sim.HeapView} {pi ci : Std.Usize}
    {ar0 : Arena} {w0 : Std.U64} {j k x : Nat} {st2 : certcheck_mach.MState} {ar2 : Arena}
    (h : BarAt X pi ci ar0 w0 j k x st2 ar2) {r : Nat} (hr : RegHolds st2 r x) :
    pwOf X R H ci pi ar0 w0 k =
      some ((R ar0 w0 (j + 1)).reg r, retVal X.f (H (j + 1)) ((R ar0 w0 (j + 1)).reg r) k) :=
  pwOf_at h (p := .reg r) hr

/-- **The prophecy word is the returned one**: the word, after the call, of the place holding the value. -/
theorem pwOf_word {X : CutCtx World} {R : Arena → Std.U64 → Nat → Reads} {H : Nat → BeamcProofs.Sim.HeapView} {pi ci : Std.Usize}
    {ar0 : Arena} {w0 : Std.U64} {j k x : Nat} {st2 : certcheck_mach.MState} {ar2 : Arena}
    (h : BarAt X pi ci ar0 w0 j k x st2 ar2) {p : Place} (hr : Has (wArena ar2) st2 p x) :
    (pwOf X R H ci pi ar0 w0).word k = some (wordAt X (R ar0 w0 (j + 1)) p) := by
  unfold Rets.word
  rw [pwOf_at h hr]
  rfl

/-- **The prophecy value is the one the returned word represents**, in the lane of the value's type. -/
theorem pwOf_valAt {X : CutCtx World} {R : Arena → Std.U64 → Nat → Reads} {H : Nat → BeamcProofs.Sim.HeapView} {pi ci : Std.Usize}
    {ar0 : Arena} {w0 : Std.U64} {j k x : Nat} {st2 : certcheck_mach.MState} {ar2 : Arena}
    (h : BarAt X pi ci ar0 w0 j k x st2 ar2) {p : Place} (hr : Has (wArena ar2) st2 p x) {t : BeamcCore.Opt.ssa.ValType}
    {v : FullVal} (ht : X.f.val_types.val[k]? = some t)
    (rep : BeamcProofs.Sim.LaneRepr (H (j + 1)) t (wordAt X (R ar0 w0 (j + 1)) p) v) :
    (pwOf X R H ci pi ar0 w0).val k = some v := by
  unfold Rets.val
  rw [pwOf_at h hr, retVal_eq ht rep]
  rfl

/-- `pwOf_valAt` at a register. -/
theorem pwOf_val {X : CutCtx World} {R : Arena → Std.U64 → Nat → Reads} {H : Nat → BeamcProofs.Sim.HeapView} {pi ci : Std.Usize}
    {ar0 : Arena} {w0 : Std.U64} {j k x : Nat} {st2 : certcheck_mach.MState} {ar2 : Arena}
    (h : BarAt X pi ci ar0 w0 j k x st2 ar2) {r : Nat} (hr : RegHolds st2 r x) {t : BeamcCore.Opt.ssa.ValType}
    {v : FullVal} (ht : X.f.val_types.val[k]? = some t)
    (rep : BeamcProofs.Sim.LaneRepr (H (j + 1)) t ((R ar0 w0 (j + 1)).reg r) v) :
    (pwOf X R H ci pi ar0 w0).val k = some v :=
  pwOf_valAt h (p := .reg r) hr ht rep

/-! ## At the event -/

/-- A node the state names is not pending where `PendFree` holds, if it is a value's leaf. -/
theorem not_pend_of_state {ps : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} {ar : Arena}
    {st : certcheck_mach.MState} (pf : PendFree ps lits (ar, st)) (fa : Facts ar) {x k : Nat}
    (hs : StateNode st x) (hv : ValAt ar x k) : ¬ Pend ps x := by
  obtain ⟨v, hn, -⟩ := hv
  have hval : ((wArena ar)[x]?.any isValueNode) = true := by
    rw [BeamcProofs.CertCheck.SegStep.wArena_plain hn (by simp [decodeLeaf])]
    simp [ofExtracted, isValueNode]
  exact BeamcProofs.CertCheck.PendFree.reachL_here (pf.1 x (.inl hs)) fa.2.2.1 fa.2.2.2.1 fa.1 x
    Relation.ReflTransGen.refl hval

/-- `not_pend_of_state` at a register. -/
theorem not_pend_of_reg {ps : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} {ar : Arena}
    {st : certcheck_mach.MState} (pf : PendFree ps lits (ar, st)) (fa : Facts ar) {r x k : Nat}
    (hr : RegHolds st r x) (hv : ValAt ar x k) : ¬ Pend ps x := by
  obtain ⟨e, he, -, hx⟩ := hr
  exact not_pend_of_state pf fa (.inl ⟨e, he, hx⟩) hv

/-- **The barrier event passes the pending results its places hold.** -/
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
    {x k : Nat} {p : Place} (hp : Pend psT x) (hv : ValAt ar x k) (hr : Has (wArena ar2) st2 p x) :
    BarAt X pi ci ar0 w0 j k x st2 ar2 := by
  have g1 : Grow (ar, st) (ar2, st2) :=
    tgt_event_grow (barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows) hte
  have fa0 : Facts ar := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2)) g1 fa
  exact ⟨hpc, hs, y, psT, ps', lits, ar, st, cur, cur2, step, op, imm, args, ht, iter_running hi, hi, hte,
    ⟨hp, not_pend_of_state pf' fa hr.stateNode (hv.mono g1.1), hv⟩, ⟨fa, uq⟩, ba,
    fun r' hr' => not_pend_of_reg pf fa0 hr' hv hp, _, pf.1, fun hn => hn hp⟩

/-- **The finished call of an accepted `Barrier` event**, with the record it pushes. -/
theorem barrier_finish {s : opt_verify.seg.Segment} {ar ar2 : Arena} {st st2 : certcheck_mach.MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {step op imm args}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    ∃ (vals : alloc.vec.Vec Std.U32) (ar1 : Arena) (res terms : alloc.vec.Vec Std.U32),
      (vals.val = [] ∨ ∃ e ∈ ps.bar_res.val, e.1 = step ∧ e.2 = vals) ∧
      BeamcProofs.CertCheck.TgtBarrier.L1Inv ar vals.val ar1 res.val ∧
      (∃ arB st1, certcheck_mach.finish_barrier ar1 s st step (alloc.vec.Vec.deref res) (alloc.vec.Vec.deref terms) cur =
        ok (true, arB, st1, cur2) ∧
        arB.nodes.val <+: ar2.nodes.val ∧ (arB.overflow = true → ar2.overflow = true) ∧
        ∃ cs ts tg sz, st2 = { st1 with ctx_slots := cs, terms := ts, tags := tg, sizes := sz }) ∧
      ps1.bars.val = ps.bars.val ++ [{ step, op, imm, args, results := res, epoch := st.epoch }] := by
  unfold certcheck_mach.path_check.tgt_event at h
  simp only at h
  peel_bind h as i
  peel_bind h as ss
  peel_bind h as nres
  peel_bind h as ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, v6, v7', v8', v9t, v10g, isLo, isHi, v11a, vmv, vps, vsd, vlt, vsp, vspw, vals⟩ with h0
  have hv : vals.val = [] ∨ ∃ e ∈ ps.bar_res.val, e.1 = step ∧ e.2 = vals := by
    simpa using BeamcProofs.CertCheck.TgtBarrier.loop0_vals h0 (.inl rfl)
  have k := BeamcProofs.CertCheck.WalkRecord.loop0_log h0
  simp only at k
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := k
  change (Std.bind _ _) = _ at h
  peel_bind h as ⟨ar1, res⟩ with h1
  change (Std.bind _ _) = _ at h
  peel_bind h as prev
  change (Std.bind _ _) = _ at h
  peel_bind h as terms
  change (Std.bind _ _) = _ at h
  peel_bind h as ⟨b, ar3, st1, cur1⟩ with hf
  have l1 := BeamcProofs.CertCheck.TgtBarrier.loop1_spec h1 rfl
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨hb, h⟩ | ⟨-, h⟩
  · subst hb
    peel_bind h as L with hrec
    obtain ⟨cs, hL⟩ := BeamcProofs.CertCheck.TgtBarrier.record_ctx_slots_eq hrec
    rw [hL] at h
    peel_bind h as ⟨ar4, st2', psAsp⟩ with hasp
    obtain ⟨hpreAsp, hovAsp, ⟨tsA, tgA, szA, hst2A⟩, ws, hpsAsp⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
    peel_bind h as v13
    peel_bind h
    peel_bind h
    peel_bind h as b1
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · peel_bind h as l1'
      peel_bind h as now
      peel_bind h as v12
      peel_bind h as v16 with h16
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, true_and] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      exact ⟨vals, ar1, res, terms, hv, l1,
        ⟨ar3, st1, hf, hpreAsp, hovAsp, cs, tsA, tgA, szA, by rw [hst2A]⟩,
        by simpa [hpsAsp] using BeamcProofs.Ssa.push_ok _ _ _ h16⟩
    · peel_bind h as now
      peel_bind h as now1
      peel_bind h as v11
      peel_bind h as v16 with h16
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, true_and] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      exact ⟨vals, ar1, res, terms, hv, l1,
        ⟨ar3, st1, hf, hpreAsp, hovAsp, cs, tsA, tgA, szA, by rw [hst2A]⟩,
        by simpa [hpsAsp] using BeamcProofs.Ssa.push_ok _ _ _ h16⟩
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    exact absurd e.1.1 (by simp [certcheck.CC_SYNC, opt_verify.VALID])

/-- **A result of the event is held by a register after it** (BAR-RES-HELD, for the results the record names), when
the step gives no memory word a value. -/
theorem result_held {X : CutCtx World} {pi ci : Std.Usize} {ar0 : Arena} {w0 : Std.U64} {j : Nat}
    {y : WState} {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} {ar ar2 : Arena}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op imm args}
    (hs : ci.val < X.segs.val.length) (hpc : pi.val < X.cert.cut.paths.val.length)
    (ht : TgtAt X pi ci ar0 w0 j y psT lits)
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (fa : Facts ar2) (ba : Below (ar, st))
    (noMem : ∀ stp, X.segs.val[ci.val].steps.val[step.val]? = some stp →
      BeamcProofs.CertCheck.FinishBarrierRun.NoMemVal stp.writes.val) {bar : certcheck_mach.path_check.Bar}
    (hbar : ps'.bars.val[psT.bars.val.length]? = some bar) {t : Std.U32} (hm : t ∈ bar.results.val) :
    ∃ r, RegHolds st2 r t.val := by
  obtain ⟨vals, ar1, res, terms, hvals, l1, hfin, hb⟩ := barrier_finish hte
  obtain ⟨arB, st1, hfin, hpreB2, hovB2, cs, tsA, tgA, szA, rfl⟩ := hfin
  rw [hb] at hbar
  simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hbar
  subst hbar
  have gc := BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows
  have gF : Grow (ar1, st) (arB, st1) := finishBarrier_grow gc.2 hfin
  have noB : arB.overflow = false := by
    cases ho : arB.overflow with
    | false => rfl
    | true => have h := hovB2 ho; rw [fa.2.2.1] at h; cases h
  have no1 : ar1.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gF noB
  have resV : BeamcProofs.CertCheck.ResVal.ResVal psT ar := by
    unfold TgtAt at ht
    obtain ⟨_, _, _, w1, ar3, st0, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, -, -, hpr, -, hsm, -, -, hasp, hw⟩ := ht
    obtain ⟨p4s, o4s, -, ⟨ws0, hps0⟩⟩ := apply_src_projs_fields hasp
    have no4 : ar4.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows
      (BeamcProofs.CertCheck.LiveWalk.grows_trans ⟨p4s, o4s⟩
        (walkRun_grow reads0 gc (barGrows gc) ((hw.iter hi).event hte) (.inl rfl))) fa.2.2.1
    have h0 : BeamcProofs.CertCheck.ResVal.ResVal ps0 ar4s := by
      intro e he v hv
      rw [hps0] at he
      rcases BeamcProofs.CertCheck.PendFreeStart.resVal_start (ps := startP env rd lits bf br tr al) rfl hpr no4 e he v hv with
        ⟨k, hk⟩ | ⟨j, hj⟩
      · exact .inl ⟨k, BeamcProofs.CertCheck.AddSound.prefix_getElem? p4s hk⟩
      · exact .inr ⟨j, BeamcProofs.CertCheck.AddSound.prefix_getElem? p4s hj⟩
    exact BeamcProofs.CertCheck.ResVal.resVal_run reads0 gc (WalkRun.iter hw hi) (.inr fun _ h => by cases h) h0
  have small : ar1.nodes.val.length ≤ 4294967295 := gF.1.length_le.trans (hpreB2.length_le.trans fa.2.2.2.1)
  have nn : ∀ u ∈ (alloc.vec.Vec.deref res).val, u ≠ ssa_sym.sym.NONE := by
    intro u hu he
    rw [BeamcProofs.Ssa.deref_val] at hu
    have hlt : u.val < ar1.nodes.val.length := by
      rcases l1.2.2.2 u hu with h | h
      · rcases BeamcProofs.CertCheck.ResVal.valsVal_of hvals resV u h with ⟨_, hk⟩ | ⟨_, hk⟩ <;>
          exact lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hk).1 l1.1.length_le
      · exact (h no1).2
    have hv : u.val = 4294967295 := by rw [he]; exact BeamcProofs.CertCheck.Coh.none_val
    omega
  obtain ⟨e, he, het⟩ := BeamcProofs.CertCheck.BarrierSorted.results_held' reads0 hfin ba.1 nn noMem t
    (by rw [BeamcProofs.Ssa.deref_val]; exact hm)
  exact ⟨e.1.val, e, he, rfl, by rw [het]⟩

/-- **PW-VAL** (`srcPart_barrier`'s `land`): the prophecy names, for a value the barrier at index `j` passes,
the source's value of it after the call. `row`, a fact of the call's row at this very source state: the returned
word represents, in the lane of the value's type, what the source has for it. -/
theorem pwVal_place {X : CutCtx World} {R : Arena → Std.U64 → Nat → Reads} {H : Nat → BeamcProofs.Sim.HeapView} {pi ci : Std.Usize}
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
    {regs : BeamcProofs.Spec.FullMachine.RegFile}
    {d : BeamcCore.Opt.ssa.ValId} {x : Std.U32} (hp : Pend psT x.val) (hnp : ¬ Pend ps' x.val)
    (hv : ValAt ar x.val d.val) {p : Place} (hr : Has (wArena ar2) st2 p x.val)
    (row : ∃ t v, X.f.val_types.val[d.val]? = some t ∧ regs (slot X.entry d) = some v ∧
        BeamcProofs.Sim.LaneRepr (H (j + 1)) t (wordAt X (R ar0 w0 (j + 1)) p) v) :
    (pwOf X R H ci pi ar0 w0).val d.val = regs (slot X.entry d) := by
  have g1 : Grow (ar, st) (ar2, st2) :=
    tgt_event_grow (barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows) hte
  have fa0 : Facts ar := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2)) g1 fa
  have h : BarAt X pi ci ar0 w0 j d.val x.val st2 ar2 :=
    ⟨hpc, hs, y, psT, ps', lits, ar, st, cur, cur2, step, op, imm, args, ht, iter_running hi, hi, hte,
      ⟨hp, hnp, hv⟩, ⟨fa, uq⟩, ba, fun r' hr' => not_pend_of_reg pf fa0 hr' hv hp, _, pf.1, fun hn => hn hp⟩
  obtain ⟨t, v, hty, hreg, rep⟩ := row
  rw [pwOf_valAt h hr hty rep, hreg]

/-- `pwVal_place` at the registers. -/
theorem pwVal_at {X : CutCtx World} {R : Arena → Std.U64 → Nat → Reads} {H : Nat → BeamcProofs.Sim.HeapView} {pi ci : Std.Usize}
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
    {regs : BeamcProofs.Spec.FullMachine.RegFile}
    {d : BeamcCore.Opt.ssa.ValId} {x : Std.U32} (hp : Pend psT x.val) (hnp : ¬ Pend ps' x.val)
    (hv : ValAt ar x.val d.val) (held : ∃ r, RegHolds st2 r x.val)
    (row : ∀ r, RegHolds st2 r x.val → ∃ t v, X.f.val_types.val[d.val]? = some t ∧ regs (slot X.entry d) = some v ∧
        BeamcProofs.Sim.LaneRepr (H (j + 1)) t ((R ar0 w0 (j + 1)).reg r) v) :
    (pwOf X R H ci pi ar0 w0).val d.val = regs (slot X.entry d):= by
  obtain ⟨r, hr⟩ := held
  exact pwVal_place hpc hs ht hi hte fa uq ba pf hp hnp hv (p := .reg r) hr (row r hr)

/-- **`pwRet`** (`BarResPin.resPin_of`'s premise) for the run's own prophecy: a place holding a pending
result after the barrier at index `j` holds the word the prophecy names. -/
theorem pwRet_place {X : CutCtx World} {R : Arena → Std.U64 → Nat → Reads} {H : Nat → BeamcProofs.Sim.HeapView} {pi ci : Std.Usize}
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
    ∀ p x k w, Has (wArena ar2) st2 p x → Pend psT x → ValAt ar x k →
      (pwOf X R H ci pi ar0 w0).word k = some w → wordAt X (R ar0 w0 (j + 1)) p = w := by
  intro r x k w hr hp hv hw
  rw [pwOf_word (barAt_of hpc hs ht hi hte fa uq ba pf pf' hp hv hr) hr] at hw
  exact Option.some.inj hw

/-- `pwRet_place` at a register. -/
theorem pwRet_of {X : CutCtx World} {R : Arena → Std.U64 → Nat → Reads} {H : Nat → BeamcProofs.Sim.HeapView} {pi ci : Std.Usize}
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
      (pwOf X R H ci pi ar0 w0).word k = some w → (R ar0 w0 (j + 1)).reg r = w :=
  fun r => pwRet_place hpc hs ht hi hte fa uq ba pf pf' (.reg r)

/-- **`retRepr`** (`EventBarrier.pairRepr_of_pend`'s premise, for the results places hold), from one fact of
the call's row (`row`): the returned word represents some value in the lane of its SSA value's type. -/
theorem retRepr_place {X : CutCtx World} {R : Arena → Std.U64 → Nat → Reads} {H : Nat → BeamcProofs.Sim.HeapView} {pi ci : Std.Usize}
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
    (pv : PendVal (pwOf X R H ci pi ar0 w0) ar psT vn Es)
    (row : ∀ p x k, Has (wArena ar2) st2 p x → Pend psT x → ValAt ar x k →
      ∃ t v, X.f.val_types.val[k]? = some t ∧ BeamcProofs.Sim.LaneRepr (H (j + 1)) t (wordAt X (R ar0 w0 (j + 1)) p) v) :
    ∀ p x, Has (wArena ar2) st2 p x → Pend psT x →
      (∃ j, ar.nodes.val[x]? = some (.Fresh j)) ∨
        ∃ t v, vn x = some (t, v) ∧ BeamcProofs.Sim.LaneRepr (H (j + 1)) t (wordAt X (R ar0 w0 (j + 1)) p) v := by
  intro r x hr hp
  rcases pv x hp with ⟨j', hj'⟩ | ⟨k, hv, -, hvn⟩
  · exact .inl ⟨j', hj'⟩
  · obtain ⟨t, v, hty, hrep⟩ := row r x k hr hp hv
    have h := barAt_of hpc hs ht hi hte fa uq ba pf pf' hp hv hr
    rw [pwOf_valAt h hr hty hrep] at hvn
    have hl := (BeamcProofs.CertCheck.BootShape.laneValue_of_laneRepr hrep).1
    exact .inr ⟨_, v, hvn, by rw [hl]; exact hrep⟩

end BeamcProofs.CertCheck.RetWord
