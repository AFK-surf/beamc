import BeamcProofs.CertCheck.CutInv0
import BeamcProofs.CertCheck.CutTrace
import BeamcProofs.CertCheck.SmfSound
import BeamcProofs.RouteB.Checker.Walk
import BeamcProofs.CertCheck.WalkRecord
import BeamcProofs.CertCheck.WalkEpoch
import BeamcProofs.CertCheck.HeapRegFrom
import BeamcProofs.CertCheck.CovIter
import BeamcProofs.CertCheck.SlotIter

/-!
# The cut walk invariant, from index `i` to `i + 1` (LV, CUT-SWITCH `Checked.Inv` step)

`inv_step`: `Inv … i σs σt` and one target hop `σt → σt'` (the machine runs walk step `i` of every
accepted path with the choices `π`) give `Inv … (i + 1) σs' σt'`.

A running walk state at index `i + 1` (`WalkRun.succ_inv`) is either

* **silent**: one continuing iteration from the running state at `i`: a write step (`Stutter`,
  `Join`, a `Float` that does not fail; `CovIter.iter_run_kind`). The src does not move (`σs' = σs`,
  `silent`); the tgt valuation moves with the frame of the environment, the value meanings (so
  `ValLink` stays) and the pending results' pins kept (`hop.coh`); or
* **an event restart**: the iteration stops at an event (a barrier, `B_BIFCMP` included, a
  collection, a branch, a taken failure, an end) and `tgt_event` restarts the walk. The src walk moves to the next pairing (rule 6 / rule 8: `src_*_sound`, the barrier's
  `u1raised_of_barrier` / `pair_barrier_args`); here the premise `event`.

Named premises (owner LV unless said): `hop` (the machine hop realizes the step: `prem`'s
static facts, `coh` (E2's `StepEffect` enters only there, through the `cohAtP_*` step lemmas at `WalkEnv`), both of a
silent step only; the composition layer), `event` (**EVENT-STEP**: the whole `InvBody` after an
event: the tgt valuation across the barrier, the `B_BIFCMP` boundary (BIFCMP-WALK) or the collection
(**GC-KEEPS**), and the src side of the pairing, the `u1raised` layer), `gcG` (V2 `applyGc_grow`), `opens`
(`SlotOpens`: the run's prophecy `cm` is right at a slot the step opens; where the slot stays, the memory does:
`SlotRun.hop_mem`, SLOT-MEM-SAME).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.Extend (Keeps)
open BeamcProofs.CertCheck.EvalStable (MachTree)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.Walk (Iter iter_running)
open BeamcProofs.Spec FullMachine
open BeamcProofs.SsaSym (Env)
open BeamcProofs.CertCheck.CutShape (choiceAt)

variable {World : Type}

theorem viewLe_trans {a b c : BeamcProofs.Sim.HeapView} (h1 : a.Le b) (h2 : b.Le c) : a.Le c :=
  h1.trans h2

/-- A walk state reached by an iteration and not running was produced by an iteration. -/
theorem WalkRun.stopped_inv {s : opt_verify.seg.Segment} {choices : Slice Std.U32} {cfg : SmfCtx}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    {q0 : SmfState}
    (h0 : x0.2.2.2.2 = true) {m : Nat} {z : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps : certcheck_mach.path_check.P} {q : SmfState}
    (h : WalkRun s choices cfg x0 ps0 q0 m z ps q)
    (hz : z.2.2.2.2 = false) :
    ∃ n y, m = n + 1 ∧ WalkRun s choices cfg x0 ps0 q0 n y ps q ∧ Iter s choices y z := by
  cases h with
  | refl => rw [h0] at hz; cases hz
  | iter hw hi => exact ⟨_, _, rfl, hw, hi⟩
  | event _ _ _ => cases hz

/-- **A running walk state at index `n + 1`**: an iteration from index `n`, or the restart after
an event (followed by its deterministic `smfStep`) that an iteration from index `n` stopped at. -/
theorem WalkRun.succ_inv {s : opt_verify.seg.Segment} {choices : Slice Std.U32} {cfg : SmfCtx}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    {q0 : SmfState}
    (h0 : x0.2.2.2.2 = true) {n : Nat} {y' : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps' : certcheck_mach.path_check.P} {q' : SmfState}
    (h : WalkRun s choices cfg x0 ps0 q0 (n + 1) y' ps' q') :
    (∃ y, WalkRun s choices cfg x0 ps0 q0 n y ps' q' ∧ Iter s choices y y') ∨
    (∃ y ar st cur ev ps q, WalkRun s choices cfg x0 ps0 q0 n y ps q ∧
      Iter s choices y (ar, st, cur, ev, false) ∧
      ∃ ar2 st2 st3 cur2, certcheck_mach.path_check.tgt_event ar s st ps cur ev =
        ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) ∧
        smfStep cfg ar2 ps' st2 ev q st3 q' ∧
        y' = (ar2, st3, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)) := by
  cases h with
  | iter hw hi => exact .inl ⟨_, hw, hi⟩
  | @event _ ar st cur ev ps q ar2 st2 st3 ps1 cur2 q2 hw ht hs =>
    obtain ⟨k, y, hk, hwy, hi⟩ := WalkRun.stopped_inv h0 hw rfl
    obtain rfl : k = n := by omega
    exact .inr ⟨y, ar, st, cur, ev, ps, q, hwy, hi, ar2, st2, st3, cur2, ht, hs, rfl⟩

/-- **What the hop `σt → σt'` gives for one accepted path's walk step `i`** (the composition
layer: the machine runs the segment step at the cursor). `prem`, `coh` and `tgt` are owed for a
**silent step only** (`y'` running; Fable P1 on #2125). At an event `y'` is the state the iteration
stopped in: its registers are read before the call while `σt'` is the machine after it, a collecting
barrier moves the young generation (no `heapView σt ≤ heapView σt'`), and `B_BIFCMP` writes a
`TermCmp` node, no machine tree; the obligation there is `StepSrc`'s `event`, the whole `InvBody` at
the restarted state. `cm` / `ma` are this traversal's
prophecies of the path (`cm k0 pi` / `ma k0 pi`, from `Inv`; reviewer B on #1994: a collection or a
`B_BIFCMP` boundary opens an epoch whose memory `ma` must predict, `memOpen`, which no arbitrary `ma` does). -/
structure Hop (X : CutCtx World) (W : SegCalls) (ci : Std.Usize) (σt σt' : BeamcProofs.Sim.MachEv.State World)
    (Zn : BeamcProofs.CertCheck.Region.Zones) (lits : certcheck_word.Lits)
    (psT : certcheck_mach.path_check.P)
    (cm : Nat → Nat → Option BeamcProofs.Sim.Memory) (ma : BeamcProofs.SsaSym.W.Openings)
    (s : opt_verify.seg.Segment) (choices : Slice Std.U32)
    (y y' : BeamcProofs.RouteB.Checker.Walk.WState) : Prop where
  /-- **A silent step's static facts** (`check_segment`'s, at the walk's cursor): the step `stp`, its
  writes well formed (`swf`), a branch's condition a machine tree (`bmt`): all the cut walk reads of
  the step (`PendFreeIter.pendFree_iter`). Not the whole `StepPrem`: its machine-effect field `eff`
  is asked for every coherent environment (EFF-ENV-FIXED, owner P1), and what a hop does to the
  valuation is `coh` below. A silent step is no collection: the machine's heap view only grows
  (VIEW-PIN). -/
  prem : y'.2.2.2.2 = true → ∃ stp, s.steps.val[y.2.2.1.step.val]? = some stp ∧
    SegWF (wArena y.1) (alloc.vec.Vec.deref stp.writes) ∧
    (∀ cond th el, stp.kind = .Branch cond th el → MachTree (wArena y.1) cond.val) ∧
    (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt).Le
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')
  /-- **A silent hop carries `CohAtP P`** for every step-stable `P` that fixes the activation's words
  (`WalkEnv`; the invariant's is `CutEnv`, which knows the epoch too) (P4 / P1, #1806's full `CohAt`; the run's constants `X.syms` fixed,
  EFF-ENV-FIXED; lead ruling (b) 12-19 14:03):
  for the run's prophecies and the frame's entry words, those of the activation (`TgtPc`: the machine's
  SP and `ctx` are `pin`'s moved by the producer's offset; for any other `sp` / `ctx` a step that
  writes a stack address, a `FrameEnter`, would have no coherent valuation after it), a coherent valuation before the hop gives
  one after it with the same value meanings, zones and node pins (a silent step drops none, P1's
  `cohAtP_*` step lemmas; the pending results' and a tail BIF's result's are read, `LeftWord`). Both valuations read the machine as the walk does
  (`seen`: at a tail resolver's `Float` / `End Return`, the result in the return register). -/
  coh : ∀ vn npin entryCsr (pin : EntryPin) (P : WEnv → Prop), BeamcProofs.CertCheck.Walk.FrameStable P →
    (∀ E, P E → BeamcProofs.CertCheck.Walk.WalkEnv entryCsr pin.sp pin.ctx X.syms E) →
    y'.2.2.2.2 = true → TgtPc X W pin ci σt y →
    BeamcProofs.CertCheck.Walk.CohAtP P Zn (Reads.ofState (seen X W ci σt y).m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) cm ma vn npin lits (y.1, y.2.1) →
    BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn →
    ∃ npin', BeamcProofs.CertCheck.Walk.CohAtP P Zn (Reads.ofState (seen X W ci σt' y').m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') cm ma vn npin' lits (y'.1, y'.2.1) ∧
      BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt' Zn ∧ ∀ x, npin' x = npin x
  /-- A silent step keeps the process's `ctx` address (`ZonesIn.machEvStep_ghost`: no silent step is a
  runtime call). -/
  ctxAddr : y'.2.2.2.2 = true → σt'.proc.ctxAddr = σt.proc.ctxAddr
  /-- **The hop moves the machine position** (`TgtPc`, SEGPROD, for the producer's calls `W`): from
  the producing call of `y`'s step to that of `y'`'s, over the absorbed ops in between. Required for
  a **silent step only** (`y'` running): at an event (a barrier, an end) the cursor stays while the
  machine may have run the call, and the position after it is the restart's, which `StepSrc`'s
  `event` gives with the whole `InvBody` (reviewer B 12-19 18:00). -/
  tgt : ∀ pin, y'.2.2.2.2 = true → TgtPc X W pin ci σt y → TgtPc X W pin ci σt' y'

/-- **A silent walk step keeps `PendFree`** (LV's `pendFree_iter`, from the step's `Iter` and the
hop's `prem`, the step's static facts: the cover lemmas read the checker's step only). Stated for **this run's** walk
record only (reviewer B P1 on #1989): `psT` is the record `TgtAt` gives for an accepted path at walk
step `i`, so its pending results are the `Val` leaves the pairing interned at the path start, not an
arbitrary set (for an arbitrary `psT` a silent `MovRI` can hash-share a pending node). A named premise
of `inv_step` until that lemma lands (owner LV, 12-20 12:00 UTC); it then proves this for every `X`. -/
def PendFreeIter (X : CutCtx World) : Prop :=
  ∀ (pi ci : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64) (i : Nat)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length)
    (y : BeamcProofs.RouteB.Checker.Walk.WState) (psT : certcheck_mach.path_check.P)
    (lits : certcheck_word.Lits) (y' : BeamcProofs.RouteB.Checker.Walk.WState),
    Accepted X pi ci ar0 w0 → TgtAt X pi ci ar0 w0 i y psT lits →
    Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y' →
    ∀ (σt σt' : BeamcProofs.Sim.MachEv.State World) (W : SegCalls) (Zn : BeamcProofs.CertCheck.Region.Zones)
      (cm : Nat → Nat → Option BeamcProofs.Sim.Memory) (ma : BeamcProofs.SsaSym.W.Openings),
    Hop X W ci σt σt' Zn psT.lits psT cm ma X.segs.val[ci.val]
        (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y' →
    y'.2.2.2.2 = true → BeamcProofs.CertCheck.SubstState.Below (y.1, y.2.1) →
    BeamcProofs.CertCheck.PendPin.PendFree psT psT.lits (y.1, y.2.1) →
    BeamcProofs.CertCheck.PendPin.PendFree psT psT.lits (y'.1, y'.2.1)

/-- **A silent iteration keeps the names of moved values**: only a collection adds any, and it opens an epoch. -/
theorem iter_silent_moved (R : Reads) {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {y y' : BeamcProofs.RouteB.Checker.Walk.WState} (hi : Iter s choices y y') (hr' : y'.2.2.2.2 = true)
    (hep : y'.2.1.epoch.val = y.2.1.epoch.val) : y'.2.1.moved = y.2.1.moved := by
  have hr := iter_running hi
  obtain ⟨ar, st, cur, ev, run⟩ := y
  obtain ⟨ar', st', cur', ev', run'⟩ := y'
  simp only at hr hr'
  have he : st'.epoch.val = st.epoch.val := hep
  subst hr hr'
  unfold Iter at hi
  rcases hs : s.steps.val[cur.step.val]? with _ | stp
  · have e : st' = st := (iter_nostep hi hs).2
    show st'.moved = st.moved
    rw [e]
  · rcases BeamcProofs.CertCheck.TagsWalk.iter_facts R s choices stp hi hs (fun hf => by cases hf) with
      ⟨-, k | ⟨_, _, _, _, -, hg⟩⟩ | ⟨k, -⟩
    · exact k.1.1
    · have h1 : st'.epoch.val = st.epoch.val + 1 := BeamcProofs.CertCheck.WalkEpoch.applyGc_epoch R hg
      exact absurd (h1.symm.trans he) (Nat.succ_ne_self st.epoch.val)
    · exact k.1

/-- **A silent iteration keeps the tag and size facts** (`FactsKept` on `Join` via `applyWrites_facts`,
on `Gc` contradicted by `hep`, on `Branch`/`Barrier` via `iter_run_kind`). -/
private theorem iter_silent_factsKept (R : Reads) {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {y y' : BeamcProofs.RouteB.Checker.Walk.WState} (hi : Iter s choices y y') (hr' : y'.2.2.2.2 = true)
    (hep : y'.2.1.epoch.val = y.2.1.epoch.val) :
    BeamcProofs.CertCheck.FactDefs.FactsKept y.2.1 y'.2.1 := by
  have hr := iter_running hi
  obtain ⟨ar, st, cur, ev, run⟩ := y
  obtain ⟨ar', st', cur', ev', run'⟩ := y'
  simp only at hr hr' hep
  subst hr hr'
  unfold Iter at hi
  rcases hs : s.steps.val[cur.step.val]? with _ | stp
  · have e : st' = st := (iter_nostep hi hs).2
    rw [e]; exact .of_eq ⟨rfl, rfl⟩
  have rk := BeamcProofs.CertCheck.CovIter.iter_run_kind s choices stp hi hs
  unfold certcheck_mach.next_event_loop.body at hi
  simp only [↓reduceIte, lift, bind_ok] at hi
  split at hi
  · (have e := Result.ok_injective hi; simp at e)
  split at hi
  · (have e := Result.ok_injective hi; simp at e)
  obtain ⟨stp', hidx, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have e2 : s.steps.val[(UScalar.cast .Usize cur.step).val]? = some stp := by rw [hcv]; exact hs
  have est : s.steps.val[(UScalar.cast .Usize cur.step).val] = stp := by
    rw [List.getElem?_eq_getElem hlt] at e2; exact Option.some.inj e2
  rw [est] at hi
  rcases rk with hk | hk | hk <;> rw [hk] at hi <;> dsimp only at hi
  · split at hi
    · split at hi
      · (have e := Result.ok_injective hi; simp at e)
      obtain ⟨_, -, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
      split at hi
      · (have e := Result.ok_injective hi; simp at e)
      obtain ⟨i8, -, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
      obtain ⟨_, -, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
      obtain ⟨⟨p, ar1, st1⟩, -, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
      change (if p = ssa_sym.sym.NONE then _ else _) = _ at hi
      split at hi
      · (have e := Result.ok_injective hi; simp at e)
      by_cases h81 : i8 = 1#u32
      · simp only [h81, ↓reduceIte] at hi
        (have e := Result.ok_injective hi; simp at e)
      · simp only [h81, ↓reduceIte] at hi
        obtain ⟨⟨b, ar2, st2⟩, -, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
        change (if b = true then _ else _) = _ at hi
        split at hi <;> (have e := Result.ok_injective hi; simp at e)
    · obtain ⟨⟨b, ar1, st1⟩, hw, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
      change (if b = true then _ else _) = _ at hi
      split at hi
      · have e := Result.ok_injective hi
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨-, rfl, -, -, -⟩ := e
        exact .of_eq (BeamcProofs.CertCheck.TagsWalk.applyWrites_facts R hw).1
      · (have e := Result.ok_injective hi; simp at e)
  all_goals
    obtain ⟨⟨b, ar1, st1⟩, hw, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
    change (if b = true then _ else _) = _ at hi
    split at hi
    · have e := Result.ok_injective hi
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl, -, -, -⟩ := e
      exact .of_eq (BeamcProofs.CertCheck.TagsWalk.applyWrites_facts R hw).1
    · (have e := Result.ok_injective hi; simp at e)

/-- **A silent iteration keeps the state's terms**: it is one accepted `apply_writes`, which keeps every region
field (`applyWrites_regionSame`). -/
theorem iter_silent_terms (R : Reads) {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {y y' : BeamcProofs.RouteB.Checker.Walk.WState} (hi : Iter s choices y y') (hr' : y'.2.2.2.2 = true)
    (ba : y.1.overflow = false → BeamcProofs.CertCheck.SubstState.Below (y.1, y.2.1))
    (no : y'.1.overflow = false) : y'.2.1.terms = y.2.1.terms := by
  have hr := iter_running hi
  obtain ⟨ar, st, cur, ev, run⟩ := y
  obtain ⟨ar', st', cur', ev', run'⟩ := y'
  simp only at hr hr'
  subst hr hr'
  have key : ∀ {ws : Slice opt_verify.seg.Write} {b : Bool} {ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
      {st1 : certcheck_mach.MState}, certcheck_mach.apply_writes ar st ws = ok (b, ar1, st1) → b = true →
      ar1.overflow = false → st1.terms = st.terms := by
    intro ws b ar1 st1 hw hb no1
    subst hb
    have g := BeamcProofs.CertCheck.Walk.applyWrites_grows R hw
    have no0 : ar.overflow = false := by
      cases ho : ar.overflow
      · rfl
      · rw [g.2 ho] at no1; cases no1
    exact (BeamcProofs.CertCheck.YoungBelowHeap0.applyWrites_regionSame R (ba no0) no1 hw).2.2.1
  unfold Iter at hi
  rcases hs : s.steps.val[cur.step.val]? with _ | stp
  · have e : st' = st := (iter_nostep hi hs).2
    show st'.terms = st.terms
    rw [e]
  have rk := BeamcProofs.CertCheck.CovIter.iter_run_kind s choices stp hi hs
  unfold certcheck_mach.next_event_loop.body at hi
  simp only [↓reduceIte, lift, bind_ok] at hi
  split at hi
  · (have e := Result.ok_injective hi; simp at e)
  split at hi
  · (have e := Result.ok_injective hi; simp at e)
  obtain ⟨stp', hidx, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have e2 : s.steps.val[(UScalar.cast .Usize cur.step).val]? = some stp := by rw [hcv]; exact hs
  have est : s.steps.val[(UScalar.cast .Usize cur.step).val] = stp := by
    rw [List.getElem?_eq_getElem hlt] at e2; exact Option.some.inj e2
  rw [est] at hi
  rcases rk with hk | hk | hk <;> rw [hk] at hi <;> dsimp only at hi
  · split at hi
    · split at hi
      · (have e := Result.ok_injective hi; simp at e)
      obtain ⟨_, -, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
      split at hi
      · (have e := Result.ok_injective hi; simp at e)
      obtain ⟨i8, -, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
      obtain ⟨_, -, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
      obtain ⟨⟨p, ar1, st1⟩, -, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
      change (if p = ssa_sym.sym.NONE then _ else _) = _ at hi
      split at hi
      · (have e := Result.ok_injective hi; simp at e)
      by_cases h81 : i8 = 1#u32
      · simp only [h81, ↓reduceIte] at hi
        (have e := Result.ok_injective hi; simp at e)
      · simp only [h81, ↓reduceIte] at hi
        obtain ⟨⟨b, ar2, st2⟩, -, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
        change (if b = true then _ else _) = _ at hi
        split at hi <;> (have e := Result.ok_injective hi; simp at e)
    · obtain ⟨⟨b, ar1, st1⟩, hw, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
      change (if b = true then _ else _) = _ at hi
      split at hi
      · rename_i hb
        have e := Result.ok_injective hi
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -⟩ := e
        exact key hw hb no
      · (have e := Result.ok_injective hi; simp at e)
  all_goals
    obtain ⟨⟨b, ar1, st1⟩, hw, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
    change (if b = true then _ else _) = _ at hi
    split at hi
    · rename_i hb
      have e := Result.ok_injective hi
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      exact key hw hb no
    · (have e := Result.ok_injective hi; simp at e)

end BeamcProofs.CertCheck.CutWalk

namespace BeamcProofs.CertCheck.SlotRun

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SlotStep
open BeamcProofs.CertCheck.CmpProphecyRun (slotOf)
open BeamcProofs.RouteB.Checker.Walk (WState)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- The walk's reads of the machine have its memory (`seen` changes a register only). -/
theorem seen_mem (X : CutCtx World) (W : SegCalls) (ci : Std.Usize)
    (σ : BeamcProofs.Sim.MachEv.State World) (y : WState) : (seen X W ci σ y).m.mem = σ.m.mem := by
  unfold seen
  split <;> rfl

open Classical in
/-- **A silent hop that keeps the slot keeps the machine memory.** -/
theorem hop_mem {X : CutCtx World} {W : SegCalls} {ci : Std.Usize}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {Zn : BeamcProofs.CertCheck.Region.Zones}
    {lits : certcheck_word.Lits} {psT : certcheck_mach.path_check.P}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : BeamcProofs.SsaSym.W.Openings}
    {s : opt_verify.seg.Segment} {choices : Slice Std.U32} {y y' : WState}
    (hop : Hop X W ci σt σt' Zn lits psT cm ma s choices y y') (hr : y'.2.2.2.2 = true)
    {entryCsr : Nat → BitVec 64} {pin : EntryPin} {P : WEnv → Prop}
    (hP : BeamcProofs.CertCheck.Walk.FrameStable P)
    (hW : ∀ E, P E → BeamcProofs.CertCheck.Walk.WalkEnv entryCsr pin.sp pin.ctx X.syms E)
    (tp : TgtPc X W pin ci σt y)
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {npin : Nat → Option (BitVec 64)}
    (co : BeamcProofs.CertCheck.Walk.CohAtP P Zn (Reads.ofState (seen X W ci σt y).m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) cm ma vn npin lits (y.1, y.2.1))
    (zi : BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn)
    (ss : SlotStep y.2.1 y'.2.1) (same : slotOf y'.2.1 = slotOf y.2.1) : σt'.m.mem = σt.m.mem := by
  obtain ⟨b1, bm, b3, b4, E, ρ, φ, hc, o, cv, lt, ll, vw, ci1, ecm, ema, evn, -, hp⟩ := co
  -- every node of the arena pinned to its word before the hop
  obtain ⟨np', ⟨-, -, -, -, E', ρ', φ', hc', -, -, -, -, -, -, -, ema', -, pn', -⟩, -, keep⟩ :=
    hop.coh vn (fun x => if x < y.1.nodes.val.length then some (ρ x) else none) entryCsr pin P hP hW hr tp
      ⟨b1, bm, b3, b4, E, ρ, φ, hc, o, cv, lt, ll, vw, ci1, ecm, ema, evn, (fun x w hx => by
        by_cases hl : x < y.1.nodes.val.length
        · simp only [hl, ↓reduceIte, Option.some.injEq] at hx
          exact ⟨hl, hx⟩
        · simp only [hl, ↓reduceIte] at hx
          cases hx), hp⟩ zi
  have old : ∀ x, x < y.1.nodes.val.length → ρ' x = ρ x := fun x hx =>
    (pn' x (ρ x) (by rw [keep]; simp only [hx, ↓reduceIte])).2
  have ep : y'.2.1.epoch = y.2.1.epoch := UScalar.eq_of_val_eq (congrArg Prod.fst same)
  have h := machMem_eq_of_holds hc.hm hc'.hm ep (mem_eq_of_sameSlot ss same) (by rw [ema', ema])
    (fun e he => ⟨old _ (bm e he).1, old _ (bm e he).2⟩)
  have h' : (seen X W ci σt' y').m.mem = (seen X W ci σt y).m.mem := h
  rwa [seen_mem, seen_mem] at h'

end BeamcProofs.CertCheck.SlotRun

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.Extend (Keeps)
open BeamcProofs.CertCheck.EvalStable (MachTree)
open BeamcProofs.CertCheck.CmpProphecyRun (slotOf)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.Walk (Iter iter_running)
open BeamcProofs.Spec FullMachine
open BeamcProofs.SsaSym (Env)
open BeamcProofs.CertCheck.CutShape (choiceAt)

variable {World : Type}

/-- The prophecy stays right where the slot and the memory stay. -/
theorem SlotMem.same {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {a b : certcheck_mach.MState}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} (h : SlotMem cm a σt) (e : slotOf b = slotOf a)
    (m : σt'.m.mem = σt.m.mem) : SlotMem cm b σt' := by
  have e1 : b.epoch.val = a.epoch.val := congrArg Prod.fst e
  have e2 : b.mem.val.length = a.mem.val.length := congrArg Prod.snd e
  unfold SlotMem
  rw [e1, e2, m]
  exact h

/-- **The prophecy `cm` where step `i` opens a slot** (CMPMEM-PROPHECY; of the run alone, no invariant in it): at every
accepted run with the choices `π`, if the walk state after step `i` is at another slot than the one before, `cm`'s
entry there is the machine's memory after the step. Slots never go back (SLOT-MONO), so this is the path's first
point at the slot, and `CmpProphecyRun.cmOf` is defined to be the memory there. -/
def SlotOpens (X : CutCtx World) (c : Nat) (cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm) (π : Nat → Nat)
    (i : Nat) (σt' : BeamcProofs.Sim.MachEv.State World) : Prop :=
  ∀ pi ci ar0 w0 tr, InvPath X c π (i + 1) pi ci ar0 w0 tr → ∀ y psT lits y' psT' lits',
    TgtAt X pi ci ar0 w0 i y psT lits → TgtAt X pi ci ar0 w0 (i + 1) y' psT' lits' → y.2.2.2.2 = true →
    y'.2.2.2.2 = true →
    slotOf y'.2.1 ≠ slotOf y.2.1 → SlotMem (cm pi ar0 w0) y'.2.1 σt'

/-- **A silent step keeps `Inv`'s conclusion** (the same `σs`, the tgt valuation moved by the step). -/
theorem invBody_silent {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs : State World} {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {y y' : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    (hseg : X.segs.val[ci.val]? = some s) (hr' : y'.2.2.2.2 = true)
    (pre : y.1.nodes.val <+: y'.1.nodes.val) (terms : y'.2.1.terms = y.2.1.terms)
    (kept : BeamcProofs.CertCheck.FactDefs.FactsKept y.2.1 y'.2.1) (hep : y'.2.1.epoch.val = y.2.1.epoch.val)
    (moved : y'.2.1.moved.val = y.2.1.moved.val)
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    (hop : ∀ Zn, Hop X W ci σt σt' Zn psT.lits psT (cm pi ar0 w0) (ma pi ar0 w0) s choices y y')
    (pf : ∀ Zn, Hop X W ci σt σt' Zn psT.lits psT (cm pi ar0 w0) (ma pi ar0 w0) s choices y y' →
      y'.2.2.2.2 = true → BeamcProofs.CertCheck.SubstState.Below (y.1, y.2.1) →
      BeamcProofs.CertCheck.PendPin.PendFree psT psT.lits (y.1, y.2.1) →
      BeamcProofs.CertCheck.PendPin.PendFree psT psT.lits (y'.1, y'.2.1))
    (sm : SlotMem (cm pi ar0 w0) y'.2.1 σt') :
    InvBody X entryCsr pin c cm ma pw W σs σt' pi ci ar0 w0 y' psT := by
  obtain ⟨Zn, vn, npin, hco, hzi, hpc, hpp, hfr, hsrc, htp⟩ := hb
  obtain ⟨npin', hco', hzi', hkeep⟩ := (hop Zn).coh vn npin entryCsr pin
    (CutEnvV X entryCsr pin (ma pi ar0 w0) Zn npin y psT)
    (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) (fun _ h => h.1) hr' htp hco hzi
  have he : y'.2.1.epoch = y.2.1.epoch := UScalar.eq_of_val_eq hep
  have hco2 : BeamcProofs.CertCheck.Walk.CohAtP
      (CutEnvV X entryCsr pin (ma pi ar0 w0) Zn npin' y' psT) Zn
      (Reads.ofState (seen X W ci σt' y').m) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (cm pi ar0 w0)
          (ma pi ar0 w0) vn npin'
      psT.lits (y'.1, y'.2.1) := hco'.imp fun E h => by
    refine ⟨h.1, ?_⟩
    rw [he]
    have h2 := h.2.mono (Av' := BeamcProofs.CertCheck.Walk.AliveVal y'.1 psT y.2.1.epoch)
      fun u hu => hu.back hfr.2 pre
    exact ⟨h2.epoch, h2.mem, h2.view, h2.sees, h2.live, h2.known.1.keep pre terms hkeep kept, h2.known.2⟩
  obtain ⟨npinC, moreC, hcpC, hcoC⟩ := cohAtP_pinCur hco2 (by rw [he]; exact hfr.2.mono pre)
    (P' := fun np => CutEnvV X entryCsr pin (ma pi ar0 w0) Zn np y' psT)
    (fun _ hm _ h => ⟨h.1, { h.2 with known := ⟨h.2.known.1.pins hm, h.2.known.2⟩ }⟩)
  refine ⟨Zn, vn, npinC, hcoC, hzi', ⟨hpc.1.trans ((hop Zn).ctxAddr hr').symm, hpc.2.1, sm,
      hpc.2.2.2.1.keep kept pre,
      (hpc.2.2.2.2.1.keep pre moved he hkeep ((hop Zn).prem hr').choose_spec.2.2.2).pins moreC, hcpC⟩,
    hpp.keep pre (fun x hx hnf => by
      obtain ⟨_, w, -, -, hw⟩ := (hpp x hx).resolve_left fun ⟨j, hj⟩ => hnf j hj
      have h1 : npin' x = some w := (hkeep x).trans hw
      rw [hw]; exact moreC x w h1),
    ⟨pf Zn (hop Zn) hr' hco.1 hfr.1, by rw [he]; exact hfr.2.mono pre⟩,
    ?_, (hop Zn).tgt pin hr' htp⟩
  rw [hep]
  refine hsrc.imp (fun h => h.mono_rv fun r v h => ?_)
    fun h => h.mono_pin fun x w hx => moreC x w ((hkeep x).trans hx)
  obtain ⟨w, hw, hrep⟩ := h
  obtain ⟨-, -, -, -, vle⟩ := (hop Zn).prem hr'
  exact ⟨w, moreC r.val w ((hkeep r.val).trans hw), BeamcProofs.CertCheck.FinishBarrierWalk.laneRepr_mono vle hrep⟩

/-- **`Inv` from `i` to `i + 1`.** `hop`: for every accepted path with the choices `π` up to `i`,
its walk step `i` is realized by the hop `σt → σt'`; `silent`: a silent step leaves the src state
(`σs' = σs`) and the entry words; `event`: a step that stops at a barrier or an end moves the src walk to the next
pairing (**EVENT-STEP**, the `u1raised` layer). -/
private theorem walkRun_det_q {s : opt_verify.seg.Segment} {ch : Slice Std.U32} {cfg : SmfCtx}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P} {q0 : SmfState}
    (h0 : x0.2.2.2.2 = true) :
    ∀ (n : Nat) (y y' : BeamcProofs.RouteB.Checker.Walk.WState)
      (ps ps' : certcheck_mach.path_check.P) (q q' : SmfState),
      WalkRun s ch cfg x0 ps0 q0 n y ps q →
      WalkRun s ch cfg x0 ps0 q0 n y' ps' q' →
      y.2.2.2.2 = true → y'.2.2.2.2 = true → y' = y ∧ ps' = ps ∧ q' = q := by
  intro n
  induction n with
  | zero =>
    intro y y' ps ps' q q' h h' _ _
    obtain ⟨rfl, rfl, rfl⟩ := WalkRun.zero h h0
    exact WalkRun.zero h' h0
  | succ n ih =>
    intro y y' ps ps' q q' h h' hy hy'
    rcases WalkRun.succ_inv h0 h with ⟨z, hz, hi⟩ |
        ⟨z, ar, st, cur, ev, p, qu, hz, hi, ar2, st2, st3, cur2, ht, hs, rfl⟩ <;>
      rcases WalkRun.succ_inv h0 h' with ⟨z', hz', hi'⟩ |
        ⟨z', ar', st', cur', ev', p', qu', hz', hi', ar2', st2', st3', cur2', ht', hs', rfl⟩ <;>
      obtain ⟨rfl, rfl, rfl⟩ := ih _ _ _ _ _ _ hz hz' (iter_running hi) (iter_running hi')
    · exact ⟨by unfold Iter at hi hi'; rw [hi] at hi'; exact (ControlFlow.cont.inj (Result.ok_injective hi')).symm, rfl, rfl⟩
    · have heq : y = (ar', st', cur', ev', false) := by
        unfold Iter at hi hi'; rw [hi] at hi'; exact ControlFlow.cont.inj (Result.ok_injective hi')
      rw [heq] at hy; cases hy
    · have heq : (ar, st, cur, ev, false) = y' := by
        unfold Iter at hi hi'; rw [hi] at hi'; exact ControlFlow.cont.inj (Result.ok_injective hi')
      rw [← heq] at hy'; cases hy'
    · have e : (ar', st', cur', ev', false) = (ar, st, cur, ev, false) := by
        unfold Iter at hi hi'; rw [hi] at hi'; exact (ControlFlow.cont.inj (Result.ok_injective hi')).symm
      simp only [Prod.mk.injEq, and_true] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      rw [ht] at ht'
      simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at ht'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ht'
      obtain ⟨rfl, rfl⟩ := smfStep.det hs hs'
      exact ⟨rfl, rfl, rfl⟩

/-- `InvBody` where `SrcOff` has already been eliminated (`SrcPart` holds directly). -/
abbrev InvBodySrc (X : CutCtx World) (entryCsr : Nat → BitVec 64) (pin : EntryPin) (c : Nat)
    (cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) (W : SegCalls)
    (σs : State World) (σt : BeamcProofs.Sim.MachEv.State World) (pi ci : Std.Usize)
    (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64)
    (y : BeamcProofs.RouteB.Checker.Walk.WState) (psT psPre : certcheck_mach.path_check.P) : Prop :=
  ∃ (Zn : BeamcProofs.CertCheck.Region.Zones)
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal))
    (npin : Nat → Option (BitVec 64)),
    BeamcProofs.CertCheck.Walk.CohAtP (CutEnvV X entryCsr pin (ma pi ar0 w0) Zn npin y psT) Zn
        (Reads.ofState (seen X W ci σt y).m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (cm pi ar0 w0) (ma pi ar0 w0) vn npin psT.lits
      (y.1, y.2.1) ∧
    BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn ∧
    (pin.ctx = σt.proc.ctxAddr ∧ BeamcProofs.CertCheck.VnLane.VnLane vn ∧ SlotMem (cm pi ar0 w0) y.2.1 σt ∧
      BeamcProofs.CertCheck.FactDefs.NodeFacts y.1 y.2.1 vn ∧
      MovedInv X pi ci ar0 w0 vn y.1 y.2.1.moved.val y.2.1.epoch npin
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (ma pi ar0 w0) ∧
      CurPinned psT y.2.1 npin) ∧
    BeamcProofs.CertCheck.PendPin.PendPinned (pw pi ar0 w0).word y.1 psT npin ∧
    (BeamcProofs.CertCheck.PendPin.PendFree psT psT.lits (y.1, y.2.1) ∧
      BeamcProofs.CertCheck.Walk.AliveIn y.1 psT y.2.1.epoch) ∧
    SrcPart X c σs pi ci ar0 w0 psT vn (pw pi ar0 w0) y.2.1.epoch.val
      (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) npin) ∧
    SrcPart X c σs pi ci ar0 w0 psPre vn (pw pi ar0 w0) y.2.1.epoch.val
      (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) npin) ∧
    TgtPc X W pin ci σt y

theorem InvBodySrc.toInvBody {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT psPre : certcheck_mach.path_check.P}
    (h : InvBodySrc X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT psPre) :
    InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT :=
  let ⟨Zn, vn, npin, h1, h2, h3, h4, h5, h6, _, h7⟩ := h
  ⟨Zn, vn, npin, h1, h2, h3, h4, h5, .inl h6, h7⟩

theorem inv_step {X : CutCtx World} {entryCsr entryCsr' : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {π : Nat → Nat} {i : Nat} {σs σs' : State World} {σt σt' : BeamcProofs.Sim.MachEv.State World}
    (hI : Inv X entryCsr pin cm ma pw W c π i σs σt) (gcG : GcGrows) (pfI : PendFreeIter X)
    (hop : ∀ pi ci ar0 w0 tr, InvPath X c π (i + 1) pi ci ar0 w0 tr →
      ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits y',
      TgtAt X pi ci ar0 w0 i y psT lits → Iter X.segs.val[ci.val]
        (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y' →
      Facts y'.1 → y'.2.2.2.2 = true → ∀ Zn, Hop X W ci σt σt' Zn psT.lits psT (cm pi ar0 w0) (ma pi ar0 w0)
          X.segs.val[ci.val]
        (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y')
    (silent : ∀ pi ci ar0 w0 tr, InvPath X c π (i + 1) pi ci ar0 w0 tr →
      ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits y',
      TgtAt X pi ci ar0 w0 i y psT lits → Iter X.segs.val[ci.val]
        (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y' →
      y'.2.2.2.2 = true → σs' = σs ∧ entryCsr' = entryCsr)
    (opens : SlotOpens X c cm π i σt')
    (event : ∀ pi ci ar0 w0 tr, InvPath X c π (i + 1) pi ci ar0 w0 tr →
      ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits ar st cur ev ps' ar2 st2 cur2,
      TgtAt X pi ci ar0 w0 i y psT lits →
      InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT →
      Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
        (ar, st, cur, ev, false) →
      certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev =
        ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) →
      Facts ar2 → (slotOf st2 ≠ slotOf y.2.1 → SlotMem (cm pi ar0 w0) st2 σt') →
      InvBody X entryCsr' pin c cm ma pw W σs' σt' pi ci ar0 w0
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps' ∧
      (∀ a b cc, ev = .Branch a b cc →
        InvBodySrc X entryCsr' pin c cm ma pw W σs' σt' pi ci ar0 w0
          (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps' psT))
    (smfFacts : ∀ pi ci ar0 w0 tr, InvPath X c π (i + 1) pi ci ar0 w0 tr →
      ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
        (hs : ci.val < X.segs.val.length)
        y psT lits ar st cur ev ps' ar2 st2 st3 cur2 q q' Zn vn npin,
      TgtAt X pi ci ar0 w0 i y psT lits →
      Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
        (ar, st, cur, ev, false) →
      certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev =
        ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) →
      Facts ar2 →
      smfStep { f := X.f, pc := X.cert.cut.paths.val[pi.val], px := X.cert.paths.val[pi.val] }
        ar2 ps' st2 ev q st3 q' →
      (∃ w1 ar3 st0 stM env rd ar4 br bf trs sp ar4s st2s ps0 al smf0,
        StartRun X.f X.cert X.abi X.bifs ci.val ar0 w0 w1 ar3 st0 env rd lits ∧
        AliveRun X.f X.cert X.abi ci.val ar0 al ∧
        certcheck_mach.path_check.paired_results ar3 X.f X.cert.cut.paths.val[pi.val]
          X.cert.paths.val[pi.val] (alloc.vec.Vec.deref rd) = ok (some br, ar4) ∧
        certcheck_mach.path_check.term_results ar4 X.f (alloc.vec.Vec.deref br) = ok trs ∧
        BeamcProofs.CertCheck.SrcMustFacts.srcMustStep ar4 X.f X.cert ci st0 = ok stM ∧
        alloc.slice.Slice.to_vec (BuiltinClone (Std.U32 × Std.U32 × Std.Usize)) X.bifs = ok bf ∧
        certcheck_mach.path_check.src_projs X.f X.cert.cut.paths.val[pi.val] X.cert.paths.val[pi.val] = ok sp ∧
        certcheck_mach.path_check.apply_src_projs ar4 stM
          { startP env rd lits bf br trs al X.abi.stack_lo X.abi.stack_hi X.abi.lit_tuples with src_projs := sp }
          ssa_sym.sym.NONE = ok (ar4s, st2s, ps0) ∧
        certcheck_mach.path_check.smf_cur_init ar4s X.f st2s (startBlkOf X.cert ci)
          X.cert.cut.paths.val[pi.val] = ok smf0 ∧
        WalkRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
          { f := X.f, pc := X.cert.cut.paths.val[pi.val], px := X.cert.paths.val[pi.val] }
          (ar4s, st2s, { step := 0#u32, choice := 0#u32 },
            certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)
          ps0 (smf0, w1) i y psT q) →
      BeamcProofs.CertCheck.Walk.CohAtP
        (CutEnvV X entryCsr' pin (ma pi ar0 w0) Zn npin
          (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')
        Zn (Reads.ofState (seen X W ci σt'
          (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (cm pi ar0 w0) (ma pi ar0 w0)
        vn npin ps'.lits (ar2, st2) →
      BeamcProofs.CertCheck.Walk.AliveIn ar2 ps' st2.epoch →
      (∀ a b cc, ev = .Branch a b cc →
        SrcPart X c σs' pi ci ar0 w0 psT vn (pw pi ar0 w0) st2.epoch.val
          (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') npin)) →
      BeamcProofs.CertCheck.FactDefs.NodeFacts ar2 st2 vn →
      BeamcProofs.CertCheck.VnLane.VnLane vn →
      (∃ Es, SmfDenoteAt X.runtime X.code X.m X.f X.base X.entry
        X.cert.cut.paths.val[pi.val] Es ar2 q.1 ∧ Es.literal = X.link.literal ∧
        BeamcProofs.SsaSym.EnvTyped X.f Es ∧ X.SrcNames Es) →
      (∀ Es, SmfForEs X pi ci ar0 w0 psT Es →
        SmfDenoteAt X.runtime X.code X.m X.f X.base X.entry
          X.cert.cut.paths.val[pi.val] Es ar2 q.1) →
      BeamcProofs.CertCheck.FactDefs.NodeFacts ar2 st3 vn ∧
        (∀ v, ViewFacts X.f Zn npin ar2 st2 v → ViewFacts X.f Zn npin ar2 st3 v) ∧
        (∀ E ρ,
          BeamcProofs.RouteB.Checker.MachInv.PathVal (wArena ar2) E ρ →
          E.valNode = vn →
          BeamcProofs.CertCheck.Walk.Pinned npin ar2.nodes.val.length ρ →
          BeamcProofs.CertCheck.LiveWalk.Cov E.live ar2 st2 →
          ViewFacts X.f Zn npin ar2 st2 E.view →
          (∀ a x, E.view.stable a = some x → a + 8 ≤ 2 ^ 64) →
          BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st2 →
          BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st3) ∧
        (∃ Es, SmfDenoteAt X.runtime X.code X.m X.f X.base X.entry
          X.cert.cut.paths.val[pi.val] Es ar2 q'.1 ∧ Es.literal = X.link.literal ∧
          BeamcProofs.SsaSym.EnvTyped X.f Es ∧ X.SrcNames Es)) :
    Inv X entryCsr' pin cm ma pw W c π (i + 1) σs' σt' := by
  intro pi ci ar0 w0 tr hci hacc htr hlt hpre y' psT' lits ht' fa' vu' hrun'
  have path : InvPath X c π (i + 1) pi ci ar0 w0 tr := ⟨hci, hacc, htr, hlt, hpre⟩
  have hlt0 : i < tr.length := by omega
  have hpre0 : ∀ j < i, choiceAt tr j = π j := fun j hj => hpre j (by omega)
  have hT' := id ht'
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, smf0, q0, hsr, hal0, hpr, htrs, hsm, hbf, hsp, hasp, hsmf0, hw⟩ := ht'
  rcases WalkRun.succ_inv rfl hw with ⟨y, hwy, hi⟩ | ⟨y, ar, st1, cur, ev, ps, q, hwy, hi, ar2, st2, st3, cur2, hte, hsmf, rfl⟩
  · -- silent
    have ht : TgtAt X pi ci ar0 w0 i y psT' lits :=
      ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, smf0, q0, hsr, hal0, hpr, htrs, hsm, hbf, hsp, hasp, hsmf0, hwy⟩
    have hi' : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y' := hi
    have hy : y.2.2.2.2 = true := iter_running hi
    -- the step grows the arena (V2's `applyGc_grow` for a collection)
    have g : Grow (y.1, y.2.1) (y'.1, y'.2.1) := by
      rcases y with ⟨ar, st, cur, ev, run⟩
      rcases y' with ⟨ar', st', cur', ev', run'⟩
      simp only at hy hrun'
      subst hy hrun'
      unfold Iter at hi
      rcases hs : X.segs.val[ci.val].steps.val[cur.step.val]? with _ | stp
      · obtain ⟨rfl, rfl⟩ := iter_nostep hi hs
        exact ⟨List.prefix_refl _, id⟩
      · exact iter_grows_v (Reads.ofState σt.m) _ _ stp hi hs (fun hf => by cases hf)
          (fun roots kept room en arF stF hg => gcG.1 _ _ _ _ roots kept room en hg)
    have fa : Facts y.1 := facts_back' g fa'
    have ⟨hb, hsmfI⟩ := hI pi ci ar0 w0 tr hci hacc htr hlt0 hpre0 y psT' lits ht fa (vu'.of_prefix g.1) hy
    obtain ⟨eS, eC⟩ := silent pi ci ar0 w0 tr path hpc hsg y psT' lits y' ht hi' hrun'
    rw [eS, eC]
    have hep := (BeamcProofs.CertCheck.WalkRecord.iter_evEp (Reads.ofState σt.m) hi (.inl hrun')
      (.inr ⟨.inl hy, rfl⟩)).of_run hrun'
    have ba : BeamcProofs.CertCheck.SubstState.Below (y.1, y.2.1) := by
      obtain ⟨_, _, _, hco, -⟩ := hb
      exact hco.1
    have h0 := hop pi ci ar0 w0 tr path hpc hsg y psT' lits y' ht hi' fa' hrun'
    -- the prophecy at the new state's slot: the memory stays with the slot, or the slot is new
    have sm : SlotMem (cm pi ar0 w0) y'.2.1 σt' := by
      by_cases e : slotOf y'.2.1 = slotOf y.2.1
      · obtain ⟨Zn, _, _, hco, hzi, ⟨-, -, sm, -⟩, -, -, -, htp⟩ := id hb
        exact sm.same e (BeamcProofs.CertCheck.SlotRun.hop_mem (h0 Zn) hrun'
          (frameStable_walkEnvS _ _ _ _ _ _ _ _ _) (fun _ h => h.1) htp hco hzi
          (BeamcProofs.CertCheck.SlotRun.iter_slot_of (Reads.ofState σt.m) hi
            fun hf => by rw [hrun'] at hf; cases hf).1 e)
      · exact opens pi ci ar0 w0 tr path y psT' lits y' psT' lits ht hT' hy hrun' e
    refine ⟨invBody_silent (List.getElem?_eq_getElem hsg) hrun' g.1
      (iter_silent_terms (Reads.ofState σt.m) hi hrun' (fun _ => ba) fa'.2.2.1)
      (iter_silent_factsKept (Reads.ofState σt.m) hi hrun' hep) hep
      (congrArg (·.val) (iter_silent_moved (Reads.ofState σt.m) hi hrun' hep))
      hb
      h0
      (fun Zn h hr2 hbw => pfI pi ci ar0 w0 i hpc hsg y psT' lits y' hacc ht hi' σt σt' W Zn _ _ h hr2 hbw) sm, ?_⟩
    intro _ _ _ lits0 qOut ⟨w10, ar30, st00, stM0, env0, rd0, ar40, br0, bf0, trs0, sp0, ar4s0, st2s0, ps00, al0, smf00,
      hsr0, hal0', hpr0, htrs0, hsm0, hbf0, hsp0, hasp0, hsmf0', hw0⟩
    have ⟨ew1, ear3, est0, eenv, erd, elits⟩ := startRun_det hsr hsr0
    have eal := AliveRun.det hal0 hal0'
    rw [ear3, erd] at hpr0
    rw [hpr] at hpr0; obtain ⟨hbr_eq, ear4⟩ := Prod.mk.inj (Result.ok_injective hpr0); cases hbr_eq
    rw [← ear4] at htrs0 hsm0 hasp0
    rw [est0] at hsm0
    rw [htrs] at htrs0; have etrs := Result.ok_injective htrs0
    rw [hsm] at hsm0; have estM := Result.ok_injective hsm0
    rw [hbf] at hbf0; have ebf := Result.ok_injective hbf0
    rw [hsp] at hsp0; have esp := Result.ok_injective hsp0
    rw [eenv, erd, elits, ← ebf, ← etrs, eal, ← esp, ← estM] at hasp0
    rw [hasp] at hasp0
    have h_asp := Result.ok_injective hasp0
    simp only [Prod.mk.injEq] at h_asp
    obtain ⟨ear4s, est2s, eps0⟩ := h_asp
    rw [← ear4s, ← est2s] at hsmf0' hw0
    rw [hsmf0] at hsmf0'; have esmf0 := Result.ok_injective hsmf0'
    rw [ew1, ← eps0, ← esmf0] at hw0
    obtain ⟨-, -, eqq⟩ := walkRun_det_q rfl (i + 1) _ _ _ _ _ _ hw hw0 hrun' hrun'
    rw [eqq]
    have ⟨Es, hden0, hlit0, hety0, hsn0⟩ := hsmfI hpc hpx hsg lits q0
      ⟨w1, ar3, st, stM, env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, smf0, hsr, hal0, hpr, htrs, hsm, hbf, hsp, hasp, hsmf0, hwy⟩
    exact ⟨Es, hden0.mono_prefix g.1, hlit0, hety0, hsn0⟩
  · -- an event restart
    have ht : TgtAt X pi ci ar0 w0 i y ps lits :=
      ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, smf0, q, hsr, hal0, hpr, htrs, hsm, hbf, hsp, hasp, hsmf0, hwy⟩
    have hi' : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
        (ar, st1, cur, ev, false) := hi
    have hy : y.2.2.2.2 = true := iter_running hi
    have gEv := tgt_event_grow (barGrows gcG) hte
    have g : Grow (y.1, y.2.1) (ar, st1) := by
      rcases y with ⟨ar', st', cur', ev', run⟩
      simp only at hy
      subst hy
      unfold Iter at hi
      rcases hs : X.segs.val[ci.val].steps.val[cur'.step.val]? with _ | stp
      · obtain ⟨rfl, rfl⟩ := iter_nostep hi hs
        exact ⟨List.prefix_refl _, id⟩
      · refine iter_grows_v (Reads.ofState σt.m) _ _ stp hi hs ?_
          (fun roots kept room en arF stF hg => gcG.1 _ _ _ _ roots kept room en hg)
        intro _ k hk
        subst hk
        unfold certcheck_mach.path_check.tgt_event at hte
        simp only at hte
        ok_inj hte
        first | exact hte.1.1 | exact hte.1
    have fa : Facts y.1 := facts_back' (grow_trans g gEv) fa'
    have ⟨hb, hsmfI⟩ := hI pi ci ar0 w0 tr hci hacc htr hlt0 hpre0 y ps lits ht fa (vu'.of_prefix (grow_trans g gEv).1) hy
    have hfm : BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged st2 st3 := hsmf.frame
    unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hfm
    have hslot : slotOf st3 = slotOf st2 := by unfold slotOf; rw [hfm]
    have hmem : st3.mem = st2.mem := by rw [hfm]
    have hep : st3.epoch = st2.epoch := by rw [hfm]
    have hmv : st3.moved = st2.moved := by rw [hfm]
    have hb2_pair := event pi ci ar0 w0 tr path hpc hsg y ps lits ar st1 cur ev psT' ar2 st2 cur2 ht hb hi' hte fa'
      fun e => by
        have hsm3 := opens pi ci ar0 w0 tr path y ps lits _ psT' lits ht hT' hy hrun' (by rwa [hslot])
        unfold SlotMem at hsm3 ⊢
        simpa [hslot, hmem, hep] using hsm3
    have hb2_ex : ∃ (Zn : BeamcProofs.CertCheck.Region.Zones)
        (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal))
        (npin : Nat → Option (BitVec 64)),
        BeamcProofs.CertCheck.Walk.CohAtP
          (CutEnvV X entryCsr' pin (ma pi ar0 w0) Zn npin
            (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT')
          Zn (Reads.ofState (seen X W ci σt'
            (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
          (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (cm pi ar0 w0) (ma pi ar0 w0)
          vn npin psT'.lits (ar2, st2) ∧
        BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt' Zn ∧
        (pin.ctx = σt'.proc.ctxAddr ∧
          BeamcProofs.CertCheck.VnLane.VnLane vn ∧
          SlotMem (cm pi ar0 w0) st2 σt' ∧
          BeamcProofs.CertCheck.FactDefs.NodeFacts ar2 st2 vn ∧
          MovedInv X pi ci ar0 w0 vn ar2 st2.moved.val st2.epoch npin
            (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (ma pi ar0 w0) ∧
          CurPinned psT' st2 npin) ∧
        BeamcProofs.CertCheck.PendPin.PendPinned (pw pi ar0 w0).word ar2 psT' npin ∧
        (BeamcProofs.CertCheck.PendPin.PendFree psT' psT'.lits (ar2, st2) ∧
          BeamcProofs.CertCheck.Walk.AliveIn ar2 psT' st2.epoch) ∧
        (SrcPart X c σs' pi ci ar0 w0 psT' vn (pw pi ar0 w0) st2.epoch.val
            (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') npin) ∨
          SrcOff X pi ci ar0 w0 psT' st2.epoch.val npin) ∧
        (∀ a b cc, ev = .Branch a b cc →
          SrcPart X c σs' pi ci ar0 w0 ps vn (pw pi ar0 w0) st2.epoch.val
            (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') npin)) ∧
        TgtPc X W pin ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) := by
      by_cases hbr : ∃ a b cc, ev = .Branch a b cc
      · obtain ⟨a, b, cc, hev⟩ := hbr
        obtain ⟨Zn, vn, npin, hco, hzi, hmid, hpp, hpa, hsrc, hsrcPre, hpcT⟩ := hb2_pair.2 a b cc hev
        exact ⟨Zn, vn, npin, hco, hzi, hmid, hpp, hpa, .inl hsrc, fun _ _ _ _ => hsrcPre, hpcT⟩
      · obtain ⟨Zn, vn, npin, hco, hzi, hmid, hpp, hpa, hsrc, hpcT⟩ := hb2_pair.1
        exact ⟨Zn, vn, npin, hco, hzi, hmid, hpp, hpa, hsrc, fun a b cc h => absurd ⟨a, b, cc, h⟩ hbr, hpcT⟩
    obtain ⟨Zn, vn, npin, hco, hzi, ⟨hctx, hvl, hsmem, hnf, hmov, hcp⟩, hpp, ⟨hpf, hal⟩, hsrc, hsrc_br, hpcT⟩ := hb2_ex
    have hsmfDen_q : ∃ Es, SmfDenoteAt X.runtime X.code X.m X.f X.base X.entry
        X.cert.cut.paths.val[pi.val] Es ar2 q.1 ∧ Es.literal = X.link.literal ∧
        BeamcProofs.SsaSym.EnvTyped X.f Es ∧ X.SrcNames Es := by
      obtain ⟨Es, hden0, hlit0, hety0, hsn0⟩ := hsmfI hpc hpx hsg lits q
        ⟨w1, ar3, st, stM, env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, smf0, hsr, hal0, hpr, htrs, hsm, hbf, hsp, hasp, hsmf0, hwy⟩
      exact ⟨Es, hden0.mono_prefix (grow_trans g gEv).1, hlit0, hety0, hsn0⟩
    have hsmfFacts_res :=
      smfFacts pi ci ar0 w0 tr path hpc hpx hsg y ps lits ar st1 cur ev psT' ar2 st2 st3 cur2 q q0 Zn vn npin ht hi' hte fa' hsmf
        ⟨w1, ar3, st, stM, env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, smf0, hsr, hal0, hpr, htrs, hsm, hbf, hsp, hasp, hsmf0, hwy⟩ hco hal hsrc_br hnf hvl hsmfDen_q
        (fun Es hfor =>
          (hfor hpc hpx hsg lits y q
            ⟨w1, ar3, st, stM, env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, smf0, i,
              hsr, hal0, hpr, htrs, hsm, hbf, hsp, hasp, hsmf0, hwy⟩ hy).mono_prefix (grow_trans g gEv).1)
    obtain ⟨hnf3, hvf3, hreg3, hsmfDen_q'⟩ := hsmfFacts_res
    have hfm_r : st3.regs = st2.regs := by rw [hfm]
    have hfm_f : st3.flags = st2.flags := by rw [hfm]
    have hfm_t : st3.terms = st2.terms := by rw [hfm]
    have hfm_e : st3.epoch_regs = st2.epoch_regs := by rw [hfm]
    have hfm_rw : st3.raw = st2.raw := by rw [hfm]
    have hfm_mf : st3.mem_facts = st2.mem_facts := by rw [hfm]
    have hfm_hp0 : st3.heap0 = st2.heap0 := by rw [hfm]
    have hfm_rm : st3.room = st2.room := by rw [hfm]
    have hfm_cs : st3.ctx_slots = st2.ctx_slots := by rw [hfm]
    have htm : BeamcProofs.CertCheck.SrcMustFacts.OnlyTermsBelow st2 st3 := by
      obtain ⟨_, _, _, _, hma⟩ := hsmf
      exact BeamcProofs.CertCheck.SrcMustFacts.maybe_advance_smf_terms hma
    have hsnf : ∀ x, BeamcProofs.CertCheck.LiveWalk.StateNodeF st3 x →
        BeamcProofs.CertCheck.LiveWalk.StateNodeF st2 x := by
      intro x hx
      rcases hx with hs | ⟨hne, heq⟩
      · left
        rcases hs with hr | hm | htg | her | ht'
        · left; obtain ⟨r, h⟩ := hr; exact ⟨r, by rwa [← hfm_r]⟩
        · right; left; rwa [← hmem]
        · obtain ⟨e, he, rfl⟩ := htg
          rcases htm.2.1 e he with he2 | htm2
          · exact .inr (.inr (.inl ⟨e, he2, rfl⟩))
          · exact .inr (.inr (.inr (.inr ⟨e.1, htm2, rfl⟩)))
        · right; right; right; left; rwa [← hfm_e]
        · right; right; right; right; rwa [← hfm_t]
      · right; rw [hfm_f] at hne heq; exact ⟨hne, heq⟩
    have hco3 : CohAtP (CutEnvV X entryCsr' pin (ma pi ar0 w0) Zn npin
        (ar2, st3, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT')
        Zn (Reads.ofState (seen X W ci σt' (ar2, st3, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (cm pi ar0 w0) (ma pi ar0 w0)
        vn npin psT'.lits (ar2, st3) := by
      obtain ⟨b1, b2, b3, b4, E, ρ, φ, hc, ho, hcv, hlt, hrl, hvl, hci', hcm', hma', hvn', hpin, hp⟩ := hco
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hp
      have hmem8v : ∀ a x, E.view.stable a = some x → a + 8 ≤ 2 ^ 64 := by
        intro a x hx
        obtain ⟨m, -, hmv'⟩ := e4
        have hm := hmv' a x hx
        unfold BeamcProofs.Sim.Memory.words at hm
        split at hm
        · omega
        · cases hm
      refine ⟨?_, ?_, ?_, b4, E, ρ, φ, ?_, ho, fun x hx => hcv x (hsnf x hx), hlt, hrl, hvl, hci', hcm', hma', hvn', hpin, ?_⟩
      · refine ⟨by rw [hfm_r]; exact b1.1, fun r x hr => b1.2.1 r x (by unfold RegHolds at hr ⊢; rwa [← hfm_r]),
          by rw [hfm_f]; exact b1.2.2⟩
      · intro e he; exact b2 e (by rwa [← hmem])
      · exact ⟨fun h => by rw [hfm_rm] at h; rw [hfm_hp0]; exact b3.1 h,
          fun t ht' => b3.2.1 t (by rwa [← hfm_t]),
          fun b hb' => b3.2.2 b (by rwa [← hfm_cs])⟩
      · refine ⟨hc.pv, hc.fv, ?_, hc.noOvf, hc.small, fun x hx => hc.mem8 x (by rwa [← hmem]),
          hreg3 E ρ hc.pv hvn' hpin hcv e7 hmem8v hc.region,
          by rw [hmem]; exact hc.memSpCtx⟩
        exact ⟨fun r x hr => hc.hm.regs r x (by unfold RegHolds at hr ⊢; rwa [← hfm_r]),
          fun h => by rw [hfm_f] at h ⊢; exact hc.hm.flags h,
          by rw [hep, hmem]; exact hc.hm.mem,
          by rw [hep, hmem, hfm_mf]; exact hc.hm.facts,
          by rw [hep]; exact hc.hm.view⟩
      · exact ⟨e1, by rw [hep]; exact e2, e3, e4, e5, by rw [hep]; exact e6, hvf3 _ e7,
          by rw [hep]; exact e8⟩
    have hpf3 : BeamcProofs.CertCheck.PendPin.PendFree psT' psT'.lits (ar2, st3) :=
      ⟨fun x hx => hpf.1 x (hsnf x hx), hpf.2⟩
    refine ⟨⟨Zn, vn, npin, hco3, hzi, ⟨hctx, hvl, ?_, hnf3, ?_, ?_⟩, hpp, ⟨hpf3, ?_⟩, ?_, hpcT⟩, ?_⟩
    · unfold SlotMem at hsmem ⊢; rw [hep, hmem]; exact hsmem
    · rw [hmv, hep]; exact hmov
    · rw [hfm]; exact hcp
    · rw [hep]; exact hal
    · rw [hep]; exact hsrc
    · intro _ _ _ lits0 qOut ⟨w10, ar30, st00, stM0, env0, rd0, ar40, br0, bf0, trs0, sp0, ar4s0, st2s0, ps00, al0, smf00,
        hsr0, hal0', hpr0, htrs0, hsm0, hbf0, hsp0, hasp0, hsmf0', hw0⟩
      have ⟨ew1, ear3, est0, eenv, erd, elits⟩ := startRun_det hsr hsr0
      have eal := AliveRun.det hal0 hal0'
      rw [ear3, erd] at hpr0
      rw [hpr] at hpr0; obtain ⟨hbr_eq, ear4⟩ := Prod.mk.inj (Result.ok_injective hpr0); cases hbr_eq
      rw [← ear4] at htrs0 hsm0 hasp0
      rw [est0] at hsm0
      rw [htrs] at htrs0; have etrs := Result.ok_injective htrs0
      rw [hsm] at hsm0; have estM := Result.ok_injective hsm0
      rw [hbf] at hbf0; have ebf := Result.ok_injective hbf0
      rw [hsp] at hsp0; have esp := Result.ok_injective hsp0
      rw [eenv, erd, elits, ← ebf, ← etrs, eal, ← esp, ← estM] at hasp0
      rw [hasp] at hasp0
      have h_asp := Result.ok_injective hasp0
      simp only [Prod.mk.injEq] at h_asp
      obtain ⟨ear4s, est2s, eps0⟩ := h_asp
      rw [← ear4s, ← est2s] at hsmf0' hw0
      rw [hsmf0] at hsmf0'; have esmf0 := Result.ok_injective hsmf0'
      rw [ew1, ← eps0, ← esmf0] at hw0
      obtain ⟨-, -, eqq⟩ := walkRun_det_q rfl (i + 1) _ _ _ _ _ _ hw hw0 rfl rfl
      rw [eqq]
      exact hsmfDen_q'

end BeamcProofs.CertCheck.CutWalk
