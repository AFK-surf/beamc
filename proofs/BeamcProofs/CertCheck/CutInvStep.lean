import BeamcProofs.CertCheck.CutInv0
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
theorem WalkRun.stopped_inv {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {f : BeamcCore.Opt.ssa.SsaFunction} {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)}
    {smf_allow : Slice Bool}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    (h0 : x0.2.2.2.2 = true) {m : Nat} {z : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps : certcheck_mach.path_check.P} (h : WalkRun s choices f bar_cont smf_allow x0 ps0 m z ps)
    (hz : z.2.2.2.2 = false) :
    ∃ n y, m = n + 1 ∧ WalkRun s choices f bar_cont smf_allow x0 ps0 n y ps ∧ Iter s choices y z := by
  cases h with
  | refl => rw [h0] at hz; cases hz
  | iter hw hi => exact ⟨_, _, rfl, hw, hi⟩
  | event _ _ _ => cases hz

/-- **A running walk state at index `n + 1`**: an iteration from index `n`, or the restart after
an event that an iteration from index `n` stopped at. -/
theorem WalkRun.succ_inv {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {f : BeamcCore.Opt.ssa.SsaFunction} {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)}
    {smf_allow : Slice Bool}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    (h0 : x0.2.2.2.2 = true) {n : Nat} {y' : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps' : certcheck_mach.path_check.P} (h : WalkRun s choices f bar_cont smf_allow x0 ps0 (n + 1) y' ps') :
    (∃ y, WalkRun s choices f bar_cont smf_allow x0 ps0 n y ps' ∧ Iter s choices y y') ∨
    (∃ y ar st cur ev ps, WalkRun s choices f bar_cont smf_allow x0 ps0 n y ps ∧ Iter s choices y (ar, st, cur, ev, false) ∧
      ∃ ar2 st2 st3 cur2, certcheck_mach.path_check.tgt_event ar s st ps cur ev =
        ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) ∧
        BeamcProofs.CertCheck.SrcMustFacts.postEv f bar_cont smf_allow ar2 st st2 ev st3 ∧
        y' = (ar2, st3, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)) := by
  cases h with
  | iter hw hi => exact .inl ⟨_, hw, hi⟩
  | @event _ ar st cur ev ps ar2 st2 st3 ps1 cur2 hw ht hp =>
    obtain ⟨k, y, hk, hwy, hi⟩ := WalkRun.stopped_inv h0 hw rfl
    obtain rfl : k = n := by omega
    exact .inr ⟨y, ar, st, cur, ev, ps, hwy, hi, ar2, st2, st3, cur2, ht, hp, rfl⟩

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
    · exact k.1
    · have h1 : st'.epoch.val = st.epoch.val + 1 := BeamcProofs.CertCheck.WalkEpoch.applyGc_epoch R hg
      exact absurd (h1.symm.trans he) (Nat.succ_ne_self st.epoch.val)
    · exact k.1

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
      hpc.2.2.2.1.imp (fun hnf => hnf.keep kept pre)
        (fun ⟨hss, hso⟩ => ⟨hss, by rw [hep]; exact hso.mono_pin fun x w hx => moreC x w ((hkeep x).trans hx)⟩),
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

/-- `OnlyFactsChanged` leaves `InvBody` unchanged once `ViewFacts` (disjointness from `WordNode`)
and `NodeFacts` (on `SrcPart` paths) are preserved. -/
theorem invBody_of_onlyFactsChanged {X : CutCtx World} {entryCsr' : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs' : State World} {σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st2 st3 : certcheck_mach.MState}
    {cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P}
    (hof : BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged st2 st3)
    (htagsSub : ∀ e ∈ st3.tags.val, e ∈ st2.tags.val ∨ e.1 ∈ st2.terms.val)
    (hnoTag : ∀ e ∈ st3.tags.val, e ∈ st2.tags.val ∨ ¬ WordNode ar2 e.1.val)
    (hnoSize : ∀ e ∈ st3.sizes.val, e ∈ st2.sizes.val ∨ ¬ WordNode ar2 e.1.val)
    (htermOK : ∀ Zn vn npin E ρ φ,
      (BeamcProofs.CertCheck.FactDefs.NodeFacts ar2 st2 vn ∨
        ((∃ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0) ∧
          SrcOff X pi ci ar0 w0 ps' st2.epoch.val npin)) →
      SrcPart X c σs' pi ci ar0 w0 ps' vn (pw pi ar0 w0) st2.epoch.val
        (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') npin) →
      E.valNode = vn →
      BeamcProofs.CertCheck.Coh.Coh Zn
        (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
        ar2 st2 E ρ φ →
      BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt' Zn →
      BeamcProofs.CertCheck.LiveWalk.Cov E.live ar2 st2 →
      BeamcProofs.CertCheck.CutWalk.ViewFacts X.f Zn npin ar2 st2 E.view →
      E.view.Le (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') →
      BeamcProofs.RouteB.Cut.Word.ViewMem E →
      BeamcProofs.CertCheck.Walk.Pinned npin ar2.nodes.val.length ρ →
      (∀ b k w, 0 < w.val → BeamcProofs.CertCheck.Region.TermWord b k w st3 →
        (ρ b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧ Zn.heap (ρ b.val + k.bv).toNat w.val))
    (hnoOff : ∀ npin, ¬ SrcOff X pi ci ar0 w0 ps' st2.epoch.val npin)
    (hb2 : InvBody X entryCsr' pin c cm ma pw W σs' σt' pi ci ar0 w0
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')
    (hnf : ∀ vn npin,
      BeamcProofs.CertCheck.FactDefs.NodeFacts ar2 st2 vn →
      SrcPart X c σs' pi ci ar0 w0 ps' vn (pw pi ar0 w0) st2.epoch.val
        (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') npin) →
      BeamcProofs.CertCheck.FactDefs.NodeFacts ar2 st3 vn) :
    InvBody X entryCsr' pin c cm ma pw W σs' σt' pi ci ar0 w0
      (ar2, st3, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps' := by
  have heq_ep : st3.epoch = st2.epoch := by rw [hof]
  have heq_mem : st3.mem = st2.mem := by rw [hof]
  have heq_terms : st3.terms = st2.terms := by rw [hof]
  have heq_moved : st3.moved = st2.moved := by rw [hof]
  have heq_regs : st3.regs = st2.regs := by rw [hof]
  have heq_flags : st3.flags = st2.flags := by rw [hof]
  have heq_unboxed : st3.unboxed = st2.unboxed := by rw [hof]
  have heq_raw : st3.raw = st2.raw := by rw [hof]
  have heq_heap_reg : st3.heap_reg = st2.heap_reg := by rw [hof]
  have heq_heap0 : st3.heap0 = st2.heap0 := by rw [hof]
  have heq_room : st3.room = st2.room := by rw [hof]
  have heq_csr : st3.csr_homes = st2.csr_homes := by rw [hof]
  have heq_mf : st3.mem_facts = st2.mem_facts := by rw [hof]
  have heq_past : st3.past = st2.past := by rw [hof]
  have heq_ctx : st3.ctx_slots = st2.ctx_slots := by rw [hof]
  have heq_st_ep : st3.epoch.val = st2.epoch.val := congrArg (·.val) heq_ep
  have heq_er : st3.epoch_regs = st2.epoch_regs := by rw [hof]
  have hsn : ∀ x, BeamcProofs.CertCheck.Live.StateNode st3 x → BeamcProofs.CertCheck.Live.StateNode st2 x := by
    intro x hx
    unfold BeamcProofs.CertCheck.Live.StateNode at hx ⊢
    rcases hx with h | h | ⟨e, he, rfl⟩ | h | h
    · exact .inl (by rwa [← heq_regs])
    · exact .inr (.inl (by rwa [← heq_mem]))
    · rcases htagsSub e he with h1 | h2
      · exact .inr (.inr (.inl ⟨e, h1, rfl⟩))
      · exact .inr (.inr (.inr (.inr ⟨e.1, h2, rfl⟩)))
    · exact .inr (.inr (.inr (.inl (by rwa [← heq_er]))))
    · exact .inr (.inr (.inr (.inr (by rwa [← heq_terms]))))
  have hsnF : ∀ x, BeamcProofs.CertCheck.LiveWalk.StateNodeF st3 x → BeamcProofs.CertCheck.LiveWalk.StateNodeF st2 x := by
    intro x hx
    rcases hx with h | h
    · exact .inl (hsn x h)
    · exact .inr (by rwa [← heq_flags])
  obtain ⟨Zn, vn, npin, hco, hzi, ⟨hpx, vnl, hsm, hnf2, hmvi, hcp⟩, hpp, ⟨hpf, hal⟩, hsrc, htpc⟩ := hb2
  have hco3 : BeamcProofs.CertCheck.Walk.CohAtP
      (CutEnvV X entryCsr' pin (ma pi ar0 w0) Zn npin
        (ar2, st3, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps') Zn
      (Reads.ofState (seen X W ci σt' (ar2, st3, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (cm pi ar0 w0) (ma pi ar0 w0) vn npin ps'.lits
      (ar2, st3) := by
    obtain ⟨b1, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci1, ecm, ema, evn, pn, hE⟩ := hco
    have hc3 : BeamcProofs.CertCheck.Coh.Coh Zn
        (Reads.ofState (seen X W ci σt' (ar2, st3, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
        ar2 st3 E ρ φ := by
      have hseen : seen X W ci σt' (ar2, st3, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) =
          seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) := by
        unfold seen; rfl
      rw [hseen]
      have heq_sl : st3.stack_lo = st2.stack_lo := by rw [hof]
      have heq_sh : st3.stack_hi = st2.stack_hi := by rw [hof]
      have hm3 : BeamcProofs.RouteB.Checker.MachInv.HoldsM ρ φ E st3
          (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) := {
        regs := fun r x hr => hc.hm.regs r x (by
          unfold BeamcProofs.RouteB.Checker.MachInv.RegHolds at hr ⊢
          rwa [← heq_regs])
        flags := by rw [heq_flags]; exact hc.hm.flags
        mem := by rw [heq_ep, heq_mem]; exact hc.hm.mem
        facts := by rw [heq_ep, heq_mem, heq_mf]; exact hc.hm.facts
        view := by rw [heq_ep]; exact hc.hm.view
      }
      have hreg3 : BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st3 := {
        stack := fun k w hw hsw => hc.region.stack k w hw (by
          unfold BeamcProofs.CertCheck.Region.StackWord at hsw ⊢
          rwa [← heq_sl, ← heq_sh])
        ctx := hc.region.ctx
        alloc := fun b k w hw haw => hc.region.alloc b k w hw (by
          unfold BeamcProofs.CertCheck.Region.HeapWord at haw ⊢
          rwa [← heq_heap0, ← heq_room])
        term := fun b k w hw tw => by
          rcases hsrc with hsp | hso
          · exact htermOK Zn vn npin E ρ φ hnf2 hsp evn hc hzi cv hE.2.known.1 vw hE.2.view pn b k w hw tw
          · exact absurd hso (hnoOff npin)
        no_cursor := by rw [hof]; exact hc.region.no_cursor
      }
      exact {
        pv := hc.pv
        fv := hc.fv
        hm := hm3
        noOvf := hc.noOvf
        small := hc.small
        mem8 := by rw [heq_mem]; exact hc.mem8
        region := hreg3
      }
    have cv3 : BeamcProofs.CertCheck.LiveWalk.Cov E.live ar2 st3 :=
      fun x hx => cv x (hsnF x hx)
    refine ⟨by rw [hof]; exact b1, by rw [hof]; exact bm, by rw [hof]; exact rb, lb, E, ρ, φ, hc3, opq, cv3,
      lt, ll, vw, ci1, ecm, ema, evn, pn, ?_⟩
    refine ⟨hE.1, ?_⟩
    rw [heq_ep]
    refine ⟨hE.2.epoch, hE.2.mem, hE.2.view, hE.2.sees, hE.2.live, ⟨?_, hE.2.known.2⟩⟩
    refine ⟨hE.2.known.1.1, fun w hw => ?_⟩
    rw [heq_terms] at hw
    rcases hE.2.known.1.2 w hw with hl | ⟨hwn, wd, x, hnp, hlr, ho⟩
    · exact .inl hl
    · refine .inr ⟨hwn, wd, x, hnp, hlr, ?_, ?_⟩
      · intro e he heq
        rcases hnoTag e he with h | hnot
        · exact ho.1 e h heq
        · rw [heq] at hnot; exact absurd hwn hnot
      · intro e he heq
        rcases hnoSize e he with h | hnot
        · exact ho.2 e h heq
        · rw [heq] at hnot; exact absurd hwn hnot
  refine ⟨Zn, vn, npin, hco3, hzi, ⟨hpx, vnl, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold SlotMem; rwa [heq_ep, heq_mem]
  · rcases hnf2 with nf2 | ⟨hss2, hso2⟩
    · by_cases hss : ∃ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0
      · rcases hsrc with hsp | hso
        · exact .inl (hnf vn npin nf2 hsp)
        · exact .inr ⟨hss, by rwa [heq_st_ep]⟩
      · exact .inl (hnf vn npin nf2 fun arS0 psS0 wS0 hs => (hss ⟨arS0, psS0, wS0, hs⟩).elim)
    · exact .inr ⟨hss2, by rwa [heq_st_ep]⟩
  · simpa only [heq_moved, heq_ep] using hmvi
  · rw [hof]; exact hcp
  · exact hpp
  · exact ⟨fun x hx => hpf.1 x (hsnF x hx), hpf.2⟩
  · rwa [heq_ep]
  · rwa [heq_st_ep]
  · rw [hof]; exact htpc

/-- **`Inv` from `i` to `i + 1`.** `hop`: for every accepted path with the choices `π` up to `i`,
its walk step `i` is realized by the hop `σt → σt'`; `silent`: a silent step leaves the src state
(`σs' = σs`) and the entry words; `event`: a step that stops at a barrier or an end moves the src walk to the next
pairing (**EVENT-STEP**, the `u1raised` layer). -/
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
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')
    (postBar : ∀ pi ci ar0 w0 tr, InvPath X c π (i + 1) pi ci ar0 w0 tr →
      ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
        (hs : ci.val < X.segs.val.length) y psT lits ar st cur ev ps' ar2 st2 st3 cur2 bar_cont rd smf_allow,
      TgtAt X pi ci ar0 w0 i y psT lits →
      Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
        (ar, st, cur, ev, false) →
      certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev =
        ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) →
      certcheck_mach.path_check.barrier_conts X.f X.cert.cut.paths.val[pi.val]
        X.cert.paths.val[pi.val] = ok bar_cont →
      certcheck_mach.path_check.smf_allow_vals X.f X.cert.cut.paths.val[pi.val]
        (alloc.vec.Vec.deref rd) = ok smf_allow →
      BeamcProofs.CertCheck.SrcMustFacts.postEv X.f (alloc.vec.Vec.deref bar_cont)
        (alloc.vec.Vec.deref smf_allow) ar2 st st2 ev st3 →
      Facts ar2 →
      InvBody X entryCsr' pin c cm ma pw W σs' σt' pi ci ar0 w0
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps' →
      InvBody X entryCsr' pin c cm ma pw W σs' σt' pi ci ar0 w0
        (ar2, st3, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps') :
    Inv X entryCsr' pin cm ma pw W c π (i + 1) σs' σt' := by
  intro pi ci ar0 w0 tr hci hacc htr hlt hpre y' psT' lits ht' fa' vu' hrun'
  have path : InvPath X c π (i + 1) pi ci ar0 w0 tr := ⟨hci, hacc, htr, hlt, hpre⟩
  have hlt0 : i < tr.length := by omega
  have hpre0 : ∀ j < i, choiceAt tr j = π j := fun j hj => hpre j (by omega)
  have hT' := id ht'
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, ar4, br, bf, trs, al, bar_cont, smf_allow, hsr, hal, hpr, htrs, hsm, hbf, hbc, hsmf, hw⟩ := ht'
  rcases WalkRun.succ_inv rfl hw with ⟨y, hwy, hi⟩ | ⟨y, ar, st1, cur, ev, ps, hwy, hi, ar2, st2, st3, cur2, hte, hp, rfl⟩
  · -- silent
    have ht : TgtAt X pi ci ar0 w0 i y psT' lits :=
      ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, ar4, br, bf, trs, al, bar_cont, smf_allow, hsr, hal, hpr, htrs, hsm, hbf, hbc, hsmf, hwy⟩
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
    have hb := hI pi ci ar0 w0 tr hci hacc htr hlt0 hpre0 y psT' lits ht fa (vu'.of_prefix g.1) hy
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
    exact invBody_silent (List.getElem?_eq_getElem hsg) hrun' g.1
      (iter_silent_terms (Reads.ofState σt.m) hi hrun' (fun _ => ba) fa'.2.2.1)
      (BeamcProofs.CertCheck.TagsWalk.iter_factsKept (Reads.ofState σt.m) hi
        (fun hf => by rw [hrun'] at hf; cases hf) (fun hf => by rw [hrun'] at hf; cases hf)) hep
      (congrArg (·.val) (iter_silent_moved (Reads.ofState σt.m) hi hrun' hep)) hb
      h0
      (fun Zn h hr2 hbw => pfI pi ci ar0 w0 i hpc hsg y psT' lits y' hacc ht hi' σt σt' W Zn _ _ h hr2 hbw) sm
  · -- an event restart
    have ht : TgtAt X pi ci ar0 w0 i y ps lits :=
      ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, ar4, br, bf, trs, al, bar_cont, smf_allow, hsr, hal, hpr, htrs, hsm, hbf, hbc, hsmf, hwy⟩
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
    have hb := hI pi ci ar0 w0 tr hci hacc htr hlt0 hpre0 y ps lits ht fa (vu'.of_prefix (grow_trans g gEv).1) hy
    have hof := (BeamcProofs.CertCheck.SrcMustFacts.postEv_pbf hp).frame
    have hsm_eq : slotOf st3 = slotOf st2 := by
      unfold slotOf
      have e1 : st3.epoch = st2.epoch := by rw [hof]
      have e2 : st3.mem = st2.mem := by rw [hof]
      rw [e1, e2]
    have hb2 := event pi ci ar0 w0 tr path hpc hsg y ps lits ar st1 cur ev psT' ar2 st2 cur2 ht hb hi' hte fa'
      fun e => (opens pi ci ar0 w0 tr path y ps lits _ psT' lits ht hT' hy hrun' (by rwa [hsm_eq])).same hsm_eq.symm rfl
    exact postBar pi ci ar0 w0 tr path hpc hpx hsg y ps lits ar st1 cur ev psT' ar2 st2 st3 cur2 bar_cont rd smf_allow
      ht hi' hte hbc hsmf hp fa' hb2

end BeamcProofs.CertCheck.CutWalk
