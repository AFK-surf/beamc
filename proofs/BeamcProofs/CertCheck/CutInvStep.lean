import BeamcProofs.CertCheck.CutInv0
import BeamcProofs.CertCheck.WalkKeep

/-!
# The cut walk invariant, from index `i` to `i + 1` (LV, CUT-SWITCH `Checked.Inv` step)

`inv_step`: `Inv … i σs σt` and one target hop `σt → σt'` (the machine runs walk step `i` of every
accepted path with the choices `π`) give `Inv … (i + 1) σs' σt'`.

A running walk state at index `i + 1` (`WalkRun.succ_inv`) is either

* **silent**: one continuing iteration from the running state at `i` (`Stutter`, `Join`, `Float`,
  `Branch`, `Gc` that keeps running). The src does not move (`σs' = σs`, `silent`); the tgt
  valuation follows `cohAtK_iter` with the frame of the environment kept (`Extend.Keeps`: the value
  meanings, so `ValLink` stays; the entry CSRs, sp, ctx; the view, below the machine's next heap
  view, `hop.view`), or for a collection the premise `hop.gc`; or
* **an event restart**: the iteration stops at a barrier or an end and `tgt_event` restarts the
  walk. The src walk moves to the next pairing (rule 6 / rule 8: `src_*_sound`, the barrier's
  `u1raised_of_barrier` / `pair_barrier_args`); here the premise `event`.

Named premises (owner LV unless said): `hop` (the machine hop realizes the step: E2's
`StepEffect` etc., the `StepPrem` fields; the composition layer), `hop.gc` (**GC-KEEPS**:
`Collect.cohCollect` with the frame but the view kept), `event` (**EVENT-STEP**: the src side of
barrier / end pairing; the `u1raised` layer), `gcG` (V2 `applyGc_grow`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.Extend (Keeps)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.Walk (Iter StepPrem iter_running)
open BeamcProofs.Spec FullMachine
open BeamcProofs.SsaSym (Env)
open BeamcProofs.CertCheck.CutShape (choiceAt)

variable {World : Type}

theorem viewLe_trans {a b c : BeamcProofs.Sim.HeapView} (h1 : a.Le b) (h2 : b.Le c) : a.Le c :=
  ⟨fun x w h => h2.1 x w (h1.1 x w h), fun x bs h => by
    obtain ⟨bs1, h1', p1⟩ := h1.2 x bs h
    obtain ⟨bs2, h2', p2⟩ := h2.2 x bs1 h1'
    exact ⟨bs2, h2', p1.trans p2⟩⟩

/-- A walk state reached by an iteration and not running was produced by an iteration. -/
theorem WalkRun.stopped_inv {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    (h0 : x0.2.2.2.2 = true) {m : Nat} {z : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps : certcheck_mach.path_check.P} (h : WalkRun s choices x0 ps0 m z ps)
    (hz : z.2.2.2.2 = false) :
    ∃ n y, m = n + 1 ∧ WalkRun s choices x0 ps0 n y ps ∧ Iter s choices y z := by
  cases h with
  | refl => rw [h0] at hz; cases hz
  | iter hw hi => exact ⟨_, _, rfl, hw, hi⟩
  | event _ _ => cases hz

/-- **A running walk state at index `n + 1`**: an iteration from index `n`, or the restart after
an event that an iteration from index `n` stopped at. -/
theorem WalkRun.succ_inv {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    (h0 : x0.2.2.2.2 = true) {n : Nat} {y' : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps' : certcheck_mach.path_check.P} (h : WalkRun s choices x0 ps0 (n + 1) y' ps') :
    (∃ y, WalkRun s choices x0 ps0 n y ps' ∧ Iter s choices y y') ∨
    (∃ y ar st cur ev ps, WalkRun s choices x0 ps0 n y ps ∧ Iter s choices y (ar, st, cur, ev, false) ∧
      ∃ ar2 st2 cur2, certcheck_mach.path_check.tgt_event ar s st ps cur ev =
        ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) ∧
        y' = (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)) := by
  cases h with
  | iter hw hi => exact .inl ⟨_, hw, hi⟩
  | @event _ ar st cur ev ps ar2 st2 ps1 cur2 hw ht =>
    obtain ⟨k, y, hk, hwy, hi⟩ := WalkRun.stopped_inv h0 hw rfl
    obtain rfl : k = n := by omega
    exact .inr ⟨y, ar, st, cur, ev, ps, hwy, hi, ar2, st2, cur2, ht, rfl⟩

/-- **What the hop `σt → σt'` gives for one accepted path's walk step `i`** (the composition
layer: the machine runs the segment step at the cursor). For a coherent tgt valuation at the state
before the step, the step's premises (`StepPrem`, with the reads of `σt` and `σt'`); a step that is
not a collection only grows the machine's heap view; a collection keeps the frame of the valuation
but its view, which lies below `σt'`'s (**GC-KEEPS**, carried by `coh`). `prem`'s `ma` / `pin` /
`pin'` are chosen per hop. `cm` / `ma` are this traversal's prophecies of the path (`cm k0 pi` /
`ma k0 pi`, from `Inv`; reviewer B on #1994: a collection or a `B_BIFCMP` boundary opens an epoch
whose memory `ma` must predict, `memOpen`, which no arbitrary `ma` does). -/
structure Hop (X : CutCtx World) (W : SegCalls) (ci : Std.Usize) (σt σt' : BeamcProofs.Sim.MachEv.State World)
    (Zn : BeamcProofs.CertCheck.Region.Zones) (lits : certcheck_word.Lits)
    (psT : certcheck_mach.path_check.P)
    (cm : Nat → Nat → Option BeamcProofs.Sim.Memory) (ma : Nat → Option BeamcProofs.Sim.Memory)
    (s : opt_verify.seg.Segment) (choices : Slice Std.U32)
    (y y' : BeamcProofs.RouteB.Checker.Walk.WState) : Prop where
  prem : ∃ Zn' stp ma pin pin', StepPrem Zn Zn' (Reads.ofState σt.m) (Reads.ofState σt'.m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')
      ma pin pin' lits s y y' stp ∧
    ((∀ k ro ke rm, stp.kind ≠ .Gc k ro ke rm) →
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt).Le
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt'))
  /-- **The hop carries `CohAtF`** (P4 / P1, #1806's full `CohAt`; lead ruling (b) 12-19 14:03):
  for the run's prophecies and the frame's entry words, a coherent valuation before the hop gives
  one after it with the same value meanings, the pins chosen anew but kept on the pending paired
  results of **this walk's record `psT`** (`PendPin.Pend psT`; P1's `cohAtF_*` step lemmas,
  `*_keepPend` on a collection: BAR-RES-REPR, on the StepHop side). Only `psT`, not any record
  (reviewer B P1 on #1989, round 3): `*_keepPend` needs `PendOK` of the pending results (`Val`
  leaves no state point names and no literal reaches), which holds for the walk's own pairing
  (BAR-RES-NEW, owner LV, RULES.md; the StepHop prover has `psT` from `TgtAt`) and not for an
  arbitrary record. -/
  coh : ∀ vn npin entryCsr sp ctx,
    BeamcProofs.CertCheck.Walk.CohAtF Zn (Reads.ofState (seen X W ci σt y).m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) cm ma vn npin lits entryCsr sp ctx
      (y.1, y.2.1) →
    ∃ Zn' npin', BeamcProofs.CertCheck.Walk.CohAtF Zn' (Reads.ofState (seen X W ci σt' y').m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') cm ma vn npin' lits entryCsr sp ctx
      (y'.1, y'.2.1) ∧ ∀ x, BeamcProofs.CertCheck.PendPin.Pend psT x → npin' x = npin x
  /-- **The hop moves the machine position** (`TgtPc`, SEGPROD, for the producer's calls `W`): from
  the producing call of `y`'s step to that of `y'`'s, over the absorbed ops in between. Required for
  a **silent step only** (`y'` running): at an event (a barrier, an end) the cursor stays while the
  machine may have run the call, and the position after it is the restart's, which `StepSrc`'s
  `event` gives with the whole `InvBody` (reviewer B 12-19 18:00). -/
  tgt : ∀ pin, y'.2.2.2.2 = true → TgtPc X W pin ci σt y → TgtPc X W pin ci σt' y'
  /-- `CUTCTX-LINK`'s BIF-key half (owner V5): a `B_CALL_BIF` barrier `[ma, fa]` the hop runs as a
  direct-BIF call (by the image's table `X.tbl`) passes in argument 1 the program's key of `(ma, fa, |args|)`. No certified
  consumer on the cut route yet (Route A's `tail_bif_direct` reads the keys through `ProgFits.bifOfKey`). -/
  bifKey : ∀ (stp : opt_verify.seg.SymStep)
    (op : Std.U32) (imm : alloc.vec.Vec Std.U64) (args : alloc.vec.Vec Std.U32) roots,
    s.steps.val[y.2.2.1.step.val]? = some stp → stp.kind = .Barrier op imm args roots →
    op = certcheck_mach.path_check.B_CALL_BIF →
    X.tbl.calleeAt X.prog σt.func σt.m.pc = some (.thunk .bifDirect) →
    ∃ ma fa : Std.U64, imm.val = [ma, fa] ∧
      X.prog.bifOfKey (X.arch.arg σt.m 1).toNat = some (ma.val, fa.val, args.val.length)

/-- **A silent walk step keeps `PendFree`** (LV's `pendFree_iter`, from the step's `Iter` and the
hop's `StepPrem`: the cover lemmas read the checker's step only). Stated for **this run's** walk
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
      (cm : Nat → Nat → Option BeamcProofs.Sim.Memory) (ma : Nat → Option BeamcProofs.Sim.Memory),
    Hop X W ci σt σt' Zn lits psT cm ma X.segs.val[ci.val]
        (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y' →
    y'.2.2.2.2 = true → BeamcProofs.CertCheck.SubstState.Below (y.1, y.2.1) →
    BeamcProofs.CertCheck.PendPin.PendFree psT lits (y.1, y.2.1) →
    BeamcProofs.CertCheck.PendPin.PendFree psT lits (y'.1, y'.2.1)

/-- **A silent step keeps `Inv`'s conclusion** (the same `σs`, the tgt valuation moved by the step). -/
theorem invBody_silent {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Std.Usize → Nat → Option BeamcProofs.Sim.Memory}
    {pw : Std.Usize → Nat → Option (BitVec 64)} {W : SegCalls}
    {σs : State World} {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {y y' : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    (hseg : X.segs.val[ci.val]? = some s) (hr' : y'.2.2.2.2 = true)
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT lits)
    (hop : ∀ Zn, Hop X W ci σt σt' Zn lits psT (cm pi) (ma pi) s choices y y')
    (pf : ∀ Zn, Hop X W ci σt σt' Zn lits psT (cm pi) (ma pi) s choices y y' →
      y'.2.2.2.2 = true → BeamcProofs.CertCheck.SubstState.Below (y.1, y.2.1) →
      BeamcProofs.CertCheck.PendPin.PendFree psT lits (y.1, y.2.1) →
      BeamcProofs.CertCheck.PendPin.PendFree psT lits (y'.1, y'.2.1)) :
    InvBody X entryCsr pin c cm ma pw W σs σt' pi ci ar0 w0 y' psT lits := by
  obtain ⟨Zn, vn, npin, hco, hpp, hfr, hsrc, htp⟩ := hb
  obtain ⟨Zn', npin', hco', hkeep⟩ := (hop Zn).coh _ _ _ _ _ hco
  refine ⟨Zn', vn, npin', hco', fun x hx => ?_, pf Zn (hop Zn) hr' hco.toCohAt.1 hfr, hsrc, (hop Zn).tgt pin hr' htp⟩
  obtain ⟨w, h1, h2⟩ := hpp x hx
  exact ⟨w, h1, (hkeep x hx).trans h2⟩

/-- **`Inv` from `i` to `i + 1`.** `hop`: for every accepted path with the choices `π` up to `i`,
its walk step `i` is realized by the hop `σt → σt'`; `silent`: a silent step leaves the src state
(`σs' = σs`); `event`: a step that stops at a barrier or an end moves the src walk to the next
pairing (**EVENT-STEP**, the `u1raised` layer). -/
theorem inv_step {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Std.Usize → Nat → Option BeamcProofs.Sim.Memory}
    {pw : Std.Usize → Nat → Option (BitVec 64)} {W : SegCalls}
    {π : Nat → Nat} {i : Nat} {σs σs' : State World} {σt σt' : BeamcProofs.Sim.MachEv.State World}
    (hI : Inv X entryCsr pin cm ma pw W c π i σs σt) (gcG : GcGrows) (pfI : PendFreeIter X)
    (hop : ∀ pi ci ar0 w0 tr, InvPath X c π (i + 1) pi ci ar0 w0 tr →
      ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits y',
      TgtAt X pi ci ar0 w0 i y psT lits → Iter X.segs.val[ci.val]
        (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y' →
      Facts y'.1 → ∀ Zn, Hop X W ci σt σt' Zn lits psT (cm pi) (ma pi) X.segs.val[ci.val]
        (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y')
    (silent : ∀ pi ci ar0 w0 tr, InvPath X c π (i + 1) pi ci ar0 w0 tr →
      ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits y',
      TgtAt X pi ci ar0 w0 i y psT lits → Iter X.segs.val[ci.val]
        (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y' →
      y'.2.2.2.2 = true → σs' = σs)
    (event : ∀ pi ci ar0 w0 tr, InvPath X c π (i + 1) pi ci ar0 w0 tr →
      ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits ar st cur ev ps' ar2 st2 cur2,
      TgtAt X pi ci ar0 w0 i y psT lits →
      InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT lits →
      Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
        (ar, st, cur, ev, false) →
      certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev =
        ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) →
      Facts ar2 →
      InvBody X entryCsr pin c cm ma pw W σs' σt' pi ci ar0 w0
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps' lits) :
    Inv X entryCsr pin cm ma pw W c π (i + 1) σs' σt' := by
  intro pi ci ar0 w0 tr hci hacc htr hlt hpre y' psT' lits ht' fa' hrun'
  have path : InvPath X c π (i + 1) pi ci ar0 w0 tr := ⟨hci, hacc, htr, hlt, hpre⟩
  have hlt0 : i < tr.length := by omega
  have hpre0 : ∀ j < i, choiceAt tr j = π j := fun j hj => hpre j (by omega)
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, env, rd, ar4, br, bf, trs, hsr, hpr, htrs, hbf, hw⟩ := ht'
  rcases WalkRun.succ_inv rfl hw with ⟨y, hwy, hi⟩ | ⟨y, ar, st1, cur, ev, ps, hwy, hi, ar2, st2, cur2, hte, rfl⟩
  · -- silent
    have ht : TgtAt X pi ci ar0 w0 i y psT' lits :=
      ⟨hpc, hpx, hsg, w1, ar3, st, env, rd, ar4, br, bf, trs, hsr, hpr, htrs, hbf, hwy⟩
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
    have hb := hI pi ci ar0 w0 tr hci hacc htr hlt0 hpre0 y psT' lits ht fa hy
    rw [silent pi ci ar0 w0 tr path hpc hsg y psT' lits y' ht hi' hrun']
    exact invBody_silent (List.getElem?_eq_getElem hsg) hrun' hb
      (hop pi ci ar0 w0 tr path hpc hsg y psT' lits y' ht hi' fa')
      (fun Zn h hr2 hbw => pfI pi ci ar0 w0 i hpc hsg y psT' lits y' hacc ht hi' σt σt' W Zn _ _ h hr2 hbw)
  · -- an event restart
    have ht : TgtAt X pi ci ar0 w0 i y ps lits :=
      ⟨hpc, hpx, hsg, w1, ar3, st, env, rd, ar4, br, bf, trs, hsr, hpr, htrs, hbf, hwy⟩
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
    have hb := hI pi ci ar0 w0 tr hci hacc htr hlt0 hpre0 y ps lits ht fa hy
    exact event pi ci ar0 w0 tr path hpc hsg y ps lits ar st1 cur ev psT' ar2 st2 cur2 ht hb hi' hte fa'

end BeamcProofs.CertCheck.CutWalk
