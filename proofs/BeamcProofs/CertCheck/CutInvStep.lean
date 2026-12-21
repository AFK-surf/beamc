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

/-- `SrcPart` reads the tgt valuation only through its value meanings. -/
theorem SrcPart.congr {X : CutCtx World} {c : Nat} {σs : State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {psT : certcheck_mach.path_check.P}
    {Ew Ew' : WEnv} (h : SrcPart X c σs pi ci ar0 w0 psT Ew) (hv : Ew'.valNode = Ew.valNode) :
    SrcPart X c σs pi ci ar0 w0 psT Ew' := by
  intro arS0 psS0 wS0 hs
  obtain ⟨b, k, arS, psS, Es, h1, h2, h3, h4, h5, h6, h7, h8, hl, h9, h10⟩ := h arS0 psS0 wS0 hs
  exact ⟨b, k, arS, psS, Es, h1, h2, h3, h4, h5, h6, h7, h8,
    fun i t v hi hv' => hl i t v hi (by rw [← hv]; exact hv'), h9, h10⟩

/-- **What the hop `σt → σt'` gives for one accepted path's walk step `i`** (the composition
layer: the machine runs the segment step at the cursor). For a coherent tgt valuation at the state
before the step, the step's premises (`StepPrem`, with the reads of `σt` and `σt'`); a step that is
not a collection only grows the machine's heap view; a collection keeps the frame of the valuation
but its view, which lies below `σt'`'s (**GC-KEEPS**). `prem`'s `ma` / `pin` / `pin'` are chosen
per hop: nothing ties one hop's `pin'` to the next hop's `pin`, so a consumer that needs pins to
persist across hops (`TERMCMP-OPERAND-WORDS`) must restate `Hop`. -/
structure Hop (X : CutCtx World) (σt σt' : BeamcProofs.Sim.MachEv.State World)
    (Zn : BeamcProofs.CertCheck.Region.Zones) (lits : certcheck_word.Lits)
    (s : opt_verify.seg.Segment) (choices : Slice Std.U32)
    (y y' : BeamcProofs.RouteB.Checker.Walk.WState) : Prop where
  prem : ∃ Zn' stp ma pin pin', StepPrem Zn Zn' (Reads.ofState σt.m) (Reads.ofState σt'.m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')
      ma pin pin' lits s y y' stp ∧
    ((∀ k ro ke rm, stp.kind ≠ .Gc k ro ke rm) →
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt).Le
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')) ∧
    (∀ k ro ke rm, stp.kind = .Gc k ro ke rm → ∀ E ρ φ,
      CohAtE Zn (Reads.ofState σt.m) lits (y.1, y.2.1) E ρ φ →
      ∃ E' ρ' φ', CohAtE Zn' (Reads.ofState σt'.m) lits (y'.1, y'.2.1) E' ρ' φ' ∧
        E'.valNode = E.valNode ∧ E'.spEntry = E.spEntry ∧ E'.ctx = E.ctx ∧
        (∀ k v, E.csr k = some v → E'.csr k = some v) ∧
        E'.view.Le (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')) ∧
    -- BIFCMP-WALK with the frame kept (`StepPrem.bifcmp` keeping `Keeps`; open, owner P1, with
    -- NONCOLLECT-FRAME-CARRY): the `B_BIFCMP` boundary keeps `CohAtK` for the same frame
    (∀ imm args ro, stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro → ∀ K,
      CohAtK Zn (Reads.ofState σt.m) lits (BeamcProofs.RouteB.Checker.Walk.pair y) K →
      CohAtK Zn (Reads.ofState σt'.m) lits (BeamcProofs.RouteB.Checker.Walk.pair y') K)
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

/-- **A silent step keeps `Inv`'s conclusion** (the same `σs`, the tgt valuation moved by the step). -/
theorem invBody_silent {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {σs : State World} {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {y y' : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    (hb : InvBody X entryCsr pin c σs σt pi ci ar0 w0 y psT lits)
    (hi : Iter s choices y y') (fa : Facts y'.1)
    (hop : ∀ Zn, Hop X σt σt' Zn lits s choices y y') :
    InvBody X entryCsr pin c σs σt' pi ci ar0 w0 y' psT lits := by
  obtain ⟨Zn, Ew, ρ, φ, hco, hcsr, hsp, hctx, hvw, hsrc⟩ := hb
  obtain ⟨Zn', stp, _, _, _, p, hview, hgc, hbif⟩ := (hop Zn).prem
  by_cases hk : ∃ k ro ke rm, stp.kind = .Gc k ro ke rm
  · obtain ⟨k, ro, ke, rm, hk⟩ := hk
    obtain ⟨E', ρ', φ', hco', hv, hsp', hctx', hcsr', hvw'⟩ := hgc k ro ke rm hk Ew ρ φ hco
    refine ⟨Zn', E', ρ', φ', hco', ?_, hsp'.trans hsp, hctx'.trans hctx, hvw', hsrc.congr hv⟩
    funext r
    exact hcsr' r (entryCsr r) (by rw [hcsr])
  have nogc : ∀ k ro ke rm, stp.kind ≠ .Gc k ro ke rm := fun k ro ke rm e => hk ⟨k, ro, ke, rm, e⟩
  obtain ⟨b, bm, rb, lb, hc, opq, cov, lt, lrl⟩ := hco
  have cK : CohAtK Zn (Reads.ofState σt.m) lits (BeamcProofs.RouteB.Checker.Walk.pair y) Ew :=
    ⟨b, bm, rb, lb, Ew, ρ, φ, Keeps.refl Ew, hc, opq, cov, lt, lrl⟩
  obtain ⟨b', bm', rb', lb', E', ρ', φ', hk', hc', opq', cov', lt', lrl'⟩ :=
    cohAtK_iter hi p fa (fun k ro ke rm e => absurd e (nogc k ro ke rm))
      (fun imm args ro e => hbif imm args ro e Ew) cK
  refine ⟨Zn', E', ρ', φ', ⟨b', bm', rb', lb', hc', opq', cov', lt', lrl'⟩, ?_,
    hk'.2.2.1.trans hsp, hk'.2.2.2.1.trans hctx, ?_, hsrc.congr hk'.1⟩
  · funext r
    exact hk'.2.2.2.2 r (entryCsr r) (by rw [hcsr])
  · rw [hk'.2.1]
    exact viewLe_trans hvw (hview nogc)

/-- **`Inv` from `i` to `i + 1`.** `hop`: for every accepted path with the choices `π` up to `i`,
its walk step `i` is realized by the hop `σt → σt'`; `silent`: a silent step leaves the src state
(`σs' = σs`); `event`: a step that stops at a barrier or an end moves the src walk to the next
pairing (**EVENT-STEP**, the `u1raised` layer). -/
theorem inv_step {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {π : Nat → Nat} {i : Nat} {σs σs' : State World} {σt σt' : BeamcProofs.Sim.MachEv.State World}
    (hI : Inv X entryCsr pin c π i σs σt) (gcG : GcGrows)
    (hop : ∀ pi ci ar0 w0 tr, InvPath X c π (i + 1) pi ci ar0 w0 tr →
      ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits y',
      TgtAt X pi ci ar0 w0 i y psT lits → Iter X.segs.val[ci.val]
        (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y' →
      Facts y'.1 → ∀ Zn, Hop X σt σt' Zn lits X.segs.val[ci.val]
        (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y')
    (silent : ∀ pi ci ar0 w0 tr, InvPath X c π (i + 1) pi ci ar0 w0 tr →
      ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits y',
      TgtAt X pi ci ar0 w0 i y psT lits → Iter X.segs.val[ci.val]
        (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y' →
      y'.2.2.2.2 = true → σs' = σs)
    (event : ∀ pi ci ar0 w0 tr, InvPath X c π (i + 1) pi ci ar0 w0 tr →
      ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits ar st cur ev ps' ar2 st2 cur2,
      TgtAt X pi ci ar0 w0 i y psT lits →
      InvBody X entryCsr pin c σs σt pi ci ar0 w0 y psT lits →
      Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
        (ar, st, cur, ev, false) →
      certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev =
        ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) →
      Facts ar2 →
      InvBody X entryCsr pin c σs' σt' pi ci ar0 w0
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps' lits) :
    Inv X entryCsr pin c π (i + 1) σs' σt' := by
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
    exact invBody_silent hb hi fa' (hop pi ci ar0 w0 tr path hpc hsg y psT' lits y' ht hi' fa')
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
