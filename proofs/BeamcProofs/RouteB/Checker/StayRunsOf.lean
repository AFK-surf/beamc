import BeamcProofs.RouteB.Checker.BranchPremOf
import BeamcProofs.RouteB.Checker.GcBifRun
import BeamcProofs.RouteB.Checker.GcStubRun
import BeamcProofs.RouteB.Checker.HopMachOf
import BeamcProofs.RouteB.Checker.PlainLand

/-!
# `ExitFacts.runs`: the machine's half of a step where the source stays (WHOLE-STEP, LV; x86-64)

`runs_of` builds `StayRuns` for a step of a listed path that goes on, with the pending callers' half of the entry words
(`EntryCsr`), from the run:

* a silent step is realized by `HopMachOf.stay_hop` (CUT-P-STEP-HOP) and keeps the entry words;
* a `Branch` is `BranchHopOf.branchPrem_of` (BRANCH-HOP);
* a `Gc` step at an inline collection point is `GcRun`'s, at a branch to a cold stub `GcStubRun`'s (GC-TGT). The entry
  words after it are those at the callee-saved registers' homes;
* a `B_BIFCMP` step is `GcBifRun`'s, and keeps them.

`StayRuns` asks for one family of entry words for every accepted run of the step, so which of these it is may not depend
on the run: two accepted runs with the same choices are at the same step of the same segment (`step_same`). An event is
at a macro step (`macro_of_event`): the first step of a call the walk splits (`LeadCall`) is a `Float`.

Named premises: the static facts per function (`MoveStat`, `StubStat`, `BifStat`, `SegStat`), `RunHere` along the run
(`StoreRun.hereAll`), `StubStays` (T6, G7) and `HopRun` (`HopLimit.hopRun_of`).
-/

namespace BeamcProofs.RouteB.Checker.StayRunsOf

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CallMove (StayRuns StayTgt gc_event_kind restart)
open BeamcProofs.CertCheck.CsrSiteMach (HomesAt RegHome)
open BeamcProofs.CertCheck.CutChecked (EmptyPos OnArm RunAt)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.Walk (Facts ValUniq)
open BeamcProofs.RouteB.Checker.AheadStay (StayOp StubStays)
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.Callee (AtCall homeCsr)
open BeamcProofs.RouteB.Checker.CalleeRun (SiteOk)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.EmptyMoved (LeadCall step_of_trace)
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.EmptyWire (facts_at push_same trajOf)
open BeamcProofs.RouteB.Checker.EntryCsrOf (entryCsr_congr)
open BeamcProofs.RouteB.Checker.GcBifRun (BifStat)
open BeamcProofs.RouteB.Checker.GcRun
open BeamcProofs.RouteB.Checker.GcStubRun (StubStat)
open BeamcProofs.RouteB.Checker.GcTgtRun (applyGc_at)
open BeamcProofs.RouteB.Checker.HeapMovesRun (MoveStat)
open BeamcProofs.RouteB.Checker.HopMachOf (HopRun SegStat toM)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.OpenTgtOf
open BeamcProofs.RouteB.Checker.PlainStay (gc_lt walk_step)
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.StoreRun (RunHere)
open BeamcProofs.RouteB.Checker.Walk (WState Iter iter_running)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (Arch)

variable {World : Type}

/-! ## Every accepted run of the step is at the same walk step -/

/-- **Two accepted runs of the step are at the same step of the same segment.** -/
theorem step_same {X : CutCtx World} {c i : Nat} {π' : Nat → Nat} {pi ci pi2 ci2 : Usize}
    {ar0 ar02 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 w02 : U64} {tr tr2 : List (Nat × Nat)}
    (r1 : RunAt X c π' i pi ci ar0 w0 tr) (r2 : RunAt X c π' i pi2 ci2 ar02 w02 tr2) {y y2 : WState}
    {psT psT2 : certcheck_mach.path_check.P} {lits lits2 : certcheck_word.Lits}
    (T1 : TgtAt X pi ci ar0 w0 i y psT lits) (T2 : TgtAt X pi2 ci2 ar02 w02 i y2 psT2 lits2)
    (h1 : y.2.2.2.2 = true) (h2 : y2.2.2.2.2 = true) (n1 : y.2.2.1.step.val ≠ opt_verify.seg.NONE.val)
    (n2 : y2.2.2.1.step.val ≠ opt_verify.seg.NONE.val) :
    ci2 = ci ∧ y2.2.2.1.step.val = y.2.2.1.step.val := by
  obtain ⟨c1, -, t1, l1, p1⟩ := r1
  obtain ⟨c2, -, t2, l2, p2⟩ := r2
  obtain rfl : ci2 = ci := UScalar.eq_of_val_eq (c2.trans c1.symm)
  refine ⟨rfl, ?_⟩
  obtain ⟨ch1, e1⟩ := (step_of_trace T1 t1 h1).resolve_right n1
  obtain ⟨ch2, e2⟩ := (step_of_trace T2 t2 h2).resolve_right n2
  obtain ⟨_, _, a1⟩ := t1
  obtain ⟨_, _, a2⟩ := t2
  have h := armRun_det_fst a2 a1 i (by omega) (by omega) fun j b1 b2 hj => by
    have h := (p2 j (by omega)).trans (p1 j (by omega)).symm
    simpa [BeamcProofs.CertCheck.CutShape.choiceAt, List.getElem?_eq_getElem b1,
      List.getElem?_eq_getElem b2] using h
  have f1 := Option.some.inj ((List.getElem?_eq_getElem (l := tr) (i := i) (by omega)).symm.trans e1)
  have f2 := Option.some.inj ((List.getElem?_eq_getElem (l := tr2) (i := i) (by omega)).symm.trans e2)
  rw [f1, f2] at h
  exact h

section Producer
variable {W : SegCalls} {ci : Usize} {s : opt_verify.seg.Segment}

/-- The first step of a call the walk splits is a `Float`. -/
theorem lead_float {c : Call W.mf W.sigs W.atoms}
    (I : Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci)) (h : LeadCall c) {n : Nat} {a : SymStep}
    (ha : s.steps.val[n]? = some a) (hc : W.C ci n = some c) (hn : n = c.pB.steps.val.length)
    (hr : ∃ o, c.r = .Ok o) : a.kind = .Float := by
  obtain ⟨o', hr⟩ := hr
  obtain ⟨c1, h1, o, -, -⟩ := I.get n a ha
  rw [hc] at h1
  cases h1
  obtain ⟨st, hs, hk, -, -⟩ := h.float hr
  have hlt := (List.getElem?_eq_some_iff.mp hs).1
  subst hn
  cases o with
  | stepped _ hj _ _ => omega
  | @inCall lo b hb same _ =>
    rw [hs] at hb
    cases hb
    have h1 := same.1
    rw [hk] at h1
    exact kind_of_skel h1 fun _ _ _ e => by cases e

/-- **A `Jcc` pushes no comparison barrier.** -/
theorem jcc_notBif {y y' : WState} {a : SymStep} {c : Call W.mf W.sigs W.atoms} (S : StepTo W ci s y y' a c)
    (I : Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci)) (sf : BeamcProofs.CertCheck.BarStepOnce.SegFwd s)
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc} {op : U32}
    (hk : a.kind = .Barrier op imm args ro) {cond : beamc_core.mach.Cond} {l : U32} (ho : c.op = .Jcc cond l) :
    False := by
  obtain ⟨sb, hst, -⟩ := EventTgt.jcc_event S I sf ho
  have sh := BeamcProofs.CertCheck.JccSteps.call_shape c ho
  have nst : ∀ k ws, c.r ≠ .Ok (.Step k ws) := by
    rcases sh with ⟨-, h, -⟩ | ⟨h, -⟩
    · exact h
    · intro k ws e
      rw [h] at e
      cases e
  obtain ⟨c1, h1, o, -⟩ := I.get _ _ S.at_
  rw [S.call] at h1
  cases h1
  cases o with
  | stepped h _ _ _ => exact nst _ _ h
  | @inCall lo b hb same _ =>
    have h := same.1
    rw [hk] at h
    have hbk : b.kind = .Barrier op imm args ro := kind_of_skel h.symm fun _ _ _ e => by cases e
    have key : ∀ {L}, BeamcProofs.CertCheck.JccSteps.kinds c.pA = BeamcProofs.CertCheck.JccSteps.kinds c.pB ++ L →
        opt_verify.seg.StepKind.Barrier op imm args ro ∈ L := by
      intro L k1
      obtain ⟨m, -, hm⟩ := EventTgt.kind_at lo hb k1
      rw [hbk] at hm
      exact List.mem_of_getElem? hm
    rcases sh with ⟨-, -, h3, -⟩ | ⟨-, l', ks, ⟨_, _, ⟨k1, -⟩, -⟩, ⟨h2, -⟩ | ⟨_, -, -, _, _, _, _, rfl⟩⟩
    · obtain ⟨ks, k1, ⟨_, _, _, _, rfl⟩ | ⟨-, rfl | rfl⟩⟩ := h3 ⟨sb, hst⟩ <;> have := key k1 <;> simp at this
    · rw [hst] at h2
      cases Result.ok_injective h2
    · have := key k1
      simp at this

/-- A call the walk splits is no tail resolver's, so the walk reads the machine itself there. -/
theorem seen_lead {X : CutCtx World} {σ : MachEv.State World} {y : WState} {c : Call W.mf W.sigs W.atoms}
    (h : LeadCall c) (hc : W.C ci y.2.2.1.step.val = some c) : seen X W ci σ y = σ := by
  refine if_neg ?_
  rintro ⟨c2, h2, t, -⟩
  obtain rfl := Option.some.inj (hc.symm.trans h2)
  exact EmptySel.lead_notTail h t

end Producer

/-! ## Which entry words -/

/-- An accepted run of the step is at a `Gc` step. -/
def Collects (X : CutCtx World) (c : Nat) (π' : Nat → Nat) (i : Nat) : Prop :=
  ∃ pi ci ar0 w0 tr, RunAt X c π' i pi ci ar0 w0 tr ∧ ∃ (hs : ci.val < X.segs.val.length) (y : WState)
    (psT : certcheck_mach.path_check.P) (lits : certcheck_word.Lits) (a : SymStep) (sp : U32)
    (ro ke : alloc.vec.Vec opt_verify.seg.Loc) (rm : U32), TgtAt X pi ci ar0 w0 i y psT lits ∧ y.2.2.2.2 = true ∧
      X.segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some a ∧ a.kind = .Gc sp ro ke rm

variable {P : WProg World}

/-- **If one accepted run is at a step of another kind, none is at a `Gc` step.** -/
theorem not_collects {g c i : Nat} (T : AbsorbedOf.TableOf P g) {π' : Nat → Nat} {pi ci : Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {tr : List (Nat × Nat)}
    (hr : RunAt (P.X g) c π' i pi ci ar0 w0 tr) (hs : ci.val < (P.X g).segs.val.length) {y : WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (hT : TgtAt (P.X g) pi ci ar0 w0 i y psT lits)
    (hy : y.2.2.2.2 = true) {a : SymStep}
    (ha : (P.X g).segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some a)
    (nk : ∀ sp ro ke rm, a.kind ≠ .Gc sp ro ke rm) : ¬ Collects (P.X g) c π' i := by
  rintro ⟨pi2, ci2, _, _, _, hr2, hs2, y2, _, _, a2, _, _, _, _, hT2, hy2, ha2, hk2⟩
  have b1 := (List.getElem?_eq_some_iff.mp ha).1
  have b2 := (List.getElem?_eq_some_iff.mp ha2).1
  have c1 := (T.inv ci hs).cap
  have c2 := (T.inv ci2 hs2).cap
  obtain ⟨rfl, e⟩ := step_same hr hr2 hT hT2 hy hy2 (by omega) (by omega)
  rw [e, ha] at ha2
  cases ha2
  exact nk _ _ _ _ hk2

/-! ## On the run -/

section Run
variable {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}

/-- The parts of a macro step. -/
theorem macro_at (r : RunStat R) {k k' : Nat × Nat} {ev : List (semM P abiReal).Ev} (hop : R.T.hop R.B R.E k ev k')
    (he : k.2 = R.E k.1) : k.1 < k'.1 ∧ InLen R.T.len k'.1 ∧ MacroBounds.B P R.T.st k'.1 ∧
      ∀ j, k.1 < j → j < k'.1 → ¬ MacroBounds.B P R.T.st j := by
  rcases id hop with ⟨h, -⟩ | ⟨-, -, hlt, hB, nB, -⟩
  · exact absurd he (Nat.ne_of_lt h)
  · rw [r.B] at hB nB
    exact ⟨hlt, (WTrace.hop_in hop).2, hB, nB⟩

variable (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat} (hg : g < P.nfun)
  {k0 c i : Nat} {k k' : Nat × Nat} {ev : List (semM P abiReal).Ev} (hop : R.T.hop R.B R.E k ev k')
  (trav : R.Trav g c k0 i k) {π : Nat → Nat} (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k) {eC : Nat → BitVec 64}
  {pin : EntryPin} {σs : State World}
  (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
    (R.T.st k.1))

include S r hg hop trav ep hI in
/-- **An event is at a macro step**: an empty step is the `Float` of a call the walk splits. -/
theorem macro_of_event {π' : Nat → Nat} (same : ∀ j < i, π' j = π j) {pi ci : Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {tr : List (Nat × Nat)}
    (hr : RunAt (P.X g) c π' i pi ci ar0 w0 tr) (hs : ci.val < (P.X g).segs.val.length) {y : WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (hT : TgtAt (P.X g) pi ci ar0 w0 i y psT lits)
    (hy : y.2.2.2.2 = true) {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (hc : (P.W g).C ci y.2.2.1.step.val = some cl) {a : SymStep}
    (ha : (P.X g).segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some a)
    (no : (∃ o, cl.r = .Ok o) ∧ a.kind ≠ .Float ∧ a.kind ≠ .End ∨ ∃ cd t e, a.kind = .Branch cd t e) : k.2 = R.E k.1 := by
  have F := S.fn g hg
  have I := F.table.inv ci hs
  have stubB : AtCut P (R.T.st k.1) → ¬ InStub P R.T.st k.1 := fun _ => r.noStub S trav hop
  by_contra he
  obtain ⟨k, e⟩ := k
  have hlt : e < R.E k := by
    rcases hop with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h he
  have hcl_n : ∀ n ch cl', tr[i]? = some (n, ch) → (P.W g).C ci n = some cl' → ¬ HandlerClobStep (P.W g) cl' n := by
    intro n0 ch0 cl0 hst0 hc0 hCl
    have en0 : n0 = y.2.2.1.step.val := by
      rcases step_of_trace hT hr.2.2.1 hy with ⟨ch1, h⟩ | h
      · rw [hst0] at h; exact congrArg Prod.fst (Option.some.inj h)
      · have := I.lt hc; have := I.cap; omega
    subst en0
    obtain rfl := Option.some.inj (hc.symm.trans hc0)
    obtain ⟨hd, -, -, b, -, hb, hkb, -⟩ := hCl
    obtain ⟨-, b', hb', same0⟩ := EmptyInner.pushed_step I (fun _ _ hr' => by rw [hd] at hr'; cases hr') ha hc
    rw [hb] at hb'; cases hb'
    have hke : a.kind = .Float := by
      have := same0.1; rw [hkb] at this; cases ha' : a.kind <;> rw [ha'] at this <;> simp [BeamcProofs.CertCheck.SegprodTrace.skel] at this ⊢
    rcases no with ⟨_, nf, -⟩ | ⟨_, _, _, hb_k⟩
    · exact nf hke
    · rw [hb_k] at hke; cases hke
  have nha : ¬ (e < arr P R.T.st k ∧ HandlerClobArr P R.T.st k) := by
    rintro ⟨hlt_a, hh⟩
    have h_arr : arr P R.T.st k = 2 := by
      have h_cut_np : Cut P R.T.st k ∧ ¬ InProp P R.T.st k := by
        by_contra h; unfold arr at hlt_a
        rw [ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩, ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩] at hlt_a; omega
      unfold arr; rw [ite_eq_left ⟨h_cut_np.1, h_cut_np.2, hh⟩]
    have hcut_k : Cut P R.T.st k := by
      unfold arr at h_arr; split at h_arr
      · rename_i h; exact h.1
      · split at h_arr <;> omega
    have hc2 : R.Cut (k, 2) := by rw [r.Cut]; exact ⟨hcut_k, h_arr.symm⟩
    have hp' : InvPath (P.X g) c π i pi ci ar0 w0 tr :=
      ⟨hr.1, hr.2.1, hr.2.2.1, by have := hr.2.2.2.1; omega, fun j hj => (hr.2.2.2.2 j (by omega)).trans (same j hj)⟩
    obtain ⟨ch0, hstep0⟩ : ∃ ch0, tr[i]? = some (y.2.2.1.step.val, ch0) := by
      rcases step_of_trace hT hr.2.2.1 hy with h | h
      · exact h
      · have := I.lt hc; have := I.cap; omega
    by_cases he0 : e = 0
    · have hnc0 : ¬ R.Cut (k, e) := fun hc0 => by
        rw [r.Cut] at hc0; have : e = arr P R.T.st k := hc0.2; omega
      exact hcl_n _ ch0 cl hstep0 hc ((ep pi ci ar0 w0 tr hp' _ ch0 cl hstep0 hc).2.1 he0 hnc0 hc2)
    · have he1 : e = 1 := by omega
      have hnc1 : ¬ R.Cut (k, e) := fun hc1 => by
        rw [r.Cut] at hc1; have : e = arr P R.T.st k := hc1.2; omega
      obtain ⟨hd, -, b, hb, hkb⟩ := (ep pi ci ar0 w0 tr hp' _ ch0 cl hstep0 hc).2.2.2 he1 hnc1 hc2
      obtain ⟨-, b', hb', same0⟩ := EmptyInner.pushed_step I (fun _ _ hr' => by rw [hd] at hr'; cases hr') ha hc
      rw [hb] at hb'; cases hb'
      have hke : a.kind = .End := by
        have := same0.1; rw [hkb] at this; cases ha' : a.kind <;> rw [ha'] at this <;> simp [BeamcProofs.CertCheck.SegprodTrace.skel] at this ⊢
      rcases no with ⟨_, -, ne⟩ | ⟨_, _, _, hb_k⟩
      · exact ne hke
      · rw [hb_k] at hke; cases hke
  obtain ⟨-, _, n, ch, _, _, cl', a', h1, -, hc1, lc, hn, ha', -⟩ :=
    EmptySel.empty_next S.facts r.B r.Cut r.E r.abs (EmptyMoved.hnd_of S.prod (τ := EmptyWire.trajOf R)) hg (cutLabels_of (S.facts g hg) F.entry) stubB F.fwd trav hlt hI ep
      same hr nha hcl_n
  have en : n = y.2.2.1.step.val := by
    rcases step_of_trace hT hr.2.2.1 hy with ⟨ch1, h⟩ | h
    · rw [h1] at h
      exact congrArg Prod.fst (Option.some.inj h)
    · have := I.lt hc
      have := I.cap
      omega
  subst en
  obtain rfl := Option.some.inj (hc.symm.trans hc1)
  rcases no with ⟨hr', nf, -⟩ | ⟨cd, t, e', hk⟩
  · exact nf (lead_float I lc ha hc hn hr')
  · exact (EmptySel.lead_stays I lc ha hc hn).1 cd t e' hk

include S r hg hop trav ep hI in
/-- **The traversal goes on to the next position** of a macro step that keeps the pending frames. -/
theorem atrav_next {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hl : i + 1 < p.shape.len)
    (arm : OnArm (P.X g) eC pin c π i p (R.T.st k.1)) (he : k.2 = R.E k.1)
    (next : ¬ InStub P R.T.st k'.1 ∧ (R.T.st k'.1).func = g ∧ ¬ Raising P R.T.st k'.1 ∧ ¬ InWindow P R.T.st k'.1)
    (hf : (R.T.st k.1).func = g) (fr : (R.T.st k'.1).frames = (R.T.st k.1).frames) : R.ATrav k0 (i + 1) k' := by
  have F := S.fn g hg
  obtain ⟨hlt, hin, -, nB⟩ := macro_at r hop he
  have run := r.branch S hg trav hop hI ⟨p, hp, hx⟩
  obtain ⟨n1, -⟩ := (EmptyWire.plain_next S.facts r.B r.Cut r.U r.E r.frames r.pc S.prod S.thunk r.abs (EmptyMoved.hnd_of S.prod (τ := EmptyWire.trajOf R)) hg F.table
    (cutLabels_of (S.facts g hg) F.entry) F.room F.fwd (fun _ => r.noStub S trav hop) trav ep hI (F.grow i) hop hp hx
    (fun _ => arm) fun _ => ⟨run, next.1, next.2.1, by rw [fr], next.2.2.1, next.2.2.2,
      fun m hm hst => r.stub m (hin.le (by omega)) hst,
      fun ci cl d y h ok _ fl =>
      TailCut.tail_notCut (τ := trajOf R) (S.facts g hg) hlt hin nB hf h fl fun _ =>
        AbsorbedOf.tail_of (τ := trajOf R) S.prod r.frames r.pc (hin.le hlt) S.thunk F.table.code hf ok h⟩).2 hl
  exact .hop trav.1 hop n1.1 n1.2.1

variable (G : MoveStat P g) (H : StubStat P g) (B : BifStat P g)
  (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) {dep : Nat → Nat → Bool}
  {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl)
  (here : ∀ m, m ≤ k'.1 → RunHere P dep (R.T.st m)) (stays : StubStays R k.1)
  {π' : Nat → Nat} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
  {tr : List (Nat × Nat)} (hr : RunAt (P.X g) c π' i pi ci ar0 w0 tr)
  (hpc : pi.val < (P.X g).cert.cut.paths.val.length) (hs : ci.val < (P.X g).segs.val.length) {y : WState}
  {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (hT : TgtAt (P.X g) pi ci ar0 w0 i y psT lits)
  (hb : InvBody (P.X g) eC pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs (R.T.st k.1) pi ci ar0 w0 y psT)
  {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
  {j : U32} (hi : Iter (P.X g).segs.val[ci.val] (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y
    (ar, st, cur, .Gc j, false))
  (hte : certcheck_mach.path_check.tgt_event ar (P.X g).segs.val[ci.val] st psT cur (.Gc j) =
    ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa2 : Facts ar2)
  {a : SymStep} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
  (sT : StepTo (P.W g) ci (P.X g).segs.val[ci.val] y (restart ar2 st2 cur2) a cl)

include S r x86 hg hop G H frame cs here stays hr hpc hs hT hb hi hte fa2 sT in
/-- **A `Gc` step**: `StayTgt.gc`, `.mv` and `.pc`, and `EntryCsr`, the entry words after it those at the homes. -/
theorem gc_run {sp rm : U32} {ro ke : alloc.vec.Vec opt_verify.seg.Loc} (hk : a.kind = .Gc sp ro ke rm) (R0 : Reads)
    (epo : EpochOpens R) (ha : R.ATrav k0 (i + 1) k') (he : k.2 = R.E k.1) (run : BranchRun P R.T.st k.1)
    (out : ¬ InStub P R.T.st k'.1) (fk' : (R.T.st k'.1).func = g) :
    GcTgt (ValOf (P.X g) c σs (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k.1)) pi ci ar0 w0
        (P.pw g k0 pi ar0 w0) y psT)
      (P.X g) eC (homeCsr P.arch P.prog (R.T.st k'.1)) pin (P.W g) ci (P.cm g k0 pi ar0 w0) (P.ma g k0 pi ar0 w0)
      (R.T.st k.1) (R.T.st k'.1) y (restart ar2 st2 cur2) psT ps' ∧
    MovedCross (P.X g) eC (homeCsr P.arch P.prog (R.T.st k'.1)) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs
      (R.T.st k.1) (R.T.st k'.1) pi ci ar0 w0 y (restart ar2 st2 cur2) psT ps' ∧
    TgtPc (P.X g) (P.W g) pin ci (R.T.st k'.1) (restart ar2 st2 cur2) ∧
    ∀ {ks : List (Kont World)} {σa : State World}, CalleeRun.StackK P abiReal R row (SiteOk P.arch abiReal P.prog)
      (AtCall P.arch P.prog) ks σa (R.T.st k.1) → EntryCsr P abiReal eC ks (R.T.st k.1) →
        EntryCsr P abiReal (homeCsr P.arch P.prog (R.T.st k'.1)) ks (R.T.st k'.1) := by
  have F := S.fn g hg
  have I := F.table.inv ci hs
  obtain ⟨-, eP, -, -, -, -⟩ := S.shared g hg
  have Q := gcAt_run S r x86 hg G frame hop hr hpc hs hT hb hi hte fa2 sT hk R0 epo ha
  have fa1 := (facts_at hr.2.1 hr.2.2.1 (Nat.lt_of_succ_lt hr.2.2.2.1) hT
    (BeamcProofs.RouteB.Checker.Walk.iter_running hi)).1
  have held := BeamcProofs.CertCheck.CsrHomesOk.apply_gc_homes (applyGc_at hi sT.at_ hk).1
  obtain ⟨Zn, vn, npin, coh, -, -, -, -, -, tpc⟩ := id hb
  rcases AheadStay.quiet_op sT I (F.table.noErr ci hs) (.inl ⟨_, _, _, _, hk⟩) with st' | ⟨cond, l, ho⟩
  · -- an inline collection point
    obtain ⟨gc, mv⟩ := gcTgt_inline S r x86 hg G frame hop hr hpc hs hT hb hi hte fa2 sT hk R0 epo ha he run st' H.mf
      (fun i hi => ⟨hi, rfl⟩)
    refine ⟨gc, mv, (pc_inline S r x86 hg hop hs hb sT hk he run st').1, fun stack ent => ?_⟩
    obtain ⟨cal, i', tr', -, h2, -, h4, -, -, h7, next, -, -, sat, op⟩ :=
      inline_row S r x86 hg hop hs hb sT hk he run st'
    have h2' : k'.1 = i' + 1 := by rw [h2]
    have hereI : RunHere P dep (movePc (R.T.st k.1) cl.pos.val) := by
      rw [← h4]
      exact here i' (by omega)
    have lc : LeadCall cl := by
      rcases st' with h | h | h | ⟨q, h⟩
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inl h
      · exfalso
        rcases op with ⟨sym, q', ho, hs', -⟩ | ⟨n, ho, -⟩
        · cases h.symm.trans ho
          exact hs'
        · cases h.symm.trans ho
    rw [seen_lead lc sT.call] at coh
    have key : (∀ r ∈ Arch.x86.csrs, homeCsr Arch.x86 P.prog (movePc (R.T.st k.1) cl.pos.val) r = eC r) ∧
        ((P.tbl.row cal).collects = false →
          ∀ r ∈ Arch.x86.csrs, RegHome Arch.x86 P.prog (movePc (R.T.st k.1) cl.pos.val) r) := by
      rw [← eP]
      rcases op with ⟨sym, q', ho, hs', hc⟩ | ⟨n, ho, -⟩
      · have e : (sp != ssa_sym.sym.NONE) = true := by
          rw [GcTgtRun.none_eq]
          exact bne_iff_ne.mpr (Q.callRt ho hs').2.2.2.1
        rw [e] at held
        exact ⟨homes_at coh held (Q.homes_callRt ho hs' fa1 Q.tab eC npin), fun h => by
          rw [hc] at h
          cases h⟩
      · have e : (sp != ssa_sym.sym.NONE) = false := by
          rw [(Q.grow ho).2.1, GcTgtRun.none_eq]
          exact bne_self_eq_false _
        rw [e] at held
        have hm := Q.homes_grow ho (Zn := Zn) fa1 Q.tab eC npin
        exact ⟨homes_at coh held hm, fun _ => regHome_grow hm⟩
    exact entry_inline S x86 cs rfl hereI h7 next sat (by rw [x86]; exact key.1)
      (fun h r hr => homeCsr_nc (by rw [← x86]; exact sat) h next hr (key.2 h r hr)) stack ent
  · -- a branch to a cold stub
    obtain ⟨sb, Bs⟩ := GcStubSite.stub_handed sT I (F.fwd ci hs) hk ho
    have here' : ∀ m, k.1 ≤ m → m ≤ k'.1 → RunHere P dep (R.T.st m) := fun m _ h => here m h
    have hin := (WTrace.hop_in hop).2
    have chk : ∀ m, k.1 ≤ m → m < k'.1 → RunRoom.CheckInv P.prog (R.T.st m) := fun m _ h =>
      GcStubRun.chk_of r x86 cs hin (fun m hm => (here m (Nat.le_of_lt hm)).frames) m h
    obtain ⟨gc, mv⟩ := GcStubRun.gcTgt_stub S r x86 hg G H frame hop hr hpc hs hT hb hi hte fa2 sT hk ho Bs R0 rfl cs
      epo ha he run out fk' here' chk
    refine ⟨gc, mv, GcStubRun.pc_stub S r x86 hg G H frame hop hs hb sT hk ho Bs rfl cs he run out fk' here',
      fun stack ent => ?_⟩
    obtain ⟨m, A, -⟩ := GcStubRun.branch_at S r hg hop he run out hs tpc sT ho hk Bs.stub
    obtain ⟨_, _, _, Sc⟩ := StubStill.scanned_of Bs.stub
    have hm := GcStubSite.homes_jcc Q ho (Bs.framed Q.noNone Sc.small) 0 (Zn := Zn) fa1 Q.tab eC npin
    rw [(GcStubSite.seen_jcc Q ho Bs).1] at coh
    have hom : ∀ r ∈ Arch.x86.csrs, homeCsr Arch.x86 P.prog (R.T.st k.1) r = eC r := by
      rw [← eP]
      exact homes_at (t := movePc (R.T.st k.1) 0) coh held hm
    refine GcStubRun.entry_stub S r x86 hg G H frame cs hs sT ho Bs A hin fk' here' stays (by rw [x86]; exact hom)
      (fun hn => ?_) stack ent
    have e : (sp != ssa_sym.sym.NONE) = false := by
      rw [Bs.sp_eq, hn, GcTgtRun.none_eq]
      exact bne_self_eq_false _
    rw [e] at hm
    rw [← eP]
    exact fun r hr => regHome_grow (t := movePc (R.T.st k.1) 0) hm r hr

include S r x86 hg hop G B frame cs here hr hpc hs hT hb hi hte fa2 sT in
/-- **A `B_BIFCMP` step**: the same, the entry words unchanged. -/
theorem bif_run {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (hk : a.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro) (R0 : Reads) (epo : EpochOpens R) {f0 : Nat}
    (init : MachEv.Init P.arch abiReal P.prog f0 (R.T.st 0)) (ha : R.ATrav k0 (i + 1) k') (he : k.2 = R.E k.1)
    (run : BranchRun P R.T.st k.1) :
    GcTgt (ValOf (P.X g) c σs (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k.1)) pi ci ar0 w0
        (P.pw g k0 pi ar0 w0) y psT)
      (P.X g) eC eC pin (P.W g) ci (P.cm g k0 pi ar0 w0) (P.ma g k0 pi ar0 w0) (R.T.st k.1) (R.T.st k'.1) y
      (restart ar2 st2 cur2) psT ps' ∧
    MovedCross (P.X g) eC eC pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs (R.T.st k.1) (R.T.st k'.1) pi ci ar0
      w0 y (restart ar2 st2 cur2) psT ps' ∧
    TgtPc (P.X g) (P.W g) pin ci (R.T.st k'.1) (restart ar2 st2 cur2) ∧
    ∀ {ks : List (Kont World)} {σa : State World}, CalleeRun.StackK P abiReal R row (SiteOk P.arch abiReal P.prog)
        (AtCall P.arch P.prog) ks σa (R.T.st k.1) →
      EntryCsr P abiReal eC ks (R.T.st k.1) → EntryCsr P abiReal eC ks (R.T.st k'.1) := by
  have F := S.fn g hg
  have I := F.table.inv ci hs
  obtain ⟨_, _, _, -, -, -, -, -, -, tpc⟩ := id hb
  have st' : StayOp cl.op :=
    (AheadStay.quiet_op sT I (F.table.noErr ci hs) (.inr ⟨_, _, _, hk⟩)).resolve_right
      fun ⟨_, _, ho⟩ => jcc_notBif sT I (F.fwd ci hs) hk ho
  obtain ⟨kc, hopk, -, -⟩ := GcBifRun.bif_handed sT I hk (GcBifRun.rtOp_of_stay st')
  obtain ⟨i', _, -, h2, -, h4, -, -⟩ :=
    row_run S r hg hop he run tpc sT.call ((callee_at S hg cl).1 _ _ hopk) nofun
  have h2' : k'.1 = i' + 1 := by rw [h2]
  have hereI : RunHere P dep (movePc (R.T.st k.1) cl.pos.val) := by
    rw [← h4]
    exact here i' (by omega)
  obtain ⟨gc, mv⟩ := GcBifRun.gcTgt_bif S r x86 hg G B frame hop hr hpc hs hT hb hi hte fa2 sT hk cs hereI R0 epo ha
    init he run st'
  exact ⟨gc, mv, (GcBifRun.pc_bif S r x86 hg hop hs hb sT hk he run st').1,
    fun stack ent => GcBifRun.entry_bif S r x86 hg hop hs hb sT hk hereI he run st' stack ent⟩

end Run

/-! ## The step -/

/-- **A step at no runtime call that stays leaves the pending caller's slot roots as they are.** -/
theorem off_slots {row : MachEv.AbiRow} {R : WRun P abiReal} (r : RunStat R) {k k' : Nat × Nat}
    {ks : List (Kont World)} {σa : State World} (stack : CalleeRun.StackK P abiReal R row
      (SiteOk P.arch abiReal P.prog) (AtCall P.arch P.prog) ks σa (R.T.st k.1)) (o : AheadStay.OffAt R k k') :
    ∀ kt ∈ ks.head?, Callee.SameRoots P.arch P.prog kt.call (R.T.st k.1) (R.T.st k'.1) := by
  intro kt hkt
  obtain ⟨site, top⟩ := top_of_stack stack kt hkt
  rcases o with ⟨i, q, hk, hin, hsi, off, st⟩ | ⟨i, q, hk, hin, hsi, off1, st1, off2, st2⟩
  · have h := r.slots i hin st (fun cal hcal => by rw [off] at hcal; cases hcal) kt.call site
      (by rw [hsi]; exact AheadStay.kept_move top)
    rw [hsi] at h
    rw [hk]
    exact h
  · have h1 := r.slots i (hin.le (by omega)) st1 (fun cal hcal => by rw [off1] at hcal; cases hcal) kt.call site
      (by rw [hsi]; exact AheadStay.kept_move top)
    have top1 := r.keep i (hin.le (by omega)) st1 kt.call site (by rw [hsi]; exact AheadStay.kept_move top)
    have h2 := r.slots (i + 1) hin st2 (fun cal hcal => by rw [off2] at hcal; cases hcal) kt.call site top1
    rw [hsi] at h1
    rw [hk]
    exact h1.trans h2

section Step
variable {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}

variable (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat} (hg : g < P.nfun)
  (G : MoveStat P g) (H : StubStat P g) (B : BifStat P g)
  (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) {dep : Nat → Nat → Bool}
  {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl) (R0 : Reads)
  (epo : EpochOpens R) {f0 : Nat} (init : MachEv.Init P.arch abiReal P.prog f0 (R.T.st 0))
  {k0 c i : Nat} {k k' : Nat × Nat} {ev : List (semM P abiReal).Ev} (hop : R.T.hop R.B R.E k ev k')
  (trav : R.Trav g c k0 i k) {π : Nat → Nat} (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k) {eC : Nat → BitVec 64}
  {pin : EntryPin} {σs : State World}
  (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
    (R.T.st k.1)) {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hk : P.kind g p i = .plain)
  (hl : i + 1 < p.shape.len) (arm : OnArm (P.X g) eC pin c π i p (R.T.st k.1))
  (here : ∀ m, m ≤ k'.1 → (R.T.st m).outcome = .running → RunHere P dep (R.T.st m)) (stays : StubStays R k.1)
  {ks : List (Kont World)} {σa : State World}
  (stack : StackR P abiReal R row ks σa (R.T.st k.1))

include S r x86 hg G H B frame cs R0 epo init hop trav ep hI hp hx hk hl arm here stays stack

set_option maxHeartbeats 1000000 in
/-- **One accepted run's event**: its target half and `EntryCsr`, for the entry words `eC'` the step's kind says. -/
theorem event_run {eC' : Nat → BitVec 64}
    (h1 : Collects (P.X g) c (push π i (p.choice i)) i → eC' = homeCsr P.arch P.prog (R.T.st k'.1))
    (h2 : ¬ Collects (P.X g) c (push π i (p.choice i)) i → eC' = eC) {pi ci : Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {tr : List (Nat × Nat)}
    (hr : RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 tr)
    (hpc : pi.val < (P.X g).cert.cut.paths.val.length) (hs : ci.val < (P.X g).segs.val.length) {y : WState}
    {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (hT : TgtAt (P.X g) pi ci ar0 w0 i y psT lits)
    (hb : InvBody (P.X g) eC pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs (R.T.st k.1) pi ci ar0 w0 y psT)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ev1 : certcheck_mach.Ev}
    (hi : Iter (P.X g).segs.val[ci.val] (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, ev1, false))
    (hte : certcheck_mach.path_check.tgt_event ar (P.X g).segs.val[ci.val] st psT cur ev1 =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa2 : Facts ar2) (nbar : ∀ a b d e, ev1 ≠ .Barrier a b d e) :
    StayTgt (P.X g) eC eC' pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs (R.T.st k.1) (R.T.st k'.1) pi ci ar0 w0
      (P.X g).segs.val[ci.val] (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y psT ps' ev1 ar2 st2
      cur2 ∧ (EntryCsr P abiReal eC ks (R.T.st k.1) → EntryCsr P abiReal eC' ks (R.T.st k'.1)) := by
  have F := S.fn g hg
  have T := F.table
  have I := T.inv ci hs
  obtain ⟨eA, eP, -, -, -, eF⟩ := S.shared g hg
  have CL := cutLabels_of (S.facts g hg) F.entry
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨_, _, _, -, -, -, -, -, -, tpc⟩ := id hb
  obtain ⟨-, _, cl, _, -, -, hc, -⟩ := id tpc
  have hf : (R.T.st k.1).func = g := tpc.1.trans eF
  have run := r.branch S hg trav hop hI ⟨p, hp, hx⟩
  have fay := (facts_at hr.2.1 hr.2.2.1 (by have := hr.2.2.2.1; omega) hT hy).1
  have preF := F.grow i pi ci ar0 w0 y psT lits hr.2.1 hT
  have wf : BeamcProofs.SsaSym.W.Arena.WF (MachInv.wArena (P.W g).arF) := fun a n h =>
    fay.1 a n (BeamcProofs.CertCheck.AddSound.prefix_getElem? (BeamcProofs.CertCheck.Coh.wArena_prefix preF) h)
  rcases event_cases hte (BeamcProofs.CertCheck.SlotRun.event_nobad hi hte)
      (BeamcProofs.CertCheck.CallMove.event_nofail R0 hs tpc hi hte) with
    ⟨_, _, _, _, h⟩ | ⟨j, rfl⟩ | ⟨a0, cc, t, rfl⟩
  · exact absurd h (nbar _ _ _ _)
  · -- a collection's step, or the comparison's
    obtain ⟨a, ha, hk0⟩ := gc_event_kind hi
    obtain ⟨a1, ha1, hn⟩ := BeamcProofs.CertCheck.OpenTgt.event_next hi hte (.inr ⟨j, rfl⟩)
    obtain rfl := Option.some.inj (ha.symm.trans ha1)
    obtain ⟨a2, sT⟩ := stepTo_of (W := P.W g) (ci := ci) hi hte (.inr ⟨j, rfl⟩)
      (by rw [hn]; exact gc_lt hr hs hT hy ha hk0 I.cap) hc
    obtain rfl := Option.some.inj (ha.symm.trans sT.at_)
    have he : k.2 = R.E k.1 := by
      refine macro_of_event S r hg hop trav ep hI (fun j hj => push_same j hj) hr hs hT hy hc ha (.inl ⟨?_, ?_, ?_⟩)
      · rcases AheadStay.quiet_op sT I (T.noErr ci hs) hk0 with st' | ⟨cond, l, ho⟩
        · rcases hk0 with ⟨sp, ro, ke, rm, h⟩ | ⟨imm, args, ro, h⟩
          · have ops : (∃ sym k, cl.op = .CallRt sym k ∧ sym ≠ .Raise) ∨ ∃ n, cl.op = .GrowStack n := by
              rcases st' with ⟨q, h⟩ | ⟨q, h⟩ | ⟨n, h⟩ | ⟨q, h⟩
              · exact .inl ⟨_, _, h, nofun⟩
              · exact .inl ⟨_, _, h, nofun⟩
              · exact .inr ⟨_, h⟩
              · exact .inl ⟨_, _, h, nofun⟩
            obtain ⟨⟨ws, h⟩, -⟩ := GcTgtRun.handed sT I (T.noErr ci hs) h ops
            exact ⟨_, h⟩
          · obtain ⟨_, -, h, -⟩ := GcBifRun.bif_handed sT I h (GcBifRun.rtOp_of_stay st')
            exact ⟨_, h⟩
        · rcases hk0 with ⟨sp, ro, ke, rm, h⟩ | ⟨imm, args, ro, h⟩
          · obtain ⟨sb, Bs⟩ := GcStubSite.stub_handed sT I (F.fwd ci hs) h ho
            exact Bs.step_ok
          · exact (jcc_notBif sT I (F.fwd ci hs) h ho).elim
      · intro h
        rcases hk0 with ⟨_, _, _, _, h'⟩ | ⟨_, _, _, h'⟩ <;> cases h.symm.trans h'
      · intro h
        rcases hk0 with ⟨_, _, _, _, h'⟩ | ⟨_, _, _, h'⟩ <;> cases h.symm.trans h'
    have next := PlainLand.next_run S r hg trav hop ep hI hp hx hk hl he
    obtain ⟨hlt, hin, -, -⟩ := macro_at r hop he
    have K : AheadStay.Kept P abiReal σa (R.T.st k.1) ev (R.T.st k'.1) := by
      obtain ⟨_, _, _, htbl⟩ := S.tbl
      exact AheadStay.kept_event htbl r.B r.frames r.pc S.thunk T S.shared hg hop he run stack.2.2.1 stack.1.2 r.keep
        CL hs tpc sT (F.fwd ci hs) hk0 stays
    have ha' := atrav_next S r hg hop trav ep hI hp hx hl arm he next hf K.frames
    -- the machine runs up to the end of the step
    have here' : ∀ m, m ≤ k'.1 → RunHere P dep (R.T.st m) := fun m hm => here m hm (by
      rcases Nat.lt_or_ge m k'.1 with h | h
      · exact WalkPos.running_of_step (τ := trajOf R) (hin.le h)
      · rw [Nat.le_antisymm hm h]
        exact K.outcome.trans stack.1.1)
    have ctxA : (R.T.st k'.1).proc.ctxAddr = (R.T.st k.1).proc.ctxAddr := by
      have h := BeamcProofs.CertCheck.OpenTgt.run_ctxAddr (toM R.T S.shared hg) k.1 (k'.1 - k.1)
        fun j _ h2 L hL => by
          have := hin L hL
          omega
      rw [Nat.add_sub_cancel' (Nat.le_of_lt hlt)] at h
      exact h
    suffices key : GcTgt (ValOf (P.X g) c σs (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k.1)) pi ci ar0 w0
          (P.pw g k0 pi ar0 w0) y psT)
        (P.X g) eC eC' pin (P.W g) ci (P.cm g k0 pi ar0 w0) (P.ma g k0 pi ar0 w0) (R.T.st k.1) (R.T.st k'.1) y
        (restart ar2 st2 cur2) psT ps' ∧
        MovedCross (P.X g) eC eC' pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs (R.T.st k.1) (R.T.st k'.1) pi ci
          ar0 w0 y (restart ar2 st2 cur2) psT ps' ∧
        TgtPc (P.X g) (P.W g) pin ci (R.T.st k'.1) (restart ar2 st2 cur2) ∧
        (EntryCsr P abiReal eC ks (R.T.st k.1) → EntryCsr P abiReal eC' ks (R.T.st k'.1)) by
      obtain ⟨gc, mv, pc, ent⟩ := key
      exact ⟨{ br := fun _ _ _ h => by cases h
               ctxAddr := fun _ _ => ctxA
               pc := fun _ _ => pc
               mv := fun _ _ => mv
               gc := fun _ _ => gc
               swf := fun _ _ stp _ _ _ hstp _ => BeamcProofs.CertCheck.BifCmpSwf.segWF_bifcmp wf (G.chk ci hs)
                (BeamcProofs.CertCheck.Coh.wArena_prefix preF) hstp }, ent⟩
    rcases hk0 with ⟨sp, ro, ke, rm, h⟩ | ⟨imm, args, ro, h⟩
    · rw [h1 ⟨pi, ci, ar0, w0, tr, hr, hs, y, psT, lits, a, sp, ro, ke, rm, hT, hy, ha, h⟩]
      obtain ⟨gc, mv, pc, ent⟩ := gc_run S r x86 hg hop G H frame cs here' stays hr hpc hs hT hb hi hte fa2 sT h R0 epo
        ha' he run next.1 next.2.1
      exact ⟨gc, mv, pc, ent stack.2.1⟩
    · rw [h2 (not_collects T hr hs hT hy ha fun _ _ _ _ e => by cases h.symm.trans e)]
      obtain ⟨gc, mv, pc, ent⟩ := bif_run S r x86 hg hop G B frame cs here' hr hpc hs hT hb hi hte fa2 sT h R0 epo init
        ha' he run
      exact ⟨gc, mv, pc, ent stack.2.1⟩
  · -- a branch
    obtain ⟨stp, cd, th, el, hstp, hkb⟩ : ∃ stp cd th el,
        (P.X g).segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some stp ∧ stp.kind = .Branch cd th el := by
      obtain ⟨ay, sy, cy, ey, ry⟩ := y
      simp only at hy
      subst hy
      obtain ⟨stp, cd, th, el, _, _, _, h1, h2, -⟩ := iter_branch_event hi
      exact ⟨stp, cd, th, el, h1, h2⟩
    have he : k.2 = R.E k.1 := macro_of_event S r hg hop trav ep hI (fun j hj => push_same j hj) hr hs hT hy hc hstp
      (.inr ⟨_, _, _, hkb⟩)
    obtain ⟨hlt, hin, hB, nB⟩ := macro_at r hop he
    have br := branchPrem_of (τ := trajOf R) r.frames r.pc S.thunk hg (S.facts g hg) T hlt hin hB nB F.entry run hr.2.1
      hr.2.2.1 hr.2.2.2.1 hT hpc hs F.room preF wf preF (G.chk ci hs) hb hi hte fa2
      (arm pi ci ar0 w0 tr hr hpc hs y psT lits hT hy)
    rw [h2 (not_collects T hr hs hT hy hstp fun _ _ _ _ e => by cases hkb.symm.trans e)]
    refine ⟨{ br := fun _ _ _ h => by
                cases h
                exact ⟨rfl, br⟩
              ctxAddr := fun _ h => by cases h
              pc := fun _ h => by cases h
              mv := fun _ h => by cases h
              gc := fun _ h => by cases h
              swf := fun _ h => by cases h }, fun ent => ?_⟩
    have view := br.hop.view
    rw [eA, eP] at view
    obtain ⟨_, _, _, htbl⟩ := S.tbl
    exact entryCsr_congr (fun _ _ => rfl) S.ret.fc view
      (off_slots r stack.2.1 (PlainStay.off_branch r.B r.frames r.pc S.thunk htbl S.shared hg (S.facts g hg) T F.entry
        hop he run stack.2.2.1 stack.1.2 r.keep hs tpc hi hy view).2) ent

/-- **`ExitFacts.runs`** at a plain step of a listed path that goes on. `here`: what holds at every running position up
to the step's end; `hopRun`: `HopMachOf`'s premise. -/
theorem runs_of (SS : SegStat P g) (hopRun : HopRun R g k k') :
    ∃ eC', StayRuns (P.X g) eC eC' pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) (push π i (p.choice i)) i σs
      (R.T.st k.1) (R.T.st k'.1) ∧
      (EntryCsr P abiReal eC ks (R.T.st k.1) → EntryCsr P abiReal eC' ks (R.T.st k'.1)) := by
  have F := S.fn g hg
  have T := F.table
  have run := r.branch S hg trav hop hI ⟨p, hp, hx⟩
  obtain ⟨eC', h1, h2⟩ : ∃ eC' : Nat → BitVec 64,
      (Collects (P.X g) c (push π i (p.choice i)) i → eC' = homeCsr P.arch P.prog (R.T.st k'.1)) ∧
        (¬ Collects (P.X g) c (push π i (p.choice i)) i → eC' = eC) := by
    by_cases h : Collects (P.X g) c (push π i (p.choice i)) i
    · exact ⟨_, fun _ => rfl, fun n => absurd h n⟩
    · exact ⟨_, fun n => absurd n h, fun _ => rfl⟩
  have event := fun {pi ci ar0 w0 tr} => event_run S r x86 hg G H B frame cs R0 epo init hop trav ep hI hp hx hk hl arm
    here stays stack h1 h2 (pi := pi) (ci := ci) (ar0 := ar0) (w0 := w0) (tr := tr)
  -- a silent step keeps the entry words
  have silent : ∀ {pi ci ar0 w0 tr}, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 tr →
      ∀ (hpc : pi.val < (P.X g).cert.cut.paths.val.length) (hs : ci.val < (P.X g).segs.val.length) {y psT lits y'},
      TgtAt (P.X g) pi ci ar0 w0 i y psT lits →
      Iter (P.X g).segs.val[ci.val] (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y y' →
      y'.2.2.2.2 = true → eC' = eC := by
    intro pi ci ar0 w0 tr hr hpc hs y psT lits y' hT hi hy'
    obtain ⟨stp, hstp, -⟩ := BeamcProofs.CertCheck.CutWalk.iter_silent_next hi hy'
    refine h2 (not_collects T hr hs hT (BeamcProofs.RouteB.Checker.Walk.iter_running hi) hstp fun _ _ _ _ e => ?_)
    rcases PlainStay.silent_kind hi hy' hstp with h | h | h <;> cases h.symm.trans e
  refine ⟨eC', ⟨fun pi ci ar0 w0 tr hr hpc hs y psT lits y' hT hi fa hy' Zn => ?_,
    fun pi ci ar0 w0 tr hr hpc hs y psT lits y' hT hi hy' => silent hr hpc hs hT hi hy',
    fun pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur ev1 ps' ar2 st2 cur2 hT hb hi hte fa2 nbar =>
      (event hr hpc hs hT hb hi hte fa2 nbar).1⟩, fun ent => ?_⟩
  · exact HopMachOf.stay_hop R0 S r hg SS trav ep hI hop ⟨p, hp, hx⟩ hopRun
      (p.choice i) pi ci ar0 w0 tr hr hpc hs y psT lits y' hT hi fa hy' Zn
  · -- the path itself is an accepted run
    obtain ⟨pi, ci, ar0, w0, tr, hr⟩ := EmptyWire.runAt_of (S.facts g hg) hp hx hl
    obtain ⟨hpc, hs, y, psT, lits, hT, hy, fa, vu, ⟨y', hi, hy', fa'⟩ | ⟨ar, st, cur, ev1, ps', ar2, st2, cur2, hi, hte,
      fa2⟩⟩ := walk_step hr
    · rw [silent hr hpc hs hT hi hy']
      obtain ⟨Zn, _, _, -, -, -, -, -, -, tpc⟩ := hI pi ci ar0 w0 tr hr.1 hr.2.1 hr.2.2.1
        (by have := hr.2.2.2.1; omega) (fun j hj => (hr.2.2.2.2 j (by omega)).trans (push_same j hj)) y psT lits hT fa
        vu hy
      obtain ⟨_, -, -, -, view⟩ := (HopMachOf.stay_hop R0 S r hg SS trav ep hI hop ⟨p, hp, hx⟩
        hopRun (p.choice i) pi ci ar0 w0 tr hr hpc hs y psT lits y' hT hi fa' hy'
        Zn).prem hy'
      obtain ⟨eA, eP, -⟩ := S.shared g hg
      rw [eA, eP] at view
      rcases id hop with ⟨-, hk0, -⟩ | ⟨he, -⟩
      · rw [hk0]
        exact ent
      obtain ⟨_, _, _, htbl⟩ := S.tbl
      exact entryCsr_congr (fun _ _ => rfl) S.ret.fc view
        (off_slots r stack.2.1 (PlainStay.off_silent r.B r.frames r.pc S.thunk htbl S.prod S.shared hg (S.facts g hg) T
          F.entry hop he run stack.2.2.1 stack.1.2 r.keep hs tpc hi hy'
          (fun cl => SilentOp.silent_op r.B r.Cut r.E r.frames r.pc S.thunk (S.facts g hg) T F.entry hop ep hI
            (fun j hj => push_same j hj) (fun _ => run) he pi ci ar0 w0 tr hr hpc hs y psT lits y' cl hT hi hy')
          (fun cl hc_cl hCl => by
            obtain ⟨ch0, hstep0⟩ : ∃ ch0, tr[i]? = some (y.2.2.1.step.val, ch0) := by
              rcases step_of_trace hT hr.2.2.1 hy with h' | h'
              · exact h'
              · have := (F.table.inv ci hs).lt hc_cl; have := (F.table.inv ci hs).cap; omega
            have hp' : InvPath (P.X g) c π i pi ci ar0 w0 tr :=
              ⟨hr.1, hr.2.1, hr.2.2.1, by have := hr.2.2.2.1; omega, fun j hj => (hr.2.2.2.2 j (by omega)).trans (push_same j hj)⟩
            obtain ⟨k0', e0'⟩ := k
            have hE' : e0' = E P R.T.st R.T.len k0' := by rw [← r.E]; exact he
            by_cases he0 : e0' = 0 ∨ R.Cut (k0', e0')
            · rcases (ep pi ci ar0 w0 tr hp' _ ch0 cl hstep0 hc_cl).1 he0 with h' | h' | ⟨-, hcut⟩ | ⟨-, hcut⟩ | h'
              · subst h'
                obtain ⟨ch0', hch0'⟩ := EmptyMoved.armRun_head hr.2.2.1.2.2
                have := congrArg Prod.fst (Option.some.inj (hch0'.symm.trans hstep0))
                obtain ⟨-, -, hj, -⟩ := hCl; omega
              · obtain ⟨-, -, hj, -⟩ := hCl; omega
              · rw [r.Cut] at hcut; have h1 : e0' + 1 = arr P R.T.st k0' := hcut.2
                have hle : arr P R.T.st k0' ≤ E P R.T.st R.T.len k0' := by unfold E; exact Nat.le_add_right _ _
                omega
              · rw [r.Cut] at hcut; have h1 : e0' + 2 = arr P R.T.st k0' := hcut.2
                have hle : arr P R.T.st k0' ≤ E P R.T.st R.T.len k0' := by unfold E; exact Nat.le_add_right _ _
                omega
              · obtain ⟨-, ⟨cond, l, hop'⟩, -⟩ := hCl; exact (h'.2.1.ne_jcc cond l hop').elim
            · push Not at he0
              exact ((ep pi ci ar0 w0 tr hp' _ ch0 cl hstep0 hc_cl).2.2.1 he0.1 he0.2).2.2 hCl)
          view).2) ent
    · have hb := hI pi ci ar0 w0 tr hr.1 hr.2.1 hr.2.2.1 (by have := hr.2.2.2.1; omega)
        (fun j hj => (hr.2.2.2.2 j (by omega)).trans (push_same j hj)) y psT lits hT fa vu hy
      exact (event hr hpc hs hT hb hi hte fa2 (BeamcProofs.CertCheck.CallMove.noBarrier_of_stay (S.facts g hg).paths
        hp hx (LeftEnd.src_plain (S.facts g hg) S.trace F.segs hp hl hk) hr hpc hs hT hi hte)).2 ent

end Step

end BeamcProofs.RouteB.Checker.StayRunsOf
