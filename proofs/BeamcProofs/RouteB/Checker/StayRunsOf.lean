import BeamcProofs.RouteB.Checker.BranchPremOf
import BeamcProofs.RouteB.Checker.GcBifRun
import BeamcProofs.RouteB.Checker.GcStubRun
import BeamcProofs.RouteB.Checker.HopMachOf
import BeamcProofs.RouteB.Checker.PlainLand
import BeamcProofs.RouteB.Checker.StaySmfBranch
import BeamcProofs.RouteB.Checker.DeriveFrame
import BeamcProofs.CertCheck.SmfStepDenote
import BeamcProofs.CertCheck.SmfCurSound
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
    EmptySel.empty_next S.facts S.prod.ops r.B r.Cut r.E r.abs (EmptyMoved.hnd_of S.prod (τ := EmptyWire.trajOf R))
      (EmptyMoved.htr_of S.prod r.frames r.pc (τ := EmptyWire.trajOf R)) hg (cutLabels_of (S.facts g hg) F.entry) stubB F.fwd trav hlt hI ep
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
    (next : ¬ InStub P R.T.st k'.1 ∧ (R.T.st k'.1).func = g ∧ ¬ Raising P R.T.st k'.1 ∧ ¬ InWindow P R.T.st k'.1 ∧
      ¬ InHandler P R.T.st k'.1)
    (hf : (R.T.st k.1).func = g) (fr : (R.T.st k'.1).frames = (R.T.st k.1).frames) : R.ATrav k0 (i + 1) k' := by
  have F := S.fn g hg
  obtain ⟨hlt, hin, -, nB⟩ := macro_at r hop he
  have run := r.branch S hg trav hop hI ⟨p, hp, hx⟩
  obtain ⟨n1, -⟩ := (EmptyWire.plain_next S.facts r.B r.Cut r.U r.E r.frames r.pc S.prod S.thunk r.abs
    (EmptyMoved.hnd_of S.prod (τ := EmptyWire.trajOf R)) (EmptyMoved.htr_of S.prod r.frames r.pc (τ := EmptyWire.trajOf R)) hg F.table
    (cutLabels_of (S.facts g hg) F.entry) F.room F.fwd (fun _ => r.noStub S trav hop) trav ep hI (F.grow i) hop hp hx
    (fun _ => arm) fun _ => ⟨run, next.1, next.2.1, by rw [fr], next.2.2.1, next.2.2.2.1, next.2.2.2.2,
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
    obtain ⟨cal, i', tr', -, h2, -, h4, -, -, h7, next, -, -, sat, op⟩ :=
      inline_row S r x86 hg hop hs hb sT hk he run st'
    have h2' : k'.1 = i' + 1 := by rw [h2]
    have hereI : RunHere P dep (movePc (R.T.st k.1) cl.pos.val) := by
      rw [← h4]
      exact here i' (by omega)
    have hfm_eq : (movePc (R.T.st k.1) cl.pos.val).func = g := by
      change (R.T.st k.1).func = g
      exact tpc.1.trans (S.shared g hg).2.2.2.2.2
    have frameIn : (movePc (R.T.st k.1) cl.pos.val).entered = true →
        ((movePc (R.T.st k.1) cl.pos.val).m.regs Arch.x86.spReg).toNat + (P.W g).mf.frame_size.val ≤
          (movePc (R.T.st k.1) cl.pos.val).stackTop.toNat := by
      intro hent
      have ht := hereI.frames.chain.top
      unfold BeamcProofs.RouteB.Checker.RunFrames.entrySlot at ht
      rw [hfm_eq, frame] at ht
      rcases hereI.up hent with hdep | hae
      · rw [hfm_eq] at hdep; rw [if_pos hdep] at ht; omega
      · exfalso
        obtain ⟨op', hop', hkind⟩ := BeamcProofs.RouteB.Checker.StoreRun.afterExit_op hae
        have hopP : P.prog.opAt (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc =
            some cl.op := by
          rw [hfm_eq]
          show P.prog.opAt g cl.pos.val = some cl.op
          simp [MachEv.Prog.opAt, (S.fn g hg).table.code, cl.atOp]
        rw [hopP] at hop'; cases hop'
        rcases st' with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
          rw [h] at hkind <;> rcases hkind with h1 | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;> cases h1
    have frameIn0 : (P.W g).mf.frame_size = 0#u32 →
        ((movePc (R.T.st k.1) cl.pos.val).m.regs Arch.x86.spReg).toNat + (P.W g).mf.frame_size.val ≤
          (movePc (R.T.st k.1) cl.pos.val).stackTop.toNat := by
      intro h0
      have ht := hereI.frames.chain.top
      unfold BeamcProofs.RouteB.Checker.RunFrames.entrySlot at ht
      rw [hfm_eq, frame, h0] at ht
      simp only [show (0#u32).val = 0 from rfl, ite_self, Nat.add_zero] at ht ⊢
      rw [h0]
      change _ + 0 ≤ _
      omega
    have low : (movePc (R.T.st k.1) cl.pos.val).stackLo.toNat ≤
        ((movePc (R.T.st k.1) cl.pos.val).m.regs Arch.x86.spReg).toNat := by
      have hfl := hereI.probe.floor
      have hen0 := hereI.probe.entry
      unfold BeamcProofs.RouteB.Checker.RunFrames.entrySlot at hen0
      rw [hfm_eq] at hen0
      have hfit0 := cs.probe.fits g
      by_cases hdep : dep g (movePc (R.T.st k.1) cl.pos.val).m.pc = true
      · rw [if_pos hdep] at hen0; omega
      · rw [if_neg hdep, Nat.add_zero] at hen0; omega
    obtain ⟨gc, mv⟩ := gcTgt_inline S r x86 hg G frame hop hr hpc hs hT hb hi hte fa2 sT hk R0 epo ha he run st' H.mf
      (fun i hi => ⟨hi, rfl⟩) frameIn frameIn0 low
    refine ⟨gc, mv, (pc_inline S r x86 hg hop hs hb sT hk he run st').1, fun stack ent => ?_⟩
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
  obtain ⟨i, q, hk, hin, hsi, off, st⟩ := o
  obtain ⟨site, top⟩ := top_of_stack stack kt hkt
  have h := r.slots i hin st (fun cal hcal => by rw [off] at hcal; cases hcal) kt.call site
    (by rw [hsi]; exact AheadStay.kept_move top)
  rw [hsi] at h
  rw [hk]
  exact h

private theorem maybe_advance_smf_idxInBlock
    {code : Std.U8} {is_branch_ev : Bool}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P}
    {st st' : certcheck_mach.MState}
    {smf smf' : certcheck_mach.path_check.SmfCur}
    {work work' : Std.U64}
    (hidx0 : BeamcProofs.CertCheck.SmfExecLoop.IdxInBlock f pc smf)
    (h : certcheck_mach.path_check.maybe_advance_smf code is_branch_ev ar f pc px ps st smf work =
      ok (st', smf', work')) :
    BeamcProofs.CertCheck.SmfExecLoop.IdxInBlock f pc smf' := by
  unfold certcheck_mach.path_check.maybe_advance_smf at h
  rw [ite_eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · rw [ite_eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · rw [ite_eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
      · have hr := Result.ok_injective h
        obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr; exact hidx0
      · rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
        rw [BeamcProofs.Ssa.bind_eq_ok] at h
        obtain ⟨⟨_, _, smf1, _⟩, hadv, h⟩ := h
        change (do
          let (i, i1, i2, b, v) ←
            certcheck_mach.path_check.maybe_advance_smf_loop smf1 _ 0#usize
          ok _) = ok _ at h
        rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨⟨i, i1, i2, b, v⟩, hlp, h⟩ := h
        have hr := Result.ok_injective h
        obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr
        unfold certcheck_mach.path_check.advance_smf_after_branch at hadv
        rw [BeamcProofs.Ssa.bind_eq_ok] at hadv
        obtain ⟨⟨_, _, bi, idx, dec, dn, env', _⟩, hloop, hadv⟩ := hadv
        have hr2 := Result.ok_injective hadv
        obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr2
        have hidx1 := BeamcProofs.RouteB.Checker.StaySmfBranch.advance_smf_after_branch_loop0_idxInBlock
          hidx0 hloop
        obtain ⟨rfl, rfl, rfl, rfl, -⟩ := BeamcProofs.CertCheck.SmfAt.maybe_advance_smf_loop_spec hlp
        exact hidx1
    · have hr := Result.ok_injective h
      obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr; exact hidx0
  · have hr := Result.ok_injective h
    obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr; exact hidx0

private theorem instr_isSome_of_instrExt
    {names : BeamcProofs.Opt.Extracted.CoreToFullSsa.ExtCtx}
    {f : BeamcCore.Opt.ssa.SsaFunction} {base : Nat}
    {entry : List BeamcCore.Opt.ssa.ValId}
    {ins : BeamcCore.Opt.ssa.SsaInstr}
    {link : BeamcProofs.Opt.Extracted.CoreToFullSsa.Link}
    {r : Option BeamcProofs.Spec.FullSsa.Edge}
    {b' : BeamcProofs.Spec.FullSsa.Block}
    (hce : BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge ins = none)
    (hno : match ins with | .Prim .. | .MakeCons .. | .RecvPeek .. | .RecvWait .. => False | _ => True)
    (hlow : BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt names f base entry ins link r = some b') :
    (BeamcProofs.Opt.Extracted.CoreToFullSsa.instr f base entry ins link).isSome = true := by
  unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt at hlow
  rw [hce] at hlow
  cases hi : BeamcProofs.Opt.Extracted.CoreToFullSsa.instr f base entry ins link with
  | none => rw [hi] at hlow; cases ins <;> simp_all
  | some _ => rfl

private theorem instrExt_eq_instr_of_no_call_no_raw
    {names : BeamcProofs.Opt.Extracted.CoreToFullSsa.ExtCtx}
    {f : BeamcCore.Opt.ssa.SsaFunction} {base : Nat}
    {entry : List BeamcCore.Opt.ssa.ValId}
    {ins : BeamcCore.Opt.ssa.SsaInstr}
    {link : BeamcProofs.Opt.Extracted.CoreToFullSsa.Link}
    {r : Option BeamcProofs.Spec.FullSsa.Edge}
    {b' : BeamcProofs.Spec.FullSsa.Block}
    (hce : BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge ins = none)
    (hrf : BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure ins = none)
    (hso : (BeamcProofs.Opt.Extracted.CoreToFullSsa.instr f base entry ins link).isSome)
    (hlow : BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt names f base entry ins link r = some b') :
    BeamcProofs.Opt.Extracted.CoreToFullSsa.instr f base entry ins link = some b' := by
  unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt at hlow
  rw [hce] at hlow
  cases hi : BeamcProofs.Opt.Extracted.CoreToFullSsa.instr f base entry ins link with
  | none => simp [hi] at hso
  | some row =>
    rw [hi] at hlow
    cases row with
    | prim body =>
      simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock, hrf,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive] at hlow
      exact congrArg some hlow
    | control c => simpa using hlow
    | ext e => simpa using hlow

private theorem absArena_wf_of_valKids {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    (hvk : BeamcProofs.CertCheck.Walk.ValKids ar) :
    (BeamcProofs.SsaSym.Ext.absArena ar).WF := by
  intro j o a b h
  simp only [BeamcProofs.SsaSym.Ext.absArena, List.getElem?_map] at h
  rcases h with h | h
  · cases hn : ar.nodes.val[j]? with
    | none => simp [hn] at h
    | some n =>
      rw [hn] at h; simp only [Option.map_some, Option.some.injEq] at h
      cases n <;> simp [BeamcProofs.SsaSym.Ext.absNode] at h
      rename_i o' a' b'
      split at h
      · rename_i h14
        simp only [BeamcProofs.SsaSym.Node.op.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have ⟨ha, hb, hb_ne, _⟩ := (hvk j o' a' b').1 hn
        exact ⟨hb (hb_ne h14), by
          by_cases hane : a' = ssa_sym.sym.NONE
          · left; subst hane; simp [ssa_sym.sym.NONE, BeamcProofs.SsaSym.NONE]; decide
          · right; exact ha hane⟩
      · rename_i hne14
        simp only [BeamcProofs.SsaSym.Node.op.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have ⟨ha, hb, _, ha_ne⟩ := (hvk j o' a' b').1 hn
        exact ⟨ha (ha_ne hne14), by
          by_cases hbne : b' = ssa_sym.sym.NONE
          · left; subst hbne; simp [ssa_sym.sym.NONE, BeamcProofs.SsaSym.NONE]; decide
          · right; exact hb hbne⟩
  · cases hn : ar.nodes.val[j]? with
    | none => simp [hn] at h
    | some n =>
      rw [hn] at h; simp only [Option.map_some, Option.some.injEq] at h
      cases n <;> simp [BeamcProofs.SsaSym.Ext.absNode] at h
      · split at h <;> cases h
      · rename_i o' a' b'
        obtain ⟨rfl, rfl, rfl⟩ := h
        have ⟨ha, hb, ha_ne⟩ := (hvk j o' a' b').2 hn
        exact ⟨ha ha_ne, by
          by_cases hbne : b' = ssa_sym.sym.NONE
          · left; subst hbne; simp [ssa_sym.sym.NONE, BeamcProofs.SsaSym.NONE]; decide
          · right; exact hb hbne⟩

private theorem walkRun_ev_prefix
    {s : opt_verify.seg.Segment} {ch : Slice Std.U32} {cfg : SmfCtx}
    {x0 : WState} {ps0 : certcheck_mach.path_check.P} {q0 : SmfState}
    (h0 : x0.2.2.2.2 = true)
    {N i : Nat} {z : WState} {psZ : certcheck_mach.path_check.P} {qZ : SmfState}
    (w : WalkRun s ch cfg x0 ps0 q0 N z psZ qZ) (hgood : BeamcProofs.RouteB.Checker.WalkStateAt.Good z)
    (hz_end : i + 1 = N → z.2.2.2.2 = false → ∃ stp e, z.2.2.2.1 = .End stp e)
    (hN : i < N)
    {y : WState} {psT ps' : certcheck_mach.path_check.P} {qY : SmfState}
    (wy : WalkRun s ch cfg x0 ps0 q0 i y psT qY) (hy : y.2.2.2.2 = true)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ev1 : certcheck_mach.Ev}
    (hne : ∀ stp e, ev1 ≠ .End stp e)
    (hi : Iter s ch y (ar, st, cur, ev1, false))
    (hte : certcheck_mach.path_check.tgt_event ar s st psT cur ev1 =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) :
    ar2.nodes.val <+: z.1.nodes.val := by
  induction w with
  | refl => omega
  | @iter n y1 z1 ps1 q1 hw1 hi1 ih =>
    have hy1 := BeamcProofs.RouteB.Checker.Walk.iter_running hi1
    have g1 := BeamcProofs.RouteB.Checker.WalkStateAt.iter_grow hi1 hgood
    rcases Nat.lt_or_ge i n with hlt | hge
    · exact (ih (fun hf => by rw [hy1] at hf; cases hf) (fun _ hf => by rw [hy1] at hf; cases hf) hlt).trans g1.1
    · obtain rfl : i = n := by omega
      obtain ⟨rfl, rfl, -⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 i _ _ _ _ _ _ wy hw1 hy hy1
      unfold Iter at hi hi1
      rw [hi] at hi1
      have heq := ControlFlow.cont.inj (Result.ok_injective hi1)
      subst heq
      obtain ⟨stp, e, he⟩ := hz_end rfl rfl
      exact absurd he (hne stp e)
  | @event n ar1 st1 cur1 ev2 ps1 q1 ar2' st2' st3' ps2' cur2' q2' hw1 ht1 hsmf1 ih =>
    have g2 : BeamcProofs.CertCheck.Walk.Grow (ar2', st2') (ar2', st3') := ⟨List.prefix_refl _, id⟩
    have g12 := BeamcProofs.CertCheck.Walk.grow_trans
      (BeamcProofs.CertCheck.CutWalk.tgt_event_grow
        (BeamcProofs.CertCheck.CutWalk.barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows) ht1) g2
    obtain ⟨k, y1, rfl, hw0, hi1⟩ := BeamcProofs.CertCheck.CutWalk.WalkRun.stopped_inv h0 hw1 rfl
    have hy1 := BeamcProofs.RouteB.Checker.Walk.iter_running hi1
    rcases Nat.lt_or_ge i k with hlt | hge
    · exact (ih (BeamcProofs.RouteB.Checker.WalkStateAt.good_of_event ht1)
        (fun h_eq _ => absurd (by omega) (by omega)) (by omega)).trans g12.1
    · obtain rfl : i = k := by omega
      obtain ⟨rfl, rfl, -⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 i _ _ _ _ _ _ wy hw0 hy hy1
      unfold Iter at hi hi1
      rw [hi] at hi1
      have heq := ControlFlow.cont.inj (Result.ok_injective hi1)
      have heq' : (ar, st, cur, ev1, false) = (ar1, st1, cur1, ev2, false) := heq
      cases heq'
      rw [hte] at ht1
      have ht_eq := Result.ok_injective ht1
      cases ht_eq
      exact List.prefix_refl _

open BeamcProofs.RouteB.Checker.ArenaFrame BeamcProofs.RouteB.Checker.JustifiesFrame
  BeamcProofs.RouteB.Checker.SrcFrame BeamcProofs.CertCheck.PathGrows in
private theorem tgt_ev_maxNodes {World : Type} {X : CutCtx World} {pi ci : Usize}
    (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length)
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {tr : List (Nat × Nat)} {i : Nat}
    {y : WState} {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ev1 : certcheck_mach.Ev}
    (hA : Accepted X pi ci ar0 w0) (ht : PathTrace X pi ci tr) (hi_lt : i < tr.length)
    (hT : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    (hne : ∀ stp e, ev1 ≠ .End stp e)
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, ev1, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev1 =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) :
    ar2.nodes.val.length ≤ 2 ^ 20 := by
  obtain ⟨hpc', hpx, arS0, psS0, wS0, fo, arE, psE, wE, hstart, hsrc, -, -, hE, -⟩ :=
    BeamcProofs.CertCheck.CutWalk.src_walk_of_acceptedL hA
  obtain ⟨_, _, hseg, w1, ar3, st0, stM, env, rd, lits1, ar4, br, bf, trs, sp, ar4s, st2s, ps0, ar5, st3, ps, cur0, tend, mem,
    ar6, st4, heap, st5, heap0, st0', st6, room, al, hsr, hal, hpr, htr, hsm, hbf, hsp, hasp, ⟨smf0, hsmf0, hloop⟩,
    -, hh1, -, -, -, e6, -⟩ := hstart
  subst e6
  obtain ⟨_, _, r⟩ := ht
  obtain ⟨n, stp, e, qE, -, hw⟩ := BeamcProofs.CertCheck.CutWalk.path_loop1_walk hloop
  have c0 : BeamcProofs.CertCheck.CutWalk.CurRun X.segs.val[ci.val]
      (alloc.vec.Vec.deref (X.cert.cut.paths.val[pi.val]).g_arms)
      { step := 0#u32, choice := 0#u32 } tr := by
    unfold BeamcProofs.CertCheck.CutWalk.CurRun
    simpa using r
  have hlen := BeamcProofs.RouteB.Checker.WalkStateAt.walk_length hw rfl c0
  have j0 := @gt_reg_get
  have g : Fr ar5 arS0 := by
    refine gt_apply (f := fun x => x.1) hh1 ?_
    clear * - j0
    kcrawl
  have h5 := endFacts_down (g.trans (gt_src_walk _ hsrc)) hE
  obtain ⟨x0, ps0, q0, qy, qy', h0, wy, hw'⟩ := BeamcProofs.CertCheck.RetWord.tgtAt_same hpc' hpx hseg hT
    ⟨hpc', hpx, hseg, w1, ar3, st0, stM, env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, smf0, qE, hsr, hal, hpr, htr, hsm, hbf, hsp, hasp, hsmf0, hw⟩
  have hpre : ar2.nodes.val <+: ar5.nodes.val :=
    walkRun_ev_prefix h0 hw' (fun _ k hk => by cases hk) (fun _ _ => ⟨stp, e, rfl⟩) (by omega) wy hy hne hi hte
  exact hpre.length_le.trans h5.2.2.2.2.2

private theorem smf_take_branch_arena_eq
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {st st' : certcheck_mach.MState}
    {smf smf' : certcheck_mach.path_check.SmfCur}
    {next_blk : Std.Usize} {next_args : Slice BeamcCore.Opt.ssa.ValId} {took : Bool}
    (h : certcheck_mach.path_check.smf_take_branch ar f pc st smf next_blk next_args =
      ok (took, ar', st', smf')) :
    ar' = ar := by
  unfold certcheck_mach.path_check.smf_take_branch at h
  rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
  dsimp only at h
  split at h
  · exact (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1.symm
  · rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
    rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
    split at h
    · exact (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1.symm
    · split at h
      · exact (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1.symm
      · rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
        split at h
        · exact (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1.symm
        · rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
          rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
          rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨⟨_, _⟩, -, h⟩ := h
          change (do
            let i7 ← smf.dec + 1#usize
            let i8 ← smf.bi + 1#usize
            let st1 ← certcheck_mach.path_check.src_must_facts_from ar f st next_blk _
            ok (true, ar, st1, _)) = ok _ at h
          rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
          rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
          rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
          exact (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1.symm

private theorem box_bool_if_small
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {t id : Std.U32} {boxed : Bool}
    (hs : ar.nodes.val.length ≤ 2 ^ 20)
    (h : ssa_sym.ssa.box_bool_if ar t boxed = ok (id, ar')) :
    ar'.nodes.val.length ≤ 2 ^ 20 := by
  unfold ssa_sym.ssa.box_bool_if at h
  split at h
  · exact BeamcProofs.CertCheck.ArenaOk.intern_small h hs
  · cases Result.ok_injective h; exact hs

private theorem list_small
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {xs : Slice Std.U32} {id : Std.U32}
    (hs : ar.nodes.val.length ≤ 2 ^ 20)
    (h : ssa_sym.ssa.list ar xs = ok (id, ar')) :
    ar'.nodes.val.length ≤ 2 ^ 20 := by
  unfold ssa_sym.ssa.list ssa_sym.ssa.list_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : BeamcCore.Opt.ssa_sym.sym.Arena × Std.U32 × Std.Usize) =>
      ssa_sym.ssa.list_loop.body xs x.1 x.2.1 x.2.2)
    (fun x => x.1.nodes.val.length ≤ 2 ^ 20)
    (fun r => r.2.nodes.val.length ≤ 2 ^ 20)
    ?_ ?_ (ar, ssa_sym.sym.NONE, Slice.len xs) (id, ar') hs h
  · rintro ⟨a1, acc1, i1⟩ ⟨a2, acc2, i2⟩ ha step
    unfold ssa_sym.ssa.list_loop.body at step
    split at step
    · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨⟨_, a'⟩, hin, step⟩ := step
      obtain ⟨rfl, -, -⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      exact BeamcProofs.CertCheck.ArenaOk.intern_small hin ha
    · nomatch Result.ok_injective step
  · rintro ⟨a1, acc1, i1⟩ r ha step
    unfold ssa_sym.ssa.list_loop.body at step
    split at step
    · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨⟨_, _⟩, -, step⟩ := step
      nomatch Result.ok_injective step
    · cases ControlFlow.done.inj (Result.ok_injective step); exact ha

private theorem intern_then_small
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {n : BeamcCore.Opt.ssa_sym.sym.Node}
    {k : Std.U32 × BeamcCore.Opt.ssa_sym.sym.Arena → Result (BeamcCore.Opt.ssa_sym.ssa.InstrSym × BeamcCore.Opt.ssa_sym.sym.Arena)}
    {r : BeamcCore.Opt.ssa_sym.ssa.InstrSym}
    (hs : ar.nodes.val.length ≤ 2 ^ 20)
    (hk : ∀ id a1, a1.nodes.val.length ≤ 2 ^ 20 → k (id, a1) = ok (r, ar') → ar'.nodes.val.length ≤ 2 ^ 20)
    (h : Std.bind (ssa_sym.sym.Arena.intern ar n) k = ok (r, ar')) :
    ar'.nodes.val.length ≤ 2 ^ 20 := by
  obtain ⟨⟨id, a1⟩, h1, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  exact hk id a1 (BeamcProofs.CertCheck.ArenaOk.intern_small h1 hs) h2

private theorem box_bool_if_then_small
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {t : Std.U32} {boxed : Bool}
    {k : Std.U32 × BeamcCore.Opt.ssa_sym.sym.Arena → Result (BeamcCore.Opt.ssa_sym.ssa.InstrSym × BeamcCore.Opt.ssa_sym.sym.Arena)}
    {r : BeamcCore.Opt.ssa_sym.ssa.InstrSym}
    (hs : ar.nodes.val.length ≤ 2 ^ 20)
    (hk : ∀ id a1, a1.nodes.val.length ≤ 2 ^ 20 → k (id, a1) = ok (r, ar') → ar'.nodes.val.length ≤ 2 ^ 20)
    (h : Std.bind (ssa_sym.ssa.box_bool_if ar t boxed) k = ok (r, ar')) :
    ar'.nodes.val.length ≤ 2 ^ 20 := by
  obtain ⟨⟨id, a1⟩, h1, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  exact hk id a1 (box_bool_if_small hs h1) h2

private theorem list_then_small
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {xs : Slice Std.U32}
    {k : Std.U32 × BeamcCore.Opt.ssa_sym.sym.Arena → Result (BeamcCore.Opt.ssa_sym.ssa.InstrSym × BeamcCore.Opt.ssa_sym.sym.Arena)}
    {r : BeamcCore.Opt.ssa_sym.ssa.InstrSym}
    (hs : ar.nodes.val.length ≤ 2 ^ 20)
    (hk : ∀ id a1, a1.nodes.val.length ≤ 2 ^ 20 → k (id, a1) = ok (r, ar') → ar'.nodes.val.length ≤ 2 ^ 20)
    (h : Std.bind (ssa_sym.ssa.list ar xs) k = ok (r, ar')) :
    ar'.nodes.val.length ≤ 2 ^ 20 := by
  obtain ⟨⟨id, a1⟩, h1, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  exact hk id a1 (list_small hs h1) h2

private theorem pure_then_small
    {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {dst : BeamcCore.Opt.ssa.ValId} {n : Std.U32}
    {k : BeamcCore.Opt.ssa_sym.ssa.InstrSym → Result (BeamcCore.Opt.ssa_sym.ssa.InstrSym × BeamcCore.Opt.ssa_sym.sym.Arena)}
    {r : BeamcCore.Opt.ssa_sym.ssa.InstrSym}
    (hk : ∀ sym, k sym = ok (r, ar') → ar'.nodes.val.length ≤ 2 ^ 20)
    (h : Std.bind (ssa_sym.ssa.pure dst n) k = ok (r, ar')) :
    ar'.nodes.val.length ≤ 2 ^ 20 := by
  obtain ⟨sym, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  exact hk sym h

private theorem other_then_small
    {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {k : BeamcCore.Opt.ssa_sym.ssa.Kind}
    {cont : BeamcCore.Opt.ssa_sym.ssa.InstrSym → Result (BeamcCore.Opt.ssa_sym.ssa.InstrSym × BeamcCore.Opt.ssa_sym.sym.Arena)}
    {r : BeamcCore.Opt.ssa_sym.ssa.InstrSym}
    (hk : ∀ sym, cont sym = ok (r, ar') → ar'.nodes.val.length ≤ 2 ^ 20)
    (h : Std.bind (ssa_sym.ssa.other k) cont = ok (r, ar')) :
    ar'.nodes.val.length ≤ 2 ^ 20 := by
  obtain ⟨sym, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  exact hk sym h

private theorem vteq_then_small
    {a b : BeamcCore.Opt.ssa.ValType}
    {k : Bool → Result (BeamcCore.Opt.ssa_sym.ssa.InstrSym × BeamcCore.Opt.ssa_sym.sym.Arena)}
    {r : BeamcCore.Opt.ssa_sym.ssa.InstrSym} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (hk : ∀ x, k x = ok (r, ar') → ar'.nodes.val.length ≤ 2 ^ 20)
    (h : Std.bind (ssa.ValType.Insts.CoreCmpPartialEqValType.eq a b) k = ok (r, ar')) :
    ar'.nodes.val.length ≤ 2 ^ 20 := by
  obtain ⟨x, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  exact hk x h

private theorem arg_then_small
    {args : Slice Std.U32} {i : Std.Usize}
    {k : Std.U32 → Result (BeamcCore.Opt.ssa_sym.ssa.InstrSym × BeamcCore.Opt.ssa_sym.sym.Arena)}
    {r : BeamcCore.Opt.ssa_sym.ssa.InstrSym} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (hk : ∀ x, k x = ok (r, ar') → ar'.nodes.val.length ≤ 2 ^ 20)
    (h : Std.bind (ssa_sym.ssa.arg args i) k = ok (r, ar')) :
    ar'.nodes.val.length ≤ 2 ^ 20 := by
  obtain ⟨x, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  exact hk x h

private theorem lift_then_small
    {α : Type} {x : α}
    {k : α → Result (BeamcCore.Opt.ssa_sym.ssa.InstrSym × BeamcCore.Opt.ssa_sym.sym.Arena)}
    {r : BeamcCore.Opt.ssa_sym.ssa.InstrSym} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (hk : ∀ a, k a = ok (r, ar') → ar'.nodes.val.length ≤ 2 ^ 20)
    (h : Std.bind (lift x : Result α) k = ok (r, ar')) :
    ar'.nodes.val.length ≤ 2 ^ 20 := by
  obtain ⟨a, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  exact hk a h

set_option maxHeartbeats 1600000 in
private theorem ssa_instr_sym_small
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ins : BeamcCore.Opt.ssa.SsaInstr} {args : Slice Std.U32}
    {r : BeamcCore.Opt.ssa_sym.ssa.InstrSym}
    (hs : ar.nodes.val.length ≤ 2 ^ 20)
    (h : ssa_sym.ssa.instr_sym ar f ins args = ok (r, ar')) :
    ar'.nodes.val.length ≤ 2 ^ 20 := by
  cases ins with
  | Prim dsts op pargs fail1 =>
    cases op <;>
      (unfold ssa_sym.ssa.instr_sym at h; dsimp only at h;
        repeat (first
          | exact hs
          | (have he := (Prod.mk.inj (Result.ok_injective h)).2; subst he; exact hs)
          | (apply intern_then_small hs _ h; intro _ _ hs h)
          | (apply box_bool_if_then_small hs _ h; intro _ _ hs h)
          | (apply list_then_small hs _ h; intro _ _ hs h)
          | (apply pure_then_small _ h; intro _ h)
          | (apply other_then_small _ h; intro _ h)
          | (apply vteq_then_small _ h; intro _ h)
          | (apply arg_then_small _ h; intro _ h)
          | (apply lift_then_small _ h; intro _ h)
          | (rw [BeamcProofs.Ssa.bind_eq_ok] at h; rcases h with ⟨_, -, h⟩)
          | (split at h)))
  | _ =>
    unfold ssa_sym.ssa.instr_sym at h; dsimp only at h
    repeat (first
      | exact hs
      | (have he := (Prod.mk.inj (Result.ok_injective h)).2; subst he; exact hs)
      | (apply intern_then_small hs _ h; intro _ _ hs h)
      | (apply box_bool_if_then_small hs _ h; intro _ _ hs h)
      | (apply list_then_small hs _ h; intro _ _ hs h)
      | (apply pure_then_small _ h; intro _ h)
      | (apply other_then_small _ h; intro _ h)
      | (apply vteq_then_small _ h; intro _ h)
      | (apply arg_then_small _ h; intro _ h)
      | (apply lift_then_small _ h; intro _ h)
      | (rw [BeamcProofs.Ssa.bind_eq_ok] at h; rcases h with ⟨_, -, h⟩)
      | (split at h))

private theorem ssa_instr_sym_ext_small
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ins : BeamcCore.Opt.ssa.SsaInstr} {args : Slice Std.U32}
    {r : BeamcCore.Opt.ssa_sym.ssa.InstrSym}
    (hs : ar.nodes.val.length ≤ 2 ^ 20)
    (h : ssa_sym.ssa.instr_sym_ext ar f ins args = ok (r, ar')) :
    ar'.nodes.val.length ≤ 2 ^ 20 := by
  cases ins with
  | Prim dsts op pargs fail1 =>
    cases op <;>
      (unfold ssa_sym.ssa.instr_sym_ext at h; dsimp only at h;
        repeat (first
          | exact ssa_instr_sym_small hs h
          | (have he := (Prod.mk.inj (Result.ok_injective h)).2; subst he; exact hs)
          | (apply intern_then_small hs _ h; intro _ _ hs h)
          | (apply pure_then_small _ h; intro _ h)
          | (apply other_then_small _ h; intro _ h)
          | (rw [BeamcProofs.Ssa.bind_eq_ok] at h; rcases h with ⟨_, -, h⟩)
          | (split at h)))
  | _ =>
    unfold ssa_sym.ssa.instr_sym_ext at h; dsimp only at h
    exact ssa_instr_sym_small hs h

private theorem instr_sym_small
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ins : BeamcCore.Opt.ssa.SsaInstr} {args : Slice Std.U32}
    {r : BeamcCore.Opt.ssa_sym.ssa.InstrSym}
    (hs : ar.nodes.val.length ≤ 2 ^ 20)
    (h : certcheck_mach.path_check.instr_sym ar f ins args = ok (r, ar')) :
    ar'.nodes.val.length ≤ 2 ^ 20 := by
  cases ins with
  | CallBif d m fn xs o =>
    cases o with
    | none =>
      unfold certcheck_mach.path_check.instr_sym at h; simp only [Std.bind_ok] at h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases (Prod.mk.inj (Result.ok_injective h)).2; exact hs
    | some e =>
      unfold certcheck_mach.path_check.instr_sym at h; simp only [Std.bind_ok] at h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases (Prod.mk.inj (Result.ok_injective h)).2; exact hs
  | CallApply d m fn xs o =>
    cases o with
    | none =>
      unfold certcheck_mach.path_check.instr_sym at h; simp only [Std.bind_ok] at h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases (Prod.mk.inj (Result.ok_injective h)).2; exact hs
    | some e =>
      rw [BeamcProofs.SsaSym.Ext.wrap_ext _ (by intros; simp) (by intros; simp) (by intros; simp)
        (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)] at h
      exact ssa_instr_sym_ext_small hs h
  | CallFun d fn xs o =>
    cases o with
    | none =>
      unfold certcheck_mach.path_check.instr_sym at h; simp only [Std.bind_ok] at h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases (Prod.mk.inj (Result.ok_injective h)).2; exact hs
    | some e =>
      rw [BeamcProofs.SsaSym.Ext.wrap_ext _ (by intros; simp) (by intros; simp) (by intros; simp)
        (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)] at h
      exact ssa_instr_sym_ext_small hs h
  | Send d a b c =>
    unfold certcheck_mach.path_check.instr_sym at h; simp only [Std.bind_ok] at h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases (Prod.mk.inj (Result.ok_injective h)).2; exact hs
  | MakeFun d i fr =>
    unfold certcheck_mach.path_check.instr_sym at h; simp only [Std.bind_ok] at h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases (Prod.mk.inj (Result.ok_injective h)).2; exact hs
  | Prim d o a fl =>
    rcases BeamcProofs.SsaSym.Ext.wrap_ext_prim h with ⟨-, -, rfl, -⟩ | h
    · exact hs
    · exact ssa_instr_sym_ext_small hs h
  | CallDirect d fn xs o =>
    cases o with
    | none =>
      rw [BeamcProofs.SsaSym.Ext.wrap_ext _ (by intros; simp) (by intros; simp) (by intros; simp)
        (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)] at h
      exact ssa_instr_sym_ext_small hs h
    | some e =>
      unfold certcheck_mach.path_check.instr_sym at h
      simp only [Std.bind_ok, bind_ok] at h
      change (if alloc.vec.Vec.len d = 1#usize then _ else ssa_sym.ssa.instr_sym_ext _ _ _ _) = _ at h
      split at h
      · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases (Prod.mk.inj (Result.ok_injective h)).2; exact hs
      · exact ssa_instr_sym_ext_small hs h
  | _ =>
    rw [BeamcProofs.SsaSym.Ext.wrap_ext _ (by intros; simp) (by intros; simp) (by intros; simp)
      (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)] at h
    exact ssa_instr_sym_ext_small hs h

private theorem walkRun_idxInBlock
    {s : opt_verify.seg.Segment} {choices : Slice Std.U32} {cfg : SmfCtx}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    {q0 : SmfState} {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps : certcheck_mach.path_check.P} {q : SmfState}
    (hidx0 : BeamcProofs.CertCheck.SmfExecLoop.IdxInBlock cfg.f cfg.pc q0.1)
    (hw : WalkRun s choices cfg x0 ps0 q0 n y ps q) :
    BeamcProofs.CertCheck.SmfExecLoop.IdxInBlock cfg.f cfg.pc q.1 := by
  induction hw with
  | refl => exact hidx0
  | iter _ _ ih => exact ih
  | event _ _ hsmf ih =>
    obtain ⟨_, _, -, -, hmay⟩ := hsmf
    exact maybe_advance_smf_idxInBlock ih hmay

private theorem write_defs_oob
    {v : alloc.vec.Vec Std.U32} {defs : alloc.vec.Vec (BeamcCore.Opt.ssa.ValId × Std.U32)}
    {dst : BeamcCore.Opt.ssa.ValId} {node : Std.U32} {env' : alloc.vec.Vec Std.U32}
    (hdefs : defs.val = [(dst, node)])
    (hoob : v.val.length ≤ dst.val)
    (h : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1 v defs 0#usize = ok env') :
    env' = v := by
  unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1.body defs x.1 x.2)
    (fun x => x.1 = v)
    (fun r => r = v)
    ?_ ?_ (v, 0#usize) env' rfl h
  · rintro ⟨v1, i1⟩ ⟨v2, i2⟩ hinv step
    subst hinv
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1.body at step
    dsimp only at step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
    · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨⟨d, nd⟩, hd_idx, step⟩ := step
      have ⟨hd_lt, hd_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hd_idx
      have hdeq : d = dst := by
        have hlen : defs.val.length = 1 := by simp [hdefs]
        have hi0 : i1.val = 0 := by omega
        simp [hi0, hdefs] at hd_eq
        exact hd_eq.1
      change (do
        let i1_1 ← lift (UScalar.cast UScalarTy.Usize d)
        let v2 ←
          if i1_1 < v1.len then do
            let i3 ← lift (UScalar.cast UScalarTy.Usize d)
            let (_, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) v1 i3
            ok (index_mut_back nd)
          else ok v1
        let i2 ← i1 + 1#usize
        ok (ControlFlow.cont (v2, i2))) = ok (ControlFlow.cont (v2, i2)) at step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨i1u, hi1u, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨v1', hv1', step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨i2', -, step⟩ := step
      have hr := ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
      have hi1u_val : i1u.val = dst.val := by
        rw [hdeq] at hi1u
        have := Result.ok_injective hi1u
        rw [← this]
        exact BeamcProofs.CertCheck.ArenaFactsOk.cast_u32_usize dst
      rw [ite_eq_iff] at hv1'; rcases hv1' with ⟨hlt, -⟩ | ⟨-, hv1'⟩
      · have hlt' : i1u.val < v1.val.length := by simpa [alloc.vec.Vec.len] using hlt
        dsimp only at hoob
        omega
      · exact (Result.ok_injective hv1').symm
    · nomatch Result.ok_injective step
  · rintro ⟨v1, i1⟩ r hinv step
    subst hinv
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1.body at step
    dsimp only at step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
    · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨⟨d, nd⟩, -, step⟩ := step
      change (do
        let i1_1 ← lift (UScalar.cast UScalarTy.Usize d)
        let v2 ←
          if i1_1 < v1.len then do
            let i3 ← lift (UScalar.cast UScalarTy.Usize d)
            let (_, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) v1 i3
            ok (index_mut_back nd)
          else ok v1
        let i2 ← i1 + 1#usize
        ok (ControlFlow.cont (v2, i2))) = ok (ControlFlow.done r) at step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · exact (ControlFlow.done.inj (Result.ok_injective step)).symm

private theorem recipe_pure_info
    {ar ar' : BeamcProofs.SsaSym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {base : Nat} {ins : BeamcCore.Opt.ssa.SsaInstr} {syms : List Nat}
    {isym : BeamcCore.Opt.ssa_sym.ssa.InstrSym}
    (rel : BeamcProofs.SsaSym.Ext.InstrSymR ar f ins syms ar'
      (BeamcProofs.SsaSym.Ext.absInstrSym isym))
    (hk : isym.kind = BeamcCore.Opt.ssa_sym.ssa.Kind.Pure) :
    (∃ dst node, isym.defs.val = [(dst, node)]) ∧
    BeamcProofs.SsaSym.Ext.NoCaughtEdge f base ins ∧
    ((∀ d a x, ins ≠ .Prim d .ReRaise a x) ∧
      (∀ d a x, ins ≠ .Prim d .GetException a x) ∧
      ∀ d u segs a x, ins ≠ .Prim d (.BsCreateBin u segs) a x) := by
  have RR := rel.2.resolve_left (by simp [BeamcProofs.SsaSym.Ext.absInstrSym,
    BeamcProofs.SsaSym.Ext.absKind, hk])
  cases hrc : BeamcProofs.SsaSym.Ext.recipe f ins syms <;> rw [hrc] at RR <;>
    simp only [BeamcProofs.SsaSym.Ext.RecipeR] at RR
  case pure d t =>
    obtain ⟨i, -, he⟩ := RR
    have hd : isym.defs.val.map (fun p => (p.1, p.2.val)) = [(d, i)] := by
      have := congrArg BeamcProofs.SsaSym.InstrSym.defs he
      simpa [BeamcProofs.SsaSym.Ext.absInstrSym] using this
    cases hdv : isym.defs.val with
    | nil => simp [hdv] at hd
    | cons p ps =>
      cases ps with
      | cons _ _ => simp [hdv] at hd
      | nil =>
        have h1 : p.1 = d := by simp [hdv] at hd; exact hd.1
        refine ⟨⟨p.1, p.2, rfl⟩, ?_, ?_⟩
        · unfold BeamcProofs.SsaSym.Ext.NoCaughtEdge
          cases ins with
          | Prim dsts op pargs fl =>
            cases fl
            · simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure]
            · cases op with
              | FloatUnbox =>
                simp only [BeamcProofs.SsaSym.Ext.recipe, BeamcProofs.SsaSym.Ext.extRecipe] at hrc
                split at hrc <;> (try split at hrc) <;> simp at hrc
              | _ =>
                simp [BeamcProofs.SsaSym.Ext.recipe, BeamcProofs.SsaSym.Ext.extRecipe,
                  BeamcProofs.SsaSym.Ext.baseRecipe] at hrc
                all_goals (try (split at hrc <;> simp at hrc))
                all_goals (try (split at hrc <;> simp at hrc))
          | Add _ _ _ fl | Sub _ _ _ fl | Mul _ _ _ fl | CallDirect _ _ _ fl
          | CallBif _ _ _ _ fl | CallApply _ _ _ _ fl | CallFun _ _ _ fl | RecvWait _ fl =>
            cases fl
            · simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure]
            · simp [BeamcProofs.SsaSym.Ext.recipe, BeamcProofs.SsaSym.Ext.extRecipe,
                BeamcProofs.SsaSym.Ext.baseRecipe] at hrc
              all_goals (try (split at hrc <;> simp at hrc))
              all_goals (try (exact absurd hrc (by cases h : BeamcProofs.SsaSym.Ext.extRecipe f _ syms <;> simp [h])))
          | UnboxI64 _ _ _ | IntDiv _ _ _ _ | IntRem _ _ _ _ =>
            simp [BeamcProofs.SsaSym.Ext.recipe, BeamcProofs.SsaSym.Ext.extRecipe,
              BeamcProofs.SsaSym.Ext.baseRecipe] at hrc
            all_goals (try (split at hrc <;> simp at hrc))
          | _ => simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure]
        · refine ⟨?_, ?_, ?_⟩
          · intro _ _ _ heq; subst heq
            simp [BeamcProofs.SsaSym.Ext.recipe] at hrc
            split at hrc <;> simp at hrc
          · intro _ _ _ heq; subst heq
            simp [BeamcProofs.SsaSym.Ext.recipe] at hrc
            split at hrc <;> simp at hrc
          · intro _ _ _ _ _ heq; subst heq
            simp [BeamcProofs.SsaSym.Ext.recipe] at hrc
            split at hrc <;> simp at hrc
  all_goals
    exfalso
    have hkd : (BeamcProofs.SsaSym.Ext.absInstrSym isym).kind = .pure := by
      simp [BeamcProofs.SsaSym.Ext.absInstrSym, BeamcProofs.SsaSym.Ext.absKind, hk]
    first
    | (rcases RR with ⟨_, _, _, _, _, he⟩; rw [he] at hkd; cases hkd)
    | (rcases RR with ⟨_, _, _, _, _, he⟩; rw [← he] at hkd; cases hkd)
    | (rcases RR with ⟨_, he⟩; rw [he] at hkd; cases hkd)
    | (rcases RR with ⟨_, he⟩; rw [← he] at hkd; cases hkd)
    | (exact RR.2 (by rw [hkd]; decide))

private theorem argsDenote_of_read_uses_sym
    {entry : List BeamcCore.Opt.ssa.ValId} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {E : BeamcProofs.SsaSym.Env} {sm : certcheck_mach.path_check.SmfCur}
    {regs : BeamcProofs.Spec.FullMachine.RegFile} {ins : BeamcCore.Opt.ssa.SsaInstr}
    {uses : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {args : alloc.vec.Vec Std.U32}
    (hagree : BeamcProofs.CertCheck.SmfExecAdvance.EnvDenoteSmf f entry ar E sm.env.val regs)
    (hnotraw : ∀ u ∈ BeamcProofs.SsaSym.Ext.symOperands ins, ¬ BeamcProofs.SsaSym.Ext.RawId f u)
    (huses : ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId) = ok uses)
    (hread : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop0
      sm.env uses (alloc.vec.Vec.new Std.U32) false 0#usize = ok (args, false)) :
    BeamcProofs.SsaSym.ArgsDenote (BeamcProofs.SsaSym.Ext.absArena ar) E entry regs
      (BeamcProofs.SsaSym.Ext.symOperands ins) (args.val.map (·.val)) ∧
    (∀ x ∈ args.val.map (·.val), x < (BeamcProofs.SsaSym.Ext.absArena ar).length) ∧
    (BeamcProofs.SsaSym.Ext.symOperands ins).length = (args.val.map (·.val)).length := by
  have ⟨hlen, hspec⟩ := BeamcProofs.CertCheck.SmfLoopSpecs.read_uses_spec
    (by simp [alloc.vec.Vec.new]) (fun _ _ h => by simp [alloc.vec.Vec.new] at h) hread
  have huses_eq : uses.val = BeamcProofs.SsaSym.Ext.symOperands ins :=
    BeamcProofs.SsaSym.Ext.cc_uses_eq huses
  refine ⟨List.forall₂_iff_get.mpr ⟨by rw [List.length_map, hlen, huses_eq], fun k hk1 hk2 => ?_⟩,
    ?_, by rw [List.length_map, hlen, huses_eq]⟩
  · have hk_args : k < args.val.length := by simpa [List.length_map] using hk2
    have hk_uses : k < uses.val.length := by rw [huses_eq]; exact hk1
    obtain ⟨hne, u, hu, henv⟩ := hspec k args.val[k] (List.getElem?_eq_getElem hk_args)
    have hu_eq : u = (BeamcProofs.SsaSym.Ext.symOperands ins)[k]'hk1 := by
      have := List.getElem?_eq_some_iff.mp hu
      have h1 : uses.val[k]'hk_uses = u := this.2
      simp only [huses_eq] at h1
      exact h1.symm
    subst hu_eq
    obtain ⟨_, hd⟩ := hagree ((BeamcProofs.SsaSym.Ext.symOperands ins)[k]'hk1) args.val[k] henv hne
    have hnr := hnotraw _ (List.getElem_mem hk1)
    simpa using hd hnr
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
    obtain ⟨hne, u, -, henv⟩ := hspec k args.val[k] (List.getElem?_eq_getElem hk)
    have ⟨hlt, _⟩ := hagree u args.val[k] henv hne
    simpa [BeamcProofs.SsaSym.Ext.absArena] using hlt

private theorem smf_pure_leaf
    {World : Type} {runtime : BeamcProofs.Spec.Runtime World}
    {p : BeamcProofs.Spec.FullSsa.Program} {m : Nat}
    {names : BeamcProofs.Opt.Extracted.CoreToFullSsa.ExtCtx}
    {f : BeamcCore.Opt.ssa.SsaFunction} {base : Nat} {entry : List BeamcCore.Opt.ssa.ValId}
    {link : BeamcProofs.Opt.Extracted.CoreToFullSsa.Link}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {E : BeamcProofs.SsaSym.Env}
    {a a' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {sm : certcheck_mach.path_check.SmfCur}
    {blk : Std.U32} {b : BeamcCore.Opt.ssa.SsaBlock} {ins : BeamcCore.Opt.ssa.SsaInstr}
    {uses : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {args : alloc.vec.Vec Std.U32}
    {isym : BeamcCore.Opt.ssa_sym.ssa.InstrSym} {env' : alloc.vec.Vec Std.U32} {idx' : Std.Usize}
    (hpre : a.nodes.val <+: a'.nodes.val)
    (ha_small : a.nodes.val.length ≤ 2 ^ 20)
    (hwf : (BeamcProofs.SsaSym.Ext.absArena a).WF)
    (hinv : BeamcProofs.CertCheck.SmfExecAdvance.SmfDenoteAt runtime p m f base entry pc E a sm)
    (hdn : sm.done = false)
    (hblk : pc.f_blocks.val[sm.bi.val]? = some blk)
    (hb : f.blocks.val[blk.val]? = some b)
    (hins : b.instrs.val[sm.idx.val]? = some ins)
    (huses : ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId) = ok uses)
    (hread : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop0
      sm.env uses (alloc.vec.Vec.new Std.U32) false 0#usize = ok (args, false))
    (hisym : certcheck_mach.path_check.instr_sym a f ins (alloc.vec.Vec.deref args) = ok (isym, a'))
    (hnoOvf : a'.overflow = false)
    (hkind : isym.kind = BeamcCore.Opt.ssa_sym.ssa.Kind.Pure)
    (hwrite : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1
      sm.env isym.defs 0#usize = ok env')
    (hidx : idx'.val = sm.idx.val + 1)
    (hlit : E.literal = link.literal)
    (hnames : E.names = names.names)
    (hraw_f : BeamcProofs.SsaSym.Ext.RawFlow f)
    (hrows : ∀ b0, b0 < f.blocks.val.length →
      BeamcProofs.SsaSym.Ext.RowsAt names p m f base entry link b0) :
    BeamcProofs.CertCheck.SmfExecAdvance.SmfDenoteAt runtime p m f base entry pc E a'
      { sm with idx := idx', env := env' } ∧
    a'.nodes.val.length ≤ 2 ^ 20 ∧ (BeamcProofs.SsaSym.Ext.absArena a').WF := by
  have ha'_small : a'.nodes.val.length ≤ 2 ^ 20 := instr_sym_small ha_small hisym
  have hbound : (BeamcProofs.SsaSym.Ext.absArena a').length < BeamcProofs.SsaSym.NONE := by
    simp [BeamcProofs.SsaSym.Ext.absArena, BeamcProofs.SsaSym.NONE]; omega
  have hroom : (BeamcProofs.SsaSym.Ext.absArena a).length + 4 < BeamcProofs.SsaSym.NONE := by
    simp [BeamcProofs.SsaSym.Ext.absArena, BeamcProofs.SsaSym.NONE]; omega
  have hreal := BeamcProofs.SsaSym.Ext.instr_sym_realizes hisym hnoOvf hbound
  obtain ⟨⟨dst, node, hdefs⟩, hnc, hnp⟩ := recipe_pure_info (base := base) hreal hkind
  obtain ⟨blk1, b1, σ, hb1, hb2, hm, hpc, hsafe, hagree⟩ := hinv.atDone hdn
  have hblk_eq : blk1 = blk := Option.some.inj (hb1.symm.trans hblk)
  subst blk1
  have hb_eq : b1 = b := Option.some.inj (hb2.symm.trans hb)
  subst b1
  have hnotraw : ∀ u ∈ BeamcProofs.SsaSym.Ext.symOperands ins, ¬ BeamcProofs.SsaSym.Ext.RawId f u := by
    refine hraw_f.row b (List.mem_of_getElem? hb) ins (List.mem_of_getElem? hins) ?_
    rintro d a_rr x rfl
    unfold BeamcProofs.SsaSym.Ext.InstrSymR at hreal
    rw [show BeamcProofs.SsaSym.Ext.recipe f (.Prim d .ReRaise a_rr x) ((alloc.vec.Vec.deref args).val.map (·.val)) =
      (if x.isNone && decide (d.val.length = 0) then .effect d.val else .unsupported) from rfl] at hreal
    split at hreal <;> simp [BeamcProofs.SsaSym.Ext.absInstrSym, BeamcProofs.SsaSym.Ext.absKind,
      BeamcProofs.SsaSym.Ext.RecipeR, hkind] at hreal
  obtain ⟨hop, hin, hlen_syms⟩ := argsDenote_of_read_uses_sym hagree hnotraw huses hread
  have hwf' : (BeamcProofs.SsaSym.Ext.absArena a').WF :=
    BeamcProofs.SsaSym.Ext.realized_wf_of hreal hwf (by simpa using hlen_syms) (by simpa using hin)
      (by simp [BeamcProofs.SsaSym.Ext.absInstrSym, BeamcProofs.SsaSym.Ext.absKind, hkind])
  have hblt : blk.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb).1
  obtain ⟨blkR, rws, hbR, hbe, hcodeR⟩ := hrows blk.val hblt
  obtain rfl : blkR = b := Option.some.inj (hbR.symm.trans hb)
  obtain ⟨hrl, -, hback⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  have hilt : sm.idx.val < blkR.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
  obtain ⟨row, hrowR⟩ : ∃ row, rws[sm.idx.val]? = some row :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hlow : BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt names f base entry ins link
      (BeamcProofs.Opt.Extracted.CoreToFullSsa.resumeAt f base entry blkR sm.idx.val) =
      some row := by
    rcases hback sm.idx.val row hrowR with ⟨ins0, hi0, hlow0⟩ | ⟨hge, -⟩
    · have : ins0 = ins := Option.some.inj (hi0.symm.trans hins)
      subst this; exact hlow0
    · omega
  have hrow : (p.blocks m)[BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc f base blk.val +
      sm.idx.val]? = some row := hcodeR sm.idx.val row hrowR
  have hsound_of : ∀ (σ2 : BeamcProofs.Spec.FullMachine.State World),
      BeamcProofs.CertCheck.SmfExecAdvance.EnvDenoteSmf f entry a' E sm.env.val σ2.frame.regs →
      BeamcProofs.SsaSym.InstrSound runtime p σ2 f base entry (BeamcProofs.SsaSym.Ext.absArena a') E
        (args.val.map (·.val)) (BeamcProofs.SsaSym.Ext.absInstrSym isym) row := by
    intro σ2 hagree2
    have hagree_a : BeamcProofs.CertCheck.SmfExecAdvance.EnvDenoteSmf f entry a E sm.env.val σ2.frame.regs := by
      intro u w hw hne
      have ⟨hlt, hd⟩ := hagree2 u w hw hne
      have ⟨hw_lt, _⟩ := hagree u w hw hne
      have heq_den : BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena a) E w.val =
          BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena a') E w.val := by
        obtain ⟨tail, htail⟩ := hpre
        exact (BeamcProofs.SsaSym.denote_prefix E
          (show BeamcProofs.SsaSym.Ext.absArena a <+: BeamcProofs.SsaSym.Ext.absArena a' by
            simp [BeamcProofs.SsaSym.Ext.absArena, ← htail]) w.val
          (by simpa [BeamcProofs.SsaSym.Ext.absArena] using hw_lt)).symm
      exact ⟨hw_lt, fun hnr => heq_den.trans (hd hnr)⟩
    obtain ⟨hop2, -, -⟩ := argsDenote_of_read_uses_sym hagree_a hnotraw huses hread
    exact BeamcProofs.SsaSym.Ext.instrSymR_sound runtime p σ2 hwf hbound hroom hin hnc hnp
      hlow hop2 hlit hnames (by simpa [alloc.vec.Vec.deref] using hreal)
  have hagree' := hagree.mono_prefix hpre
  have hsound := hsound_of σ hagree'
  have hden_val : ∃ val, BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena a') E node.val =
      some val := by
    unfold BeamcProofs.SsaSym.InstrSound at hsound
    simp only [BeamcProofs.SsaSym.Ext.absInstrSym, BeamcProofs.SsaSym.Ext.absKind, hkind, hdefs,
      List.map_cons, List.map_nil] at hsound
    cases hd : BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena a') E node.val with
    | some val => exact ⟨val, rfl⟩
    | none =>
      exfalso
      rw [hd] at hsound
      have hst : BeamcProofs.Spec.FullSsa.step runtime p σ = .stuck := by
        rw [BeamcProofs.SsaSym.Ext.step_at (runtime := runtime) (code := p) (s := σ)
          (by rw [hm, hpc]; exact hrow)]
        exact hsound
      exact hsafe 0 [] σ (.nil σ) hst
  obtain ⟨val, hval⟩ := hden_val
  have hnode_lt : node.val < a'.nodes.val.length := by
    have : node.val < (BeamcProofs.SsaSym.Ext.absArena a').length := by
      rw [BeamcProofs.SsaSym.denote.eq_def] at hval
      cases hg : (BeamcProofs.SsaSym.Ext.absArena a')[node.val]? with
      | none => simp [hg] at hval
      | some nd => exact (List.getElem?_eq_some_iff.mp hg).1
    simpa [BeamcProofs.SsaSym.Ext.absArena] using this
  have hstep_fn : ∀ (σ2 : BeamcProofs.Spec.FullMachine.State World),
      σ2.currentModule = m →
      σ2.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc f base blk.val +
        sm.idx.val →
      BeamcProofs.CertCheck.SmfExecAdvance.EnvDenoteSmf f entry a' E sm.env.val σ2.frame.regs →
      ∃ tr σ2',
        BeamcProofs.Spec.FullSsa.step runtime p σ2 = .next tr σ2' ∧
        σ2'.currentModule = m ∧
        σ2'.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc f base blk.val +
          sm.idx.val + 1 ∧
        σ2'.frame.regs = σ2.frame.regs.write
          (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry dst) val := by
    intro σ2 hm2 hpc2 hagree2
    have hsound2 := hsound_of σ2 hagree2
    simp only [BeamcProofs.SsaSym.Ext.absInstrSym, BeamcProofs.SsaSym.Ext.absKind, hkind, hdefs,
      List.map_cons, List.map_nil] at hsound2
    exact BeamcProofs.CertCheck.SmfPureLeaf.pure_single_step
      (f := f) (base := base) (syms := args.val.map (·.val)) hrow hm2 hpc2 hsound2 hval
  refine ⟨?_, ha'_small, hwf'⟩
  by_cases hlt : dst.val < sm.env.val.length
  · refine BeamcProofs.CertCheck.SmfDenoteOps.pure_single_def_denote hpre hinv hdn hdefs hlt hnode_lt
      hwrite hidx hval (fun u hu => BeamcProofs.Opt.Extracted.CoreToFullSsa.slot_injective entry hu) ?_
    intro blk2 b2 σ2 hb1' hb2' hm2 hpc2 _ hagree2
    have hblk_eq2 : blk2 = blk := Option.some.inj (hb1'.symm.trans hblk)
    subst blk2
    exact hstep_fn σ2 hm2 hpc2 hagree2
  · have hoob : env' = sm.env := write_defs_oob hdefs (by omega) hwrite
    subst hoob
    refine ⟨hinv.envIn.mono hpre, fun _ => ?_⟩
    obtain ⟨tr, σ', hst, hm', hpc', hregs'⟩ := hstep_fn σ hm hpc hagree'
    refine ⟨blk, blkR, σ', hb1, hb2, hm', by rw [hidx]; exact hpc',
      BeamcProofs.CertCheck.SmfDenoteOps.safeFrom_next hsafe hst, ?_⟩
    intro u w hw hne
    have ⟨hw_lt, hd⟩ := hagree' u w hw hne
    have hult : u.val < sm.env.val.length := (List.getElem?_eq_some_iff.mp hw).1
    have hune : u ≠ dst := fun heq => by subst heq; omega
    have hsne : BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry u ≠
        BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry dst :=
      fun heq => hune (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot_injective entry heq)
    refine ⟨hw_lt, ?_⟩
    rw [hregs']
    unfold BeamcProofs.Spec.FullMachine.RegFile.write
    rw [if_neg hsne.symm]
    exact hd

private theorem denoteFails_none_of_denote_some
    {ar : BeamcProofs.SsaSym.Arena} {E : BeamcProofs.SsaSym.Env} {i : Nat}
    {v : BeamcProofs.Spec.FullVal}
    (hd : BeamcProofs.SsaSym.denote ar E i = some v) :
    BeamcProofs.SsaSym.denoteFails ar E i = none := by
  unfold BeamcProofs.SsaSym.denoteFails
  rw [BeamcProofs.SsaSym.denote.eq_def] at hd
  cases hg : ar[i]? with
  | none => rfl
  | some n =>
    cases n with
    | fails _ _ _ => simp [hg] at hd
    | _ => rfl

private theorem smf_take_branch_loop0_eq
    {v : alloc.vec.Vec Std.U32} {next_args : Slice BeamcCore.Opt.ssa.ValId}
    {vals' : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.smf_take_branch_loop0 v next_args
      (alloc.vec.Vec.new Std.U32) 0#usize = ok vals') :
    vals'.val.length = next_args.val.length ∧
      ∀ (j : Nat) (u : BeamcCore.Opt.ssa.ValId), next_args.val[j]? = some u →
        (if hlt : u.val < v.val.length then vals'.val[j]? = some v.val[u.val]
         else vals'.val[j]? = some ssa_sym.sym.NONE) := by
  unfold certcheck_mach.path_check.smf_take_branch_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.smf_take_branch_loop0.body v next_args x.1 x.2)
    (fun x => x.1.val.length = x.2.val ∧ x.2.val ≤ next_args.val.length ∧
      ∀ (j : Nat) (u : BeamcCore.Opt.ssa.ValId), j < x.2.val → next_args.val[j]? = some u →
        (if hlt : u.val < v.val.length then x.1.val[j]? = some v.val[u.val]
         else x.1.val[j]? = some ssa_sym.sym.NONE))
    (fun r => r.val.length = next_args.val.length ∧
      ∀ (j : Nat) (u : BeamcCore.Opt.ssa.ValId), next_args.val[j]? = some u →
        (if hlt : u.val < v.val.length then r.val[j]? = some v.val[u.val]
         else r.val[j]? = some ssa_sym.sym.NONE))
    ?_ ?_ (alloc.vec.Vec.new Std.U32, 0#usize) vals'
    ⟨by simp [alloc.vec.Vec.new], Nat.zero_le _, fun j _ hj => by simp at hj⟩ h
  · rintro ⟨v1, i1⟩ ⟨v2, i2⟩ ⟨hlen1, hle1, hinv⟩ step
    unfold certcheck_mach.path_check.smf_take_branch_loop0.body at step
    dsimp only at hlen1 hle1 hinv step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨hlt, step⟩ | ⟨_, step⟩
    · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨vi, hvi, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨u, hu, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨w0, hw0, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨v1', hv1', step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨i2', hi2', step⟩ := step
      have hr := ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
      have hu_val : u.val = vi.val := by
        have := Result.ok_injective hu
        rw [← this]; exact BeamcProofs.CertCheck.ArenaFactsOk.cast_u32_usize vi
      have hvi_get : next_args.val[i1.val]? = some vi := by
        have ⟨hlt', heq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvi
        exact (List.getElem?_eq_getElem hlt').trans (congrArg some (by simpa using heq.symm))
      have hlen_lt : i1.val < next_args.val.length := (List.getElem?_eq_some_iff.mp hvi_get).1
      have hi2_val : i2'.val = i1.val + 1 := by
        have e := UScalar.add_equiv i1 1#usize
        rw [hi2'] at e; simp at e; exact e.2.1
      have hpush : v1'.val = v1.val ++ [w0] := BeamcProofs.Ssa.push_ok _ _ _ hv1'
      refine ⟨by rw [hpush, List.length_append, List.length_singleton, hlen1, hi2_val], by omega, ?_⟩
      intro j uj hj hju
      rw [hpush]
      by_cases hjlt : j < i1.val
      · have hprev := hinv j uj hjlt hju
        by_cases hult : uj.val < v.val.length
        · simp only [hult, dif_pos] at hprev ⊢
          rw [List.getElem?_append_left (by omega)]; exact hprev
        · simp only [hult, dif_neg] at hprev ⊢
          rw [List.getElem?_append_left (by omega)]; exact hprev
      · have hjeq : j = i1.val := by omega
        subst hjeq
        have heq_u : uj = vi := Option.some.inj (hju.symm.trans hvi_get)
        subst heq_u
        rw [List.getElem?_append_right (by omega), show i1.val - v1.val.length = 0 by omega,
          List.getElem?_cons_zero]
        unfold certcheck_mach.path_check.env_get at hw0
        dsimp only at hw0
        split at hw0
        · rename_i hult
          have hlt' : uj.val < v.val.length := by
            simp [alloc.vec.Vec.deref, Slice.len] at hult; omega
          rw [dif_pos hlt']
          have ⟨h1, h2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hw0
          have h2' : v.val[uj.val]'hlt' = w0 := by
            have hd : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
            have h1' : u.val < (alloc.vec.Vec.deref v).val.length := h1
            have hget_opt : (alloc.vec.Vec.deref v).val[u.val]? = some w0 := by
              rw [List.getElem?_eq_getElem h1']; exact congrArg some h2.symm
            rw [hd, hu_val, List.getElem?_eq_getElem hlt'] at hget_opt
            exact Option.some.inj hget_opt
          exact congrArg some h2'.symm
        · rename_i huge
          have hw_val := Result.ok_injective hw0
          subst hw_val
          have hge' : ¬ uj.val < v.val.length := by
            simp [alloc.vec.Vec.deref, Slice.len] at huge; omega
          rw [dif_neg hge']
    · nomatch Result.ok_injective step
  · rintro ⟨v1, i1⟩ r ⟨hlen1, hle1, hinv⟩ step
    unfold certcheck_mach.path_check.smf_take_branch_loop0.body at step
    dsimp only at hlen1 hle1 hinv step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨hge, step⟩
    · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · have hr := ControlFlow.done.inj (Result.ok_injective step)
      subst hr
      have hieq : i1.val = next_args.val.length := by
        simp [Slice.len] at hge; omega
      exact ⟨by omega, fun j uj hju =>
        hinv j uj (by have := (List.getElem?_eq_some_iff.mp hju).1; omega) hju⟩

private theorem smf_take_branch_loop2_eq
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {v v' : alloc.vec.Vec Std.U32}
    {prm : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {vals : alloc.vec.Vec Std.U32}
    {al al' : alloc.vec.Vec (Std.U32 × Std.U32)}
    (hlen_pv : prm.val.length = vals.val.length)
    (h : certcheck_mach.path_check.smf_take_branch_loop2 ar v prm vals al 0#usize = ok (v', al')) :
    v'.val.length = v.val.length ∧
      (∀ (u : Nat) (w : Std.U32), v'.val[u]? = some w →
        (∃ (k : Nat) (d : BeamcCore.Opt.ssa.ValId),
          prm.val[k]? = some d ∧ d.val = u ∧ vals.val[k]? = some w) ∨
        ((∀ (k : Nat) (d : BeamcCore.Opt.ssa.ValId), prm.val[k]? = some d → d.val ≠ u) ∧
          v.val[u]? = some w)) ∧
      (∀ (k : Nat) (d : BeamcCore.Opt.ssa.ValId) (w : Std.U32),
        prm.val.Nodup → prm.val[k]? = some d → vals.val[k]? = some w →
        d.val < v.val.length → v'.val[d.val]? = some w) := by
  unfold certcheck_mach.path_check.smf_take_branch_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec Std.U32 × alloc.vec.Vec (Std.U32 × Std.U32) × Std.Usize) =>
      certcheck_mach.path_check.smf_take_branch_loop2.body ar prm vals x.1 x.2.1 x.2.2)
    (fun x => x.1.val.length = v.val.length ∧ x.2.2.val ≤ prm.val.length ∧
      (∀ (u : Nat) (w : Std.U32), x.1.val[u]? = some w →
        (∃ (k : Nat) (d : BeamcCore.Opt.ssa.ValId),
          k < x.2.2.val ∧ prm.val[k]? = some d ∧ d.val = u ∧ vals.val[k]? = some w) ∨
        ((∀ (k : Nat) (d : BeamcCore.Opt.ssa.ValId), k < x.2.2.val → prm.val[k]? = some d → d.val ≠ u) ∧
          v.val[u]? = some w)) ∧
      (∀ (k : Nat) (d : BeamcCore.Opt.ssa.ValId) (w : Std.U32),
        prm.val.Nodup → k < x.2.2.val → prm.val[k]? = some d → vals.val[k]? = some w →
        d.val < v.val.length → x.1.val[d.val]? = some w))
    (fun r => r.1.val.length = v.val.length ∧
      (∀ (u : Nat) (w : Std.U32), r.1.val[u]? = some w →
        (∃ (k : Nat) (d : BeamcCore.Opt.ssa.ValId),
          prm.val[k]? = some d ∧ d.val = u ∧ vals.val[k]? = some w) ∨
        ((∀ (k : Nat) (d : BeamcCore.Opt.ssa.ValId), prm.val[k]? = some d → d.val ≠ u) ∧
          v.val[u]? = some w)) ∧
      (∀ (k : Nat) (d : BeamcCore.Opt.ssa.ValId) (w : Std.U32),
        prm.val.Nodup → prm.val[k]? = some d → vals.val[k]? = some w →
        d.val < v.val.length → r.1.val[d.val]? = some w))
    ?_ ?_ (v, al, 0#usize) (v', al')
    ⟨rfl, Nat.zero_le _, fun _ _ hu => .inr ⟨fun _ _ hk => by simp at hk, hu⟩,
      fun _ _ _ _ hk => by simp at hk⟩ h
  · rintro ⟨v1, al1, i1⟩ ⟨v2, al2, i2⟩ ⟨hlen1, hle1, hback, hfwd⟩ step
    unfold certcheck_mach.path_check.smf_take_branch_loop2.body at step
    dsimp only at hlen1 hle1 hback hfwd step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨hlt, step⟩ | ⟨_, step⟩
    · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨w0, hw0, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨vi, hvi, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨i1u, hi1u, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨v1', hv1', step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨i2', hi2', step⟩ := step
      have hr := ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨rfl, -, rfl⟩ := Prod.mk.inj hr
      have hi1u_val : i1u.val = vi.val := by
        have := Result.ok_injective hi1u
        rw [← this]; exact BeamcProofs.CertCheck.ArenaFactsOk.cast_u32_usize vi
      have hvi_get : prm.val[i1.val]? = some vi := by
        have ⟨h1, h2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvi
        rw [List.getElem?_eq_getElem h1, h2]
      have hw0_get : vals.val[i1.val]? = some w0 := by
        have ⟨h1, h2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hw0
        rw [List.getElem?_eq_getElem h1, h2]
      have hlt_prm : i1.val < prm.val.length := (List.getElem?_eq_some_iff.mp hvi_get).1
      have hi2_val : i2.val = i1.val + 1 := by
        have e := UScalar.add_equiv i1 1#usize
        rw [hi2'] at e; simp at e; exact e.2.1
      split at hv1'
      · rename_i hlt_v
        rw [BeamcProofs.Ssa.bind_eq_ok] at hv1'; obtain ⟨i3, hi3, hv1'⟩ := hv1'
        rw [BeamcProofs.Ssa.bind_eq_ok] at hv1'; obtain ⟨⟨_, back⟩, hmut, hv1'⟩ := hv1'
        have := Result.ok_injective hv1'; subst this
        have hi3_val : i3.val = vi.val := by
          have := Result.ok_injective hi3
          rw [← this]; exact BeamcProofs.CertCheck.ArenaFactsOk.cast_u32_usize vi
        have hset := BeamcProofs.CertCheck.ArenaFactsOk.vec_index_mut_get hmut
        rw [hi3_val] at hset
        refine ⟨by rw [hset.2.2, List.length_set, hlen1], by omega, ?_, ?_⟩
        · intro u w hu
          rw [hset.2.2] at hu
          by_cases hdu : u = vi.val
          · subst hdu
            rw [List.getElem?_set_self hset.1] at hu
            exact .inl ⟨i1.val, vi, by omega, hvi_get, rfl, Option.some.inj hu ▸ hw0_get⟩
          · rw [List.getElem?_set_ne (Ne.symm hdu)] at hu
            rcases hback u w hu with ⟨k, d, hk, hpd, hdu', hvw⟩ | ⟨hnone, hvu⟩
            · exact .inl ⟨k, d, by omega, hpd, hdu', hvw⟩
            · refine .inr ⟨fun k d hk hpd heq => ?_, hvu⟩
              by_cases hki : k = i1.val
              · subst hki; have := Option.some.inj (hpd.symm.trans hvi_get); subst this; exact hdu heq.symm
              · exact hnone k d (by omega) hpd heq
        · intro k d w hnd hk hpd hvw hdlt
          rw [hset.2.2]
          by_cases hki : k = i1.val
          · subst hki
            have hd_eq := Option.some.inj (hpd.symm.trans hvi_get); subst hd_eq
            have hw_eq := Option.some.inj (hvw.symm.trans hw0_get); subst hw_eq
            exact List.getElem?_set_self hset.1
          · have hne : d.val ≠ vi.val := by
              intro heq
              have hdeq : d = vi := UScalar.eq_of_val_eq heq
              subst hdeq
              have hkeq := (List.Nodup.getElem_inj_iff hnd).mp (by
                have h1 := (List.getElem?_eq_some_iff.mp hpd).2
                have h2 := (List.getElem?_eq_some_iff.mp hvi_get).2
                exact h1.trans h2.symm)
              exact hki hkeq
            rw [List.getElem?_set_ne (Ne.symm hne)]
            exact hfwd k d w hnd (by omega) hpd hvw hdlt
      · rename_i hge_v
        have := Result.ok_injective hv1'; subst this
        have hvige : v.val.length ≤ vi.val := by
          simp [alloc.vec.Vec.len] at hge_v; omega
        refine ⟨hlen1, by omega, ?_, ?_⟩
        · intro u w hu
          rcases hback u w hu with ⟨k, d, hk, hpd, hdu', hvw⟩ | ⟨hnone, hvu⟩
          · exact .inl ⟨k, d, by omega, hpd, hdu', hvw⟩
          · refine .inr ⟨fun k d hk hpd heq => ?_, hvu⟩
            by_cases hki : k = i1.val
            · subst hki; have := Option.some.inj (hpd.symm.trans hvi_get); subst this
              have hult := (List.getElem?_eq_some_iff.mp hvu).1; omega
            · exact hnone k d (by omega) hpd heq
        · intro k d w hnd hk hpd hvw hdlt
          by_cases hki : k = i1.val
          · subst hki; have := Option.some.inj (hpd.symm.trans hvi_get); subst this; omega
          · exact hfwd k d w hnd (by omega) hpd hvw hdlt
    · nomatch Result.ok_injective step
  · rintro ⟨v1, al1, i1⟩ ⟨vr, alr⟩ ⟨hlen1, hle1, hback, hfwd⟩ step
    unfold certcheck_mach.path_check.smf_take_branch_loop2.body at step
    dsimp only at hlen1 hle1 hback hfwd step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨hge, step⟩
    · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · have hr := ControlFlow.done.inj (Result.ok_injective step)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
      have hieq : i1.val = prm.val.length := by
        simp [alloc.vec.Vec.len] at hge; omega
      refine ⟨hlen1, fun u w hu => ?_, fun k d w hnd hpd hvw hdlt =>
        hfwd k d w hnd (by have := (List.getElem?_eq_some_iff.mp hpd).1; omega) hpd hvw hdlt⟩
      rcases hback u w hu with ⟨k, d, -, hpd, hdu, hvw⟩ | ⟨hnone, hvu⟩
      · exact .inl ⟨k, d, hpd, hdu, hvw⟩
      · exact .inr ⟨fun k d hpd heq =>
          hnone k d (by have := (List.getElem?_eq_some_iff.mp hpd).1; omega) hpd heq, hvu⟩

private theorem list_zip_getElem? {α β : Type} :
    ∀ (xs : List α) (ys : List β) (k : Nat) (x : α) (y : β),
      xs[k]? = some x → ys[k]? = some y → (xs.zip ys)[k]? = some (x, y)
  | [], _, _, _, _, hx, _ => by simp at hx
  | _, [], _, _, _, _, hy => by simp at hy
  | _ :: xs, _ :: ys, 0, _, _, hx, hy => by simp at hx hy; subst hx; subst hy; rfl
  | _ :: xs, _ :: ys, k + 1, x, y, hx, hy =>
    list_zip_getElem? xs ys k x y hx hy

private theorem list_mapM_opt_len {α β : Type} {g : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM g = some ys → ys.length = xs.length
  | [], _, h => by simp at h; subst h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases hx : g x with
    | none => simp [hx] at h
    | some y =>
      rw [hx] at h
      cases hxs : xs.mapM g with
      | none => simp [hxs] at h
      | some ys' =>
        rw [hxs] at h; simp at h; subst h
        simp [list_mapM_opt_len hxs]

private theorem list_mapM_opt_getElem? {α β : Type} {g : α → Option β} :
    ∀ {xs : List α} {ys : List β} {k : Nat} {x : α} {y : β},
      xs.mapM g = some ys → xs[k]? = some x → g x = some y → ys[k]? = some y
  | [], _, _, _, _, _, hx, _ => by simp at hx
  | _ :: xs, _, 0, x, y, h, hx, hg => by
    simp at hx; subst hx
    simp only [List.mapM_cons, Option.bind_eq_bind, hg] at h
    cases hxs : xs.mapM g with
    | none => simp [hxs] at h
    | some ys' => rw [hxs] at h; simp at h; subst h; rfl
  | x0 :: xs, ys, k + 1, x, y, h, hx, hg => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases hx0 : g x0 with
    | none => simp [hx0] at h
    | some y0 =>
      rw [hx0] at h
      cases hxs : xs.mapM g with
      | none => simp [hxs] at h
      | some ys' =>
        rw [hxs] at h; simp at h; subst h
        exact list_mapM_opt_getElem? (xs := xs) (ys := ys') hxs hx hg

private theorem list_mapM_opt_some_at {α β : Type} {g : α → Option β} :
    ∀ {xs : List α} {ys : List β} {k : Nat} {x : α},
      xs.mapM g = some ys → xs[k]? = some x → ∃ y, g x = some y ∧ ys[k]? = some y
  | [], _, _, _, _, hx => by simp at hx
  | x0 :: xs, ys, 0, x, h, hx => by
    simp at hx; subst hx
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases hg : g x0 with
    | none => simp [hg] at h
    | some y =>
      rw [hg] at h
      cases hxs : xs.mapM g with
      | none => simp [hxs] at h
      | some ys' => rw [hxs] at h; simp at h; subst h; exact ⟨y, rfl, rfl⟩
  | x0 :: xs, ys, k + 1, x, h, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases hx0 : g x0 with
    | none => simp [hx0] at h
    | some y0 =>
      rw [hx0] at h
      cases hxs : xs.mapM g with
      | none => simp [hxs] at h
      | some ys' =>
        rw [hxs] at h; simp at h; subst h
        exact list_mapM_opt_some_at (xs := xs) (ys := ys') hxs hx

private theorem list_mapM_opt_back {α β : Type} {g : α → Option β} :
    ∀ {xs : List α} {ys : List β} {k : Nat} {y : β},
      xs.mapM g = some ys → ys[k]? = some y → ∃ x, xs[k]? = some x ∧ g x = some y
  | [], _, _, _, h, hy => by simp at h; subst h; simp at hy
  | x0 :: xs, ys, 0, y, h, hy => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases hx0 : g x0 with
    | none => simp [hx0] at h
    | some y0 =>
      rw [hx0] at h
      cases hxs : xs.mapM g with
      | none => simp [hxs] at h
      | some ys' => rw [hxs] at h; simp at h; subst h; simp at hy; subst hy; exact ⟨x0, rfl, hx0⟩
  | x0 :: xs, ys, k + 1, y, h, hy => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases hx0 : g x0 with
    | none => simp [hx0] at h
    | some y0 =>
      rw [hx0] at h
      cases hxs : xs.mapM g with
      | none => simp [hxs] at h
      | some ys' =>
        rw [hxs] at h; simp at h; subst h
        exact list_mapM_opt_back (xs := xs) (ys := ys') hxs hy

private theorem smf_take_branch_loop1_hi
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {v : alloc.vec.Vec Std.U32}
    {al al' : alloc.vec.Vec (Std.U32 × Std.U32)} {i : Std.Usize}
    (hlen : v.val.length ≤ ssa_sym.sym.NONE.val)
    (h0 : ∀ p ∈ al.val, p.1.val < v.val.length)
    (h : certcheck_mach.path_check.smf_take_branch_loop1 ar v al i = ok al') :
    ∀ p ∈ al'.val, p.1.val < v.val.length := by
  unfold certcheck_mach.path_check.smf_take_branch_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec (Std.U32 × Std.U32) × Std.Usize) =>
      certcheck_mach.path_check.smf_take_branch_loop1.body ar v x.1 x.2)
    (fun x => ∀ p ∈ x.1.val, p.1.val < v.val.length)
    (fun r => ∀ p ∈ r.val, p.1.val < v.val.length)
    ?_ ?_ (al, i) al' h0 h
  · rintro ⟨a1, i1⟩ ⟨a2, i2⟩ hinv step
    unfold certcheck_mach.path_check.smf_take_branch_loop1.body at step
    dsimp only at hinv step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨hlt, step⟩ | ⟨_, step⟩
    · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨w, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨m, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨u, hu, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨a1', ha1', step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨i2', -, step⟩ := step
      have hr := ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨rfl, -⟩ := Prod.mk.inj hr
      have hlt' : i1.val < v.val.length := by simp [alloc.vec.Vec.len] at hlt; omega
      have hnb : i1.val < 2 ^ UScalarTy.U32.numBits := by
        have hnv : ssa_sym.sym.NONE.val = 4294967295 := by unfold ssa_sym.sym.NONE; decide
        rw [show UScalarTy.U32.numBits = 32 from rfl]
        omega
      split at ha1'
      · rw [BeamcProofs.Ssa.bind_eq_ok] at ha1'; obtain ⟨i2, hi2, ha1'⟩ := ha1'
        have hpush := BeamcProofs.Ssa.push_ok _ _ _ ha1'
        have hi2_val : i2.val = i1.val := by
          have := Result.ok_injective hi2
          rw [← this, UScalar.cast_val_eq .U32 i1, Nat.mod_eq_of_lt hnb]
        intro p hp
        rw [hpush] at hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hinv p hp
        · simp at hp; subst hp; dsimp only
          rw [hi2_val]; exact hlt'
      · have := Result.ok_injective ha1'; subst this; exact hinv
    · nomatch Result.ok_injective step
  · rintro ⟨a1, i1⟩ r hinv step
    unfold certcheck_mach.path_check.smf_take_branch_loop1.body at step
    dsimp only at hinv step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
    · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · have hr := ControlFlow.done.inj (Result.ok_injective step)
      subst hr; exact hinv

private theorem smf_take_branch_loop2_hi
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {v v' : alloc.vec.Vec Std.U32}
    {prm : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {vals : alloc.vec.Vec Std.U32}
    {al al' : alloc.vec.Vec (Std.U32 × Std.U32)} {pi : Std.Usize}
    (h0 : ∀ p ∈ al.val, p.1.val < v.val.length)
    (hprm : ∀ d ∈ prm.val, d.val < v.val.length)
    (h : certcheck_mach.path_check.smf_take_branch_loop2 ar v prm vals al pi = ok (v', al')) :
    ∀ p ∈ al'.val, p.1.val < v.val.length := by
  unfold certcheck_mach.path_check.smf_take_branch_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec Std.U32 × alloc.vec.Vec (Std.U32 × Std.U32) × Std.Usize) =>
      certcheck_mach.path_check.smf_take_branch_loop2.body ar prm vals x.1 x.2.1 x.2.2)
    (fun x => ∀ p ∈ x.2.1.val, p.1.val < v.val.length)
    (fun r => ∀ p ∈ r.2.val, p.1.val < v.val.length)
    ?_ ?_ (v, al, pi) (v', al') h0 h
  · rintro ⟨v1, a1, i1⟩ ⟨v2, a2, i2⟩ hinv step
    unfold certcheck_mach.path_check.smf_take_branch_loop2.body at step
    dsimp only at hinv step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
    · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨vi, hvi, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨a1', ha1', step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      have hr := ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr
      have hpush := BeamcProofs.Ssa.push_ok _ _ _ ha1'
      have ⟨hlt, heq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvi
      have hmem : vi ∈ prm.val := List.mem_of_getElem? (by rw [List.getElem?_eq_getElem hlt]; exact congrArg some heq.symm)
      intro p hp
      rw [hpush] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hinv p hp
      · simp at hp; subst hp; exact hprm vi hmem
    · nomatch Result.ok_injective step
  · rintro ⟨v1, a1, i1⟩ ⟨vr, alr⟩ hinv step
    unfold certcheck_mach.path_check.smf_take_branch_loop2.body at step
    dsimp only at hinv step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
    · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · have hr := ControlFlow.done.inj (Result.ok_injective step)
      obtain ⟨-, rfl⟩ := Prod.mk.inj hr; exact hinv

private theorem resolveAlias_id_of_hi {al : List (Std.U32 × Std.U32)} {u : Std.U32}
    (h : ∀ p ∈ al, p.1 ≠ u) :
    BeamcProofs.CertCheck.SmfCurSound.resolveAlias al u = u := by
  induction al using List.reverseRecOn with
  | nil => exact BeamcProofs.CertCheck.SmfCurSound.resolveAlias_nil u
  | append_singleton al p ih =>
    rw [BeamcProofs.CertCheck.SmfCurSound.resolveAlias_append_singleton,
        if_neg (h p (by simp))]
    exact ih (fun q hq => h q (by simp [hq]))

private theorem smf_take_branch_loop2_hi_resolve
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {v v' : alloc.vec.Vec Std.U32}
    {prm : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {vals : alloc.vec.Vec Std.U32}
    {al al' : alloc.vec.Vec (Std.U32 × Std.U32)} {pi : Std.Usize}
    (h0 : ∀ p ∈ al.val, p.1.val < v.val.length)
    (h : certcheck_mach.path_check.smf_take_branch_loop2 ar v prm vals al pi = ok (v', al')) :
    ∀ u : Std.U32, v.val.length ≤ u.val →
      BeamcProofs.CertCheck.SmfCurSound.resolveAlias al'.val u = u ∨
      ∃ (k : Nat) (d w0 : Std.U32), prm.val[k]? = some d ∧ vals.val[k]? = some w0 ∧ d = u ∧
        BeamcProofs.CertCheck.SmfCurSound.resolveAlias al'.val u =
          BeamcProofs.CertCheck.SmfCurSound.nodeOrig ar w0 := by
  unfold certcheck_mach.path_check.smf_take_branch_loop2 at h
  have hinv := BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec Std.U32 × alloc.vec.Vec (Std.U32 × Std.U32) × Std.Usize) =>
      certcheck_mach.path_check.smf_take_branch_loop2.body ar prm vals x.1 x.2.1 x.2.2)
    (fun x => ∀ u : Std.U32, v.val.length ≤ u.val →
      BeamcProofs.CertCheck.SmfCurSound.resolveAlias x.2.1.val u = u ∨
      ∃ (k : Nat) (d w0 : Std.U32), prm.val[k]? = some d ∧ vals.val[k]? = some w0 ∧ d = u ∧
        BeamcProofs.CertCheck.SmfCurSound.resolveAlias x.2.1.val u =
          BeamcProofs.CertCheck.SmfCurSound.nodeOrig ar w0)
    (fun r => ∀ u : Std.U32, v.val.length ≤ u.val →
      BeamcProofs.CertCheck.SmfCurSound.resolveAlias r.2.val u = u ∨
      ∃ (k : Nat) (d w0 : Std.U32), prm.val[k]? = some d ∧ vals.val[k]? = some w0 ∧ d = u ∧
        BeamcProofs.CertCheck.SmfCurSound.resolveAlias r.2.val u =
          BeamcProofs.CertCheck.SmfCurSound.nodeOrig ar w0)
    ?_ ?_ (v, al, pi) (v', al')
    (fun u hu => .inl (resolveAlias_id_of_hi (fun p hp heq => by
      have := h0 p hp; rw [heq] at this; omega))) h
  · exact hinv
  · rintro ⟨v1, a1, i1⟩ ⟨v2, a2, i2⟩ hinv step
    unfold certcheck_mach.path_check.smf_take_branch_loop2.body at step
    dsimp only at hinv step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
    · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨w0, hw0, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨mp, hmp, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨vi, hvi, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨a1', ha1', step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      have hr := ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr
      have hpush := BeamcProofs.Ssa.push_ok _ _ _ ha1'
      have ⟨hwlt, hweq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hw0
      have ⟨hvlt, hveq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvi
      have hmp_eq : mp = BeamcProofs.CertCheck.SmfCurSound.nodeOrig ar w0 :=
        BeamcProofs.CertCheck.SmfCurSound.node_orig_val_eq hmp
      intro u hu
      rw [hpush, BeamcProofs.CertCheck.SmfCurSound.resolveAlias_append_singleton]
      by_cases heq : vi = u
      · subst heq; rw [if_pos rfl]
        exact .inr ⟨i1.val, vi, w0,
          by rw [List.getElem?_eq_getElem hvlt, hveq],
          by rw [List.getElem?_eq_getElem hwlt, hweq], rfl, hmp_eq⟩
      · rw [if_neg heq]; exact hinv u hu
    · nomatch Result.ok_injective step
  · rintro ⟨v1, a1, i1⟩ ⟨vr, alr⟩ hinv step
    unfold certcheck_mach.path_check.smf_take_branch_loop2.body at step
    dsimp only at hinv step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
    · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · have hr := ControlFlow.done.inj (Result.ok_injective step)
      obtain ⟨-, rfl⟩ := Prod.mk.inj hr; exact hinv

/-- Self-contained `htake` proof for `SmfStepDenote.smfStep_denote` given `Ok S f E a ps`. -/
private theorem smf_htake_of_ok
    {World : Type} {runtime : BeamcProofs.Spec.Runtime World}
    {p : BeamcProofs.Spec.FullSsa.Program} {m : Nat}
    {S : Nat → Prop} {names : BeamcProofs.Opt.Extracted.CoreToFullSsa.ExtCtx}
    {f : BeamcCore.Opt.ssa.SsaFunction} {base : Nat}
    {entry : List BeamcCore.Opt.ssa.ValId}
    {link : BeamcProofs.Opt.Extracted.CoreToFullSsa.Link}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P}
    {E : BeamcProofs.SsaSym.Env} {ev : Std.U32 → Option BeamcProofs.Spec.FullVal}
    {st0 : certcheck_mach.MState}
    {ar0 a a' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {s s' : certcheck_mach.MState}
    {sm sm' : certcheck_mach.path_check.SmfCur}
    {blk : Std.U32} {b : BeamcCore.Opt.ssa.SsaBlock}
    {cond : BeamcCore.Opt.ssa.ValId}
    {then_bb else_bb : BeamcCore.Opt.ssa.BlockId}
    {then_args else_args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {arm : Std.U32} {i6 : Std.Usize} {cond_node : Std.U32}
    {i7 : Std.Usize} {s1 : Slice BeamcCore.Opt.ssa.ValId}
    {d : BeamcCore.Opt.certfmt.Decision} {w w' : Std.U64} {took : Bool}
    (hraw_f : BeamcProofs.SsaSym.Ext.RawFlow f)
    (hsrc_fresh : BeamcProofs.RouteB.Cut.Wexpand.SrcFreshNone E)
    (hrows : ∀ b0, b0 < f.blocks.val.length →
      BeamcProofs.SsaSym.Ext.RowsAt names p m f base entry link b0)
    (huniq : ∀ b0, b0 < f.blocks.val.length →
      ∃ sb, f.blocks.val[b0]? = some sb ∧ sb.params.val.Nodup)
    (hhi_none : ∀ (u : Std.U32), sm.env.val.length ≤ u.val → ev u = none)
    (hev : ∀ ov v, ev ov = some v → E.val ov.val = some v)
    (hnone : ev ssa_sym.sym.NONE = none)
    (hcode : ∀ blk0 idx0 (b0 : BeamcCore.Opt.ssa.SsaBlock) (ins0 : BeamcCore.Opt.ssa.SsaInstr),
      f.blocks.val[blk0]? = some b0 → b0.instrs.val[idx0]? = some ins0 →
      match ins0 with
      | .TupleGet .. | .ConsHead .. | .ConsTail ..
      | .RedsCheck .. | .HeapCheck .. | .Line ..
      | .ConstSmall .. | .ConstAtom .. | .ConstNil .. | .ConstFloatBits ..
      | .ConstLiteral .. | .BoxI64 .. | .MakeTuple .. =>
        ∃ b', BeamcProofs.Opt.Extracted.CoreToFullSsa.instr f base entry ins0 link = some b' ∧
          (p.blocks m)[BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc f base blk0 + idx0]? = some b'
      | .MakeCons d hd tl =>
        (p.blocks m)[BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc f base blk0 + idx0]? =
          some (.ext (.primitive .makeCons
            [BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry hd,
             BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry tl]
            [BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry d] none))
      | _ => True)
    (hterm : ∀ blk0 (b0 : BeamcCore.Opt.ssa.SsaBlock) target args,
      f.blocks.val[blk0]? = some b0 → b0.term = .Jump target args →
      ∃ e, BeamcProofs.Opt.Extracted.CoreToFullSsa.edge f base entry target args.val = some e ∧
        (p.blocks m)[BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc f base blk0 +
          b0.instrs.val.length]? =
          some (.control (.condBr (.constant (.bool true)) e e)))
    (hlen : sm.env.val.length ≤ ssa_sym.sym.NONE.val)
    (har0_small : ar0.nodes.val.length ≤ 2 ^ 20)
    (hwf_a : (BeamcProofs.SsaSym.Ext.absArena a).WF)
    (hinv : BeamcProofs.CertCheck.SmfExecAdvance.SmfDenoteAt runtime p m f base entry pc E ar0 sm)
    (hdn : sm.done = false)
    (hblk : pc.f_blocks.val[sm.bi.val]? = some blk)
    (hb : f.blocks.val[blk.val]? = some b)
    (hbterm : b.term = .Branch cond then_bb then_args else_bb else_args)
    (hidx_end : sm.idx.val = b.instrs.val.length)
    (harm : arm = 0#u32 ∨ arm = 1#u32)
    (hi6 : i6.val = cond.val)
    (hget : certcheck_mach.path_check.env_get (alloc.vec.Vec.deref sm.env) i6 = ok cond_node)
    (hcne : cond_node ≠ ssa_sym.sym.NONE)
    (hjust : certcheck_mach.path_check.justifies ar0 ps px d cond_node (decide (arm = 0#u32)) w =
      ok (true, a, w'))
    (hnoOvf : a.overflow = false)
    (hok : BeamcProofs.RouteB.Cut.Word.Ok S f E a ps)
    (hbranch_sel : if arm = 0#u32 then i7.val = then_bb.val ∧ s1 = alloc.vec.Vec.deref then_args
      else i7.val = else_bb.val ∧ s1 = alloc.vec.Vec.deref else_args)
    (htm : s.terms = st0.terms) (hraw : s.raw = st0.raw)
    (ht : BeamcProofs.CertCheck.SrcMustFacts.TagsSound a st0 ev s.tags.val)
    (hz : BeamcProofs.CertCheck.SrcMustFacts.SizesSound a st0 ev s.sizes.val)
    (htb : certcheck_mach.path_check.smf_take_branch a f pc s sm i7 s1 = ok (took, a', s', sm')) :
    a.nodes.val <+: a'.nodes.val ∧ s'.terms = st0.terms ∧ s'.raw = st0.raw ∧
      BeamcProofs.CertCheck.SrcMustFacts.TagsSound a' st0 ev s'.tags.val ∧
      BeamcProofs.CertCheck.SrcMustFacts.SizesSound a' st0 ev s'.sizes.val ∧
      BeamcProofs.CertCheck.SmfExecAdvance.SmfDenoteAt runtime p m f base entry pc E a' sm' ∧
      (sm'.done = false → a'.nodes.val.length ≤ 2 ^ 20 ∧ (BeamcProofs.SsaSym.Ext.absArena a').WF) := by
  have hfrw := BeamcProofs.RouteB.Checker.JustifiesFrame.wordGrow_justifies
    BeamcProofs.RouteB.Checker.JustifiesFrame.gtw_derive_decision hjust
  have hpre0 : ar0.nodes.val <+: a.nodes.val := hfrw.1.1
  have ha_small : a.nodes.val.length ≤ 2 ^ 20 := hfrw.2.2 har0_small
  have hbound : (BeamcProofs.SsaSym.Ext.absArena a).length < BeamcProofs.SsaSym.NONE := by
    simp only [BeamcProofs.SsaSym.Ext.absArena, List.length_map, BeamcProofs.SsaSym.NONE]
    omega
  have ha_eq : a' = a := smf_take_branch_arena_eq htb
  have hinv_a := hinv.mono_prefix hpre0
  obtain ⟨blk0, b0, σ, hblk0, hb0, hm, hpc, hsafe, hagree⟩ := hinv_a.2 hdn
  have hblk_eq : blk0 = blk := Option.some.inj (hblk0.symm.trans hblk)
  subst blk0
  have hb_eq : b0 = b := Option.some.inj (hb0.symm.trans hb)
  subst b0
  rw [hidx_end] at hpc
  -- From SafeFrom at the .Branch terminator, `cond` must read to some `.bool fl`.
  obtain ⟨ye0, ne0, -, -, hrow0⟩ :=
    BeamcProofs.RouteB.Checker.StaySmfBranch.hterm_branch_of_rowsAt
      hrows blk.val b cond then_bb then_args else_bb else_args hb hbterm
  obtain ⟨fl, hcond_read⟩ : ∃ fl : Bool,
      (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry cond).read σ.frame.regs =
        some (.bool fl) := by
    cases hcr : (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry cond).read σ.frame.regs with
    | some v =>
      cases v with
      | bool fl => exact ⟨fl, rfl⟩
      | _ =>
        exfalso
        have hst : BeamcProofs.Spec.FullSsa.step runtime p σ = .stuck := by
          rw [BeamcProofs.SsaSym.Ext.step_at (runtime := runtime) (code := p) (s := σ)
            (by rw [hm, hpc]; exact hrow0)]
          simp [BeamcProofs.Spec.FullSsa.exec, BeamcProofs.Spec.FullSsa.execTerm, hcr]
        exact hsafe 0 [] σ (.nil σ) hst
    | none =>
      exfalso
      have hst : BeamcProofs.Spec.FullSsa.step runtime p σ = .stuck := by
        rw [BeamcProofs.SsaSym.Ext.step_at (runtime := runtime) (code := p) (s := σ)
          (by rw [hm, hpc]; exact hrow0)]
        simp [BeamcProofs.Spec.FullSsa.exec, BeamcProofs.Spec.FullSsa.execTerm, hcr]
      exact hsafe 0 [] σ (.nil σ) hst
  have hden_cond : BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena a) E cond_node.val =
      some (.bool fl) := by
    have hreg := BeamcProofs.CertCheck.SmfExecAdvance.env_get_denote
      (List.prefix_refl _) hagree hi6 hget hcne
    have hslot : (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry cond).read σ.frame.regs =
        σ.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry cond) := by
      simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.operand, BeamcProofs.Spec.FullSsa.Operand.read]
    rw [hslot] at hcond_read
    have hnr_cond : ¬ BeamcProofs.SsaSym.Ext.RawId f cond :=
      hraw_f.term b (List.mem_of_getElem? hb) cond (by simp [hbterm, BeamcProofs.SsaSym.Ext.termReads])
    exact (hreg hnr_cond).trans hcond_read
  have hjf := BeamcProofs.RouteB.Cut.Word.justifiesFails_ok (S := S) (f := f) hsrc_fresh
    ar0 ps px d cond_node (decide (arm = 0#u32)) w a w' hjust hnoOvf hbound
  have hcond_eq := hjf.2.2.2 hok (.inr (by simp [hden_cond]))
  have hfl_eq : fl = decide (arm = 0#u32) := by
    rcases hcond_eq with hfail | hd'
    · rw [denoteFails_none_of_denote_some hden_cond] at hfail; cases hfail
    · rw [hden_cond] at hd'
      exact BeamcProofs.Spec.FullVal.bool.inj (Option.some.inj hd')
  subst hfl_eq
  -- Unfold `smf_take_branch`.
  have htb_save := htb
  unfold certcheck_mach.path_check.smf_take_branch at htb
  rw [BeamcProofs.Ssa.bind_eq_ok] at htb; obtain ⟨i, hi_add, htb⟩ := htb
  dsimp only at htb
  split at htb
  · have hr := Result.ok_injective htb
    obtain ⟨-, rfl, rfl, rfl⟩ := Prod.mk.inj hr
    exact ⟨List.prefix_refl _, htm, hraw, ht, hz, hinv_a.done_true, fun h => by simp at h⟩
  · rw [BeamcProofs.Ssa.bind_eq_ok] at htb; obtain ⟨i2, hi2, htb⟩ := htb
    rw [BeamcProofs.Ssa.bind_eq_ok] at htb; obtain ⟨i3, hi3, htb⟩ := htb
    split at htb
    · have hr := Result.ok_injective htb
      obtain ⟨-, rfl, rfl, rfl⟩ := Prod.mk.inj hr
      exact ⟨List.prefix_refl _, htm, hraw, ht, hz, hinv_a.done_true, fun h => by simp at h⟩
    · rename_i hne_blk
      split at htb
      · have hr := Result.ok_injective htb
        obtain ⟨-, rfl, rfl, rfl⟩ := Prod.mk.inj hr
        exact ⟨List.prefix_refl _, htm, hraw, ht, hz, hinv_a.done_true, fun h => by simp at h⟩
      · rename_i hlt_nb
        rw [BeamcProofs.Ssa.bind_eq_ok] at htb; obtain ⟨sb, hsb, htb⟩ := htb
        split at htb
        · have hr := Result.ok_injective htb
          obtain ⟨-, rfl, rfl, rfl⟩ := Prod.mk.inj hr
          exact ⟨List.prefix_refl _, htm, hraw, ht, hz, hinv_a.done_true, fun h => by simp at h⟩
        · rename_i hlen_eq_b
          have hlen_pa : sb.params.val.length = s1.val.length := by
            have := hlen_eq_b; simp [alloc.vec.Vec.len, Slice.len] at this; omega
          rw [BeamcProofs.Ssa.bind_eq_ok] at htb; obtain ⟨vals, hvals, htb⟩ := htb
          rw [BeamcProofs.Ssa.bind_eq_ok] at htb; obtain ⟨ia0, hia0, htb⟩ := htb
          rw [BeamcProofs.Ssa.bind_eq_ok] at htb; obtain ⟨⟨v, ia1⟩, hia1, htb⟩ := htb
          change (do
            let i7' ← sm.dec + 1#usize
            let i8 ← sm.bi + 1#usize
            let st1 ← certcheck_mach.path_check.src_must_facts_from a f s i7 ia1
            ok (true, a, st1, { sm with bi := i8, idx := 0#usize, dec := i7', env := v })) = ok _ at htb
          rw [BeamcProofs.Ssa.bind_eq_ok] at htb; obtain ⟨i7', -, htb⟩ := htb
          rw [BeamcProofs.Ssa.bind_eq_ok] at htb; obtain ⟨i8, hi8, htb⟩ := htb
          rw [BeamcProofs.Ssa.bind_eq_ok] at htb; obtain ⟨st1, hsf, htb⟩ := htb
          have hr := Result.ok_injective htb
          obtain ⟨-, rfl, rfl, rfl⟩ := Prod.mk.inj hr
          have hia0_res := BeamcProofs.CertCheck.SmfCurSound.smf_take_branch_loop1_resolve
            (fun u hu => absurd hu (by simp)) (fun u _ => rfl) hlen hia0
          have hia1_res := BeamcProofs.CertCheck.SmfCurSound.smf_take_branch_loop2_resolve
            (fun u w0 hw0 => hia0_res u (List.getElem?_eq_some_iff.mp hw0).1 w0 hw0) hia1
          have ⟨hvals_len, hvals_eq⟩ := smf_take_branch_loop0_eq hvals
          have ⟨hv_len, hv_back, hv_fwd⟩ := smf_take_branch_loop2_eq (by omega) hia1
          have hbi_val : i8.val = sm.bi.val + 1 := by
            have e := UScalar.add_equiv sm.bi 1#usize
            rw [hi8] at e; simp at e; exact e.2.1
          have hi_val : i.val = sm.bi.val + 1 := by
            have e := UScalar.add_equiv sm.bi 1#usize
            rw [hi_add] at e; simp at e; exact e.2.1
          have hi2_get : pc.f_blocks.val[i8.val]? = some i2 := by
            have ⟨hlt, heq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi2
            rw [hbi_val, ← hi_val, List.getElem?_eq_getElem hlt, heq]
          have hsb_get : f.blocks.val[i7.val]? = some sb := by
            have ⟨hlt, heq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
            rw [List.getElem?_eq_getElem hlt, heq]
          have hsb_lt : i7.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hsb_get).1
          obtain ⟨sb', hsb', hnd⟩ := huniq i7.val hsb_lt
          have hsb_eq : sb = sb' := Option.some.inj (hsb_get.symm.trans hsb')
          subst sb'
          have hi2_val : i2.val = i7.val := by
            have hcast : i3.val = i2.val := by
              have := Result.ok_injective hi3
              rw [← this]; exact BeamcProofs.CertCheck.ArenaFactsOk.cast_u32_usize i2
            have heq : i3.val = i7.val := by simpa using hne_blk
            omega
          -- Step σ through the .Branch terminator.
          obtain ⟨ye, ne, writes, tr, σ', hye, hne, hst_br, hm', hpc', hregs', hsafe'⟩ :=
            BeamcProofs.RouteB.Checker.StaySmfBranch.branch_step_of_rowsAt
              hrows hb hbterm hm hpc hsafe hcond_read
          have htarget : (if decide (arm = 0#u32) then ye else ne).target =
              BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc f base i7.val := by
            by_cases h0 : arm = 0#u32
            · simp only [h0, decide_true, ite_true] at hbranch_sel ⊢
              unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.edge at hye
              rw [← hbranch_sel.1, hsb_get] at hye
              change (if _ then some _ else none) = some ye at hye
              split at hye <;> simp at hye
              subst hye; rfl
            · simp only [h0, decide_false, ite_false] at hbranch_sel ⊢
              unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.edge at hne
              rw [← hbranch_sel.1, hsb_get] at hne
              change (if _ then some _ else none) = some ne at hne
              split at hne <;> simp at hne
              subst hne; rfl
          rw [htarget] at hpc'
          have hedge_eq : (if decide (arm = 0#u32) then ye else ne) =
              { target := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc f base i7.val,
                arguments := (sb.params.val.zip s1.val).map (fun (d0, a0) =>
                  (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry d0,
                   BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry a0)) } := by
            -- edge succeeded on the taken arm
            by_cases h0 : arm = 0#u32
            · simp only [h0, decide_true, ite_true] at hbranch_sel ⊢
              unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.edge at hye
              rw [← hbranch_sel.1, hsb_get] at hye
              change (if _ then some _ else none) = some ye at hye
              split at hye <;> simp at hye
              subst hye; simp [hbranch_sel.2, alloc.vec.Vec.deref]
            · simp only [h0, decide_false, ite_false] at hbranch_sel ⊢
              unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.edge at hne
              rw [← hbranch_sel.1, hsb_get] at hne
              change (if _ then some _ else none) = some ne at hne
              split at hne <;> simp at hne
              subst hne; simp [hbranch_sel.2, alloc.vec.Vec.deref]
          -- Recover `writes` equality from `condBr_bool_step`? Wait: `branch_step_of_rowsAt`
          -- didn't return `hargs` — extract `writes` directly using `condBr_bool_writes_of_safe`.
          obtain ⟨ye2, ne2, hye2, hne2, hrow2⟩ :=
            BeamcProofs.RouteB.Checker.StaySmfBranch.hterm_branch_of_rowsAt
              hrows blk.val b cond then_bb then_args else_bb else_args hb hbterm
          have hye_eq : ye2 = ye := Option.some.inj (hye2.symm.trans hye)
          have hne_eq : ne2 = ne := Option.some.inj (hne2.symm.trans hne)
          subst hye_eq; subst hne_eq
          obtain ⟨writes2, hargs2⟩ :=
            BeamcProofs.RouteB.Checker.StaySmfBranch.condBr_bool_writes_of_safe
              hrow2 hm hpc hcond_read hsafe
          obtain ⟨tr2, σ2, hst2, hm2, hpc2, hregs2⟩ :=
            BeamcProofs.RouteB.Checker.StaySmfBranch.condBr_bool_step
              hrow2 hm hpc hcond_read hargs2
          rw [htarget] at hpc2
          have hsafe2 := BeamcProofs.CertCheck.SmfDenoteOps.safeFrom_next hsafe hst2
          rw [hedge_eq] at hargs2
          -- Prove `EnvDenoteSmf` for `v` in `σ2.frame.regs`.
          have hwrites_len : writes2.length = sb.params.val.length := by
            have := list_mapM_opt_len hargs2
            simp [List.length_zip, hlen_pa] at this; omega
          have hagree_v : BeamcProofs.CertCheck.SmfExecAdvance.EnvDenoteSmf f entry a E v.val σ2.frame.regs := by
            intro u w0 hu hwne
            rcases hv_back u w0 hu with ⟨k, d0, hpd, hdu, hvw⟩ | ⟨hnotp, hvu⟩
            · have hk_lt : k < s1.val.length := by
                have := (List.getElem?_eq_some_iff.mp hpd).1; omega
              obtain ⟨a0, ha0⟩ : ∃ a0, s1.val[k]? = some a0 :=
                ⟨_, List.getElem?_eq_getElem hk_lt⟩
              have hveq := hvals_eq k a0 ha0
              have hw_in : a0.val < sm.env.val.length ∧ sm.env.val[a0.val]? = some w0 := by
                split at hveq
                · rename_i halt
                  have hweq := Option.some.inj (hvw.symm.trans hveq)
                  exact ⟨halt, by rw [List.getElem?_eq_getElem halt, hweq]⟩
                · have hweq := Option.some.inj (hvw.symm.trans hveq)
                  exact absurd hweq hwne
              obtain ⟨hw_lt, hden⟩ := hagree a0 w0 hw_in.2 hwne
              have harg_k : ((sb.params.val.zip s1.val).map (fun (d1, a1) =>
                  (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry d1,
                   BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry a1)))[k]? =
                  some (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry d0,
                        BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry a0) := by
                simp [List.getElem?_map, list_zip_getElem? _ _ k d0 a0 hpd ha0]
              obtain ⟨val0, hmap_k, hwk⟩ := list_mapM_opt_some_at hargs2 harg_k
              have hval0 : ¬ BeamcProofs.SsaSym.Ext.RawId f u →
                  BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena a) E w0.val =
                  some val0.2 := fun hnr_u => by
                cases hrr : (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry a0).read σ.frame.regs with
                | none => simp [hrr] at hmap_k
                | some rv =>
                  simp [hrr] at hmap_k; subst hmap_k
                  have hslot_eq : (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry a0).read σ.frame.regs =
                      σ.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry a0) := by
                    simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.operand, BeamcProofs.Spec.FullSsa.Operand.read]
                  rw [hslot_eq] at hrr
                  have hdu_eq : d0 = u := UScalar.eq_of_val_eq hdu
                  have hnr_a0 : ¬ BeamcProofs.SsaSym.Ext.RawId f a0 := by
                    by_cases h0 : arm = 0#u32
                    · simp only [h0, ite_true] at hbranch_sel
                      have hedge := hraw_f.edge b (List.mem_of_getElem? hb) then_bb s1.val sb
                        (by rw [hbterm]; left; exact ⟨rfl, by rw [hbranch_sel.2]; simp [alloc.vec.Vec.deref]⟩)
                        (by rwa [← hbranch_sel.1]) k a0 d0 ha0 hpd
                      exact fun hr_a0 => hnr_u (hdu_eq ▸ hedge.mp hr_a0)
                    · simp only [h0, ite_false] at hbranch_sel
                      have hedge := hraw_f.edge b (List.mem_of_getElem? hb) else_bb s1.val sb
                        (by rw [hbterm]; right; exact ⟨rfl, by rw [hbranch_sel.2]; simp [alloc.vec.Vec.deref]⟩)
                        (by rwa [← hbranch_sel.1]) k a0 d0 ha0 hpd
                      exact fun hr_a0 => hnr_u (hdu_eq ▸ hedge.mp hr_a0)
                  exact (hden hnr_a0).trans hrr
              have hfst_k : val0.1 = BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry d0 := by
                cases hrr : (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry a0).read σ.frame.regs with
                | none => simp [hrr] at hmap_k
                | some rv => simp [hrr] at hmap_k; rw [← hmap_k]
              refine ⟨hw_lt, fun hnr_u => ?_⟩
              rw [hregs2, hval0 hnr_u]
              have hnd_slots : (writes2.map Prod.fst).Nodup := by
                have hfst : writes2.map Prod.fst =
                    sb.params.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry) := by
                  apply List.ext_getElem?
                  intro j
                  simp only [List.getElem?_map]
                  by_cases hj : j < sb.params.val.length
                  · obtain ⟨dj, hdj⟩ : ∃ dj, sb.params.val[j]? = some dj :=
                      ⟨_, List.getElem?_eq_getElem hj⟩
                    obtain ⟨aj, haj⟩ : ∃ aj, s1.val[j]? = some aj :=
                      ⟨_, List.getElem?_eq_getElem (by omega)⟩
                    have harg_j : ((sb.params.val.zip s1.val).map (fun (d1, a1) =>
                        (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry d1,
                         BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry a1)))[j]? =
                        some (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry dj,
                              BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry aj) := by
                      simp [List.getElem?_map, list_zip_getElem? _ _ j dj aj hdj haj]
                    obtain ⟨v0, hv0_map, hwj⟩ := list_mapM_opt_some_at hargs2 harg_j
                    have hv0_fst : v0.1 = BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry dj := by
                      cases hrr : (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry aj).read σ.frame.regs with
                      | none => simp [hrr] at hv0_map
                      | some rv => simp [hrr] at hv0_map; rw [← hv0_map]
                    simp [hwj, hdj, hv0_fst]
                  · have h1 : writes2[j]? = none := List.getElem?_eq_none (by omega)
                    have h2 : sb.params.val[j]? = none := List.getElem?_eq_none (by omega)
                    simp [h1, h2]
                rw [hfst]
                exact hnd.map (fun _ _ h => BeamcProofs.Opt.Extracted.CoreToFullSsa.slot_injective entry h)
              have hmem_k : (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry d0, val0.2) ∈ writes2 := by
                rcases val0 with ⟨k0, v0⟩
                dsimp only at hfst_k
                rw [← hfst_k]
                exact List.mem_of_getElem? hwk
              have hhit := BeamcProofs.CertCheck.SmfValLinkBridge.foldl_write_hit
                writes2 σ.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry d0) val0.2
                hnd_slots hmem_k
              have hslot_du : BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry d0 =
                  BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry u := by
                have := UScalar.eq_of_val_eq hdu
                rw [this]
              rw [← hslot_du]
              exact hhit.symm
            · obtain ⟨hw_lt, hden⟩ := hagree u w0 hvu hwne
              refine ⟨hw_lt, fun hnr_u => ?_⟩
              rw [hregs2]
              have hmiss : ∀ pr ∈ writes2, pr.1 ≠ BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry u := by
                intro pr hpr heq
                obtain ⟨j, hj⟩ := List.getElem?_of_mem hpr
                obtain ⟨⟨ds, op⟩, harg_j, hmap_j⟩ := list_mapM_opt_back hargs2 hj
                simp only [List.getElem?_map] at harg_j
                cases hzp : (sb.params.val.zip s1.val)[j]? with
                | none => simp [hzp] at harg_j
                | some da =>
                  rw [hzp] at harg_j; simp at harg_j
                  have hj_lt : j < sb.params.val.length := by
                    have := (List.getElem?_eq_some_iff.mp hzp).1
                    simp [List.length_zip, hlen_pa] at this; omega
                  obtain ⟨dj, hdj⟩ : ∃ dj, sb.params.val[j]? = some dj :=
                    ⟨_, List.getElem?_eq_getElem hj_lt⟩
                  obtain ⟨aj, haj⟩ : ∃ aj, s1.val[j]? = some aj :=
                    ⟨_, List.getElem?_eq_getElem (by omega)⟩
                  have hda_eq := Option.some.inj (hzp.symm.trans (list_zip_getElem? _ _ j dj aj hdj haj))
                  subst hda_eq
                  have hpr_fst : pr.1 = BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry dj := by
                    rw [← harg_j.1, ← harg_j.2] at hmap_j
                    dsimp only at hmap_j
                    cases hrr : (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry aj).read σ.frame.regs with
                    | none => rw [hrr] at hmap_j; simp at hmap_j
                    | some rv => rw [hrr] at hmap_j; cases hmap_j; rfl
                  have := BeamcProofs.Opt.Extracted.CoreToFullSsa.slot_injective entry (hpr_fst.symm.trans heq)
                  exact hnotp j dj hdj (by rw [this])
              rw [BeamcProofs.CertCheck.SmfValLinkBridge.foldl_write_other writes2 σ.frame.regs _ hmiss]
              exact hden hnr_u
          have henvIn_v : BeamcProofs.CertCheck.SmfEnvSound.EnvInArena a
              { sm with bi := i8, idx := 0#usize, dec := i7', env := v } := by
            intro u w0 hu hwne
            have hult : u < v.val.length := (List.getElem?_eq_some_iff.mp hu).1
            have hu_bd : u ≤ UScalar.cMax .U32 := by
              have hne_val : ssa_sym.sym.NONE.val = 4294967295 := by unfold ssa_sym.sym.NONE; decide
              have hcm : UScalar.cMax .U32 = 4294967295 := rfl
              rw [hv_len] at hult
              omega
            exact (hagree_v (UScalar.ofNat u hu_bd) w0 (by simpa using hu) hwne).1
          have hhi_v : ∀ (u : Std.U32), v.val.length ≤ u.val → ¬ BeamcProofs.SsaSym.Ext.RawId f u →
              BeamcProofs.CertCheck.SmfCurSound.resolveAlias ia1.val u = ssa_sym.sym.NONE ∨
              ∀ val, ev (BeamcProofs.CertCheck.SmfCurSound.resolveAlias ia1.val u) = some val →
                σ2.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry u) = some val := by
            intro u hu hnr_u
            have hia0_hi := smf_take_branch_loop1_hi hlen (fun _ hp => by simp [alloc.vec.Vec.new] at hp) hia0
            rcases smf_take_branch_loop2_hi_resolve hia0_hi hia1 u (by omega) with hid | ⟨k, d0, w0, hpd, hvw, hdu, hres⟩
            · right
              intro val hval
              rw [hid] at hval
              rw [hhi_none u (by omega)] at hval
              cases hval
            · by_cases hwne : w0 = ssa_sym.sym.NONE
              · left
                rw [hres, hwne]
                simp [BeamcProofs.CertCheck.SmfCurSound.nodeOrig]
              · right
                have hk_lt : k < s1.val.length := by
                  have := (List.getElem?_eq_some_iff.mp hpd).1; omega
                obtain ⟨a0, ha0⟩ : ∃ a0, s1.val[k]? = some a0 :=
                  ⟨_, List.getElem?_eq_getElem hk_lt⟩
                have hveq := hvals_eq k a0 ha0
                have hw_in : a0.val < sm.env.val.length ∧ sm.env.val[a0.val]? = some w0 := by
                  split at hveq
                  · rename_i halt
                    have hweq := Option.some.inj (hvw.symm.trans hveq)
                    exact ⟨halt, by rw [List.getElem?_eq_getElem halt, hweq]⟩
                  · have hweq := Option.some.inj (hvw.symm.trans hveq)
                    exact absurd hweq hwne
                obtain ⟨_, hden⟩ := hagree a0 w0 hw_in.2 hwne
                have harg_k : ((sb.params.val.zip s1.val).map (fun (d1, a1) =>
                    (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry d1,
                     BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry a1)))[k]? =
                    some (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry d0,
                          BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry a0) := by
                  simp [List.getElem?_map, list_zip_getElem? _ _ k d0 a0 hpd ha0]
                obtain ⟨val0, hmap_k, hwk⟩ := list_mapM_opt_some_at hargs2 harg_k
                have hval0 : BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena a) E w0.val =
                    some val0.2 := by
                  cases hrr : (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry a0).read σ.frame.regs with
                  | none => simp [hrr] at hmap_k
                  | some rv =>
                    simp [hrr] at hmap_k; subst hmap_k
                    have hslot_eq : (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry a0).read σ.frame.regs =
                        σ.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry a0) := by
                      simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.operand, BeamcProofs.Spec.FullSsa.Operand.read]
                    rw [hslot_eq] at hrr
                    have hdu_eq : d0 = u := hdu
                    have hnr_a0 : ¬ BeamcProofs.SsaSym.Ext.RawId f a0 := by
                      by_cases h0 : arm = 0#u32
                      · simp only [h0, ite_true] at hbranch_sel
                        have hedge := hraw_f.edge b (List.mem_of_getElem? hb) then_bb s1.val sb
                          (by rw [hbterm]; left; exact ⟨rfl, by rw [hbranch_sel.2]; simp [alloc.vec.Vec.deref]⟩)
                          (by rwa [← hbranch_sel.1]) k a0 d0 ha0 hpd
                        exact fun hr_a0 => hnr_u (hdu_eq ▸ hedge.mp hr_a0)
                      · simp only [h0, ite_false] at hbranch_sel
                        have hedge := hraw_f.edge b (List.mem_of_getElem? hb) else_bb s1.val sb
                          (by rw [hbterm]; right; exact ⟨rfl, by rw [hbranch_sel.2]; simp [alloc.vec.Vec.deref]⟩)
                          (by rwa [← hbranch_sel.1]) k a0 d0 ha0 hpd
                        exact fun hr_a0 => hnr_u (hdu_eq ▸ hedge.mp hr_a0)
                    exact (hden hnr_a0).trans hrr
                have hfst_k : val0.1 = BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry d0 := by
                  cases hrr : (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry a0).read σ.frame.regs with
                  | none => simp [hrr] at hmap_k
                  | some rv => simp [hrr] at hmap_k; rw [← hmap_k]
                have hnd_slots : (writes2.map Prod.fst).Nodup := by
                  have hfst : writes2.map Prod.fst =
                      sb.params.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry) := by
                    apply List.ext_getElem?
                    intro j
                    simp only [List.getElem?_map]
                    by_cases hj : j < sb.params.val.length
                    · obtain ⟨dj, hdj⟩ : ∃ dj, sb.params.val[j]? = some dj :=
                        ⟨_, List.getElem?_eq_getElem hj⟩
                      obtain ⟨aj, haj⟩ : ∃ aj, s1.val[j]? = some aj :=
                        ⟨_, List.getElem?_eq_getElem (by omega)⟩
                      have harg_j : ((sb.params.val.zip s1.val).map (fun (d1, a1) =>
                          (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry d1,
                           BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry a1)))[j]? =
                          some (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry dj,
                                BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry aj) := by
                        simp [List.getElem?_map, list_zip_getElem? _ _ j dj aj hdj haj]
                      obtain ⟨v0, hv0_map, hwj⟩ := list_mapM_opt_some_at hargs2 harg_j
                      have hv0_fst : v0.1 = BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry dj := by
                        cases hrr : (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry aj).read σ.frame.regs with
                        | none => simp [hrr] at hv0_map
                        | some rv => simp [hrr] at hv0_map; rw [← hv0_map]
                      simp [hwj, hdj, hv0_fst]
                    · have h1 : writes2[j]? = none := List.getElem?_eq_none (by omega)
                      have h2 : sb.params.val[j]? = none := List.getElem?_eq_none (by omega)
                      simp [h1, h2]
                  rw [hfst]
                  exact hnd.map (fun _ _ h => BeamcProofs.Opt.Extracted.CoreToFullSsa.slot_injective entry h)
                have hmem_k : (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry d0, val0.2) ∈ writes2 := by
                  rcases val0 with ⟨k0, v0⟩
                  dsimp only at hfst_k
                  rw [← hfst_k]
                  exact List.mem_of_getElem? hwk
                have hhit := BeamcProofs.CertCheck.SmfValLinkBridge.foldl_write_hit
                  writes2 σ.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry d0) val0.2
                  hnd_slots hmem_k
                intro val hval
                rw [hres] at hval
                by_cases hval_node : ∃ ov, a.nodes.val[w0.val]? = some (.Val ov)
                · obtain ⟨ov, hov⟩ := hval_node
                  have horig : BeamcProofs.CertCheck.SmfCurSound.nodeOrig a w0 = ov := by
                    simp [BeamcProofs.CertCheck.SmfCurSound.nodeOrig, hwne, hov]
                  rw [horig] at hval
                  have hval' := hev ov val hval
                  have hden_ov : BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena a) E w0.val = some val := by
                    rw [BeamcProofs.SsaSym.denote.eq_def]
                    simp [BeamcProofs.SsaSym.Ext.absArena, List.getElem?_map, hov,
                      BeamcProofs.SsaSym.Ext.absNode, hval']
                  have hv_eq := Option.some.inj (hden_ov.symm.trans hval0)
                  rw [hregs2, ← hdu, hv_eq]
                  exact hhit
                · have hno_ov : BeamcProofs.CertCheck.SmfCurSound.nodeOrig a w0 = ssa_sym.sym.NONE := by
                    unfold BeamcProofs.CertCheck.SmfCurSound.nodeOrig
                    rw [if_neg hwne]
                    cases hg : a.nodes.val[w0.val]? with
                    | none => rfl
                    | some nd =>
                      cases nd with
                      | Val ov => exact absurd ⟨ov, hg⟩ hval_node
                      | _ => rfl
                  rw [hno_ov, hnone] at hval; cases hval
          have hfm := BeamcProofs.CertCheck.SrcMustFacts.src_must_facts_from_frame hsf
          unfold certcheck_mach.path_check.src_must_facts_from at hsf
          have hsound := BeamcProofs.CertCheck.SrcMustFacts.src_must_facts_loop0_sound
            (BeamcProofs.CertCheck.SmfPrefixSound.prefixSound_of_safe runtime p m f base entry link ev
              hraw_f hnone hcode hterm)
            (blk := i7) (idx := 0#usize) (aliases := ia1)
            (steps := 0#usize) (jumps := 0#usize) (done1 := false)
            htm hraw ht hz
            (fun _ => BeamcProofs.CertCheck.SmfStepSound.prefixAt_of_resolve
              hm2 hpc2 hsafe2 hia1_res.2
              (fun u w hw hne hnr_u v0 hv0 => by
                have hwne : w ≠ ssa_sym.sym.NONE := fun heq => by
                  subst heq; simp [BeamcProofs.CertCheck.SmfCurSound.nodeOrig] at hne
                have ⟨_, hden⟩ := hagree_v u w hw hwne
                cases hget_n : a.nodes.val[w.val]? with
                | none => simp [BeamcProofs.CertCheck.SmfCurSound.nodeOrig, hwne, hget_n] at hne
                | some n =>
                  cases n with
                  | Val ov =>
                    have hno : BeamcProofs.CertCheck.SmfCurSound.nodeOrig a w = ov := by
                      simp [BeamcProofs.CertCheck.SmfCurSound.nodeOrig, hwne, hget_n]
                    rw [hno] at hv0
                    have hden := hden hnr_u
                    rw [BeamcProofs.SsaSym.denote.eq_def] at hden
                    have haget : (BeamcProofs.SsaSym.Ext.absArena a)[w.val]? = some (.val ov.val) := by
                      simp [BeamcProofs.SsaSym.Ext.absArena, List.getElem?_map, hget_n, BeamcProofs.SsaSym.Ext.absNode]
                    rw [haget] at hden
                    dsimp only at hden
                    rw [hev ov v0 hv0] at hden
                    exact hden.symm
                  | _ => simp [BeamcProofs.CertCheck.SmfCurSound.nodeOrig, hwne, hget_n] at hne)
              hhi_v)
            hsf
          refine ⟨List.prefix_refl _, by rw [hfm]; exact htm, by rw [hfm]; exact hraw,
            hsound.1, hsound.2, ?_, fun _ => ⟨ha_small, hwf_a⟩⟩
          exact ⟨henvIn_v, fun _ => ⟨i2, sb, σ2, hi2_get, by rw [hi2_val]; exact hsb_get, hm2,
            by simpa [hi2_val] using hpc2, hsafe2, hagree_v⟩⟩

private theorem decidedTrue_of_empty {V : BeamcProofs.SsaSym.Env}
    {T : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    (h : ps.decided.val = []) : BeamcProofs.RouteB.Cut.Word.DecidedTrue V T ps :=
  fun _ hp => by rw [h] at hp; cases hp

private theorem valSem_of_prefix {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {a a' : BeamcCore.Opt.ssa_sym.sym.Arena} {E : BeamcProofs.SsaSym.W.WEnv}
    (pre : a.nodes.val <+: a'.nodes.val) (wf : BeamcProofs.RouteB.Cut.Word.ArenaWF a)
    (envT : BeamcProofs.SsaSym.EnvTyped f V)
    (h : BeamcProofs.RouteB.Cut.Word.ValSem f V a' E) :
    BeamcProofs.RouteB.Cut.Word.ValSem f V a (BeamcProofs.RouteB.Cut.Word.restrictEnv E a.nodes.val.length) := by
  have absP := BeamcProofs.RouteB.Cut.Word.absArena_pre pre
  have htyped : BeamcProofs.SsaSym.TypedOps f (BeamcProofs.SsaSym.Ext.absArena a) := by
    intro j o a0 b0 hget
    have ⟨t, ht⟩ := absP
    have hget' : (BeamcProofs.SsaSym.Ext.absArena a')[j]? = some (BeamcProofs.SsaSym.Node.op o a0 b0) ∨
        (BeamcProofs.SsaSym.Ext.absArena a')[j]? = some (BeamcProofs.SsaSym.Node.fails o a0 b0) :=
      hget.imp
        (fun hx => by rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx)
        (fun hx => by rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx)
    have hwf_edge : a0 < (BeamcProofs.SsaSym.Ext.absArena a).length ∧
        (b0 = BeamcProofs.SsaSym.NONE ∨ b0 < (BeamcProofs.SsaSym.Ext.absArena a).length) := by
      have hj := hget.elim (fun hx => (List.getElem?_eq_some_iff.mp hx).1)
        (fun hx => (List.getElem?_eq_some_iff.mp hx).1)
      have hab := wf.1 j o a0 b0 hget
      exact ⟨by omega, hab.2.imp id (fun h => by omega)⟩
    obtain ⟨ins, out, hsig, hfit⟩ := h.typed j o a0 b0 hget'
    refine ⟨ins, out, hsig, ?_⟩
    cases ins with
    | nil => exact hfit
    | cons x xs =>
      cases xs with
      | nil =>
        rw [BeamcProofs.SsaSym.Ext.laneOf_prefix absP hwf_edge.1] at hfit
        exact hfit
      | cons y ys =>
        cases ys with
        | nil =>
          rw [BeamcProofs.SsaSym.Ext.laneOf_prefix absP hwf_edge.1] at hfit
          refine ⟨hfit.1, ?_⟩
          rcases hwf_edge.2 with rfl | hblt
          · exact Or.inl rfl
          · exact hfit.2.imp id (fun hy => by rwa [← BeamcProofs.SsaSym.Ext.laneOf_prefix absP hblt])
        | cons _ _ => exact hfit
  refine ⟨fun i t v hv => ?_, htyped,
    BeamcProofs.SsaSym.denoteTyped_of_envTyped envT htyped wf.1⟩
  change (if i < a.nodes.val.length then E.valNode i else none) = some (t, v) at hv
  split at hv
  · rename_i hlt
    have same : a'.nodes.val[i]? = a.nodes.val[i]? := by
      obtain ⟨t, ht⟩ := pre; rw [← ht, List.getElem?_append_left hlt]
    have hlt_abs : i < (BeamcProofs.SsaSym.Ext.absArena a).length := by
      simpa [BeamcProofs.SsaSym.Ext.absArena] using hlt
    obtain ⟨ht, hf, hnf⟩ := h.sem i t v hv
    refine ⟨ht, fun hf' => ?_, fun hnf' => ?_⟩
    · obtain ⟨b, hvb, hdf⟩ := hf (by rwa [same])
      exact ⟨b, hvb, by rwa [← BeamcProofs.SsaSym.denoteFails_prefix V absP hlt_abs]⟩
    · rcases hnf (by rwa [same]) with hd | hdead
      · left; rwa [← BeamcProofs.SsaSym.denote_prefix V absP i hlt_abs]
      · right; exact ⟨hdead.1, hdead.2.1, hdead.2.2.imp
          (fun ⟨u, hu, hv⟩ => ⟨u, by rwa [← same], hv⟩)
          (fun ⟨k, hk, hv⟩ => ⟨k, by rwa [← same], hv⟩)⟩
  · cases hv

private theorem pathVal_of_prefix {a a' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {E : BeamcProofs.SsaSym.W.WEnv} {ρ : Nat → BitVec 64}
    (pre : a.nodes.val <+: a'.nodes.val) (kids : BeamcProofs.RouteB.Cut.Word.KidsIn a)
    (h : BeamcProofs.RouteB.Checker.MachInv.PathVal (BeamcProofs.RouteB.Checker.MachInv.wArena a') E ρ) :
    BeamcProofs.RouteB.Checker.MachInv.PathVal (BeamcProofs.RouteB.Checker.MachInv.wArena a)
      (BeamcProofs.RouteB.Cut.Word.restrictEnv E a.nodes.val.length) ρ := by
  have wpre := BeamcProofs.RouteB.Cut.Word.wArena_pre pre
  have old : ∀ {i : Nat} {x : BeamcProofs.SsaSym.W.WNode},
      (BeamcProofs.RouteB.Checker.MachInv.wArena a)[i]? = some x →
      (BeamcProofs.RouteB.Checker.MachInv.wArena a')[i]? = some x := by
    intro i x hx; obtain ⟨t, ht⟩ := wpre
    rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx
  refine ⟨fun i hl hv => ?_,
    fun i c hi => h.imm i c (old hi),
    fun i k hi => h.fresh i k (old hi),
    fun i hi => h.spEntry i (old hi),
    fun i hi => h.ctx i (old hi),
    fun i k hi => h.csr i k (old hi),
    fun i c k hi => h.callRet i c k (old hi),
    fun i c hi => h.callExc i c (old hi),
    fun i n hi => h.literal i n (old hi),
    fun i n hi => h.xentry i n (old hi),
    fun i hi => h.xret i (old hi),
    fun i n hi => h.primDesc i n (old hi),
    fun i a0 b0 hi => h.add i a0 b0 (old hi),
    fun i a0 b0 hi => h.sub i a0 b0 (old hi),
    fun i a0 b0 hi => h.band i a0 b0 (old hi),
    fun i a0 b0 hi => h.bor i a0 b0 (old hi),
    fun i a0 b0 hi => h.bxor i a0 b0 (old hi),
    fun i a0 b0 hi => h.mul i a0 b0 (old hi),
    fun i s a0 k op hi ho => h.shift i s a0 k op (old hi) ho,
    fun i a0 e m hi hm => h.load i a0 e m (old hi) hm,
    fun i c a0 b0 cond r hi hc hr => h.setCC i c a0 b0 cond r (old hi) hc hr,
    fun i k a0 b0 w hi hw => h.opaqueOp i k a0 b0 w (old hi) hw,
    fun i k a0 ei c m hi h1 h2 hei hm => h.loadNarrow i k a0 ei c m (old hi) h1 h2 (old hei) hm⟩
  obtain ⟨hli, hlt⟩ := hl
  have hwa : (BeamcProofs.RouteB.Checker.MachInv.wArena a')[i]? =
      (BeamcProofs.RouteB.Checker.MachInv.wArena a)[i]? := by
    obtain ⟨t, ht⟩ := wpre
    rw [← ht, List.getElem?_append_left (by simpa [BeamcProofs.RouteB.Checker.MachInv.wArena] using hlt)]
  obtain ⟨t, v, hvn, hrep⟩ := h.value i hli (by rwa [hwa])
  exact ⟨t, v, by change (if i < a.nodes.val.length then E.valNode i else none) = _; rw [if_pos hlt, hvn], hrep⟩

private theorem reaches_of_prefix {A A' : BeamcProofs.SsaSym.W.WArena} (hpre : A <+: A')
    {x y : Nat} (h : BeamcProofs.CertCheck.Live.Reaches A x y) :
    BeamcProofs.CertCheck.Live.Reaches A' x y := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨w, hw, hb⟩ := step
    exact .tail ih ⟨w, BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre hw, hb⟩

private theorem liveSub_of_prefix {E : BeamcProofs.SsaSym.W.WEnv}
    {a a' : BeamcCore.Opt.ssa_sym.sym.Arena} {r : Std.U32}
    (pre : a.nodes.val <+: a'.nodes.val)
    (h : BeamcProofs.RouteB.Cut.Word.LiveSub E a' r) :
    BeamcProofs.RouteB.Cut.Word.LiveSub (BeamcProofs.RouteB.Cut.Word.restrictEnv E a.nodes.val.length) a r := by
  intro z hz hzv
  have hwa := BeamcProofs.RouteB.Cut.Word.wArena_pre pre
  have hlt : z < (BeamcProofs.RouteB.Checker.MachInv.wArena a).length := by
    cases hget : (BeamcProofs.RouteB.Checker.MachInv.wArena a)[z]? with
    | none => simp [hget] at hzv
    | some _ => exact (List.getElem?_eq_some_iff.mp hget).1
  refine ⟨h z (reaches_of_prefix hwa hz) ?_, by simpa [BeamcProofs.RouteB.Checker.MachInv.wArena] using hlt⟩
  rw [BeamcProofs.CertCheck.AddSound.prefix_getElem? hwa (List.getElem?_eq_getElem hlt),
    ← List.getElem?_eq_getElem hlt]
  exact hzv

private theorem litFlag_of_prefix {a a' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ρ : Nat → BitVec 64} {l : Nat} (pre : a.nodes.val <+: a'.nodes.val)
    (h : BeamcProofs.RouteB.Cut.Word.LitFlag (BeamcProofs.RouteB.Checker.MachInv.wArena a') ρ l) :
    BeamcProofs.RouteB.Cut.Word.LitFlag (BeamcProofs.RouteB.Checker.MachInv.wArena a) ρ l := by
  have wpre := BeamcProofs.RouteB.Cut.Word.wArena_pre pre
  have old : ∀ {i : Nat} {x : BeamcProofs.SsaSym.W.WNode},
      (BeamcProofs.RouteB.Checker.MachInv.wArena a)[i]? = some x →
      (BeamcProofs.RouteB.Checker.MachInv.wArena a')[i]? = some x := fun hx =>
    BeamcProofs.CertCheck.AddSound.prefix_getElem? wpre hx
  exact ⟨fun k ci fl p q c cond hl hk hci hle hcond hfl =>
      h.1 k ci fl p q c cond (old hl) hk (old hci) hle hcond (old hfl),
    fun k ci fl p q c cond hl hk hci heq hcond hfl =>
      h.2 k ci fl p q c cond (old hl) hk (old hci) heq hcond (old hfl)⟩

private theorem is_prim_query_bar_loop_found {q : certcheck_mach.path_check.P}
    {cond ep : Std.U32} {i : Std.Usize}
    (h : certcheck_mach.path_check.is_prim_query_bar_loop q cond ep i = ok true) :
    ∃ (j : Nat) (hj : j < q.bars.val.length), i.val ≤ j ∧
      certcheck_mach.path_check.bar_is_prim_query q.bars.val[j] cond ep = ok true ∧
      ∀ (k : Nat) (hk : k < j), i.val ≤ k →
        certcheck_mach.path_check.bar_is_prim_query (q.bars.val[k]'(Nat.lt_trans hk hj)) cond ep = ok false := by
  unfold certcheck_mach.path_check.is_prim_query_bar_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun k => i.val ≤ k.val ∧
      ∀ (t : Nat) (ht : t < k.val), i.val ≤ t →
        ∃ (ht' : t < q.bars.val.length),
          certcheck_mach.path_check.bar_is_prim_query q.bars.val[t] cond ep = ok false)
    (fun r => r = true →
      ∃ (j : Nat) (hj : j < q.bars.val.length), i.val ≤ j ∧
        certcheck_mach.path_check.bar_is_prim_query q.bars.val[j] cond ep = ok true ∧
        ∀ (k : Nat) (hk : k < j), i.val ≤ k →
          certcheck_mach.path_check.bar_is_prim_query (q.bars.val[k]'(Nat.lt_trans hk hj)) cond ep = ok false)
    ?_ ?_ i true ⟨Nat.le_refl _, fun _ ht hi => by omega⟩ h rfl
  · intro k k' ⟨hle, hprev⟩ step
    unfold certcheck_mach.path_check.is_prim_query_bar_loop.body at step
    by_cases hlt : k < alloc.vec.Vec.len q.bars
    · simp only [hlt, ↓reduceIte] at step
      obtain ⟨b, hb, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨b1, hb1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases b1 with
      | true =>
        simp only [↓reduceIte] at step
        nomatch Result.ok_injective step
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at step
        obtain ⟨k2, hk2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have heq := ControlFlow.cont.inj (Result.ok_injective step)
        subst heq
        have hk2v : k2.val = k.val + 1 := BeamcProofs.CertCheck.RegRoles.add1 hk2
        obtain ⟨hlt', hb_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb
        refine ⟨by omega, fun t ht hit => ?_⟩
        by_cases htk : t < k.val
        · exact hprev t htk hit
        · have : t = k.val := by omega
          subst this
          exact ⟨hlt', by rwa [← hb_eq]⟩
    · simp only [hlt, ↓reduceIte] at step
      nomatch Result.ok_injective step
  · intro k r ⟨hle, hprev⟩ step
    unfold certcheck_mach.path_check.is_prim_query_bar_loop.body at step
    by_cases hlt : k < alloc.vec.Vec.len q.bars
    · simp only [hlt, ↓reduceIte] at step
      obtain ⟨b, hb, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨b1, hb1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases b1 with
      | true =>
        simp only [↓reduceIte] at step
        have heq := ControlFlow.done.inj (Result.ok_injective step)
        subst heq
        obtain ⟨hlt', hb_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb
        exact fun _ => ⟨k.val, hlt', hle, by rwa [← hb_eq], fun t ht hit => (hprev t ht hit).2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at step
        obtain ⟨k2, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        nomatch Result.ok_injective step
    · simp only [hlt, ↓reduceIte] at step
      have heq := ControlFlow.done.inj (Result.ok_injective step)
      subst heq
      intro hf; cases hf

private theorem is_prim_query_bar_loop_hit {q' : certcheck_mach.path_check.P}
    {cond ep : Std.U32} {j : Nat} (hj : j < q'.bars.val.length)
    (hhit : certcheck_mach.path_check.bar_is_prim_query q'.bars.val[j] cond ep = ok true) :
    ∀ (d : Nat) (i : Std.Usize), i.val + d = j →
      (∀ (k : Nat) (hk : k < j), i.val ≤ k →
        certcheck_mach.path_check.bar_is_prim_query (q'.bars.val[k]'(Nat.lt_trans hk hj)) cond ep = ok false) →
      certcheck_mach.path_check.is_prim_query_bar_loop q' cond ep i = ok true := by
  intro d
  induction d with
  | zero =>
    intro i hi _
    have hij : i.val = j := by omega
    unfold certcheck_mach.path_check.is_prim_query_bar_loop
    rw [loop]
    unfold certcheck_mach.path_check.is_prim_query_bar_loop.body
    have hlt : i < alloc.vec.Vec.len q'.bars := by
      change i.val < q'.bars.val.length; omega
    simp only [hlt, ↓reduceIte]
    have hget : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        certcheck_mach.path_check.Bar) q'.bars i = ok q'.bars.val[j] := by
      simp only [alloc.vec.Vec.index, Slice.index_usize]
      rw [show q'.bars.slice[i]? = some q'.bars.val[j] by
        change q'.bars.val[i.val]? = some q'.bars.val[j]
        rw [List.getElem?_eq_getElem (by omega)]; simp [hij]]
    rw [hget]
    simp only [Std.bind_ok, hhit, ↓reduceIte]
  | succ d ih =>
    intro i hi hfalse
    have hlt_j : i.val < j := by omega
    have hlt : i < alloc.vec.Vec.len q'.bars := by
      change i.val < q'.bars.val.length; omega
    obtain ⟨next, hadd, hnext_v⟩ := BeamcProofs.uadd_ok i 1#usize (by
      have h1v : (1#usize).val = 1 := by decide
      have hle_len : i.val + 1 ≤ q'.bars.val.length := by omega
      rw [h1v]
      have hmax : q'.bars.val.length ≤ UScalar.max UScalarTy.Usize := by
        have hp := System.Platform.numBits_eq
        rcases hp with hp | hp <;>
          simpa [Usize.max, UScalar.max_def, Usize.numBits, UScalarTy.numBits, hp] using q'.bars.property
      exact Nat.le_trans hle_len hmax)
    unfold certcheck_mach.path_check.is_prim_query_bar_loop
    rw [loop]
    unfold certcheck_mach.path_check.is_prim_query_bar_loop.body
    simp only [hlt, ↓reduceIte]
    have hget : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        certcheck_mach.path_check.Bar) q'.bars i = ok (q'.bars.val[i.val]'(Nat.lt_trans hlt_j hj)) := by
      simp only [alloc.vec.Vec.index, Slice.index_usize]
      rw [show q'.bars.slice[i]? = some (q'.bars.val[i.val]'(Nat.lt_trans hlt_j hj)) by
        change q'.bars.val[i.val]? = some (q'.bars.val[i.val]'(Nat.lt_trans hlt_j hj))
        rw [List.getElem?_eq_getElem (Nat.lt_trans hlt_j hj)]]
    have hfi := hfalse i.val hlt_j (Nat.le_refl _)
    rw [hget]
    simp only [Std.bind_ok]
    rw [hfi]
    simp only [Bool.false_eq_true, ↓reduceIte, hadd, Std.bind_ok]
    exact ih next (by rw [hnext_v, show (1#usize).val = 1 by decide]; omega)
      (fun k hk hik => hfalse k hk (by rw [hnext_v, show (1#usize).val = 1 by decide] at hik; omega))

private theorem is_prim_query_bar_of_prefix {q q' : certcheck_mach.path_check.P}
    {cond ep : Std.U32} (hpre : q.bars.val <+: q'.bars.val)
    (h : certcheck_mach.path_check.is_prim_query_bar q cond ep = ok true) :
    certcheck_mach.path_check.is_prim_query_bar q' cond ep = ok true := by
  obtain ⟨j, hj, -, hhit, hfalse⟩ := is_prim_query_bar_loop_found h
  have hj' : j < q'.bars.val.length := Nat.lt_of_lt_of_le hj hpre.length_le
  have hget : ∀ (k : Nat) (hk : k < q.bars.val.length),
      q'.bars.val[k]'(Nat.lt_of_lt_of_le hk hpre.length_le) = q.bars.val[k] := by
    intro k hk; obtain ⟨tl, htl⟩ := hpre
    simp [← htl, List.getElem_append_left hk]
  exact is_prim_query_bar_loop_hit hj' (by rw [hget j hj]; exact hhit) j 0#usize (by simp)
    (fun k hk _ => by rw [hget k (Nat.lt_trans hk hj)]; exact hfalse k hk (Nat.zero_le _))

private theorem rtg_litTuples {s : opt_verify.seg.Segment} {choices : Slice Std.U32} {cfg : SmfCtx}
    {a b : BeamcProofs.CertCheck.WalkRecord.RState}
    (h : Relation.ReflTransGen (BeamcProofs.CertCheck.WalkRecord.MStep s choices cfg) a b) :
    b.2.1.lit_tuples = a.2.1.lit_tuples := by
  induction h with
  | refl => rfl
  | tail _ step ih =>
    cases step with
    | iter _ => exact ih
    | event hte _ => exact (BeamcProofs.CertCheck.CutWalk.tgt_event_lit_tuples hte).trans ih

private theorem kidsW_ofExtractedLeaf_mem_children (n : BeamcCore.Opt.ssa_sym.sym.Node)
    {k : Std.U32} (hk : k ∈ BeamcProofs.CertCheck.EvalStable.kidsW
      (BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf n)) :
    ∃ (j : Std.Usize) (hj : j.val < 3) (arr : Array Std.U32 3#usize),
      certcheck_mach.children n = ok arr ∧ arr.val[j.val]'(by simpa [arr.property] using hj) = k := by
  have h01 : ∀ (a b : Std.U32),
      certcheck_mach.children n = ok (Array.make 3#usize [a, b, ssa_sym.sym.NONE]) →
      k = a ∨ k = b →
      ∃ (j : Std.Usize) (hj : j.val < 3) (arr : Array Std.U32 3#usize),
        certcheck_mach.children n = ok arr ∧ arr.val[j.val]'(by simpa [arr.property] using hj) = k := by
    intro a b hc hab
    rcases hab with rfl | rfl
    · exact ⟨0#usize, by decide, _, hc, by simp⟩
    · exact ⟨1#usize, by decide, _, hc, by simp⟩
  have h0 : ∀ (a : Std.U32),
      certcheck_mach.children n = ok (Array.make 3#usize [a, ssa_sym.sym.NONE, ssa_sym.sym.NONE]) →
      k = a →
      ∃ (j : Std.Usize) (hj : j.val < 3) (arr : Array Std.U32 3#usize),
        certcheck_mach.children n = ok arr ∧ arr.val[j.val]'(by simpa [arr.property] using hj) = k := by
    intro a hc ha; subst ha
    exact ⟨0#usize, by decide, _, hc, by simp⟩
  have hopaque : ∀ (o x y : Std.U32) {k' : Std.U32},
      k' ∈ BeamcProofs.CertCheck.EvalStable.kidsW
        (BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf (.Opaque o x y)) →
      k' = x ∨ k' = y := by
    intro o x y k' hk'
    unfold BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf
      BeamcProofs.RouteB.Checker.MachInv.decodeLeaf at hk'
    dsimp only at hk'
    by_cases h1 : o.val = 61863 ∧ x.val = 4294967295 ∧ y.val = 4294967295
    · rw [if_pos h1] at hk'; simp [BeamcProofs.CertCheck.EvalStable.kidsW] at hk'
    · rw [if_neg h1] at hk'
      by_cases h2 : 509607936 ≤ o.val ∧ o.val - 509607936 < 65536 ∧ x.val = 4294967295 ∧ y.val = 4294967295
      · rw [if_pos h2] at hk'; simp [BeamcProofs.CertCheck.EvalStable.kidsW] at hk'
      · rw [if_neg h2] at hk'
        by_cases h3 : 506462208 ≤ o.val ∧ o.val - 506462208 < 256 ∧ y.val = 4294967295
        · rw [if_pos h3] at hk'; simp [BeamcProofs.CertCheck.EvalStable.kidsW] at hk'
          exact Or.inl hk'
        · rw [if_neg h3] at hk'
          simp [BeamcProofs.SsaSym.W.ofExtracted, BeamcProofs.CertCheck.EvalStable.kidsW] at hk'
          exact hk'
  cases n with
  | Opaque o x y => exact h01 x y rfl (hopaque o x y hk)
  | _ =>
    simp only [BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf,
      BeamcProofs.RouteB.Checker.MachInv.decodeLeaf,
      BeamcProofs.SsaSym.W.ofExtracted, Option.getD,
      BeamcProofs.CertCheck.EvalStable.kidsW, List.mem_cons, List.not_mem_nil, or_false] at hk
    all_goals first
      | exact h01 _ _ rfl hk
      | exact h0 _ rfl hk
      | exact absurd hk (by simp)

private theorem usize3_val : (3#usize).val = 3 := by decide

private theorem smf_tail_ok_loop0_loop0_sound {ok1 : Bool} {i : Std.Usize}
    {k : Array Std.U32 3#usize} {need : Std.U32} {j : Std.Usize}
    (h : certcheck_mach.smf_tail_ok_loop0_loop0 ok1 i k need j = ok true) :
    ok1 = true ∧ ∀ (jj : Nat) (hjj : jj < 3), j.val ≤ jj →
      let c := k.val[jj]'(by have := k.property; rw [usize3_val] at this; omega)
      c ≠ ssa_sym.sym.NONE → c.val < i.val := by
  unfold certcheck_mach.smf_tail_ok_loop0_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (p : Bool × Std.Usize) =>
      (p.1 = true → ok1 = true) ∧
      (p.1 = true → ∀ (jj : Nat) (hjj : jj < 3), j.val ≤ jj → jj < p.2.val →
        let c := k.val[jj]'(by have := k.property; rw [usize3_val] at this; omega)
        c ≠ ssa_sym.sym.NONE → c.val < i.val))
    (fun r => r = true → ok1 = true ∧ ∀ (jj : Nat) (hjj : jj < 3), j.val ≤ jj →
      let c := k.val[jj]'(by have := k.property; rw [usize3_val] at this; omega)
      c ≠ ssa_sym.sym.NONE → c.val < i.val)
    ?_ ?_ (ok1, j) true ⟨id, fun _ _ _ hle hlt => absurd (Nat.lt_of_le_of_lt hle hlt) (Nat.lt_irrefl _)⟩ h rfl
  · rintro ⟨okc, jc⟩ ⟨okn, jn⟩ ⟨h1, h2⟩ step
    unfold certcheck_mach.smf_tail_ok_loop0_loop0.body at step
    dsimp only at h1 h2 step ⊢
    by_cases hlt : jc < 3#usize
    · simp only [hlt, ↓reduceIte] at step
      obtain ⟨c, hc, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨ok2, hok2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨j1, hj1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have heq := ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hj1v : j1.val = jc.val + 1 := BeamcProofs.CertCheck.RegRoles.add1 hj1
      have hjc_lt : jc.val < k.val.length := by
        have := k.property; rw [usize3_val] at this; have : jc.val < (3#usize).val := hlt; rw [usize3_val] at this; omega
      have hcv : c = k.val[jc.val]'hjc_lt := by
        unfold Array.index_usize at hc
        cases hg : k.val[jc.val]? with
        | none =>
          rw [List.getElem?_eq_getElem hjc_lt] at hg; cases hg
        | some x =>
          rw [show (k[jc]? : Option Std.U32) = k.val[jc.val]? from rfl, hg] at hc
          have := Result.ok_injective hc
          rw [List.getElem?_eq_getElem hjc_lt] at hg
          exact this.symm.trans (Option.some.inj hg.symm)
      have hok2_imp : ok2 = true → okc = true ∧ (c ≠ ssa_sym.sym.NONE → c.val < i.val) := by
        intro ht
        rw [ht] at hok2
        by_cases hnone : c = ssa_sym.sym.NONE
        · simp only [hnone, ↓reduceIte] at hok2
          split at hok2
          · obtain ⟨i2, -, hok2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hok2
            obtain ⟨i3, -, hok2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hok2
            split at hok2
            · cases Result.ok_injective hok2
            · exact ⟨Result.ok_injective hok2, fun hn => absurd hnone hn⟩
          · exact ⟨Result.ok_injective hok2, fun hn => absurd hnone hn⟩
        · simp only [hnone, ↓reduceIte] at hok2
          obtain ⟨i2, hi2, hok2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hok2
          have hi2v : i2.val = c.val := by
            have := Result.ok_injective hi2; subst this
            exact BeamcProofs.CertCheck.ArenaFactsOk.cast_u32_usize c
          split at hok2
          · cases Result.ok_injective hok2
          · rename_i hge
            exact ⟨Result.ok_injective hok2, fun _ => by
              have : ¬ (i2.val ≥ i.val) := by simpa using hge
              omega⟩
      refine ⟨fun ht => h1 (hok2_imp ht).1, fun ht jj hjj hle hlt' => ?_⟩
      by_cases hjjc : jj < jc.val
      · exact h2 (hok2_imp ht).1 jj hjj hle hjjc
      · have he : jj = jc.val := by omega
        subst he
        simpa [← hcv] using (hok2_imp ht).2
    · simp only [hlt, ↓reduceIte] at step
      nomatch Result.ok_injective step
  · rintro ⟨okc, jc⟩ r ⟨h1, h2⟩ step
    unfold certcheck_mach.smf_tail_ok_loop0_loop0.body at step
    dsimp only at h1 h2 step ⊢
    by_cases hlt : jc < 3#usize
    · simp only [hlt, ↓reduceIte] at step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      nomatch Result.ok_injective step
    · simp only [hlt, ↓reduceIte] at step
      have heq := ControlFlow.done.inj (Result.ok_injective step)
      subst heq
      intro ht
      exact ⟨h1 ht, fun jj hjj hle => h2 ht jj hjj hle (by
        have : ¬ (jc.val < (3#usize).val) := by simpa using hlt
        rw [usize3_val] at this; omega)⟩

private theorem smf_tail_ok_kids_lits_typed
    {S : Nat → Prop} {f : BeamcCore.Opt.ssa.SsaFunction}
    {a0 a1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    (hpre : a0.nodes.val <+: a1.nodes.val)
    (hkids0 : BeamcProofs.RouteB.Cut.Word.KidsIn a0)
    (hlits0 : BeamcProofs.RouteB.Cut.Word.LitsIn S a0)
    (htyped0 : BeamcProofs.SsaSym.TypedOps f (BeamcProofs.SsaSym.Ext.absArena a0))
    (htail : certcheck_mach.smf_tail_ok a1 f (alloc.vec.Vec.len a0.nodes) = ok true) :
    BeamcProofs.RouteB.Cut.Word.KidsIn a1 ∧
    BeamcProofs.RouteB.Cut.Word.LitsIn S a1 ∧
    BeamcProofs.SsaSym.TypedOps f (BeamcProofs.SsaSym.Ext.absArena a1) := by
  unfold certcheck_mach.smf_tail_ok at htail
  obtain ⟨maxN, hmaxN, htail⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htail
  split at htail
  · cases Result.ok_injective htail
  · rename_i hlen_le_max
    obtain ⟨raw, -, htail⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htail
    have hloop : ∀ (k : Nat) (n : BeamcCore.Opt.ssa_sym.sym.Node),
        a0.nodes.val.length ≤ k → a1.nodes.val[k]? = some n →
        (∃ arr, certcheck_mach.children n = ok arr ∧
          ∀ (jj : Nat) (hjj : jj < 3),
            let c := arr.val[jj]'(by have := arr.property; rw [usize3_val] at this; omega)
            c ≠ ssa_sym.sym.NONE → c.val < k) ∧
        (∀ l, n ≠ .Literal l) ∧
        certcheck_mach.node_typed a1 f raw.deref n = ok true := by
      unfold certcheck_mach.smf_tail_ok_loop0 at htail
      have hres := BeamcProofs.Opt.Escape.loop_success _
        (fun (p : Bool × Std.Usize) =>
          p.1 = true → a0.nodes.val.length ≤ p.2.val ∧
          ∀ (k : Nat) (n : BeamcCore.Opt.ssa_sym.sym.Node),
            a0.nodes.val.length ≤ k → k < p.2.val → a1.nodes.val[k]? = some n →
            (∃ arr, certcheck_mach.children n = ok arr ∧
              ∀ (jj : Nat) (hjj : jj < 3),
                let c := arr.val[jj]'(by have := arr.property; rw [usize3_val] at this; omega)
                c ≠ ssa_sym.sym.NONE → c.val < k) ∧
            (∀ l, n ≠ .Literal l) ∧
            certcheck_mach.node_typed a1 f raw.deref n = ok true)
        (fun r => r = true → ∀ (k : Nat) (n : BeamcCore.Opt.ssa_sym.sym.Node),
          a0.nodes.val.length ≤ k → a1.nodes.val[k]? = some n →
          (∃ arr, certcheck_mach.children n = ok arr ∧
            ∀ (jj : Nat) (hjj : jj < 3),
              let c := arr.val[jj]'(by have := arr.property; rw [usize3_val] at this; omega)
              c ≠ ssa_sym.sym.NONE → c.val < k) ∧
          (∀ l, n ≠ .Literal l) ∧
          certcheck_mach.node_typed a1 f raw.deref n = ok true)
        ?_ ?_ (true, alloc.vec.Vec.len a0.nodes) true
        (fun _ => ⟨Nat.le_refl _, fun _ _ hle hlt => absurd (Nat.lt_of_le_of_lt hle hlt) (Nat.lt_irrefl _)⟩) htail rfl
      · exact hres
      · rintro ⟨okc, ic⟩ ⟨okn, in_⟩ hinv step
        unfold certcheck_mach.smf_tail_ok_loop0.body at step
        dsimp only at hinv step ⊢
        by_cases hlt : ic < alloc.vec.Vec.len a1.nodes
        · simp only [hlt, ↓reduceIte] at step
          cases okc with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at step
            nomatch Result.ok_injective step
          | true =>
            simp only [↓reduceIte] at step
            obtain ⟨n, hn, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨arr, harr, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨need, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨ok2, hok2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨b1, hb1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨ok3, hok3, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨b2, hb2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨ok4, hok4, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨i2, hi2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            have heq := ControlFlow.cont.inj (Result.ok_injective step)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            intro h4t
            have ⟨hb2t, hok3t⟩ : b2 = true ∧ ok3 = true := by
              rw [h4t] at hok4
              split at hok4
              · exact ⟨by simpa, Result.ok_injective hok4⟩
              · cases Result.ok_injective hok4
            have ⟨hb1f, hok2t⟩ : b1 = false ∧ ok2 = true := by
              rw [hok3t] at hok3
              split at hok3
              · cases Result.ok_injective hok3
              · rename_i hbf
                exact ⟨Bool.eq_false_iff.mpr hbf, Result.ok_injective hok3⟩
            have hnotlit : ∀ l, n ≠ .Literal l := by
              intro l hl; subst hl; simp at hb1
              rw [hb1] at hb1f; cases hb1f
            rw [hok2t] at hok2
            have hkids_i := (smf_tail_ok_loop0_loop0_sound hok2).2
            obtain ⟨hinv_le, hinv_all⟩ := hinv rfl
            have hi2v : i2.val = ic.val + 1 := BeamcProofs.CertCheck.RegRoles.add1 hi2
            obtain ⟨hlt_n, hget_n⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hn
            refine ⟨by omega, fun k n' hk_le hk_lt hk_get => ?_⟩
            by_cases hki : k < ic.val
            · exact hinv_all k n' hk_le hki hk_get
            · have hke : k = ic.val := by omega
              subst hke
              have hn_eq : n' = n := Option.some.inj (hk_get.symm.trans (by
                rw [List.getElem?_eq_getElem hlt_n]; exact congrArg some hget_n.symm))
              subst hn_eq
              exact ⟨⟨arr, harr, fun jj hjj => hkids_i jj hjj (Nat.zero_le _)⟩, hnotlit,
                by rwa [← hb2t]⟩
        · simp only [hlt, ↓reduceIte] at step
          nomatch Result.ok_injective step
      · rintro ⟨okc, ic⟩ r hinv step
        unfold certcheck_mach.smf_tail_ok_loop0.body at step
        dsimp only at hinv step ⊢
        by_cases hlt : ic < alloc.vec.Vec.len a1.nodes
        · simp only [hlt, ↓reduceIte] at step
          cases okc with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at step
            have heq := ControlFlow.done.inj (Result.ok_injective step)
            subst heq; intro hf; cases hf
          | true =>
            simp only [↓reduceIte] at step
            obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            nomatch Result.ok_injective step
        · simp only [hlt, ↓reduceIte] at step
          have heq := ControlFlow.done.inj (Result.ok_injective step)
          subst heq
          intro hokt k n hk_le hk_get
          have hge : ¬ (ic.val < a1.nodes.val.length) := by simpa [alloc.vec.Vec.len] using hlt
          have hkl : k < a1.nodes.val.length := (List.getElem?_eq_some_iff.mp hk_get).1
          exact (hinv hokt).2 k n hk_le (by omega) hk_get
    refine ⟨?_, ?_, ?_⟩
    · intro x w hw k hk hne
      by_cases hx : x < a0.nodes.val.length
      · have hw0 : (BeamcProofs.RouteB.Checker.MachInv.wArena a0)[x]? = some w := by
          have wpre := BeamcProofs.RouteB.Cut.Word.wArena_pre hpre
          have hxl : x < (BeamcProofs.RouteB.Checker.MachInv.wArena a0).length := by
            simpa [BeamcProofs.RouteB.Checker.MachInv.wArena] using hx
          rw [BeamcProofs.CertCheck.AddSound.prefix_getElem? wpre (List.getElem?_eq_getElem hxl),
            ← List.getElem?_eq_getElem hxl] at hw
          exact hw
        exact hkids0 x w hw0 k hk hne
      · have hx_ge : a0.nodes.val.length ≤ x := by omega
        cases hn : a1.nodes.val[x]? with
        | none => simp [BeamcProofs.RouteB.Checker.MachInv.wArena, hn] at hw
        | some n =>
          have hweq : BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf n = w := by
            simp [BeamcProofs.RouteB.Checker.MachInv.wArena, hn] at hw; exact hw
          subst hweq
          obtain ⟨⟨arr, harr, hkids⟩, -, -⟩ := hloop x n hx_ge hn
          obtain ⟨j, hj, arr', harr', hval⟩ := kidsW_ofExtractedLeaf_mem_children n hk
          rw [harr] at harr'; cases Result.ok_injective harr'
          simpa [hval] using hkids j.val hj (by simpa [hval] using hne)
    · intro i l hi
      by_cases hlt : i < a0.nodes.val.length
      · obtain ⟨tl, htl⟩ := hpre
        rw [← htl, List.getElem?_append_left hlt] at hi
        exact hlits0 i l hi
      · exact absurd rfl ((hloop i (.Literal l) (by omega) hi).2.1 l)
    · rw [BeamcProofs.SsaSym.Ext.typedOps_iff]
      intro j o a b hj
      by_cases hlt : j < a0.nodes.val.length
      · rw [BeamcProofs.SsaSym.Ext.typedOps_iff] at htyped0
        have habs_pre := BeamcProofs.RouteB.Cut.Word.absArena_pre hpre
        have hjl : j < (BeamcProofs.SsaSym.Ext.absArena a0).length := by
          simpa [BeamcProofs.SsaSym.Ext.absArena] using hlt
        have ⟨tl, htl⟩ := habs_pre
        have hj0 : (BeamcProofs.SsaSym.Ext.absArena a0)[j]? = some (.op o a b) ∨
            (BeamcProofs.SsaSym.Ext.absArena a0)[j]? = some (.fails o a b) := by
          simpa [← htl, List.getElem?_append_left hjl] using hj
        have hop0 := htyped0 j o a b hj0
        have hkid_lt : (a = BeamcProofs.SsaSym.NONE ∨ a < j) ∧ (b = BeamcProofs.SsaSym.NONE ∨ b < j) := by
          have hj_eq : (BeamcProofs.SsaSym.Ext.absArena a0)[j]? = some (.op o a b) ∨
              (BeamcProofs.SsaSym.Ext.absArena a0)[j]? = some (.fails o a b) := hj0
          rw [BeamcProofs.SsaSym.Ext.absArena_get] at hj_eq
          cases hn : a0.nodes.val[j]? with
          | none => simp [hn] at hj_eq
          | some n =>
            have hw : (BeamcProofs.RouteB.Checker.MachInv.wArena a0)[j]? =
                some (BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf n) := by
              simp [BeamcProofs.RouteB.Checker.MachInv.wArena, hn]
            have hk0 := hkids0 j _ hw
            have hmem : ∀ (u : Std.U32),
                u ∈ BeamcProofs.CertCheck.EvalStable.kidsW (BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf n) →
                u.val = BeamcProofs.SsaSym.NONE ∨ u.val < j := fun u hu => by
              by_cases h1 : u = ssa_sym.sym.NONE
              · exact .inl (by
                  have hnv : ssa_sym.sym.NONE.val = BeamcProofs.SsaSym.NONE :=
                    BeamcProofs.CertCheck.AddSound.none_val
                  rw [← hnv]; exact congrArg (·.val) h1)
              · exact .inr (hk0 u hu h1)
            cases n <;> simp only [BeamcProofs.SsaSym.Ext.absNode, hn, Option.map_some, Option.some.injEq] at hj_eq
            case Op o' x y =>
              have hxy : (x ∈ BeamcProofs.CertCheck.EvalStable.kidsW
                  (BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf (.Op o' x y))) ∧
                (y ∈ BeamcProofs.CertCheck.EvalStable.kidsW
                  (BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf (.Op o' x y))) := by
                simp [BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf,
                  BeamcProofs.RouteB.Checker.MachInv.decodeLeaf,
                  BeamcProofs.SsaSym.W.ofExtracted, BeamcProofs.CertCheck.EvalStable.kidsW]
              rcases hj_eq with hj_eq | hj_eq
              · by_cases h14 : o'.val = 14
                · rw [if_pos h14] at hj_eq; cases hj_eq; exact ⟨hmem y hxy.2, hmem x hxy.1⟩
                · rw [if_neg h14] at hj_eq; cases hj_eq; exact ⟨hmem x hxy.1, hmem y hxy.2⟩
              · by_cases h14 : o'.val = 14
                · rw [if_pos h14] at hj_eq; cases hj_eq
                · rw [if_neg h14] at hj_eq; cases hj_eq
            case Fails o' x y =>
              have hxy : (x ∈ BeamcProofs.CertCheck.EvalStable.kidsW
                  (BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf (.Fails o' x y))) ∧
                (y ∈ BeamcProofs.CertCheck.EvalStable.kidsW
                  (BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf (.Fails o' x y))) := by
                simp [BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf,
                  BeamcProofs.RouteB.Checker.MachInv.decodeLeaf,
                  BeamcProofs.SsaSym.W.ofExtracted, BeamcProofs.CertCheck.EvalStable.kidsW]
              rcases hj_eq with hj_eq | hj_eq
              · cases hj_eq
              · cases hj_eq; exact ⟨hmem x hxy.1, hmem y hxy.2⟩
            all_goals
              rcases hj_eq with hj_eq | hj_eq <;> cases hj_eq
        have hlen_a1 : a1.nodes.val.length ≤ maxN.val := by
          change ¬ (a1.nodes.val.length > maxN.val) at hlen_le_max; omega
        have hlane_eq : ∀ u, (u = BeamcProofs.SsaSym.NONE ∨ u < j) →
            BeamcProofs.SsaSym.laneOf f (BeamcProofs.SsaSym.Ext.absArena a0) u =
            BeamcProofs.SsaSym.laneOf f (BeamcProofs.SsaSym.Ext.absArena a1) u := by
          intro u hu
          rcases hu with rfl | hult
          · have hm : maxN.val ≤ 2 ^ 20 := by
              rw [BeamcProofs.CertCheck.ArenaFacts.max_nodes_eq] at hmaxN
              have := Result.ok_injective hmaxN
              subst this; decide
            have h0le := hpre.length_le
            have hn0 : (BeamcProofs.SsaSym.Ext.absArena a0)[BeamcProofs.SsaSym.NONE]? = none :=
              List.getElem?_eq_none (by simp only [BeamcProofs.SsaSym.Ext.absArena, List.length_map, BeamcProofs.SsaSym.NONE]; omega)
            have hn1 : (BeamcProofs.SsaSym.Ext.absArena a1)[BeamcProofs.SsaSym.NONE]? = none :=
              List.getElem?_eq_none (by simp only [BeamcProofs.SsaSym.Ext.absArena, List.length_map, BeamcProofs.SsaSym.NONE]; omega)
            simp [BeamcProofs.SsaSym.laneOf, hn0, hn1]
          · exact (BeamcProofs.SsaSym.Ext.laneOf_prefix habs_pre
              (by simpa [BeamcProofs.SsaSym.Ext.absArena] using Nat.lt_trans hult hlt)).symm
        exact BeamcProofs.SsaSym.Ext.OpFits.congr
          (hlane_eq a hkid_lt.1) (hlane_eq b hkid_lt.2) Iff.rfl hop0
      · rw [BeamcProofs.SsaSym.Ext.absArena_get] at hj
        rcases hn : a1.nodes.val[j]? with _ | n
        · rw [hn] at hj; rcases hj with hj | hj <;> cases hj
        rw [hn] at hj
        have t := (hloop j n (by omega) hn).2.2
        rcases hj with hj | hj
        · have hj : BeamcProofs.SsaSym.Ext.absNode n = .op o a b := Option.some.inj hj
          cases n with
          | Op o' x y =>
            unfold certcheck_mach.node_typed at t
            try dsimp only at t
            split at t
            · rename_i h14
              have v14 : o'.val = 14 := by rw [h14]; simp [ssa_sym.ssa.OP_MAKE_TUPLE]
              simp [BeamcProofs.SsaSym.Ext.absNode, v14] at hj
              have s := BeamcProofs.CertCheck.TypedOpsOk.op_fits_spec t
              rw [v14] at s
              obtain ⟨rfl, rfl, rfl⟩ := hj
              exact s
            · rename_i h14
              have v14 : ¬ o'.val = 14 := fun e =>
                h14 (UScalar.eq_of_val_eq (by rw [e]; simp [ssa_sym.ssa.OP_MAKE_TUPLE]))
              simp [BeamcProofs.SsaSym.Ext.absNode, v14] at hj
              obtain ⟨rfl, rfl, rfl⟩ := hj
              exact BeamcProofs.CertCheck.TypedOpsOk.op_fits_spec t
          | _ => exact absurd hj (by simp [BeamcProofs.SsaSym.Ext.absNode])
        · have hj : BeamcProofs.SsaSym.Ext.absNode n = .fails o a b := Option.some.inj hj
          cases n with
          | Fails o' x y =>
            simp [BeamcProofs.SsaSym.Ext.absNode] at hj
            obtain ⟨rfl, rfl, rfl⟩ := hj
            exact BeamcProofs.CertCheck.TypedOpsOk.op_fits_spec t
          | Op o' x y =>
            simp [BeamcProofs.SsaSym.Ext.absNode] at hj
            split at hj <;> cases hj
          | _ => exact absurd hj (by simp [BeamcProofs.SsaSym.Ext.absNode])

private theorem walkRun_done_true
    {s : opt_verify.seg.Segment} {choices : Slice Std.U32} {cfg : SmfCtx}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    {q0 : SmfState} {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps : certcheck_mach.path_check.P} {q : SmfState}
    (hw_d : BeamcProofs.CertCheck.CutWalk.WalkRun s choices cfg x0 ps0 q0 n y ps q)
    (hd0 : q0.1.done = true) :
    q.1.done = true ∧ q.1.env = q0.1.env := by
  induction hw_d with
  | refl => exact ⟨hd0, rfl⟩
  | iter _ _ ih => exact ih
  | event _ _ hsmf_e0 ih =>
    obtain ⟨_, _, _, _, hmay0⟩ := hsmf_e0
    unfold certcheck_mach.path_check.maybe_advance_smf at hmay0
    simp [ih.1] at hmay0
    obtain ⟨-, hq2_eq⟩ := hmay0
    rw [← hq2_eq]; exact ih

private theorem smf_cur_init_done_of_vt_gt
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {st : certcheck_mach.MState} {start_blk : Std.Usize}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {smf : certcheck_mach.path_check.SmfCur}
    (h : certcheck_mach.path_check.smf_cur_init ar f st start_blk pc = ok smf)
    (hgt : ssa_sym.sym.NONE.val < f.val_types.val.length) :
    smf.done = true := by
  unfold certcheck_mach.path_check.smf_cur_init at h
  rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
  rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
  rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
  split at h
  · have hr := Result.ok_injective h; subst hr; rfl
  · rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
    rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
    split at h
    · have hr := Result.ok_injective h; subst hr; rfl
    · dsimp only at h
      split at h
      · have hr := Result.ok_injective h; subst hr; rfl
      · rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨i5, hi5, h⟩ := h
        have hr := Result.ok_injective h; subst hr
        have hi5v : i5.val = ssa_sym.sym.NONE.val := by
          have := Result.ok_injective hi5; subst this
          exact BeamcProofs.CertCheck.ArenaFactsOk.cast_u32_usize ssa_sym.sym.NONE
        show decide (alloc.vec.Vec.len f.val_types ≥ i5) = true
        simp only [decide_eq_true_eq]
        change i5.val ≤ f.val_types.val.length
        omega

private theorem epochOk_of_prefix {S : Nat → Prop} {f : BeamcCore.Opt.ssa.SsaFunction}
    {V : BeamcProofs.SsaSym.Env} {a a' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {q q' : certcheck_mach.path_check.P} {ep : Std.U32}
    (pre : a.nodes.val <+: a'.nodes.val)
    (kids : BeamcProofs.RouteB.Cut.Word.KidsIn a)
    (wf : BeamcProofs.RouteB.Cut.Word.ArenaWF a)
    (envT : BeamcProofs.SsaSym.EnvTyped f V)
    (hgcs : ∀ g ∈ q'.gc_epochs.val, g ∈ q.gc_epochs.val ∨ ep.val < g.val)
    (hfloor : ∀ floor, certcheck_mach.path_check.gc_floor (alloc.vec.Vec.deref q.gc_epochs) ep = ok floor →
      certcheck_mach.path_check.gc_floor (alloc.vec.Vec.deref q'.gc_epochs) ep = ok floor)
    (hal : ∀ alv, certcheck_mach.path_check.alive_at q ep = ok alv →
      ∃ alv', certcheck_mach.path_check.alive_at q' ep = ok alv' ∧
        ∀ u ∈ alv.val, u ∈ alv'.val ∧ u.val < a.nodes.val.length)
    (hnow : ∀ now, certcheck_mach.path_check.lits_at q ep = ok now →
      ∃ now', certcheck_mach.path_check.lits_at q' ep = ok now' ∧
        ∀ p ∈ now.v.val, p ∈ now'.v.val ∧ p.1.val < a.nodes.val.length)
    (hlat : ∀ step lit pol, (step, lit, pol, ep) ∈ q.lit_at.val →
      (step, lit, pol, ep) ∈ q'.lit_at.val ∧ lit.val < a.nodes.val.length)
    (hlt_tups : q.lit_tuples = q'.lit_tuples)
    (hbars : ∀ cond ep, certcheck_mach.path_check.is_prim_query_bar q cond ep = ok true →
      certcheck_mach.path_check.is_prim_query_bar q' cond ep = ok true)
    (h : BeamcProofs.RouteB.Cut.Word.EpochOk S f V a' q' ep) :
    BeamcProofs.RouteB.Cut.Word.EpochOk S f V a q ep := by
  obtain ⟨Ew, ρ, pv, hep, vs, es, al, lts, inner, cmp, ltT, pb⟩ := h
  have wpre := BeamcProofs.RouteB.Cut.Word.wArena_pre pre
  let Ew' := BeamcProofs.RouteB.Cut.Word.restrictEnv Ew a.nodes.val.length
  refine ⟨Ew', ρ, pathVal_of_prefix pre kids pv, hep, valSem_of_prefix pre wf envT vs,
    ⟨es.toEnvSide.keep rfl rfl rfl rfl (fun _ _ h => h),
      fun y hy => es.span y ⟨hy.1, fun g hg => (hgcs g hg).elim (hy.2 g) (fun h => .inr (by rw [hep]; exact h))⟩⟩,
    fun alv ha u hu => by
      obtain ⟨alv', ha', hsub⟩ := hal alv ha
      obtain ⟨hmem', hlt'⟩ := hsub u hu
      exact ⟨⟨(al alv' ha' u hmem').1, hlt'⟩, hlt'⟩,
    fun now hn => by
      obtain ⟨now', hn', hsub⟩ := hnow now hn
      obtain ⟨lt', ll', -, lf'⟩ := lts now' hn'
      exact ⟨fun p hp => lt' p (hsub p hp).1,
        fun p hp => liveSub_of_prefix pre (ll' p (hsub p hp).1),
        fun p hp => (hsub p hp).2,
        fun p hp => litFlag_of_prefix pre (lf' p (hsub p hp).1)⟩,
    fun step lit pol hm => by
      obtain ⟨hm', hlt'⟩ := hlat step lit pol hm
      obtain ⟨lt', ls', -, lf'⟩ := inner step lit pol hm'
      exact ⟨lt', liveSub_of_prefix pre ls', hlt', litFlag_of_prefix pre lf'⟩,
    fun floor hf lit i k a0 b0 e n x hlit hreach hop hk hx he hn hfl hle va vb hva hvb => by
      have hf' := hfloor floor hf
      have hlit' : BeamcProofs.RouteB.Cut.Word.EpochLit q' ep lit := by
        obtain ⟨step, pol, hm⟩ := hlit
        exact ⟨step, pol, (hlat step lit pol hm).1⟩
      exact cmp floor hf' lit i k a0 b0 e n x hlit' (reaches_of_prefix wpre hreach)
        (BeamcProofs.CertCheck.AddSound.prefix_getElem? wpre hop) hk hx he hn hfl hle va vb hva hvb,
    by rw [BeamcProofs.RouteB.Cut.Word.LitTuplesOk, hlt_tups]; exact ltT,
    fun cond v hv hlv hq t w hvn => by
      have hlt_c := hlv.2
      have hvn' : Ew.valNode cond.val = some (t, w) := by
        simpa [Ew', BeamcProofs.RouteB.Cut.Word.restrictEnv, hlt_c] using hvn
      have hq' : certcheck_mach.path_check.is_prim_query_bar q' cond ep = ok true :=
        hbars cond ep hq
      exact pb cond v (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hv) hlv.1 hq' t w hvn'⟩

private theorem bars_epoch_le_walkRun (R : BeamcProofs.SsaSym.W.Reads)
    {s : opt_verify.seg.Segment} {choices : Slice Std.U32} {cfg : BeamcProofs.CertCheck.CutWalk.SmfCtx}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    {q0 : BeamcProofs.CertCheck.CutWalk.SmfState}
    {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps : certcheck_mach.path_check.P} {q : BeamcProofs.CertCheck.CutWalk.SmfState}
    (hr0 : x0.2.2.2.2 = true)
    (hb0 : ∀ bar ∈ ps0.bars.val, bar.epoch.val ≤ x0.2.1.epoch.val)
    (hw : BeamcProofs.CertCheck.CutWalk.WalkRun s choices cfg x0 ps0 q0 n y ps q) :
    (y.2.2.2.2 = true → ∀ bar ∈ ps.bars.val, bar.epoch.val ≤ y.2.1.epoch.val) ∧
    (y.2.2.2.2 = false → ∀ ar2 st2 ps' cur2,
      certcheck_mach.path_check.tgt_event y.1 s y.2.1 ps y.2.2.1 y.2.2.2.1 =
        ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) →
      ∀ bar ∈ ps'.bars.val, bar.epoch.val ≤ st2.epoch.val) := by
  induction hw with
  | refl =>
    exact ⟨fun _ => hb0, fun h => by rw [hr0] at h; cases h⟩
  | @iter n y z ps q _ hi ih =>
    have hy : y.2.2.2.2 = true := BeamcProofs.RouteB.Checker.Walk.iter_running hi
    have hprev := ih.1 hy
    rcases y with ⟨ar, st, cur, ev, run⟩
    rcases z with ⟨ar', st', cur', ev', run'⟩
    simp only at hy hprev ⊢
    subst hy
    refine ⟨fun hrun' => ?_, fun hrun' ar2 st2 ps' cur2 hte => ?_⟩
    · subst hrun'
      rcases hs : s.steps.val[cur.step.val]? with _ | stp
      · obtain ⟨est, -, -⟩ := BeamcProofs.CertCheck.WalkRecord.iter_nostep_bad hi hs
        intro bar hbar; rw [est]; exact hprev bar hbar
      · rcases BeamcProofs.CertCheck.WalkEpoch.iter_epoch R s choices stp hi hs (fun hf => by cases hf) with
          ⟨e1, -⟩ | ⟨⟨hf, -⟩, -⟩
        · intro bar hbar; rw [e1]; exact hprev bar hbar
        · cases hf
    · subst hrun'
      have nobad := BeamcProofs.CertCheck.SlotRun.event_nobad hi hte
      rcases hs : s.steps.val[cur.step.val]? with _ | stp
      · obtain ⟨-, k, rfl⟩ := BeamcProofs.CertCheck.WalkRecord.iter_nostep_bad hi hs
        exact absurd rfl (nobad k)
      · have hep : st.epoch.val ≤ st'.epoch.val := by
          rcases BeamcProofs.CertCheck.WalkEpoch.iter_epoch R s choices stp hi hs (fun _ => nobad) with
            ⟨e1, -⟩ | ⟨-, e1⟩
          · rw [e1]
          · dsimp only at e1; omega
        cases BeamcProofs.CertCheck.WalkRecord.tgt_event_rec R hte with
        | same _ _ he psEq =>
          intro bar hbar; rw [he]; exact Nat.le_trans (hprev bar (by rwa [psEq] at hbar)) hep
        | lit _ _ _ _ _ he _ _ _ hb _ =>
          intro bar hbar; rw [he]; exact Nat.le_trans (hprev bar (by rwa [hb] at hbar)) hep
        | gc _ _ _ _ he _ _ _ hb _ _ =>
          intro bar hbar; rw [he]; exact Nat.le_trans (hprev bar (by rwa [hb] at hbar)) hep
        | barrier _ _ _ _ he _ _ _ hb _ _ _ =>
          intro bar hbar; rw [hb] at hbar
          rcases List.mem_append.mp hbar with h | h
          · exact Nat.le_trans (hprev bar h) (by omega)
          · simp at h; subst h; dsimp only; omega
  | @event n ar st cur ev ps q ar2 st2 st3 ps1 cur2 q2 _ hte hsmf ih =>
    have hfm : BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged st2 st3 := hsmf.frame
    have hep3 : st3.epoch = st2.epoch := by rw [hfm]
    refine ⟨fun _ bar hbar => ?_, fun h => ?_⟩
    · rw [hep3]; exact ih.2 rfl ar2 st2 ps1 cur2 hte bar hbar
    · exact absurd h (by simp)

private theorem lit_ep_of_mem {ps : certcheck_mach.path_check.P} {step lit ep : Std.U32} {pol : Bool}
    (h : certcheck_mach.path_check.lit_ep_of ps step = ok (some (lit, pol, ep))) :
    (step, lit, pol, ep) ∈ ps.lit_at.val := by
  unfold certcheck_mach.path_check.lit_ep_of certcheck_mach.path_check.lit_ep_of_loop at h
  exact BeamcProofs.Opt.Escape.loop_success
    (fun (x : Option (Std.U32 × Bool × Std.U32) × Std.Usize) =>
      certcheck_mach.path_check.lit_ep_of_loop.body ps step x.1 x.2)
    (fun x => ∀ l p e, x.1 = some (l, p, e) → (step, l, p, e) ∈ ps.lit_at.val)
    (fun r => ∀ l p e, r = some (l, p, e) → (step, l, p, e) ∈ ps.lit_at.val)
    (by
      rintro ⟨o, i⟩ ⟨o', i'⟩ hinv hs
      unfold certcheck_mach.path_check.lit_ep_of_loop.body at hs
      dsimp only at hinv hs ⊢
      rw [ite_eq_iff] at hs; rcases hs with ⟨hlt, hs⟩ | ⟨_, hs⟩
      · rw [BeamcProofs.Ssa.bind_eq_ok] at hs; obtain ⟨⟨i2, i3, b, i4⟩, hidx, hs⟩ := hs
        obtain ⟨hilt, hget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
        change (do
          let out1 ← if i2 = step then ok (some (i3, b, i4)) else ok o
          let i5 ← i + 1#usize
          ok (cont (out1, i5))) = ok (cont (o', i')) at hs
        rw [BeamcProofs.Ssa.bind_eq_ok] at hs; obtain ⟨o1, ho1, hs⟩ := hs
        rw [BeamcProofs.Ssa.bind_eq_ok] at hs; obtain ⟨i5, -, hs⟩ := hs
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective hs))
        intro l p e he
        split at ho1
        · rename_i heq
          subst heq
          have := Option.some.inj ((Result.ok_injective ho1).trans he)
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj this
          rw [hget]; exact List.getElem_mem hilt
        · exact hinv l p e ((Result.ok_injective ho1).trans he)
      · nomatch Result.ok_injective hs)
    (by
      rintro ⟨o, i⟩ r hinv hs
      unfold certcheck_mach.path_check.lit_ep_of_loop.body at hs
      dsimp only at hinv hs ⊢
      rw [ite_eq_iff] at hs; rcases hs with ⟨_, hs⟩ | ⟨_, hs⟩
      · rw [BeamcProofs.Ssa.bind_eq_ok] at hs; obtain ⟨⟨i2, i3, b, i4⟩, -, hs⟩ := hs
        change (do
          let out1 ← if i2 = step then ok (some (i3, b, i4)) else ok o
          let i5 ← i + 1#usize
          ok (cont (out1, i5))) = ok (done r) at hs
        rw [BeamcProofs.Ssa.bind_eq_ok] at hs; obtain ⟨o1, -, hs⟩ := hs
        rw [BeamcProofs.Ssa.bind_eq_ok] at hs; obtain ⟨i5, -, hs⟩ := hs
        nomatch Result.ok_injective hs
      · rw [← ControlFlow.done.inj (Result.ok_injective hs)]; exact hinv)
    (none, 0#usize) (some (lit, pol, ep)) (fun _ _ _ h => by cases h) h lit pol ep rfl

private def litEpFold (step : Std.U32)
    (init : Option (Std.U32 × Bool × Std.U32))
    (l : List (Std.U32 × Std.U32 × Bool × Std.U32)) : Option (Std.U32 × Bool × Std.U32) :=
  l.foldl (fun o x => if x.1 = step then some (x.2.1, x.2.2.1, x.2.2.2) else o) init

private theorem litEpFold_ne {step : Std.U32} {init : Option (Std.U32 × Bool × Std.U32)}
    {l : List (Std.U32 × Std.U32 × Bool × Std.U32)} (h : ∀ x ∈ l, x.1 ≠ step) :
    litEpFold step init l = init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    unfold litEpFold at *
    rw [List.foldl_cons, if_neg (h x (by simp))]
    exact ih (fun y hy => h y (by simp [hy]))

private theorem lit_ep_of_val {ps : certcheck_mach.path_check.P} {step : Std.U32}
    {r : Option (Std.U32 × Bool × Std.U32)}
    (h : certcheck_mach.path_check.lit_ep_of ps step = ok r) :
    r = litEpFold step none ps.lit_at.val := by
  unfold certcheck_mach.path_check.lit_ep_of certcheck_mach.path_check.lit_ep_of_loop at h
  exact BeamcProofs.Opt.Escape.loop_success
    (fun (x : Option (Std.U32 × Bool × Std.U32) × Std.Usize) =>
      certcheck_mach.path_check.lit_ep_of_loop.body ps step x.1 x.2)
    (fun x => x.2.val ≤ ps.lit_at.val.length ∧
      litEpFold step x.1 (ps.lit_at.val.drop x.2.val) = litEpFold step none ps.lit_at.val)
    (fun res => res = litEpFold step none ps.lit_at.val)
    (by
      rintro ⟨o, i⟩ ⟨o', i'⟩ ⟨hle, hinv⟩ hs
      unfold certcheck_mach.path_check.lit_ep_of_loop.body at hs
      dsimp only at hle hinv hs ⊢
      rw [ite_eq_iff] at hs; rcases hs with ⟨hlt, hs⟩ | ⟨_, hs⟩
      · rw [BeamcProofs.Ssa.bind_eq_ok] at hs; obtain ⟨⟨i2, i3, b, i4⟩, hidx, hs⟩ := hs
        obtain ⟨hilt, hget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
        change (do
          let out1 ← if i2 = step then ok (some (i3, b, i4)) else ok o
          let i5 ← i + 1#usize
          ok (cont (out1, i5))) = ok (cont (o', i')) at hs
        rw [BeamcProofs.Ssa.bind_eq_ok] at hs; obtain ⟨o1, ho1, hs⟩ := hs
        rw [BeamcProofs.Ssa.bind_eq_ok] at hs; obtain ⟨i5, hi5, hs⟩ := hs
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective hs))
        have hi5v : i5.val = i.val + 1 := by
          have hs := UScalar.add_equiv i 1#usize
          rw [hi5] at hs; simp at hs
          exact hs.2.1
        have ho1' : o1 = if i2 = step then some (i3, b, i4) else o := by
          split at ho1
          · rename_i hc; rw [if_pos hc]; exact (Result.ok_injective ho1).symm
          · rename_i hc; rw [if_neg hc]; exact (Result.ok_injective ho1).symm
        refine ⟨by omega, ?_⟩
        rw [hi5v, ← hinv, ← List.cons_getElem_drop_succ (h := hilt)]
        unfold litEpFold; rw [List.foldl_cons, ← hget, ho1']
      · nomatch Result.ok_injective hs)
    (by
      rintro ⟨o, i⟩ res ⟨hle, hinv⟩ hs
      unfold certcheck_mach.path_check.lit_ep_of_loop.body at hs
      dsimp only at hle hinv hs ⊢
      rw [ite_eq_iff] at hs; rcases hs with ⟨_, hs⟩ | ⟨hge, hs⟩
      · rw [BeamcProofs.Ssa.bind_eq_ok] at hs; obtain ⟨⟨i2, i3, b, i4⟩, -, hs⟩ := hs
        change (do
          let out1 ← if i2 = step then ok (some (i3, b, i4)) else ok o
          let i5 ← i + 1#usize
          ok (cont (out1, i5))) = ok (done res) at hs
        rw [BeamcProofs.Ssa.bind_eq_ok] at hs; obtain ⟨o1, -, hs⟩ := hs
        rw [BeamcProofs.Ssa.bind_eq_ok] at hs; obtain ⟨i5, -, hs⟩ := hs
        nomatch Result.ok_injective hs
      · have hge' : ps.lit_at.val.length ≤ i.val := by
          simpa [alloc.vec.Vec.len] using hge
        have hdrop : ps.lit_at.val.drop i.val = [] := List.drop_eq_nil_of_le hge'
        rw [← ControlFlow.done.inj (Result.ok_injective hs), ← hinv, hdrop]
        rfl)
    (none, 0#usize) r ⟨Nat.zero_le _, rfl⟩ h

private theorem usize_add_one_ok (i : Std.Usize) (hmax : i.val + 1 ≤ Usize.max) :
    ∃ i1 : Std.Usize, i + 1#usize = ok i1 ∧ i1.val = i.val + 1 := by
  have hspec := UScalar.add_equiv i 1#usize
  have hlt_b : i.val + (1#usize).val < 2 ^ UScalarTy.Usize.numBits := by
    have hnum : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by
      simp [Usize.max, Usize.numBits]
    have hpos : 0 < 2 ^ UScalarTy.Usize.numBits := Nat.pow_pos (by decide)
    have h1 : (1#usize).val = 1 := rfl
    omega
  cases hm : i + 1#usize with
  | ret z =>
    change i + 1#usize = ok z at hm
    rw [hm] at hspec
    exact ⟨z, rfl, by simpa using hspec.2.1⟩
  | vis eff k =>
    change i + 1#usize = Result.vis eff k at hm
    rw [hm] at hspec
    cases eff with
    | fail e => exact absurd (by simpa [UScalar.inBounds] using hlt_b) hspec
  | div =>
    change i + 1#usize = Result.div at hm
    rw [hm] at hspec
    exact False.elim hspec

private theorem lit_ep_of_loop_ok {ps : certcheck_mach.path_check.P} {step : Std.U32}
    (n : Nat) (o : Option (Std.U32 × Bool × Std.U32)) (i : Std.Usize)
    (hn : ps.lit_at.val.length - i.val = n) (hle : i.val ≤ ps.lit_at.val.length) :
    certcheck_mach.path_check.lit_ep_of_loop ps step o i =
      ok (litEpFold step o (ps.lit_at.val.drop i.val)) := by
  induction n generalizing o i with
  | zero =>
    have hge : ps.lit_at.val.length ≤ i.val := by omega
    unfold certcheck_mach.path_check.lit_ep_of_loop
    rw [loop.eq_1]
    unfold certcheck_mach.path_check.lit_ep_of_loop.body
    dsimp only
    rw [ite_eq_right (by simpa [alloc.vec.Vec.len] using hge)]
    simp [List.drop_eq_nil_of_le hge, litEpFold]
  | succ n ih =>
    have hlt : i.val < ps.lit_at.val.length := by omega
    have hmax : i.val + 1 ≤ Usize.max := by
      have := ps.lit_at.property
      omega
    obtain ⟨i1, hi1, hi1v⟩ := usize_add_one_ok i hmax
    have hget : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Std.U32 × Bool × Std.U32))
        ps.lit_at i = ok ps.lit_at.val[i.val] := by
      unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice
      simp only [Slice.index_usize]
      have hsi : ps.lit_at.slice[i]? = some ps.lit_at.val[i.val] := by
        show (ps.lit_at.val)[i.val]? = some ps.lit_at.val[i.val]
        exact List.getElem?_eq_getElem hlt
      rw [hsi]
    rcases hx : ps.lit_at.val[i.val] with ⟨i2, i3, b, i4⟩
    let o1 := if i2 = step then some (i3, b, i4) else o
    have hbody : certcheck_mach.path_check.lit_ep_of_loop.body ps step o i =
        ok (ControlFlow.cont (β := Option (Std.U32 × Bool × Std.U32)) (o1, i1)) := by
      unfold certcheck_mach.path_check.lit_ep_of_loop.body
      dsimp only
      rw [ite_eq_left (by simpa [alloc.vec.Vec.len] using hlt), hget, hx]
      by_cases heq : i2 = step <;> simp [o1, heq, bind_ok, hi1]
    unfold certcheck_mach.path_check.lit_ep_of_loop
    rw [loop.eq_1]
    dsimp only
    rw [hbody, bind_ok]
    change certcheck_mach.path_check.lit_ep_of_loop ps step o1 i1 = _
    rw [ih o1 i1 (by omega) (by omega)]
    rw [hi1v, ← List.cons_getElem_drop_succ (h := hlt), hx]
    unfold litEpFold; rw [List.foldl_cons]

private theorem lit_ep_of_ok {ps : certcheck_mach.path_check.P} {step : Std.U32} :
    certcheck_mach.path_check.lit_ep_of ps step = ok (litEpFold step none ps.lit_at.val) := by
  unfold certcheck_mach.path_check.lit_ep_of
  simpa using lit_ep_of_loop_ok ps.lit_at.val.length none 0#usize (by simp) (Nat.zero_le _)

private def gcFloorFold (ep init : Std.U32) (l : List Std.U32) : Std.U32 :=
  l.foldl (fun f g => if g.val ≤ ep.val ∧ f.val < g.val then g else f) init

private theorem gcFloorFold_gt {ep init : Std.U32} {l : List Std.U32}
    (h : ∀ g ∈ l, ep.val < g.val) : gcFloorFold ep init l = init := by
  induction l generalizing init with
  | nil => rfl
  | cons g gs ih =>
    unfold gcFloorFold at *
    rw [List.foldl_cons, if_neg (by intro ⟨h1, _⟩; have := h g (by simp); omega)]
    exact ih (fun x hx => h x (by simp [hx]))

private theorem gc_floor_val {gcs : Slice Std.U32} {ep floor : Std.U32}
    (h : certcheck_mach.path_check.gc_floor gcs ep = ok floor) :
    floor = gcFloorFold ep 0#u32 gcs.val := by
  unfold certcheck_mach.path_check.gc_floor certcheck_mach.path_check.gc_floor_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : Std.U32 × Std.Usize => x.2.val ≤ gcs.val.length ∧
      gcFloorFold ep x.1 (gcs.val.drop x.2.val) = gcFloorFold ep 0#u32 gcs.val)
    (fun y => y = gcFloorFold ep 0#u32 gcs.val) ?_ ?_ (0#u32, 0#usize) floor ⟨Nat.zero_le _, rfl⟩ h
  · rintro ⟨f, i⟩ ⟨f', i'⟩ ⟨hle, hinv⟩ hb
    unfold certcheck_mach.path_check.gc_floor_loop.body at hb
    dsimp only at hle hinv hb ⊢
    rw [ite_eq_iff] at hb; rcases hb with ⟨_, hb⟩ | ⟨_, hb⟩
    · peel_bind hb as g with hg
      peel_bind hb as f1 with hf
      peel_bind hb as i1 with hi1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective hb))
      obtain ⟨hilt, hget⟩ := BeamcProofs.CertCheck.Samples.sidx_ok hg
      have hi1v : i1.val = i.val + 1 := by
        have := UScalar.add_equiv i 1#usize; rw [hi1] at this; simp at this; exact this.2.1
      have hf1 : f1 = if g.val ≤ ep.val ∧ f.val < g.val then g else f := by
        split at hf
        · split at hf
          · obtain rfl := Result.ok_injective hf; rw [if_pos ⟨by assumption, by assumption⟩]
          · obtain rfl := Result.ok_injective hf; rw [if_neg (by intro ⟨_, h2⟩; contradiction)]
        · obtain rfl := Result.ok_injective hf; rw [if_neg (by intro ⟨h1, _⟩; contradiction)]
      refine ⟨by omega, ?_⟩
      rw [hi1v, ← hinv, ← List.cons_getElem_drop_succ (h := hilt)]
      unfold gcFloorFold; rw [List.foldl_cons, ← hget, hf1]
    · nomatch Result.ok_injective hb
  · rintro ⟨f, i⟩ y ⟨hle, hinv⟩ hb
    unfold certcheck_mach.path_check.gc_floor_loop.body at hb
    dsimp only at hle hinv hb ⊢
    rw [ite_eq_iff] at hb; rcases hb with ⟨_, hb⟩ | ⟨hge, hb⟩
    · peel_bind hb; peel_bind hb; peel_bind hb; nomatch Result.ok_injective hb
    · have hge' : gcs.val.length ≤ i.val := by simpa [Slice.len] using hge
      rw [← ControlFlow.done.inj (Result.ok_injective hb), ← hinv, List.drop_eq_nil_of_le hge']
      rfl

private theorem gc_floor_loop_ok {gcs : Slice Std.U32} {ep : Std.U32}
    (n : Nat) (f : Std.U32) (i : Std.Usize)
    (hn : gcs.val.length - i.val = n) (hle : i.val ≤ gcs.val.length) :
    certcheck_mach.path_check.gc_floor_loop gcs ep f i =
      ok (gcFloorFold ep f (gcs.val.drop i.val)) := by
  induction n generalizing f i with
  | zero =>
    have hge : gcs.val.length ≤ i.val := by omega
    unfold certcheck_mach.path_check.gc_floor_loop
    rw [loop.eq_1]
    unfold certcheck_mach.path_check.gc_floor_loop.body
    dsimp only
    rw [ite_eq_right (by simpa [Slice.len] using hge)]
    simp [List.drop_eq_nil_of_le hge, gcFloorFold]
  | succ n ih =>
    have hlt : i.val < gcs.val.length := by omega
    have hmax : i.val + 1 ≤ Usize.max := by
      have := gcs.property; omega
    obtain ⟨i1, hi1, hi1v⟩ := usize_add_one_ok i hmax
    have hget : Slice.index_usize gcs i = ok gcs.val[i.val] := by
      unfold Slice.index_usize; simp [List.getElem?_eq_getElem hlt]
    unfold certcheck_mach.path_check.gc_floor_loop
    rw [loop.eq_1]
    unfold certcheck_mach.path_check.gc_floor_loop.body
    dsimp only
    rw [ite_eq_left (by simpa [Slice.len] using hlt), hget]
    let g := gcs.val[i.val]
    let f1 := if g.val ≤ ep.val ∧ f.val < g.val then g else f
    have hf1 : (if g ≤ ep then if g > f then ok g else ok f else ok f) = ok f1 := by
      by_cases h1 : g.val ≤ ep.val
      · by_cases h2 : f.val < g.val
        · simp [f1, h1, h2]
        · simp [f1, h1, h2]
      · simp [f1, h1]
    simp only [bind_ok]
    rw [hf1]; simp only [bind_ok]
    rw [hi1]; simp only [bind_ok]
    change certcheck_mach.path_check.gc_floor_loop gcs ep f1 i1 = _
    rw [ih f1 i1 (by omega) (by omega)]
    rw [hi1v, ← List.cons_getElem_drop_succ (h := hlt)]
    unfold gcFloorFold; rw [List.foldl_cons]

private theorem gc_floor_append_gt {gcs gcs' : alloc.vec.Vec Std.U32}
    {ep floor : Std.U32} {G : List Std.U32}
    (happ : gcs'.val = gcs.val ++ G) (hgt : ∀ g ∈ G, ep.val < g.val)
    (h : certcheck_mach.path_check.gc_floor (alloc.vec.Vec.deref gcs) ep = ok floor) :
    certcheck_mach.path_check.gc_floor (alloc.vec.Vec.deref gcs') ep = ok floor := by
  have hv := gc_floor_val h
  unfold certcheck_mach.path_check.gc_floor
  rw [gc_floor_loop_ok (alloc.vec.Vec.deref gcs').val.length 0#u32 0#usize (by simp) (Nat.zero_le _)]
  simp only [BeamcProofs.Ssa.deref_val] at hv ⊢
  rw [show (0#usize).val = 0 by rfl, List.drop_zero, happ]
  change ok (gcFloorFold ep 0#u32 (gcs.val ++ G)) = ok floor
  rw [gcFloorFold, List.foldl_append, ← gcFloorFold, ← gcFloorFold, gcFloorFold_gt hgt, ← hv]

private theorem alive_at_loop_ok {ps : certcheck_mach.path_check.P} {ep : Std.U32}
    (n : Nat) (out : alloc.vec.Vec Std.U32) (i : Std.Usize)
    (hn : ps.alive.val.length - i.val = n) (hle : i.val ≤ ps.alive.val.length) :
    certcheck_mach.path_check.alive_at_loop ps ep out i =
      ok (BeamcProofs.CertCheck.WalkRecord.lastAl ep out (ps.alive.val.drop i.val)) := by
  induction n generalizing out i with
  | zero =>
    have hge : ps.alive.val.length ≤ i.val := by omega
    unfold certcheck_mach.path_check.alive_at_loop
    rw [loop.eq_1]
    unfold certcheck_mach.path_check.alive_at_loop.body
    dsimp only
    rw [ite_eq_right (by simpa [alloc.vec.Vec.len] using hge)]
    simp [List.drop_eq_nil_of_le hge, BeamcProofs.CertCheck.WalkRecord.lastAl]
  | succ n ih =>
    have hlt : i.val < ps.alive.val.length := by omega
    have hmax : i.val + 1 ≤ Usize.max := by
      have := ps.alive.property; omega
    obtain ⟨i1, hi1, hi1v⟩ := usize_add_one_ok i hmax
    have hget : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 × alloc.vec.Vec Std.U32))
        ps.alive i = ok ps.alive.val[i.val] := by
      unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice
      simp only [Slice.index_usize]
      have hsi : ps.alive.slice[i]? = some ps.alive.val[i.val] := by
        show (ps.alive.val)[i.val]? = some ps.alive.val[i.val]
        exact List.getElem?_eq_getElem hlt
      rw [hsi]
    rcases hx : ps.alive.val[i.val] with ⟨i2, v⟩
    let out1 := if i2 = ep then v else out
    have hout1 : (if i2 = ep then alloc.vec.CloneVec.clone core.clone.CloneU32 v else ok out) = ok out1 := by
      by_cases he : i2 = ep
      · simp [out1, he, BeamcProofs.CertCheck.BootRun.vec_clone_id (inst := core.clone.CloneU32) (fun _ => rfl) v]
      · simp [out1, he]
    have hbody : certcheck_mach.path_check.alive_at_loop.body ps ep out i = ok (cont (out1, i1)) := by
      unfold certcheck_mach.path_check.alive_at_loop.body
      dsimp only
      rw [ite_eq_left (by simpa [alloc.vec.Vec.len] using hlt), hget, hx]
      by_cases he : i2 = ep <;>
        simp [out1, he, bind_ok, hi1,
          BeamcProofs.CertCheck.BootRun.vec_clone_id (inst := core.clone.CloneU32) (fun _ => rfl) v]
    unfold certcheck_mach.path_check.alive_at_loop
    rw [loop.eq_1]; dsimp only; rw [hbody, bind_ok]
    change certcheck_mach.path_check.alive_at_loop ps ep out1 i1 = _
    rw [ih out1 i1 (by omega) (by omega)]
    rw [hi1v, ← List.cons_getElem_drop_succ (h := hlt), hx]
    unfold BeamcProofs.CertCheck.WalkRecord.lastAl
    rw [List.foldl_cons]

private theorem alive_at_of_later {e : Nat} {ps ps' : certcheck_mach.path_check.P} {ep : Std.U32}
    {alv : alloc.vec.Vec Std.U32}
    (hrec : BeamcProofs.CertCheck.WalkRecord.RecLater e ps ps') (hlt : ep.val < e)
    (h : certcheck_mach.path_check.alive_at ps ep = ok alv) :
    certcheck_mach.path_check.alive_at ps' ep = ok alv := by
  obtain ⟨-, -, -, D, hD, lD⟩ := hrec
  have hv := BeamcProofs.CertCheck.WalkRecord.alive_at_val h
  unfold certcheck_mach.path_check.alive_at
  rw [alive_at_loop_ok ps'.alive.val.length (alloc.vec.Vec.new Std.U32) 0#usize (by simp) (Nat.zero_le _)]
  rw [show (0#usize).val = 0 by rfl, List.drop_zero, hD,
    BeamcProofs.CertCheck.WalkRecord.lastAl_append,
    BeamcProofs.CertCheck.WalkRecord.lastAl_none]
  · rw [← hv]
  · intro x hx hh
    have := lD x hx
    rw [hh] at this
    omega

private theorem lits_at_loop_ok {v : alloc.vec.Vec (Std.U32 × alloc.vec.Vec (Std.U32 × Bool))}
    {ep : Std.U32} (n : Nat) (out : alloc.vec.Vec (Std.U32 × Bool)) (i : Std.Usize)
    (hn : v.val.length - i.val = n) (hle : i.val ≤ v.val.length) :
    certcheck_mach.path_check.lits_at_loop v ep out i =
      ok (BeamcProofs.CertCheck.WalkRecord.lastOf ep out (v.val.drop i.val)) := by
  induction n generalizing out i with
  | zero =>
    have hge : v.val.length ≤ i.val := by omega
    unfold certcheck_mach.path_check.lits_at_loop
    rw [loop.eq_1]
    unfold certcheck_mach.path_check.lits_at_loop.body
    dsimp only
    rw [ite_eq_right (by simpa [alloc.vec.Vec.len] using hge)]
    simp [List.drop_eq_nil_of_le hge, BeamcProofs.CertCheck.WalkRecord.lastOf]
  | succ n ih =>
    have hlt : i.val < v.val.length := by omega
    have hmax : i.val + 1 ≤ Usize.max := by
      have := v.property; omega
    obtain ⟨i1, hi1, hi1v⟩ := usize_add_one_ok i hmax
    have hget : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice (Std.U32 × alloc.vec.Vec (Std.U32 × Bool)))
        v i = ok v.val[i.val] := by
      unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice
      simp only [Slice.index_usize]
      have hsi : v.slice[i]? = some v.val[i.val] := by
        show (v.val)[i.val]? = some v.val[i.val]
        exact List.getElem?_eq_getElem hlt
      rw [hsi]
    have hcl : ∀ w : alloc.vec.Vec (Std.U32 × Bool),
        alloc.vec.CloneVec.clone (BuiltinClone (Std.U32 × Bool)) w = ok w :=
      BeamcProofs.CertCheck.BootRun.vec_clone_id (fun ⟨_, _⟩ => rfl)
    rcases hx : v.val[i.val] with ⟨i2, w⟩
    let out1 := if i2 = ep then w else out
    have hout1 : (if i2 = ep then alloc.vec.CloneVec.clone (BuiltinClone (Std.U32 × Bool)) w else ok out) = ok out1 := by
      by_cases he : i2 = ep
      · simp [out1, he, hcl]
      · simp [out1, he]
    have hbody : certcheck_mach.path_check.lits_at_loop.body v ep out i = ok (cont (out1, i1)) := by
      unfold certcheck_mach.path_check.lits_at_loop.body
      dsimp only
      rw [ite_eq_left (by simpa [alloc.vec.Vec.len] using hlt), hget, hx]
      by_cases he : i2 = ep <;> simp [out1, he, bind_ok, hi1, hcl]
    unfold certcheck_mach.path_check.lits_at_loop
    rw [loop.eq_1]; dsimp only; rw [hbody, bind_ok]
    change certcheck_mach.path_check.lits_at_loop v ep out1 i1 = _
    rw [ih out1 i1 (by omega) (by omega)]
    rw [hi1v, ← List.cons_getElem_drop_succ (h := hlt), hx]
    unfold BeamcProofs.CertCheck.WalkRecord.lastOf
    rw [List.foldl_cons]

private theorem lastOf_indep {ep : Std.U32} {d d' : alloc.vec.Vec (Std.U32 × Bool)}
    {l : List (Std.U32 × alloc.vec.Vec (Std.U32 × Bool))} (h : ∃ w, (ep, w) ∈ l) :
    BeamcProofs.CertCheck.WalkRecord.lastOf ep d l =
      BeamcProofs.CertCheck.WalkRecord.lastOf ep d' l := by
  induction l generalizing d d' with
  | nil => obtain ⟨_, hm⟩ := h; cases hm
  | cons x xs ih =>
    unfold BeamcProofs.CertCheck.WalkRecord.lastOf
    rw [List.foldl_cons, List.foldl_cons]
    by_cases hx : x.1 = ep
    · simp only [hx, ↓reduceIte]
    · simp only [hx, ↓reduceIte]
      apply ih
      obtain ⟨w, hm⟩ := h
      rcases List.mem_cons.mp hm with rfl | hm
      · exact absurd rfl hx
      · exact ⟨w, hm⟩

private theorem lits_at_of_later {e : Nat} {ps ps' : certcheck_mach.path_check.P} {ep : Std.U32}
    {now : certcheck_word.Lits}
    (hrec : BeamcProofs.CertCheck.WalkRecord.RecLater e ps ps') (hlt : ep.val < e)
    (hin : ∃ w, (ep, w) ∈ ps.lits_ep.val)
    (h : certcheck_mach.path_check.lits_at ps ep = ok now) :
    ∃ now', certcheck_mach.path_check.lits_at ps' ep = ok now' ∧ now'.v.val = now.v.val := by
  obtain ⟨-, ⟨B, hB, lB⟩, -, -⟩ := hrec
  have hv := BeamcProofs.CertCheck.WalkRecord.lits_at_val h
  have hcl : alloc.vec.CloneVec.clone (BuiltinClone (Std.U32 × Bool)) ps'.lits.v = ok ps'.lits.v :=
    BeamcProofs.CertCheck.BootRun.vec_clone_id (fun ⟨_, _⟩ => rfl) ps'.lits.v
  refine ⟨⟨BeamcProofs.CertCheck.WalkRecord.lastOf ep ps'.lits.v ps'.lits_ep.val⟩, ?_, ?_⟩
  · unfold certcheck_mach.path_check.lits_at
    simp only [certcheck_word.Lits.new, bind_ok, hcl]
    rw [lits_at_loop_ok ps'.lits_ep.val.length ps'.lits.v 0#usize (by simp) (Nat.zero_le _)]
    simp [show (0#usize).val = 0 by rfl]
  · rw [hv, hB, BeamcProofs.CertCheck.WalkRecord.lastOf_append,
      BeamcProofs.CertCheck.WalkRecord.lastOf_none, lastOf_indep hin]
    intro x hx hh
    have := lB x hx
    rw [hh] at this
    omega

private theorem lits_ep_closed_walk (R : BeamcProofs.SsaSym.W.Reads)
    {s : opt_verify.seg.Segment} {choices : Slice Std.U32} {cfg : BeamcProofs.CertCheck.CutWalk.SmfCtx}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    {q0 : BeamcProofs.CertCheck.CutWalk.SmfState} {n : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {ps : certcheck_mach.path_check.P}
    {q : BeamcProofs.CertCheck.CutWalk.SmfState}
    (w : BeamcProofs.CertCheck.CutWalk.WalkRun s choices cfg x0 ps0 q0 n y ps q)
    (hx0 : x0.2.2.2.2 = true)
    (h0 : ∀ e, e < x0.2.1.epoch.val → ∃ (ep : Std.U32) (w : alloc.vec.Vec (Std.U32 × Bool)), ep.val = e ∧ (ep, w) ∈ ps0.lits_ep.val)
    (hg : y.2.2.2.2 = true ∨ ∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID) :
    ∃ e0, BeamcProofs.CertCheck.WalkRecord.EvEp y e0 ∧
      ∀ e, e < e0 → ∃ (ep : Std.U32) (w : alloc.vec.Vec (Std.U32 × Bool)), ep.val = e ∧ (ep, w) ∈ ps.lits_ep.val := by
  induction w with
  | refl =>
    exact ⟨x0.2.1.epoch.val, .inr ⟨.inl hx0, rfl⟩, h0⟩
  | @iter n y z ps q w' hi ih =>
    have hrun := BeamcProofs.RouteB.Checker.Walk.iter_running hi
    obtain ⟨e0, hep, hcl⟩ := ih (.inl hrun)
    exact ⟨e0, BeamcProofs.CertCheck.WalkRecord.iter_evEp R hi hg hep, hcl⟩
  | @event n ar st cur ev ps q ar2 st2 st3 ps1 cur2 q2 w' ht hsmf ih =>
    have hgood : ∀ k, ev = .Bad k → k = opt_verify.VALID := by
      intro k hk; subst hk
      unfold certcheck_mach.path_check.tgt_event at ht
      have e := Result.ok_injective ht
      simp only [Prod.mk.injEq] at e
      exact e.1.1
    obtain ⟨e0, hep, hcl⟩ := ih (.inr hgood)
    have hfm := hsmf.frame
    unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hfm
    refine ⟨st3.epoch.val, .inr ⟨.inl rfl, rfl⟩, fun e he => ?_⟩
    rw [hfm] at he
    cases BeamcProofs.CertCheck.WalkRecord.tgt_event_rec R ht with
    | same hng _ heq hps =>
      subst hps; rw [heq] at he
      rcases hep with ⟨⟨_, k, hk⟩, _⟩ | ⟨_, hst⟩
      · exact absurd hk (hng k)
      · dsimp only at hst; rw [hst] at he; exact hcl e he
    | lit _ _ _ hng _ heq _ _ hlep _ _ =>
      rw [hlep]; rw [heq] at he
      rcases hep with ⟨⟨_, k, hk⟩, _⟩ | ⟨_, hst⟩
      · exact absurd hk (hng k)
      · dsimp only at hst; rw [hst] at he; exact hcl e he
    | gc ep L nw hprev heq _ hlep _ _ _ _ =>
      rw [heq] at he
      rcases hep with ⟨_, hst⟩ | ⟨hrun', _⟩
      · dsimp only at hst
        have he0 : e0 = ep.val := by omega
        by_cases hlt : e < e0
        · obtain ⟨ep0, w0, h0v, h0m⟩ := hcl e hlt
          exact ⟨ep0, w0, h0v, by rw [hlep]; exact List.mem_append_left _ h0m⟩
        · have heep : e = ep.val := by omega
          exact ⟨ep, L, heep.symm, by rw [hlep]; exact List.mem_append_right _ (by simp)⟩
      · rcases hrun' with hr | hng'
        · cases hr
        · exact absurd rfl (hng' _)
    | barrier res L prev nw hinc _ hlep _ _ _ _ _ =>
      rcases hep with ⟨⟨_, k, hk⟩, _⟩ | ⟨_, hst⟩
      · cases hk
      · dsimp only at hst
        by_cases hlt : e < st.epoch.val
        · obtain ⟨ep0, w0, h0v, h0m⟩ := hcl e (by rw [← hst]; exact hlt)
          exact ⟨ep0, w0, h0v, by rw [hlep]; exact List.mem_append_left _ h0m⟩
        · have heq : e = st.epoch.val := Nat.eq_of_le_of_lt_succ (Nat.le_of_not_lt hlt) (by rwa [← hinc])
          exact ⟨st.epoch, L, heq.symm, by rw [hlep]; exact List.mem_append_right _ (by simp)⟩

private theorem lastOf_mem_or_default (ep : Std.U32) (d : alloc.vec.Vec (Std.U32 × Bool))
    (l : List (Std.U32 × alloc.vec.Vec (Std.U32 × Bool))) :
    BeamcProofs.CertCheck.WalkRecord.lastOf ep d l = d ∨
      ∃ x ∈ l, x.2 = BeamcProofs.CertCheck.WalkRecord.lastOf ep d l := by
  induction l generalizing d with
  | nil => exact .inl rfl
  | cons x t ih =>
    unfold BeamcProofs.CertCheck.WalkRecord.lastOf at ih ⊢
    rw [List.foldl_cons]
    by_cases h : x.1 = ep
    · rw [ite_eq_left h]
      rcases ih x.2 with h1 | ⟨y, hy, h1⟩
      · exact .inr ⟨x, List.mem_cons_self, h1.symm⟩
      · exact .inr ⟨y, List.mem_cons_of_mem _ hy, h1⟩
    · rw [ite_eq_right h]
      rcases ih d with h1 | ⟨y, hy, h1⟩
      · exact .inl h1
      · exact .inr ⟨y, List.mem_cons_of_mem _ hy, h1⟩

private theorem lastAl_mem_or_default (ep : Std.U32) (d : alloc.vec.Vec Std.U32)
    (l : List (Std.U32 × alloc.vec.Vec Std.U32)) :
    BeamcProofs.CertCheck.WalkRecord.lastAl ep d l = d ∨
      ∃ x ∈ l, x.2 = BeamcProofs.CertCheck.WalkRecord.lastAl ep d l := by
  induction l generalizing d with
  | nil => exact .inl rfl
  | cons x t ih =>
    unfold BeamcProofs.CertCheck.WalkRecord.lastAl at ih ⊢
    rw [List.foldl_cons]
    by_cases h : x.1 = ep
    · rw [ite_eq_left h]
      rcases ih x.2 with h1 | ⟨y, hy, h1⟩
      · exact .inr ⟨x, List.mem_cons_self, h1.symm⟩
      · exact .inr ⟨y, List.mem_cons_of_mem _ hy, h1⟩
    · rw [ite_eq_right h]
      rcases ih d with h1 | ⟨y, hy, h1⟩
      · exact .inl h1
      · exact .inr ⟨y, List.mem_cons_of_mem _ hy, h1⟩

private structure RecBounds (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (ps : certcheck_mach.path_check.P) : Prop where
  lits    : ∀ p ∈ ps.lits.v.val, p.1.val < ar.nodes.val.length
  lit_at  : ∀ x ∈ ps.lit_at.val, x.2.1.val < ar.nodes.val.length
  lits_ep : ∀ e ∈ ps.lits_ep.val, ∀ p ∈ e.2.val, p.1.val < ar.nodes.val.length
  alive   : ∀ e ∈ ps.alive.val, ∀ u ∈ e.2.val, u.val < ar.nodes.val.length

private theorem RecBounds.mono {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    (rb : RecBounds ar ps) (pre : ar.nodes.val <+: ar'.nodes.val) : RecBounds ar' ps :=
  ⟨fun p hp => lt_of_lt_of_le (rb.lits p hp) pre.length_le,
   fun x hx => lt_of_lt_of_le (rb.lit_at x hx) pre.length_le,
   fun e he p hp => lt_of_lt_of_le (rb.lits_ep e he p hp) pre.length_le,
   fun e he u hu => lt_of_lt_of_le (rb.alive e he u hu) pre.length_le⟩

private theorem RecBounds.alive_at_lt {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P} (rb : RecBounds ar ps) {ep : Std.U32} {alv : alloc.vec.Vec Std.U32}
    (ha : certcheck_mach.path_check.alive_at ps ep = ok alv) :
    ∀ u ∈ alv.val, u.val < ar.nodes.val.length := by
  have hv := BeamcProofs.CertCheck.WalkRecord.alive_at_val ha
  rw [hv]
  rcases lastAl_mem_or_default ep (alloc.vec.Vec.new Std.U32) ps.alive.val with h0 | ⟨x, hx, h1⟩
  · rw [h0]; simp [alloc.vec.Vec.new]
  · rw [← h1]; exact rb.alive x hx

private theorem RecBounds.lits_at_lt {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P} (rb : RecBounds ar ps) {ep : Std.U32} {now : certcheck_word.Lits}
    (hn : certcheck_mach.path_check.lits_at ps ep = ok now) :
    ∀ p ∈ now.v.val, p.1.val < ar.nodes.val.length := by
  have hv := BeamcProofs.CertCheck.WalkRecord.lits_at_val hn
  rw [hv]
  rcases lastOf_mem_or_default ep ps.lits.v ps.lits_ep.val with h0 | ⟨x, hx, h1⟩
  · rw [h0]; exact rb.lits
  · rw [← h1]; exact rb.lits_ep x hx

private theorem recBounds_event (R : BeamcProofs.SsaSym.W.Reads)
    (bgc : BeamcProofs.CertCheck.CutWalk.BarrierGcGrowsP)
    {s : opt_verify.seg.Segment} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2))
    (rv : BeamcProofs.CertCheck.ResVal.ResVal ps ar)
    (no : ar2.overflow = false)
    (rb : RecBounds ar ps)
    (hlit_lt : ∀ stp l p, (ev = .Branch stp l p ∨ ev = .Fails stp l p) → l.val < ar.nodes.val.length) :
    RecBounds ar2 ps1 := by
  have g : BeamcProofs.CertCheck.Walk.Grow (ar, st) (ar2, st2) :=
    BeamcProofs.CertCheck.CutWalk.tgt_event_grow
      (fun _ _ _ _ _ _ _ _ _ _ hf => BeamcProofs.CertCheck.CutWalk.finishBarrier_grow bgc hf) h
  have pre : ar.nodes.val <+: ar2.nodes.val := g.1
  have rb' := rb.mono pre
  cases ev with
  | Barrier step op imm args =>
    obtain ⟨vals, ar1, res, nw, prev, hv, l1, g1, hp, hal, sub, -⟩ :=
      BeamcProofs.CertCheck.AliveStep.barrier_alive bgc h
    have no1 : ar1.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g1 no
    have hres_lt : ∀ u ∈ res.val, u.val < ar2.nodes.val.length := by
      intro u hu
      rcases l1.2.2.2 u hu with hin | hnew
      · rcases hv with h0 | ⟨e, hee, -, rfl⟩
        · rw [h0] at hin; cases hin
        · have hlt : u.val < ar.nodes.val.length := by
            rcases rv e hee u hin with ⟨_, hk⟩ | ⟨_, hk⟩ <;> exact (List.getElem?_eq_some_iff.mp hk).1
          exact lt_of_lt_of_le hlt pre.length_le
      · exact lt_of_lt_of_le (hnew no1).2 g1.1.length_le
    cases BeamcProofs.CertCheck.WalkRecord.tgt_event_rec R h with
    | same _ hnb => exact absurd rfl (hnb _ _ _ _)
    | lit _ _ _ _ hnb => exact absurd rfl (hnb _ _ _ _)
    | barrier _ L _ _ _ hL hlep hlat _ hsub _ _ =>
      refine ⟨fun p hp => rb'.lits p (hsub p hp),
        fun x hx => by rw [hlat] at hx; exact rb'.lit_at x hx,
        fun e he p hp => by
          rw [hlep] at he
          rcases List.mem_append.mp he with he | he
          · exact rb'.lits_ep e he p hp
          · rw [List.mem_singleton] at he; subst he; rw [hL] at hp; exact rb'.lits p hp,
        fun e he u hu => by
          rw [hal] at he
          rcases List.mem_append.mp he with he | he
          · exact rb'.alive e he u hu
          · rw [List.mem_singleton] at he; subst he
            rcases sub u hu with hu | hu
            · exact rb'.alive_at_lt hp u hu
            · exact hres_lt u hu⟩
  | Gc k =>
    obtain ⟨ep', nw, prev, -, -, hp, hal, -, sub⟩ := BeamcProofs.CertCheck.AliveStep.gc_alive h
    cases BeamcProofs.CertCheck.WalkRecord.tgt_event_rec R h with
    | same hng _ => exact absurd rfl (hng _)
    | lit _ _ _ hng _ => exact absurd rfl (hng _)
    | gc _ L _ _ _ hL hlep hlat _ hsub _ =>
      refine ⟨fun p hp => rb'.lits p (hsub p hp),
        fun x hx => by rw [hlat] at hx; exact rb'.lit_at x hx,
        fun e he p hp => by
          rw [hlep] at he
          rcases List.mem_append.mp he with he | he
          · exact rb'.lits_ep e he p hp
          · rw [List.mem_singleton] at he; subst he; rw [hL] at hp; exact rb'.lits p hp,
        fun e he u hu => by
          rw [hal] at he
          rcases List.mem_append.mp he with he | he
          · exact rb'.alive e he u hu
          · rw [List.mem_singleton] at he; subst he
            exact rb'.alive_at_lt hp u (sub u hu)⟩
  | Branch step cond taken =>
    have hlt := lt_of_lt_of_le (hlit_lt step cond taken (.inl rfl)) pre.length_le
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h
    peel_bind h as l with hl
    peel_bind h as v with hv
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, true_and] at e
    obtain ⟨-, rfl, rfl, -⟩ := e
    unfold certcheck_word.Lits.push at hl
    peel_bind hl as v1 with h1
    have e1 := Result.ok_injective hl
    subst e1
    refine ⟨fun p hp => by
        rw [BeamcProofs.CertCheck.WalkRecord.push_val h1] at hp
        rcases List.mem_append.mp hp with hp | hp
        · exact rb'.lits p hp
        · rw [List.mem_singleton] at hp; rw [hp]; exact hlt,
      fun x hx => by
        rw [BeamcProofs.CertCheck.WalkRecord.push_val hv] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact rb'.lit_at x hx
        · rw [List.mem_singleton] at hx; rw [hx]; exact hlt,
      rb'.lits_ep, rb'.alive⟩
  | Fails step fails failed =>
    have hlt := lt_of_lt_of_le (hlit_lt step fails failed (.inr rfl)) pre.length_le
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h
    peel_bind h as l with hl
    peel_bind h as v with hv
    unfold certcheck_word.Lits.push at hl
    peel_bind hl as v1 with h1
    have e1 := Result.ok_injective hl
    subst e1
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      exact absurd e.1.1 (by simp [certcheck.CC_END, opt_verify.VALID])
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq, true_and] at e
      obtain ⟨-, rfl, rfl, -⟩ := e
      refine ⟨fun p hp => by
          rw [BeamcProofs.CertCheck.WalkRecord.push_val h1] at hp
          rcases List.mem_append.mp hp with hp | hp
          · exact rb'.lits p hp
          · rw [List.mem_singleton] at hp; rw [hp]; exact hlt,
        fun x hx => by
          rw [BeamcProofs.CertCheck.WalkRecord.push_val hv] at hx
          rcases List.mem_append.mp hx with hx | hx
          · exact rb'.lit_at x hx
          · rw [List.mem_singleton] at hx; rw [hx]; exact hlt,
        rb'.lits_ep, rb'.alive⟩
  | End a b =>
    unfold certcheck_mach.path_check.tgt_event at h
    try simp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, true_and] at e
    obtain ⟨-, -, -, rfl, -⟩ := e
    exact rb'
  | Bad a =>
    unfold certcheck_mach.path_check.tgt_event at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, true_and] at e
    obtain ⟨-, -, -, rfl, -⟩ := e
    exact rb'

private theorem iter_ev_lit_lt (R : BeamcProofs.SsaSym.W.Reads)
    {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {cur cur' : certcheck_mach.Cursor} {ev ev' : certcheck_mach.Ev}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', false)))
    (ia : BeamcProofs.CertCheck.Walk.InArena (ar, st))
    (no : ar'.overflow = false)
    (wf : BeamcProofs.SsaSym.W.Arena.WF (BeamcProofs.RouteB.Checker.MachInv.wArena ar'))
    {stp l : Std.U32} {p : Bool}
    (hev : ev' = .Branch stp l p ∨ ev' = .Fails stp l p) :
    l.val < ar'.nodes.val.length := by
  rcases hev with rfl | rfl
  · obtain ⟨_, _, _, _, _, ar1, st1, -, -, -, hs, hne, hbf, -, -⟩ :=
      BeamcProofs.CertCheck.CutWalk.iter_branch_event h
    have hshape := (BeamcProofs.CertCheck.Walk.branchFacts_shape hbf).1
    subst hshape
    exact BeamcProofs.CertCheck.SubstBound.subst_lt R hs ia no wf hne
  · unfold certcheck_mach.next_event_loop.body at h
    simp only [↓reduceIte, lift, bind_ok] at h
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1
    obtain ⟨stp0, hidx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    case h_1 hk =>
      split at h
      · split at h
        · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        split at h
        · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1
        obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨⟨p1, ar1, st1⟩, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if p1 = ssa_sym.sym.NONE then _ else _) = _ at h
        split at h
        · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1
        · rename_i hne
          by_cases h81 : i8 = 1#u32
          · simp only [h81, ↓reduceIte] at h
            have e := Result.ok_injective h
            simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl, -, hev', -⟩ := e
            injection hev' with _ hlp _
            subst hlp
            exact BeamcProofs.CertCheck.SubstBound.subst_lt R hs ia no wf hne
          · simp only [h81, ↓reduceIte] at h
            obtain ⟨⟨b, ar2, st2⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            change (if b = true then _ else _) = _ at h
            split at h
            · have e := Result.ok_injective h
              simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
              obtain ⟨rfl, rfl, -, hev', -⟩ := e
              injection hev' with _ hlp _
              subst hlp
              have hg := BeamcProofs.CertCheck.Walk.applyWrites_grows R hw
              have no1 : ar1.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows hg no
              have wf1 : BeamcProofs.SsaSym.W.Arena.WF (BeamcProofs.RouteB.Checker.MachInv.wArena ar1) :=
                fun i n hi => wf i n (BeamcProofs.CertCheck.AddSound.prefix_getElem? (BeamcProofs.RouteB.Cut.Word.wArena_pre hg.1) hi)
              exact lt_of_lt_of_le (BeamcProofs.CertCheck.SubstBound.subst_lt R hs ia no1 wf1 hne) hg.1.length_le
            · have e := Result.ok_injective h
              simp only [ControlFlow.cont.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_and, Bool.true_eq_false] at e
      · obtain ⟨⟨b, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if b = true then _ else _) = _ at h
        split at h <;>
          (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_and, Bool.true_eq_false] at e)
    case h_2 hk =>
      obtain ⟨⟨b, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = _ at h
      split at h <;>
        (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_and, Bool.true_eq_false] at e)
    case h_3 op imm args hk =>
      rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
      simp only [decide_eq_true_eq] at h
      split at h
      · obtain ⟨⟨a, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        split at h
        · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        split at h
        swap
        · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1
        obtain ⟨⟨b1, ar2, st2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if b1 = true then _ else _) = _ at h
        split at h
        · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1
        · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1
      obtain ⟨⟨a, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1
    case h_4 k ro ke rm hk =>
      obtain ⟨⟨b, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = _ at h
      split at h <;>
        (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
    case h_5 cond th el hk =>
      split at h
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1
      obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨⟨cc, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if cc = ssa_sym.sym.NONE then _ else _) = _ at h
      split at h
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1
      obtain ⟨⟨ar2, st2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      by_cases h80 : i8 = 0#u32 <;> simp only [h80, ↓reduceIte] at h <;>
        (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
    case h_6 hk =>
      obtain ⟨⟨b, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = _ at h
      split at h <;>
        (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_and, Bool.true_eq_false] at e)
    case h_7 hk =>
      obtain ⟨o, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_and] at e
      obtain ⟨⟨o1, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (match o1 with | none => _ | some r => _) = _ at h
      split at h
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_and] at e
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h <;>
        (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_and] at e)

private theorem recBounds_walk (R : BeamcProofs.SsaSym.W.Reads) (gcG : BeamcProofs.CertCheck.CutWalk.GcGrows)
    {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {cfg : BeamcProofs.CertCheck.CutWalk.SmfCtx}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    {q0 : BeamcProofs.CertCheck.CutWalk.SmfState} {n : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {ps : certcheck_mach.path_check.P}
    {q : BeamcProofs.CertCheck.CutWalk.SmfState}
    (w : BeamcProofs.CertCheck.CutWalk.WalkRun s choices cfg x0 ps0 q0 n y ps q)
    (g : BeamcProofs.CertCheck.WalkRecord.Good y)
    (no : y.1.overflow = false)
    (h0 : x0.2.2.2.2 = true)
    (rv : BeamcProofs.CertCheck.ResVal.ResVal ps0 x0.1)
    (hlit : ∀ {m ar st cur ev ps' q' ar' st' cur' ev'},
      BeamcProofs.CertCheck.CutWalk.WalkRun s choices cfg x0 ps0 q0 m (ar, st, cur, ev, true) ps' q' →
      BeamcProofs.RouteB.Checker.Walk.Iter s choices (ar, st, cur, ev, true) (ar', st', cur', ev', false) →
      BeamcProofs.CertCheck.Walk.Grow (ar', st') (y.1, y.2.1) →
      ∀ stp l p, (ev' = .Branch stp l p ∨ ev' = .Fails stp l p) → l.val < ar'.nodes.val.length)
    (rb0 : RecBounds x0.1 ps0) :
    RecBounds y.1 ps := by
  induction w with
  | refl => exact rb0
  | @iter n y z ps q hw hi ih =>
    have g1 : BeamcProofs.CertCheck.Walk.Grow (y.1, y.2.1) (z.1, z.2.1) :=
      BeamcProofs.CertCheck.CutWalk.walkRun_grow R gcG
        (BeamcProofs.CertCheck.CutWalk.barGrows gcG)
        (BeamcProofs.CertCheck.CutWalk.WalkRun.iter (BeamcProofs.CertCheck.CutWalk.WalkRun.refl (cfg := cfg) (ps0 := ps) (q0 := q)) hi) g
    exact (ih (.inl (BeamcProofs.RouteB.Checker.Walk.iter_running hi))
      (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g1 no)
      (fun hwm him hgm => hlit hwm him ⟨hgm.1.trans g1.1, fun h => g1.2 (hgm.2 h)⟩)).mono g1.1
  | @event n ar st cur ev ps q ar2 st2 st3 ps1 cur2 q2 hw ht hsmf ih =>
    have hb : ∀ k, ev = .Bad k → k = opt_verify.VALID := by
      intro k hk; subst hk
      unfold certcheck_mach.path_check.tgt_event at ht
      have e := Result.ok_injective ht
      simp only [Prod.mk.injEq] at e
      exact e.1.1
    have g1 : BeamcProofs.CertCheck.Walk.Grow (ar, st) (ar2, st2) :=
      BeamcProofs.CertCheck.CutWalk.tgt_event_grow
        (BeamcProofs.CertCheck.CutWalk.barGrows gcG) ht
    have hno_ar : ar.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g1 no
    have hrv : BeamcProofs.CertCheck.ResVal.ResVal ps ar :=
      BeamcProofs.CertCheck.ResVal.resVal_run R gcG hw (.inr hb) rv
    have hrb := ih (.inr hb) hno_ar
      (fun hwm him hgm => hlit hwm him ⟨hgm.1.trans g1.1, fun h => g1.2 (hgm.2 h)⟩)
    cases hw with
    | refl => cases h0
    | @iter m y0 _ _ _ hw' hi' =>
      rcases y0 with ⟨a0, s0, c0, e0, r0⟩
      have hr0 : r0 = true := BeamcProofs.RouteB.Checker.Walk.iter_running hi'
      subst hr0
      exact recBounds_event R gcG.2 ht hrv no hrb (fun stp l p he => hlit hw' hi' g1 stp l p he)

private theorem run_gcs_later_aux (R : BeamcProofs.SsaSym.W.Reads)
    {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {cfg : BeamcProofs.CertCheck.CutWalk.SmfCtx}
    {a b : BeamcProofs.CertCheck.WalkRecord.RState}
    (h : Relation.ReflTransGen (BeamcProofs.CertCheck.WalkRecord.MStep s choices cfg) a b) :
    (a.1.2.1.epoch.val ≤ b.1.2.1.epoch.val ∧
      ∃ G, b.2.1.gc_epochs.val = a.2.1.gc_epochs.val ++ G ∧
        ∀ x ∈ G, a.1.2.1.epoch.val ≤ x.val) ∨
    (b.1.2.2.2.2 = false ∧ ∃ k, b.1.2.2.2.1 = .Bad k ∧ k ≠ opt_verify.VALID) := by
  induction h with
  | refl => exact .inl ⟨le_rfl, [], by simp, by simp⟩
  | tail _ hs ih =>
    cases hs with
    | @iter y z ps q hi =>
      obtain ⟨ar, st, cur, ev, run⟩ := y
      obtain ⟨ar', st', cur', ev', run'⟩ := z
      rcases ih with ⟨hle, G, hG, hGx⟩ | ⟨hr, k, hev, hk⟩
      · have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
        simp only at hy; subst hy
        by_cases hbad : run' = false ∧ ∃ k, ev' = .Bad k
        · obtain ⟨rfl, k, rfl⟩ := hbad
          exact .inr ⟨rfl, k, rfl, BeamcProofs.CertCheck.CutEndLabel.body_bad hi rfl⟩
        · have nb : run' = false → ∀ k, ev' ≠ .Bad k := fun hf k he => hbad ⟨hf, k, he⟩
          have hep : st.epoch.val ≤ st'.epoch.val := by
            rcases hs' : s.steps.val[cur.step.val]? with _ | stp
            · obtain ⟨est, -, -⟩ := BeamcProofs.CertCheck.WalkRecord.iter_nostep_bad hi hs'
              rw [est]
            · rcases BeamcProofs.CertCheck.WalkEpoch.iter_epoch R s choices stp hi hs' nb with
                ⟨e1, -⟩ | ⟨-, e1⟩
              · rw [e1]
              · dsimp only at e1; omega
          exact .inl ⟨le_trans hle hep, G, hG, hGx⟩
      · exact absurd (BeamcProofs.RouteB.Checker.Walk.iter_running hi) (by rw [hr]; simp)
    | @event ar st cur ev ps q ar2 st2 st3 ps1 cur2 q2 ht hsmf =>
      rcases ih with ⟨hle, G, hG, hGx⟩ | ⟨-, k, hev, hk⟩
      swap
      · subst hev
        unfold certcheck_mach.path_check.tgt_event at ht
        simp only at ht
        have e := Result.ok_injective ht
        simp only [Prod.mk.injEq] at e
        exact absurd e.1.1 hk
      have hfm : BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged st2 st3 := hsmf.frame
      have hep3 : st3.epoch = st2.epoch := by rw [hfm]
      have hst_le : st.epoch.val ≤ st2.epoch.val := by
        cases BeamcProofs.CertCheck.WalkRecord.tgt_event_rec R ht with
        | same _ _ he _ => rw [he]
        | lit _ _ _ _ _ he _ _ _ _ _ => rw [he]
        | gc _ _ _ _ he _ _ _ _ _ _ => rw [he]
        | barrier _ _ _ _ he _ _ _ _ _ _ _ => omega
      have hgc := BeamcProofs.CertCheck.WalkRecord.tgt_event_gcs ht
      refine .inl ⟨by rw [hep3]; exact le_trans hle hst_le, ?_⟩
      cases ev with
      | Gc k =>
        by_cases hbt : certcheck_mach.path_check.bifcmp_step s k = ok true
        · exact ⟨G, by rw [hgc.2.2.2 k rfl hbt]; exact hG, hGx⟩
        · have hbf : certcheck_mach.path_check.bifcmp_step s k = ok false := by
            unfold certcheck_mach.path_check.tgt_event at ht
            try simp only at ht
            peel_bind ht; peel_bind ht; peel_bind ht; peel_bind ht
            peel_bind ht as b with hb
            cases b with
            | true => exact absurd hb hbt
            | false => exact hb
          refine ⟨G ++ [st2.epoch], by rw [hgc.2.1 k rfl hbf, hG, List.append_assoc], fun x hx => ?_⟩
          rcases List.mem_append.mp hx with hx | hx
          · exact hGx x hx
          · rw [List.mem_singleton] at hx; subst hx; exact le_trans hle hst_le
      | Barrier step op imm args =>
        refine ⟨G ++ [st2.epoch], by rw [hgc.2.2.1 step op imm args rfl, hG, List.append_assoc], fun x hx => ?_⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact hGx x hx
        · rw [List.mem_singleton] at hx; subst hx; exact le_trans hle hst_le
      | Branch step cond taken =>
        have hkeep : ps1.gc_epochs = ps.gc_epochs := by
          unfold certcheck_mach.path_check.tgt_event at ht
          simp only at ht; peel_bind ht; peel_bind ht
          have e := Result.ok_injective ht; simp only [Prod.mk.injEq] at e
          obtain ⟨-, -, -, rfl, -⟩ := e; rfl
        exact ⟨G, by rw [hkeep]; exact hG, hGx⟩
      | Fails step fails failed =>
        have hkeep : ps1.gc_epochs = ps.gc_epochs := by
          unfold certcheck_mach.path_check.tgt_event at ht
          simp only at ht; peel_bind ht; peel_bind ht
          rw [ite_eq_iff] at ht; rcases ht with ⟨-, ht⟩ | ⟨-, ht⟩
          · have e := Result.ok_injective ht; simp only [Prod.mk.injEq] at e
            exact absurd e.1.1 (by unfold certcheck.CC_END opt_verify.VALID; decide)
          · have e := Result.ok_injective ht; simp only [Prod.mk.injEq] at e
            obtain ⟨-, -, -, rfl, -⟩ := e; rfl
        exact ⟨G, by rw [hkeep]; exact hG, hGx⟩
      | End stp e =>
        unfold certcheck_mach.path_check.tgt_event at ht; simp only at ht
        have he := Result.ok_injective ht; simp at he
      | Bad k =>
        have hkeep : ps1.gc_epochs = ps.gc_epochs := by
          unfold certcheck_mach.path_check.tgt_event at ht; simp only at ht
          have e := Result.ok_injective ht; simp only [Prod.mk.injEq] at e
          obtain ⟨-, -, -, rfl, -⟩ := e; rfl
        exact ⟨G, by rw [hkeep]; exact hG, hGx⟩

private theorem run_gcs_later (R : BeamcProofs.SsaSym.W.Reads)
    {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {cfg : BeamcProofs.CertCheck.CutWalk.SmfCtx}
    {a b : BeamcProofs.CertCheck.WalkRecord.RState}
    (h : Relation.ReflTransGen (BeamcProofs.CertCheck.WalkRecord.MStep s choices cfg) a b)
    (g : BeamcProofs.CertCheck.WalkRecord.Good b.1) :
    a.1.2.1.epoch.val ≤ b.1.2.1.epoch.val ∧
      ∃ G, b.2.1.gc_epochs.val = a.2.1.gc_epochs.val ++ G ∧
        ∀ x ∈ G, a.1.2.1.epoch.val ≤ x.val := by
  rcases run_gcs_later_aux R h with ok | ⟨hr, k, hev, hk⟩
  · exact ok
  · rcases g with hg | hg
    · simp [hg] at hr
    · exact absurd (hg k hev) hk

private theorem lastOf_eq_of_mem {ep : Std.U32} {d1 d2 : alloc.vec.Vec (Std.U32 × Bool)}
    {l : List (Std.U32 × alloc.vec.Vec (Std.U32 × Bool))}
    (h : ∃ x ∈ l, x.1 = ep) :
    BeamcProofs.CertCheck.WalkRecord.lastOf ep d1 l =
      BeamcProofs.CertCheck.WalkRecord.lastOf ep d2 l := by
  induction l generalizing d1 d2 with
  | nil => obtain ⟨_, hx, _⟩ := h; cases hx
  | cons x xs ih =>
    unfold BeamcProofs.CertCheck.WalkRecord.lastOf at *
    rw [List.foldl_cons, List.foldl_cons]
    by_cases hx : x.1 = ep
    · rw [if_pos hx, if_pos hx]
    · rw [if_neg hx, if_neg hx]
      obtain ⟨y, hy, hye⟩ := h
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd hye hx
      · exact ih ⟨y, hy', hye⟩

set_option maxHeartbeats 1000000 in
private theorem iter_ev_step_eq {s : opt_verify.seg.Segment} {ch : Slice Std.U32}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {cur cur' : certcheck_mach.Cursor} {ev ev' : certcheck_mach.Ev}
    (h : certcheck_mach.next_event_loop.body s ch ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', false))) :
    ∀ step a b, (ev' = .Branch step a b ∨ ev' = .Fails step a b) → step = cur.step := by
  intro step a b hev
  have not_ev : ∀ {e : certcheck_mach.Ev}, ev' = e →
      (∀ x y z, e ≠ .Branch x y z) → (∀ x y z, e ≠ .Fails x y z) → False := by
    intro e he nb nf
    rcases hev with rfl | rfl
    · exact nb _ _ _ he.symm
    · exact nf _ _ _ he.symm
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    exact (not_ev e.2.2.2.1.symm (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)).elim
  split at h
  · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    exact (not_ev e.2.2.2.1.symm (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)).elim
  obtain ⟨stp, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · split at h
    · split at h
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact (not_ev e.2.2.2.1.symm (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)).elim
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact (not_ev e.2.2.2.1.symm (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)).elim
      obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨⟨p, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if p = ssa_sym.sym.NONE then _ else _) = _ at h
      split at h
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact (not_ev e.2.2.2.1.symm (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)).elim
      by_cases h81 : i8 = 1#u32
      · simp only [h81, ↓reduceIte] at h
        have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        rcases hev with he | he
        · rw [← e.2.2.2.1] at he; cases he
        · rw [← e.2.2.2.1] at he; cases he; rfl
      · simp only [h81, ↓reduceIte] at h
        obtain ⟨⟨b0, _, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if b0 = true then _ else _) = _ at h
        split at h
        · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          rcases hev with he | he
          · rw [← e.2.2.2.1] at he; cases he
          · rw [← e.2.2.2.1] at he; cases he; rfl
        · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          exact (not_ev e.2.2.2.1.symm (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)).elim
    · obtain ⟨⟨b0, _, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b0 = true then _ else _) = _ at h
      split at h
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        cases e.2.2.2.2
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact (not_ev e.2.2.2.1.symm (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)).elim
  · obtain ⟨⟨b0, _, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b0 = true then _ else _) = _ at h
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      cases e.2.2.2.2
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact (not_ev e.2.2.2.1.symm (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)).elim
  · rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · obtain ⟨⟨_, _, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact (not_ev e.2.2.2.1.symm (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)).elim
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      swap
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact (not_ev e.2.2.2.1.symm (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)).elim
      obtain ⟨⟨b1, _, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b1 = true then _ else _) = _ at h
      split at h
      · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact (not_ev e.2.2.2.1.symm (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)).elim
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact (not_ev e.2.2.2.1.symm (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)).elim
    obtain ⟨⟨_, _, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact (not_ev e.2.2.2.1.symm (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)).elim
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact (not_ev e.2.2.2.1.symm (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)).elim
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    exact (not_ev e.2.2.2.1.symm (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)).elim
  · obtain ⟨⟨b0, _, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b0 = true then _ else _) = _ at h
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact (not_ev e.2.2.2.1.symm (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)).elim
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact (not_ev e.2.2.2.1.symm (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)).elim
  · split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact (not_ev e.2.2.2.1.symm (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)).elim
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact (not_ev e.2.2.2.1.symm (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)).elim
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨cc, _, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if cc = ssa_sym.sym.NONE then _ else _) = _ at h
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact (not_ev e.2.2.2.1.symm (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)).elim
    obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      rcases hev with he | he
      · rw [← e.2.2.2.1] at he; cases he; rfl
      · rw [← e.2.2.2.1] at he; cases he
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      rcases hev with he | he
      · rw [← e.2.2.2.1] at he; cases he; rfl
      · rw [← e.2.2.2.1] at he; cases he
  · obtain ⟨⟨b0, _, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b0 = true then _ else _) = _ at h
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      cases e.2.2.2.2
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact (not_ev e.2.2.2.1.symm (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)).elim
  · obtain ⟨o, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases o with
    | none =>
      have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact (not_ev e.2.2.2.1.symm (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)).elim
    | some p =>
      dsimp only at h
      obtain ⟨⟨o1, _, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases o1 with
      | none =>
        have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact (not_ev e.2.2.2.1.symm (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)).elim
      | some r =>
        obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if b = true then _ else _) = _ at h
        split at h
        · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          exact (not_ev e.2.2.2.1.symm (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)).elim
        · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          exact (not_ev e.2.2.2.1.symm (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)).elim

set_option maxHeartbeats 1000000 in
private theorem litsBelow_walk (R : BeamcProofs.SsaSym.W.Reads) {s : opt_verify.seg.Segment}
    (sf : BeamcProofs.CertCheck.BarStepOnce.SegFwd s)
    {ch : Slice Std.U32} {cfg : BeamcProofs.CertCheck.CutWalk.SmfCtx}
    {tr : List (Nat × Nat)} {x0 : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps0 : certcheck_mach.path_check.P} {q0 : BeamcProofs.CertCheck.CutWalk.SmfState}
    {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps : certcheck_mach.path_check.P} {q : BeamcProofs.CertCheck.CutWalk.SmfState}
    (w : BeamcProofs.CertCheck.CutWalk.WalkRun s ch cfg x0 ps0 q0 n y ps q)
    (h0 : x0.2.2.2.2 = true) (c0 : BeamcProofs.CertCheck.CutWalk.CurRun s ch x0.2.2.1 tr)
    (hl0 : ps0.lit_at.val = []) :
    ((y.2.2.2.2 = false → ∀ k, y.2.2.2.1 ≠ .Bad k) →
      ∀ x ∈ ps.lit_at.val, x.1.val < y.2.2.1.step.val) ∧
    (y.2.2.2.2 = false →
      y.2.2.2.1 ≠ .Bad opt_verify.VALID ∧
      (∀ step cond taken, y.2.2.2.1 = .Branch step cond taken →
        step.val < y.2.2.1.step.val) ∧
      (∀ step fails failed, y.2.2.2.1 = .Fails step fails failed →
        step.val < y.2.2.1.step.val) ∧
      (∀ step op imm a, y.2.2.2.1 = .Barrier step op imm a →
        step = y.2.2.1.step ∧
        ∃ stp, s.steps.val[y.2.2.1.step.val]? = some stp ∧ BeamcProofs.CertCheck.ArmsReach.Plain stp.kind)) := by
  induction w with
  | refl =>
    exact ⟨fun _ x hx => by rw [hl0] at hx; simp at hx, fun h => by rw [h0] at h; cases h⟩
  | @iter n y z ps q w' hit ih =>
    have I := BeamcProofs.CertCheck.CutEndLabel.runInv_walk w' h0 c0
    have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hit
    have old := ih.1 (fun h => by rw [hr] at h; cases h)
    obtain ⟨ar, st, cur, ev, run⟩ := y
    obtain ⟨ar', st', cur', ev', run'⟩ := z
    simp only at hr old
    subst hr
    unfold BeamcProofs.RouteB.Checker.Walk.Iter at hit
    simp only at hit
    rcases I.1 rfl with run0 | hn
    swap
    · have e := BeamcProofs.CertCheck.CutEndLabel.body_none hn hit
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
      refine ⟨fun hz => absurd rfl (hz rfl _), fun _ => ?_⟩
      refine ⟨(fun he => absurd (certcheck_mach.Ev.Bad.inj he) (by unfold opt_verify.VALID certcheck_mach.CM_SEGMENT; decide)), ?_, ?_, ?_⟩
      · intro _ _ _ he; cases he
      · intro _ _ _ he; cases he
      · intro _ _ _ _ he; cases he
    by_cases hbad : run' = false ∧ ∃ k, ev' = .Bad k
    · obtain ⟨rfl, k, rfl⟩ := hbad
      have hne : k ≠ opt_verify.VALID := BeamcProofs.CertCheck.CutEndLabel.body_bad hit rfl
      refine ⟨fun hz => absurd rfl (hz rfl k), fun _ => ?_⟩
      refine ⟨fun he => hne (by cases he; rfl), ?_, ?_, ?_⟩
      · intro _ _ _ he; cases he
      · intro _ _ _ he; cases he
      · intro _ _ _ _ he; cases he
    have nb : run' = false → ∀ k, ev' ≠ .Bad k := fun hf k he => hbad ⟨hf, k, he⟩
    have le : cur.step.val ≤ cur'.step.val := by
      obtain ⟨c, tr', hd, hcase⟩ := BeamcProofs.CertCheck.CutWalk.iter_cursor hit nb run0
      unfold BeamcProofs.CertCheck.CutWalk.CurRun at run0
      rw [hd] at run0
      rcases hcase with ⟨-, cr⟩ | ⟨-, -, cr | ⟨-, hnone⟩⟩ | ⟨-, rfl, -⟩
      · unfold BeamcProofs.CertCheck.CutWalk.CurRun at cr
        exact le_of_lt (BeamcProofs.CertCheck.BarStepOnce.lt_of_tail sf run0 cr)
      · unfold BeamcProofs.CertCheck.CutWalk.CurRun at cr
        exact le_of_lt (BeamcProofs.CertCheck.BarStepOnce.lt_of_tail sf run0 cr)
      · rw [hnone]; exact BeamcProofs.CertCheck.BarStepOnce.u32_le_none _
      · exact le_refl _
    refine ⟨fun _ x hx => lt_of_lt_of_le (old x hx) le, fun hf => ?_⟩
    subst hf
    refine ⟨fun he => nb rfl _ he,
      fun step cond taken he => ?_, fun step fails failed he => ?_, fun step op imm a he => ?_⟩
    · subst he
      obtain ⟨stp, c0', th, el, _, _, _, hstp, hsk, -, -, -, -, -, hstep'⟩ :=
        BeamcProofs.CertCheck.CutWalk.iter_branch_event hit
      have h2 := (sf _ _ hstp).2 c0' th el hsk
      have hlt : cur.step.val < cur'.step.val := by
        rw [hstep']; cases taken <;> simp [h2.1, h2.2]
      have hcur_eq : step = cur.step := iter_ev_step_eq hit step cond taken (.inl rfl)
      rw [hcur_eq]; exact hlt
    · subst he
      have hcur_lt : cur.step.val < cur'.step.val := by
        obtain ⟨c, tr', hd, hcase⟩ := BeamcProofs.CertCheck.CutWalk.iter_cursor hit nb run0
        unfold BeamcProofs.CertCheck.CutWalk.CurRun at run0
        rw [hd] at run0
        rcases hcase with ⟨-, cr⟩ | ⟨-, -, cr | ⟨-, hnone⟩⟩ | ⟨-, -, hat, -⟩
        · unfold BeamcProofs.CertCheck.CutWalk.CurRun at cr
          exact BeamcProofs.CertCheck.BarStepOnce.lt_of_tail sf run0 cr
        · unfold BeamcProofs.CertCheck.CutWalk.CurRun at cr
          exact BeamcProofs.CertCheck.BarStepOnce.lt_of_tail sf run0 cr
        · by_cases hcn : cur.step = ssa_sym.sym.NONE
          · have e := BeamcProofs.CertCheck.CutEndLabel.body_none hcn hit
            simp only [Prod.mk.injEq] at e; cases e.2.2.2.1
          · rw [hnone]
            have := cur.step.hmax; simp at this
            rw [BeamcProofs.CertCheck.Coh.none_val]
            have : cur.step.val ≠ 4294967295 := fun heq => hcn (UScalar.eq_of_val_eq (by rw [heq, BeamcProofs.CertCheck.Coh.none_val]))
            omega
        · rcases hat with ⟨_, _, _, he⟩ | ⟨_, he⟩ <;> cases he
      have hcur_eq : step = cur.step := iter_ev_step_eq hit step fails failed (.inr rfl)
      rw [hcur_eq]; exact hcur_lt
    · subst he
      obtain ⟨rfl, rfl, stp0, hs0, hpl0⟩ := BeamcProofs.CertCheck.CutEndLabel.body_barrier hit rfl
      exact ⟨rfl, stp0, hs0, hpl0⟩
  | @event n ar st cur ev ps q ar2 st2 st3 ps1 cur2 q2 w' ht hsmf ih =>
    refine ⟨fun _ x hx => ?_, fun h => by cases h⟩
    have hnb : ∀ k, ev ≠ .Bad k := fun k hk => by
      subst hk
      have hnv : certcheck_mach.Ev.Bad k ≠ certcheck_mach.Ev.Bad opt_verify.VALID := (ih.2 rfl).1
      unfold certcheck_mach.path_check.tgt_event at ht
      have e := Result.ok_injective ht
      simp only [Prod.mk.injEq] at e
      exact hnv (by rw [e.1.1])
    have old := ih.1 (fun _ => hnb)
    cases ev with
    | Branch step cond taken =>
      have hlt := (ih.2 rfl).2.1 step cond taken rfl
      have hcur2 : cur2 = cur := by
        unfold certcheck_mach.path_check.tgt_event at ht
        peel_bind ht; peel_bind ht
        have e := Result.ok_injective ht
        simp only [Prod.mk.injEq] at e
        exact e.2.2.2.2.symm
      have hlat : ps1.lit_at.val = ps.lit_at.val ++ [(step, cond, taken, st.epoch)] := by
        unfold certcheck_mach.path_check.tgt_event at ht
        peel_bind ht; peel_bind ht as v with hv
        have e := Result.ok_injective ht
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, -, -, rfl, -⟩ := e
        exact BeamcProofs.CertCheck.WalkRecord.push_val hv
      rw [hcur2]; rw [hlat] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact old x hx
      · rw [List.mem_singleton] at hx; subst hx; exact hlt
    | Fails step fails failed =>
      have hlt := (ih.2 rfl).2.2.1 step fails failed rfl
      have hcur2 : cur2 = cur := by
        unfold certcheck_mach.path_check.tgt_event at ht
        peel_bind ht; peel_bind ht
        rw [ite_eq_iff] at ht; rcases ht with ⟨-, ht⟩ | ⟨-, ht⟩
        · have e := Result.ok_injective ht; simp only [Prod.mk.injEq] at e
          exact absurd e.1.1 (by unfold certcheck.CC_END opt_verify.VALID; decide)
        · have e := Result.ok_injective ht; simp only [Prod.mk.injEq] at e
          exact e.2.2.2.2.symm
      have hlat : ps1.lit_at.val = ps.lit_at.val ++ [(step, fails, failed, st.epoch)] := by
        unfold certcheck_mach.path_check.tgt_event at ht
        peel_bind ht; peel_bind ht as v with hv
        rw [ite_eq_iff] at ht; rcases ht with ⟨-, ht⟩ | ⟨-, ht⟩
        · have e := Result.ok_injective ht; simp only [Prod.mk.injEq] at e
          exact absurd e.1.1 (by unfold certcheck.CC_END opt_verify.VALID; decide)
        · have e := Result.ok_injective ht; simp only [Prod.mk.injEq] at e
          obtain ⟨-, -, -, rfl, -⟩ := e
          exact BeamcProofs.CertCheck.WalkRecord.push_val hv
      rw [hcur2]; rw [hlat] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact old x hx
      · rw [List.mem_singleton] at hx; subst hx; exact hlt
    | Gc _ =>
      have hlat : ps1.lit_at = ps.lit_at := by
        cases BeamcProofs.CertCheck.WalkRecord.tgt_event_rec R ht with
        | same _ _ _ hp => rw [hp]
        | lit _ _ _ ng => exact absurd rfl (ng _)
        | gc _ _ _ _ _ _ _ h1 => exact h1
      have hcur2 : cur2 = cur := by
        unfold certcheck_mach.path_check.tgt_event at ht
        try simp only at ht
        peel_bind ht; peel_bind ht; peel_bind ht; peel_bind ht; peel_bind ht
        peel_bind ht; peel_bind ht; peel_bind ht; peel_bind ht
        have e := Result.ok_injective ht; simp only [Prod.mk.injEq] at e
        exact e.2.2.2.2.symm
      rw [hcur2]; rw [hlat] at hx; exact old x hx
    | Barrier step op imm args =>
      have hlat : ps1.lit_at = ps.lit_at := by
        cases BeamcProofs.CertCheck.WalkRecord.tgt_event_rec R ht with
        | same _ _ _ hp => rw [hp]
        | lit _ _ _ _ nb => exact absurd rfl (nb _ _ _ _)
        | barrier _ _ _ _ _ _ _ h1 => exact h1
      obtain ⟨heq_st, stp1, hs1, hpl⟩ := (ih.2 rfl).2.2.2 step op imm args rfl
      dsimp only at heq_st hs1
      subst heq_st
      obtain ⟨hbar, -⟩ := BeamcProofs.CertCheck.CutEndLabel.tgtEvent_cur ht
      obtain ⟨stp', hs', hcur2⟩ := hbar _ _ _ _ rfl
      have hlt : cur.step.val < stp'.next.val := by
        rw [hs'] at hs1; cases hs1
        exact (sf _ _ hs').1 (.inl hpl)
      rw [hlat] at hx; rw [hcur2]; exact lt_trans (old x hx) hlt
    | End _ _ =>
      unfold certcheck_mach.path_check.tgt_event at ht; simp only at ht
      have he := Result.ok_injective ht; simp at he
    | Bad k => exact absurd rfl (hnb k)

set_option maxHeartbeats 1000000 in
private theorem iter_step_le {s : opt_verify.seg.Segment}
    (sf : BeamcProofs.CertCheck.BarStepOnce.SegFwd s) {ch : Slice Std.U32}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {cur cur' : certcheck_mach.Cursor} {ev ev' : certcheck_mach.Ev} {run' : Bool}
    (h : certcheck_mach.next_event_loop.body s ch ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (nb : run' = false → ∀ k, ev' ≠ .Bad k) :
    cur.step.val ≤ cur'.step.val := by
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    exact absurd e.2.2.2.1.symm (nb e.2.2.2.2.symm _)
  split at h
  · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    exact absurd e.2.2.2.1.symm (nb e.2.2.2.2.symm _)
  obtain ⟨stp, hidx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, estp⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have hstp : s.steps.val[cur.step.val]? = some stp := by
    rw [← hcv, List.getElem?_eq_getElem hlt, ← estp]
  have hfwd := sf cur.step.val stp hstp
  split at h
  · rename_i hk
    split at h
    · split at h
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact absurd e.2.2.2.1.symm (nb e.2.2.2.2.symm _)
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact absurd e.2.2.2.1.symm (nb e.2.2.2.2.symm _)
      obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨⟨p, _, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if p = ssa_sym.sym.NONE then _ else _) = _ at h
      split at h
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact absurd e.2.2.2.1.symm (nb e.2.2.2.2.symm _)
      by_cases h81 : i8 = 1#u32
      · simp only [h81, ↓reduceIte] at h
        have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        rw [← e.2.2.1]
        exact BeamcProofs.CertCheck.BarStepOnce.u32_le_none _
      · simp only [h81, ↓reduceIte] at h
        obtain ⟨⟨b0, _, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if b0 = true then _ else _) = _ at h
        split at h
        · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          have := e.2.2.1; subst this; exact Nat.le_of_lt (hfwd.1 (.inr hk))
        · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          exact absurd e.2.2.2.1.symm (nb e.2.2.2.2.symm _)
    · obtain ⟨⟨b0, _, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b0 = true then _ else _) = _ at h
      split at h
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        have := e.2.2.1; subst this; exact Nat.le_of_lt (hfwd.1 (.inr hk))
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact absurd e.2.2.2.1.symm (nb e.2.2.2.2.symm _)
  · rename_i hk
    obtain ⟨⟨b0, _, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b0 = true then _ else _) = _ at h
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      have := e.2.2.1; subst this; exact le_of_lt (hfwd.1 (.inl (by simp [BeamcProofs.CertCheck.ArmsReach.Plain, hk])))
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd e.2.2.2.1.symm (nb e.2.2.2.2.symm _)
  · rename_i op imm args hk
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · obtain ⟨⟨_, _, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact absurd e.2.2.2.1.symm (nb e.2.2.2.2.symm _)
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      swap
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact absurd e.2.2.2.1.symm (nb e.2.2.2.2.symm _)
      obtain ⟨⟨b1, _, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b1 = true then _ else _) = _ at h
      split at h
      · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        have := e.2.2.1; subst this; exact le_of_lt (hfwd.1 (.inl (by simp [BeamcProofs.CertCheck.ArmsReach.Plain, hk])))
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact absurd e.2.2.2.1.symm (nb e.2.2.2.2.symm _)
    obtain ⟨⟨_, _, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd e.2.2.2.1.symm (nb e.2.2.2.2.symm _)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd e.2.2.2.1.symm (nb e.2.2.2.2.symm _)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    have := e.2.2.1; subst this; exact le_rfl
  · rename_i k ro ke rm hk
    obtain ⟨⟨b0, _, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b0 = true then _ else _) = _ at h
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      have := e.2.2.1; subst this; exact Nat.le_of_lt (hfwd.1 (.inl (by simp [BeamcProofs.CertCheck.ArmsReach.Plain, hk])))
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd e.2.2.2.1.symm (nb e.2.2.2.2.symm _)
  · rename_i cond th el hk
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd e.2.2.2.1.symm (nb e.2.2.2.2.symm _)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd e.2.2.2.1.symm (nb e.2.2.2.2.symm _)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨cc, _, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if cc = ssa_sym.sym.NONE then _ else _) = _ at h
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd e.2.2.2.1.symm (nb e.2.2.2.2.symm _)
    obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have hb := hfwd.2 cond th el hk
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      have := e.2.2.1; subst this; exact le_of_lt hb.1
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      have := e.2.2.1; subst this; exact le_of_lt hb.2
  · rename_i hk
    obtain ⟨⟨b0, _, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b0 = true then _ else _) = _ at h
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      have := e.2.2.1; subst this; exact Nat.le_of_lt (hfwd.1 (.inl (by simp [BeamcProofs.CertCheck.ArmsReach.Plain, hk])))
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd e.2.2.2.1.symm (nb e.2.2.2.2.symm _)
  · obtain ⟨o, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases o with
    | none =>
      have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd e.2.2.2.1.symm (nb e.2.2.2.2.symm _)
    | some p =>
      obtain ⟨⟨o1, _, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases o1 with
      | none =>
        have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact absurd e.2.2.2.1.symm (nb e.2.2.2.2.symm _)
      | some r =>
        obtain ⟨b0, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if b0 = true then _ else _) = _ at h
        split at h
        · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          exact absurd e.2.2.2.1.symm (nb e.2.2.2.2.symm _)
        · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          have := e.2.2.1; subst this; exact le_rfl

set_option maxHeartbeats 1000000 in
private theorem litsLater_run_aux (R : BeamcProofs.SsaSym.W.Reads) {s : opt_verify.seg.Segment}
    (sf : BeamcProofs.CertCheck.BarStepOnce.SegFwd s)
    {choices : Slice Std.U32} {cfg : BeamcProofs.CertCheck.CutWalk.SmfCtx}
    {a b : BeamcProofs.CertCheck.WalkRecord.RState}
    (h : Relation.ReflTransGen (BeamcProofs.CertCheck.WalkRecord.MStep s choices cfg) a b)
    (hstart : a.1.2.2.2.2 = true) :
    (a.1.2.2.1.step.val ≤ b.1.2.2.1.step.val ∧
      (b.1.2.2.2.2 = false →
        (∀ step cond taken, b.1.2.2.2.1 = .Branch step cond taken → a.1.2.2.1.step.val ≤ step.val) ∧
        (∀ step fails failed, b.1.2.2.2.1 = .Fails step fails failed → a.1.2.2.1.step.val ≤ step.val) ∧
        (∀ step op imm args, b.1.2.2.2.1 = .Barrier step op imm args →
          step = b.1.2.2.1.step ∧
          ∃ stp, s.steps.val[b.1.2.2.1.step.val]? = some stp ∧
            BeamcProofs.CertCheck.ArmsReach.Plain stp.kind)) ∧
      ∃ A, b.2.1.lit_at.val = a.2.1.lit_at.val ++ A ∧
        ∀ x ∈ A, a.1.2.2.1.step.val ≤ x.1.val) ∨
    (b.1.2.2.2.2 = false ∧ ∃ k, b.1.2.2.2.1 = .Bad k ∧ k ≠ opt_verify.VALID) := by
  induction h with
  | refl =>
    exact .inl ⟨le_rfl, (fun hf => by rw [hstart] at hf; cases hf), [], by simp, by simp⟩
  | tail _ hs ih =>
    rcases ih with ⟨hle, hevF, A, hA, hAx⟩ | bad
    swap
    · rcases hs with ⟨hi⟩ | ⟨ht, -⟩
      · exact absurd (BeamcProofs.RouteB.Checker.Walk.iter_running hi) (by rw [bad.1]; decide)
      · obtain ⟨k, hev, hk⟩ := bad.2
        dsimp only at hev; rw [hev] at ht
        unfold certcheck_mach.path_check.tgt_event at ht
        have e := Result.ok_injective ht
        simp only [Prod.mk.injEq] at e
        exact absurd e.1.1 hk
    cases hs with
    | @iter y z ps q hi =>
      obtain ⟨ar, st, cur, ev, run⟩ := y
      obtain ⟨ar', st', cur', ev', run'⟩ := z
      have hrun : run = true := BeamcProofs.RouteB.Checker.Walk.iter_running hi
      subst hrun
      unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
      simp only at hi
      by_cases hbad : run' = false ∧ ∃ k, ev' = .Bad k
      · obtain ⟨rfl, k, rfl⟩ := hbad
        exact .inr ⟨rfl, k, rfl, BeamcProofs.CertCheck.CutEndLabel.body_bad hi rfl⟩
      have nb : run' = false → ∀ k, ev' ≠ .Bad k := fun hf k he => hbad ⟨hf, k, he⟩
      have hle' : cur.step.val ≤ cur'.step.val := iter_step_le sf hi nb
      refine .inl ⟨le_trans hle hle', fun hf => ?_, A, hA, hAx⟩
      subst hf
      refine ⟨fun step cond taken he => ?_, fun step fails failed he => ?_, fun step op imm args he => ?_⟩
      · have := iter_ev_step_eq hi step cond taken (.inl he)
        rw [this]; exact hle
      · have := iter_ev_step_eq hi step fails failed (.inr he)
        rw [this]; exact hle
      · subst he
        obtain ⟨rfl, rfl, stp0, hs0, hpl0⟩ := BeamcProofs.CertCheck.CutEndLabel.body_barrier hi rfl
        exact ⟨rfl, stp0, hs0, hpl0⟩
    | @event ar st cur ev ps q ar2 st2 st3 ps1 cur2 q2 ht hsmf =>
      cases ev with
      | Branch step cond taken =>
        have hstep_ge := (hevF rfl).1 step cond taken rfl
        have hcur2 : cur2 = cur := by
          unfold certcheck_mach.path_check.tgt_event at ht
          peel_bind ht; peel_bind ht
          have e := Result.ok_injective ht
          simp only [Prod.mk.injEq] at e
          exact e.2.2.2.2.symm
        have hlat : ps1.lit_at.val = ps.lit_at.val ++ [(step, cond, taken, st.epoch)] := by
          unfold certcheck_mach.path_check.tgt_event at ht
          peel_bind ht; peel_bind ht as v with hv
          have e := Result.ok_injective ht
          simp only [Prod.mk.injEq] at e
          obtain ⟨-, -, -, rfl, -⟩ := e
          exact BeamcProofs.CertCheck.WalkRecord.push_val hv
        exact .inl ⟨by rw [hcur2]; exact hle, (fun hf => by cases hf),
          A ++ [(step, cond, taken, st.epoch)],
          by rw [hlat, hA, List.append_assoc],
          fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · exact hAx x hx
            · rw [List.mem_singleton] at hx; subst hx; exact hstep_ge⟩
      | Fails step fails failed =>
        have hstep_ge := (hevF rfl).2.1 step fails failed rfl
        have hcur2 : cur2 = cur := by
          unfold certcheck_mach.path_check.tgt_event at ht
          peel_bind ht; peel_bind ht
          rw [ite_eq_iff] at ht; rcases ht with ⟨-, ht⟩ | ⟨-, ht⟩
          · have e := Result.ok_injective ht; simp only [Prod.mk.injEq] at e
            exact absurd e.1.1 (by unfold certcheck.CC_END opt_verify.VALID; decide)
          · have e := Result.ok_injective ht; simp only [Prod.mk.injEq] at e
            exact e.2.2.2.2.symm
        have hlat : ps1.lit_at.val = ps.lit_at.val ++ [(step, fails, failed, st.epoch)] := by
          unfold certcheck_mach.path_check.tgt_event at ht
          peel_bind ht; peel_bind ht as v with hv
          rw [ite_eq_iff] at ht; rcases ht with ⟨-, ht⟩ | ⟨-, ht⟩
          · have e := Result.ok_injective ht; simp only [Prod.mk.injEq] at e
            exact absurd e.1.1 (by unfold certcheck.CC_END opt_verify.VALID; decide)
          · have e := Result.ok_injective ht; simp only [Prod.mk.injEq] at e
            obtain ⟨-, -, -, rfl, -⟩ := e
            exact BeamcProofs.CertCheck.WalkRecord.push_val hv
        exact .inl ⟨by rw [hcur2]; exact hle, (fun hf => by cases hf),
          A ++ [(step, fails, failed, st.epoch)],
          by rw [hlat, hA, List.append_assoc],
          fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · exact hAx x hx
            · rw [List.mem_singleton] at hx; subst hx; exact hstep_ge⟩
      | Gc _ =>
        have hlat : ps1.lit_at = ps.lit_at := by
          cases BeamcProofs.CertCheck.WalkRecord.tgt_event_rec R ht with
          | same _ _ _ hp => rw [hp]
          | lit _ _ _ ng => exact absurd rfl (ng _)
          | gc _ _ _ _ _ _ _ h1 => exact h1
        have hcur2 : cur2 = cur := by
          unfold certcheck_mach.path_check.tgt_event at ht
          simp only at ht
          peel_bind ht; peel_bind ht; peel_bind ht; peel_bind ht; peel_bind ht
          peel_bind ht; peel_bind ht; peel_bind ht; peel_bind ht
          have e := Result.ok_injective ht; simp only [Prod.mk.injEq] at e
          exact e.2.2.2.2.symm
        exact .inl ⟨by rw [hcur2]; exact hle, (fun hf => by cases hf),
          A, by rw [hlat]; exact hA, hAx⟩
      | Barrier step op imm args =>
        have hlat : ps1.lit_at = ps.lit_at := by
          cases BeamcProofs.CertCheck.WalkRecord.tgt_event_rec R ht with
          | same _ _ _ hp => rw [hp]
          | lit _ _ _ _ nb => exact absurd rfl (nb _ _ _ _)
          | barrier _ _ _ _ _ _ _ h1 => exact h1
        obtain ⟨heq_st, stp1, hs1, hpl⟩ := (hevF rfl).2.2 step op imm args rfl
        dsimp only at heq_st hs1
        subst heq_st
        obtain ⟨hbar, -⟩ := BeamcProofs.CertCheck.CutEndLabel.tgtEvent_cur ht
        obtain ⟨stp', hs', hcur2⟩ := hbar _ _ _ _ rfl
        have hlt : cur.step.val < stp'.next.val := by
          rw [hs'] at hs1; cases hs1
          exact (sf _ _ hs').1 (.inl hpl)
        exact .inl ⟨by rw [hcur2]; exact Nat.le_trans hle (Nat.le_of_lt hlt), (fun hf => by cases hf),
          A, by rw [hlat]; exact hA, hAx⟩
      | End _ _ =>
        unfold certcheck_mach.path_check.tgt_event at ht; simp only at ht
        have he := Result.ok_injective ht; simp at he
      | Bad k =>
        unfold certcheck_mach.path_check.tgt_event at ht; simp only at ht
        have e := Result.ok_injective ht; simp only [Prod.mk.injEq] at e
        obtain ⟨-, -, -, rfl, rfl⟩ := e
        exact .inl ⟨hle, (fun hf => by cases hf), A, hA, hAx⟩

private theorem litsLater_run (R : BeamcProofs.SsaSym.W.Reads) {s : opt_verify.seg.Segment}
    (sf : BeamcProofs.CertCheck.BarStepOnce.SegFwd s)
    {choices : Slice Std.U32} {cfg : BeamcProofs.CertCheck.CutWalk.SmfCtx}
    {a b : BeamcProofs.CertCheck.WalkRecord.RState}
    (h : Relation.ReflTransGen (BeamcProofs.CertCheck.WalkRecord.MStep s choices cfg) a b)
    (g : BeamcProofs.CertCheck.WalkRecord.Good b.1)
    (hstart : a.1.2.2.2.2 = true) :
    ∃ A, b.2.1.lit_at.val = a.2.1.lit_at.val ++ A ∧
      ∀ x ∈ A, a.1.2.2.1.step.val ≤ x.1.val := by
  rcases litsLater_run_aux R sf h hstart with ⟨-, -, A, hA, hAx⟩ | ⟨hr, k, hev, hk⟩
  · exact ⟨A, hA, hAx⟩
  · rcases g with hg | hg
    · simp [hg] at hr
    · exact absurd (hg k hev) hk

private theorem ok_extend {S : Nat → Prop} {f : BeamcCore.Opt.ssa.SsaFunction}
    {V : BeamcProofs.SsaSym.Env} {a a' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {q : certcheck_mach.path_check.P}
    (pre : a.nodes.val <+: a'.nodes.val) (kids' : BeamcProofs.RouteB.Cut.Word.KidsIn a')
    (wf' : BeamcProofs.RouteB.Cut.Word.ArenaWF a') (lin' : BeamcProofs.RouteB.Cut.Word.LitsIn S a')
    (typed : BeamcProofs.SsaSym.TypedOps f (BeamcProofs.SsaSym.Ext.absArena a'))
    (envT : BeamcProofs.SsaSym.EnvTyped f V)
    (h : BeamcProofs.RouteB.Cut.Word.Ok S f V a q) :
    BeamcProofs.RouteB.Cut.Word.Ok S f V a' q :=
  ⟨kids', wf', lin', h.2.2.2.1.prefix (BeamcProofs.RouteB.Cut.Word.absArena_pre pre),
    fun step0 lit0 pol0 ep e bn =>
      BeamcProofs.RouteB.Cut.Word.EpochOk.extend pre h.1 kids' wf' typed envT
        (h.2.2.2.2 step0 lit0 pol0 ep e bn)⟩

private theorem rest_after_event
    {s : opt_verify.seg.Segment} {choices : Slice Std.U32} {cfg : BeamcProofs.CertCheck.CutWalk.SmfCtx}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT ps' psE : certcheck_mach.path_check.P}
    {ar ar2 arE : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 stE : certcheck_mach.MState}
    {cur cur2 curE : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    {stp : Std.U32} {e : opt_verify.seg.SegEnd}
    {qT qE : BeamcProofs.CertCheck.CutWalk.SmfState}
    (hy : y.2.2.2.2 = true)
    (nev : ∀ stp' e', ev ≠ .End stp' e')
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y (ar, st, cur, ev, false))
    (hte : certcheck_mach.path_check.tgt_event ar s st psT cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (hrun : Relation.ReflTransGen (BeamcProofs.CertCheck.WalkRecord.MStep s choices cfg)
      (y, psT, qT) ((arE, stE, curE, .End stp e, false), psE, qE)) :
    ∃ st3 qT',
      BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged st2 st3 ∧
      Relation.ReflTransGen (BeamcProofs.CertCheck.WalkRecord.MStep s choices cfg)
        ((ar2, st3, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true), ps', qT')
        ((arE, stE, curE, .End stp e, false), psE, qE) := by
  rcases Relation.ReflTransGen.cases_head hrun with h | ⟨⟨m1, p1, q1⟩, h1, r1⟩
  · have : y.2.2.2.2 = false := congrArg (fun z => z.1.2.2.2.2) h
    rw [hy] at this; cases this
  · cases h1 with
    | iter hi1 =>
      have hdet : m1 = (ar, st, cur, ev, false) :=
        ControlFlow.cont.inj (Result.ok_injective (hi1.symm.trans hi))
      subst hdet
      rcases Relation.ReflTransGen.cases_head r1 with h2 | ⟨⟨m2, p2, q2⟩, h2, r2⟩
      · exact absurd (congrArg (fun z => z.1.2.2.2.1) h2) (nev stp e)
      · cases h2 with
        | iter hi2 =>
          exact absurd (BeamcProofs.RouteB.Checker.Walk.iter_running hi2) (by simp)
        | event hte2 hsmf2 =>
          have hdet2 := hte2.symm.trans hte
          simp only [Result.ok.injEq, Prod.mk.injEq] at hdet2
          obtain ⟨-, h_ar, h_st, h_ps, h_cur⟩ := hdet2
          exact ⟨_, _, h_st ▸ hsmf2.frame, h_ar ▸ h_ps ▸ h_cur ▸ r2⟩
    | event _ _ =>
      cases hy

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
private theorem ok_ar2_of_branch {eC' : Nat → BitVec 64}
    {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {tr : List (Nat × Nat)}
    (hr : RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 tr)
    (hpc : pi.val < (P.X g).cert.cut.paths.val.length) (hs : ci.val < (P.X g).segs.val.length)
    {y : WState} {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (hT : TgtAt (P.X g) pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {a0 cc : Std.U32} {t : Bool}
    (hi : Iter (P.X g).segs.val[ci.val] (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms)
      y (ar, st, cur, certcheck_mach.Ev.Branch a0 cc t, false))
    (hte : certcheck_mach.path_check.tgt_event ar (P.X g).segs.val[ci.val] st psT cur
      (certcheck_mach.Ev.Branch a0 cc t) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (fa2 : Facts ar2)
    {arS psS Es vn}
    (hety : BeamcProofs.SsaSym.EnvTyped (P.X g).f Es)
    (hlit : Es.literal = (P.X g).link.literal)
    (hnames : (P.X g).SrcNames Es)
    (hvl : BeamcProofs.CertCheck.CutWalk.ValLinkV arS arS vn Es)
    (hdead : BeamcProofs.CertCheck.CutWalk.DeadIsMapGet arS psS psT vn Es)
    (heps : BeamcProofs.RouteB.Cut.Word.EpsOk (P.X g).linked (P.X g).f Es arS psS y.2.1.epoch.val)
    {arS0 psS0 wS0}
    (hsS : BeamcProofs.CertCheck.CutWalk.SrcStart (P.X g) pi ci ar0 w0 arS0 psS0 wS0)
    (hpre_arS : arS0.nodes.val <+: arS.nodes.val ∧
      BeamcProofs.RouteB.Cut.Word.ArOK (P.X g).linked arS ∧
      BeamcProofs.SsaSym.Ext.Log psS = BeamcProofs.SsaSym.Ext.Log psS0)
    {Zn' npin'}
    (hco2 : BeamcProofs.CertCheck.Walk.CohAtP
      (BeamcProofs.CertCheck.CutWalk.CutEnvV (P.X g) eC' pin (P.ma g k0 pi ar0 w0) Zn' npin'
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')
      Zn' (Reads.ofState (BeamcProofs.CertCheck.CutWalk.seen (P.X g) (P.W g) ci (R.T.st k'.1)
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
      (BeamcProofs.Sim.MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k'.1))
      (P.cm g k0 pi ar0 w0) (P.ma g k0 pi ar0 w0) vn npin' ps'.lits (ar2, st2))
    (hal2 : BeamcProofs.CertCheck.Walk.AliveIn ar2 ps' st2.epoch) :
    BeamcProofs.RouteB.Cut.Word.Ok (P.X g).linked (P.X g).f Es ar2 ps' := by
  obtain ⟨_, _, _, lb2, Ew, ρ, φ, hc2, -, -, lt2, ll2, vw2, ci2, -, -, evn2, -, hP2⟩ := hco2
  have hep2 : Ew.epoch = st2.epoch.val := hP2.2.epoch
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, _, -, hrecT, -⟩ :=
    BeamcProofs.CertCheck.CutWalk.tgt_rest R0 hT hy hsS
  obtain ⟨e', -, hev', hrec', -⟩ :=
    BeamcProofs.CertCheck.WalkRecord.event_rec (ar := ar) (cur := cur) (ar2 := ar2) (cur2 := cur2)
      (BeamcProofs.CertCheck.WalkRecord.tgt_event_rec R0 hte)
      (.inr ⟨.inr (fun _ hk => by cases hk), by
        have hst_ep : st.epoch = y.2.1.epoch := by
          rcases y with ⟨ay, sy, cy, ey, ry⟩
          have hrunY : ry = true := hy
          subst hrunY
          obtain ⟨stp0, _, _, _, _, _, _, hstp0, -, -, hs0, -, hbf0, -, -⟩ :=
            BeamcProofs.CertCheck.CutWalk.iter_branch_event hi
          obtain ⟨-, _, _, _, _, h1, -⟩ := BeamcProofs.CertCheck.Walk.branchFacts_shape hbf0
          have h2 := (BeamcProofs.CertCheck.SubstState.substS R0 hs0).1.1.2.2.2.2.1
          exact (congrArg (fun (x : certcheck_mach.MState) => x.epoch) h1).trans h2
        exact congrArg (·.val) hst_ep⟩)
      hrecT
  have heq_e' : e' = st2.epoch.val := by
    rcases hev' with ⟨⟨h, -⟩, -⟩ | ⟨-, h⟩
    · cases h
    · exact h.symm
  subst heq_e'
  refine BeamcProofs.CertCheck.CutWalk.ok_of_branch (ep := st2.epoch) ?_ ?_ ?_ ?_
  · intro bar hbar
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hasp_b, _, hwT⟩ := hT
    have hbarsT := (bars_epoch_le_walkRun R0 rfl
      (fun b hb => by rw [BeamcProofs.CertCheck.CutWalk.apply_src_projs_bars hasp_b] at hb; simp [BeamcProofs.CertCheck.CutWalk.startP] at hb) hwT).1 hy
    have hst_ep : st.epoch = y.2.1.epoch := by
      rcases y with ⟨ay, sy, cy, ey, ry⟩
      have hrunY : ry = true := hy
      subst hrunY
      obtain ⟨stp0, _, _, _, _, _, _, hstp0, -, -, hs0, -, hbf0, -, -⟩ :=
        BeamcProofs.CertCheck.CutWalk.iter_branch_event hi
      obtain ⟨-, _, _, _, _, h1, -⟩ := BeamcProofs.CertCheck.Walk.branchFacts_shape hbf0
      have h2 := (BeamcProofs.CertCheck.SubstState.substS R0 hs0).1.1.2.2.2.2.1
      exact (congrArg (fun (x : certcheck_mach.MState) => x.epoch) h1).trans h2
    have hmem' : bar ∈ ps'.bars.val := List.mem_of_getElem? hbar
    cases BeamcProofs.CertCheck.WalkRecord.tgt_event_rec R0 hte with
    | same _ _ he psEq =>
      rw [he, hst_ep]; exact hbarsT bar (by rwa [psEq] at hmem')
    | lit _ _ _ _ _ he _ _ _ hb _ =>
      rw [he, hst_ep]; exact hbarsT bar (by rwa [hb] at hmem')
  · obtain ⟨_, _, _, arE, stE, curE, stpE, eE, psE, qT, qE, hrun, hlogE, hpreE, -, -⟩ :=
      BeamcProofs.CertCheck.CutWalk.tgt_rest R0 hT hy hsS
    obtain ⟨st3', qT', hfm3, hrest⟩ :=
      rest_after_event hy (fun _ _ h => by cases h) hi hte hrun
    have hpre_ar2_arS : ar2.nodes.val <+: arS.nodes.val :=
      (BeamcProofs.CertCheck.CutWalk.rtg_grow R0
        BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows hrest
        (.inr fun k hk => by cases hk)).trans (hpreE.trans hpre_arS.1)
    obtain ⟨kids2, wf2, lin2⟩ := hpre_arS.2.1.2.2 ar2 hpre_ar2_arS
    obtain ⟨_, _, _, w1, ar3, st_s, stM, env, rd, ar4, br0, bf, tr0, sp0, ar4s, st2s, ps0, al, smf0, _, hsr, hAl, hpr, _, hsm, _, _, hasp, _, hwT'⟩ := hT
    have hno4 : ar4.overflow = false := by
      have g1 := BeamcProofs.CertCheck.CutWalk.walkRun_grow R0
        BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows
        (BeamcProofs.CertCheck.CutWalk.barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows)
        (BeamcProofs.CertCheck.CutWalk.WalkRun.iter hwT' hi)
        (.inr fun k hk => by cases hk)
      have g2 : BeamcProofs.CertCheck.Walk.Grow (ar, st) (ar2, st2) :=
        BeamcProofs.CertCheck.CutWalk.tgt_event_grow
          (BeamcProofs.CertCheck.CutWalk.barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows) hte
      obtain ⟨p4s, o4s, -, -⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
      have g01 : BeamcProofs.CertCheck.Walk.Grow (ar4, st_s) (ar, st) :=
        ⟨p4s.trans g1.1, fun h => g1.2 (o4s h)⟩
      exact BeamcProofs.CertCheck.LiveWalk.ovf_of_grows
        ⟨g01.1.trans g2.1, fun h => g2.2 (g01.2 h)⟩ fa2.2.2.1
    have hsh := BeamcProofs.CertCheck.StartNodes.startShape_of_startRun hsr
      (BeamcProofs.CertCheck.CutWalk.paired_results_grow hpr) hno4
    have hmf := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
    have hrb0 : RecBounds ar4
        (BeamcProofs.CertCheck.CutWalk.startP env rd lits bf br0 tr0 al (P.X g).abi.stack_lo (P.X g).abi.stack_hi) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hp
        obtain ⟨w, hw, -, -⟩ := hsh.lits p hp p.1.val Relation.ReflTransGen.refl
        have hlt := (List.getElem?_eq_some_iff.mp hw).1
        simpa [BeamcProofs.RouteB.Checker.MachInv.wArena] using hlt
      · intro x hx; simp [BeamcProofs.CertCheck.CutWalk.startP] at hx
      · intro e he; simp [BeamcProofs.CertCheck.CutWalk.startP] at he
      · intro e he u hu
        obtain ⟨hkc, hic, st0, st1, st2_s, a1, a2, a3, vub, homes, v11, v14, l0, bf0,
          hst0, -, hch, ⟨alive0, arA, hal0, _, -, hloop⟩, hheap, -, est, -, -, -, -, -, hfacts⟩ := hsr
        obtain ⟨hk', homes', a1', alive0', arA', hch', hal0', hpush⟩ := hAl
        rw [hch] at hch'; simp only [Result.ok.injEq, Prod.mk.injEq] at hch'; obtain ⟨rfl, rfl⟩ := hch'
        rw [hal0] at hal0'; simp only [Result.ok.injEq, Prod.mk.injEq] at hal0'; obtain ⟨rfl, rfl⟩ := hal0'
        have hc : al.val = [(0#u32, alive0)] := by
          rw [BeamcProofs.CertCheck.WalkRecord.push_val hpush]; simp
        simp only [BeamcProofs.CertCheck.CutWalk.startP, hc, List.mem_singleton] at he
        rw [he] at hu
        have gl := BeamcProofs.CertCheck.StartGrows.pathLoop0_grows hloop
        have gh : BeamcProofs.CertCheck.AddSound.Grows a2 a3 := by
          split at hheap
          · obtain ⟨⟨_, a, s⟩, hg, hheap⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hheap
            have e := Result.ok_injective hheap; simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            exact (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1.1
          · have e := Result.ok_injective hheap; simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            exact BeamcProofs.CertCheck.AliveStart.grows_rfl _
        have g1 : BeamcProofs.CertCheck.AddSound.Grows arA ar4 :=
          BeamcProofs.CertCheck.AliveStart.grows_trans gl
            (BeamcProofs.CertCheck.AliveStart.grows_trans gh
              (BeamcProofs.CertCheck.AliveStart.grows_trans
                (BeamcProofs.CertCheck.AliveStart.startFacts_grows' hfacts)
                (BeamcProofs.CertCheck.CutWalk.paired_results_grow hpr)))
        have novA : arA.overflow ≠ true := fun o => by have := g1.2 o; rw [hno4] at this; cases this
        obtain ⟨-, named⟩ := BeamcProofs.CertCheck.AliveStart.startAlive_named hal0
        obtain ⟨j, v, -, hn⟩ := (named u hu).resolve_left novA
        have h4 := BeamcProofs.CertCheck.AddSound.prefix_getElem? g1.1 hn
        exact (List.getElem?_eq_some_iff.mp h4).1
    have hrv0 : BeamcProofs.CertCheck.ResVal.ResVal
        (BeamcProofs.CertCheck.CutWalk.startP env rd lits bf br0 tr0 al (P.X g).abi.stack_lo (P.X g).abi.stack_hi) ar4 :=
      BeamcProofs.CertCheck.PendFreeStart.resVal_start
        (ps := BeamcProofs.CertCheck.CutWalk.startP env rd lits bf br0 tr0 al (P.X g).abi.stack_lo (P.X g).abi.stack_hi) rfl hpr hno4
    obtain ⟨homes_ia, ar1_ia, hch_ia, hh_ia⟩ := BeamcProofs.CertCheck.HomesStart.startRun_homes hsr
    have g13_ia := BeamcProofs.CertCheck.StartGrows.startGrows (P.X g) ci.val ar0 w0 _ ar3 _ env rd lits hsr homes_ia ar1_ia hch_ia
    have g34_ia := BeamcProofs.CertCheck.CutWalk.paired_results_grow hpr
    have h4_ia : BeamcProofs.CertCheck.HomesSp.HomesInv ar1_ia (ar4, stM) := by
      have hch_eq : stM.csr_homes = st_s.csr_homes := by
        unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf; rw [hmf]
      exact ⟨by rw [hch_eq]; exact (BeamcProofs.CertCheck.HomesSp.homesInv_start hch_ia hh_ia).1,
        BeamcProofs.CertCheck.AddReach.grows_trans' g13_ia g34_ia⟩
    have hkM_ia : BeamcProofs.CertCheck.InArenaWalk.Kept (P.X g).abi.heap_reg ar4 stM := by
      unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf
      rw [hmf]
      exact BeamcProofs.CertCheck.InArenaWalk.startRun_kept hsr g34_ia hno4
    obtain ⟨p4s, o4s, ⟨ts4s, tg4s, sz4s, hst2s⟩, ⟨ws4s, hps0_eq⟩⟩ :=
      BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
    have hno4s : ar4s.overflow = false := by
      have g1 := BeamcProofs.CertCheck.CutWalk.walkRun_grow R0
        BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows
        (BeamcProofs.CertCheck.CutWalk.barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows)
        (BeamcProofs.CertCheck.CutWalk.WalkRun.iter hwT' hi)
        (.inr fun k hk => by cases hk)
      have g2 : BeamcProofs.CertCheck.Walk.Grow (ar, st) (ar2, st2) :=
        BeamcProofs.CertCheck.CutWalk.tgt_event_grow
          (BeamcProofs.CertCheck.CutWalk.barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows) hte
      exact BeamcProofs.CertCheck.LiveWalk.ovf_of_grows
        ⟨g1.1.trans g2.1, fun h => g2.2 (g1.2 h)⟩ fa2.2.2.1
    have hrv0s : BeamcProofs.CertCheck.ResVal.ResVal ps0 ar4s := by
      rw [hps0_eq]; exact hrv0.mono p4s
    have h4s_ia : BeamcProofs.CertCheck.HomesSp.HomesInv ar1_ia (ar4s, st2s) :=
      ⟨by rw [hst2s]; exact h4_ia.1,
        BeamcProofs.CertCheck.AddReach.grows_trans' h4_ia.2 ⟨p4s, o4s⟩⟩
    have hsh_ia := hkM_ia.1
    have htts_ia := BeamcProofs.CertCheck.ApplySrcProjs.apply_src_projs_tts hasp hno4s
      hsh_ia.2.2.2.1 (by intro q hq; simp [BeamcProofs.CertCheck.CutWalk.startP] at hq)
    have hkMs_ia : BeamcProofs.CertCheck.InArenaWalk.Kept (P.X g).abi.heap_reg ar4s st2s := by
      have h1s : BeamcProofs.CertCheck.Walk.InArena (ar4s, st2s) := by
        rw [hst2s]
        exact ⟨⟨hsh_ia.1.1, fun r x hx => lt_of_lt_of_le (hsh_ia.1.2.1 r x hx) p4s.length_le,
            hsh_ia.1.2.2.imp id fun h' => lt_of_lt_of_le h' p4s.length_le⟩,
          fun e he => ⟨lt_of_lt_of_le (hsh_ia.2.1 e he).1 p4s.length_le,
            lt_of_lt_of_le (hsh_ia.2.1 e he).2 p4s.length_le⟩,
          fun hr => lt_of_lt_of_le (hsh_ia.2.2.1 hr) p4s.length_le,
          fun t ht => htts_ia.1 t (by rwa [hst2s]),
          fun b hb => lt_of_lt_of_le (hsh_ia.2.2.2.2 b hb) p4s.length_le⟩
      have h2s : BeamcProofs.CertCheck.YoungBelowHeap0.HeapRegFrom ar4s st2s := by
        rw [hst2s]
        exact ⟨hkM_ia.2.1.1, hkM_ia.2.1.2.1, fun h0 hr hreg =>
          ⟨(hkM_ia.2.1.2.2 h0 hr hreg).1, fun x hx =>
            ((hkM_ia.2.1.2.2 h0 hr hreg).2 x hx).imp id fun ⟨kk, hb, h1', h2', h3'⟩ =>
              ⟨kk, BeamcProofs.CertCheck.YoungBelowHeap0.base_off_prefix p4s hb, h1', h2', h3'⟩⟩⟩
      exact ⟨h1s, h2s, by rw [hst2s]; exact hkM_ia.2.2⟩
    have hdec_nil : ps'.decided.val = [] := by
      obtain ⟨-, -, -, ⟨_, hps0_eq⟩⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
      rw [(BeamcProofs.CertCheck.CutWalk.tgt_event_keep hte).2.2.2,
        (BeamcProofs.CertCheck.CutWalk.WalkRun.keep hwT').2.2.2, hps0_eq]
      simp [BeamcProofs.CertCheck.CutWalk.startP]
    refine ⟨kids2, wf2, lin2, ⟨fun p hp => (by rw [hdec_nil] at hp; cases hp), fun step0 lit0 pol0 ep hle_ep hlt_ep => ?_⟩⟩
    have hlog_eq := hpre_arS.2.2.trans hlogE
    have hlog_parts : psS.lits = psE.lits ∧ psS.lit_at = psE.lit_at ∧ psS.lits_ep = psE.lits_ep ∧
        psS.alive = psE.alive ∧ psS.gc_epochs = psE.gc_epochs := by
      simp only [BeamcProofs.SsaSym.Ext.Log, Prod.mk.injEq] at hlog_eq
      exact ⟨hlog_eq.2.1, hlog_eq.2.2.1, hlog_eq.2.2.2.1, hlog_eq.2.2.2.2.1, hlog_eq.2.2.2.2.2.1⟩
    obtain ⟨eE, -, -, -, hrl⟩ :=
      BeamcProofs.CertCheck.WalkRecord.run_rec R0 hrest
        (.inr fun k hk => by cases hk)
        (.inr ⟨.inl rfl, by rw [hfm3]⟩) hrec'
    obtain ⟨_, Gs, hG, hGx⟩ :=
      run_gcs_later R0 hrest (.inr fun k hk => by cases hk)
    have hG_S : psS.gc_epochs.val = ps'.gc_epochs.val ++ Gs := by
      rw [hlog_parts.2.2.2.2, hG]
    have hgcs_S : ∀ g ∈ psS.gc_epochs.val, g ∈ ps'.gc_epochs.val ∨ ep.val < g.val := by
      intro g hg
      rw [hG_S] at hg
      rcases List.mem_append.mp hg with hg | hg
      · exact .inl hg
      · have := hGx g hg
        have hst3e : st3'.epoch = st2.epoch := by rw [hfm3]
        rw [hst3e] at this
        exact .inr (by omega)
    have hfloor_S : ∀ floor,
        certcheck_mach.path_check.gc_floor (alloc.vec.Vec.deref ps'.gc_epochs) ep = ok floor →
        certcheck_mach.path_check.gc_floor (alloc.vec.Vec.deref psS.gc_epochs) ep = ok floor := by
      intro floor hf
      refine gc_floor_append_gt hG_S (fun g hg => ?_) hf
      have := hGx g hg
      have hst3e : st3'.epoch = st2.epoch := by rw [hfm3]
      rw [hst3e] at this
      omega
    have hlat_S : (step0, lit0, pol0, ep) ∈ psS.lit_at.val := by
      rw [hlog_parts.2.1]
      obtain ⟨⟨A, hA, -⟩, -, -, -⟩ := hrl
      rw [hA]
      exact List.mem_append_left _ (lit_ep_of_mem hle_ep)
    have hlit_S : certcheck_mach.path_check.lit_ep_of psS step0 = ok (some (lit0, pol0, ep)) := by
      have sf := BeamcProofs.CertCheck.BarStepOnce.segFwd_of_check_segment (G.chk ci hs)
      have hwT1 := BeamcProofs.CertCheck.CutWalk.WalkRun.iter hwT' hi
      have hcur2_eq : cur2 = cur := by
        unfold certcheck_mach.path_check.tgt_event at hte
        peel_bind hte; peel_bind hte
        have e := Result.ok_injective hte
        simp only [Prod.mk.injEq] at e
        exact e.2.2.2.2.symm
      have hlb := litsBelow_walk R0 sf hwT1 rfl
        (by
          unfold BeamcProofs.CertCheck.CutWalk.CurRun
          obtain ⟨_, _, htr⟩ := hr.2.2.1
          simpa using htr)
        (by
          obtain ⟨-, -, -, ⟨_, hps0_eq⟩⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
          rw [hps0_eq]; simp [BeamcProofs.CertCheck.CutWalk.startP])
      have hstep0_lt : step0.val < cur2.step.val := by
        rw [hcur2_eq]
        have hmem' : (step0, lit0, pol0, ep) ∈ ps'.lit_at.val := lit_ep_of_mem hle_ep
        have hlat' : ps'.lit_at.val = psT.lit_at.val ++ [(a0, cc, t, st.epoch)] := by
          unfold certcheck_mach.path_check.tgt_event at hte
          peel_bind hte; peel_bind hte as v with hv
          have e := Result.ok_injective hte
          simp only [Prod.mk.injEq] at e
          obtain ⟨-, -, -, rfl, -⟩ := e
          exact BeamcProofs.CertCheck.WalkRecord.push_val hv
        rw [hlat'] at hmem'
        rcases List.mem_append.mp hmem' with hm | hm
        · exact hlb.1 (fun _ _ h => by cases h) _ hm
        · rw [List.mem_singleton] at hm
          have heq_s : step0 = a0 := congrArg (·.1) hm
          rw [heq_s]
          exact (hlb.2 rfl).2.1 a0 cc t rfl
      obtain ⟨A, hA, hAx⟩ := litsLater_run R0 sf hrest (.inr fun _ h => by cases h) rfl
      rw [lit_ep_of_ok, hlog_parts.2.1, hA]
      have hfold : litEpFold step0 none (ps'.lit_at.val ++ A) =
          litEpFold step0 (litEpFold step0 none ps'.lit_at.val) A := by
        unfold litEpFold; exact List.foldl_append
      rw [hfold, ← lit_ep_of_val hle_ep]
      exact congrArg ok (litEpFold_ne (fun x hx heq => by
        have := hAx x hx
        dsimp only at this
        have : step0.val = x.1.val := congrArg (·.val) heq.symm
        omega))
    have hst_ep : st.epoch = y.2.1.epoch := by
      rcases y with ⟨ay, sy, cy, ey, ry⟩
      have hrunY : ry = true := hy
      subst hrunY
      obtain ⟨stp0, _, _, _, _, _, _, hstp0, -, -, hs0, -, hbf0, -, -⟩ :=
        BeamcProofs.CertCheck.CutWalk.iter_branch_event hi
      obtain ⟨-, _, _, _, _, h1, -⟩ := BeamcProofs.CertCheck.Walk.branchFacts_shape hbf0
      have h2 := (BeamcProofs.CertCheck.SubstState.substS R0 hs0).1.1.2.2.2.2.1
      exact (congrArg (fun (x : certcheck_mach.MState) => x.epoch) h1).trans h2
    have hhep2 : y.2.1.epoch.val = st2.epoch.val := by
      cases BeamcProofs.CertCheck.WalkRecord.tgt_event_rec R0 hte with
      | same _ _ he _ => rw [he, hst_ep]
      | lit _ _ _ _ _ he _ _ _ _ _ => rw [he, hst_ep]
    have hrb2 : RecBounds ar2 ps' := by
      have hhlit : ∀ {m ar_m st_m cur_m ev_m ps_m q_m ar'_m st'_m cur'_m ev'_m},
          BeamcProofs.CertCheck.CutWalk.WalkRun (P.X g).segs.val[ci.val]
            (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms)
            { f := (P.X g).f, pc := (P.X g).cert.cut.paths.val[pi.val], px := (P.X g).cert.paths.val[pi.val] }
            (ar4s, st2s, { step := 0#u32, choice := 0#u32 }, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)
            ps0
            (smf0, w1) m (ar_m, st_m, cur_m, ev_m, true) ps_m q_m →
          BeamcProofs.RouteB.Checker.Walk.Iter (P.X g).segs.val[ci.val]
            (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms)
            (ar_m, st_m, cur_m, ev_m, true) (ar'_m, st'_m, cur'_m, ev'_m, false) →
          BeamcProofs.CertCheck.Walk.Grow (ar'_m, st'_m) (y.1, y.2.1) →
          ∀ stp_l l_l p_l, (ev'_m = .Branch stp_l l_l p_l ∨ ev'_m = .Fails stp_l l_l p_l) →
            l_l.val < ar'_m.nodes.val.length := by
        intro m ar_m st_m cur_m ev_m ps_m q_m ar'_m st'_m cur'_m ev'_m hwm him hgm stp_l l_l p_l hev_l
        have g_step : BeamcProofs.CertCheck.Walk.Grow (ar_m, st_m) (ar'_m, st'_m) :=
          BeamcProofs.CertCheck.CutWalk.walkRun_grow R0 BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows
            (BeamcProofs.CertCheck.CutWalk.barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows)
            (BeamcProofs.CertCheck.CutWalk.WalkRun.iter
              (BeamcProofs.CertCheck.CutWalk.WalkRun.refl (cfg := { f := (P.X g).f, pc := (P.X g).cert.cut.paths.val[pi.val], px := (P.X g).cert.paths.val[pi.val] }) (ps0 := ps_m) (q0 := q_m)) him)
            (.inr fun _ hk => by
              rcases hev_l with rfl | rfl <;> cases hk)
        have g_yi : BeamcProofs.CertCheck.Walk.Grow (y.1, y.2.1) (ar, st) :=
          BeamcProofs.CertCheck.CutWalk.walkRun_grow R0 BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows
            (BeamcProofs.CertCheck.CutWalk.barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows)
            (BeamcProofs.CertCheck.CutWalk.WalkRun.iter (BeamcProofs.CertCheck.CutWalk.WalkRun.refl (cfg := { f := (P.X g).f, pc := (P.X g).cert.cut.paths.val[pi.val], px := (P.X g).cert.paths.val[pi.val] }) (ps0 := psT) (q0 := (smf0, w1))) hi)
            (.inr fun _ hk => by cases hk)
        have g_ev := BeamcProofs.CertCheck.CutWalk.tgt_event_grow
          (BeamcProofs.CertCheck.CutWalk.barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows) hte
        have g_y_ar2 : BeamcProofs.CertCheck.Walk.Grow (y.1, y.2.1) (ar2, st2) :=
          ⟨g_yi.1.trans g_ev.1, fun h => g_ev.2 (g_yi.2 h)⟩
        have g_ar'_ar2 : BeamcProofs.CertCheck.Walk.Grow (ar'_m, st'_m) (ar2, st2) :=
          ⟨hgm.1.trans g_y_ar2.1, fun h => g_y_ar2.2 (hgm.2 h)⟩
        have fa_ar' := BeamcProofs.CertCheck.Walk.facts_back' g_ar'_ar2 fa2
        have fa_ar_m := BeamcProofs.CertCheck.Walk.facts_back' g_step fa_ar'
        have ia_m := (BeamcProofs.CertCheck.InArenaWalk.kept_run R0 BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows
          hwm (.inl (BeamcProofs.RouteB.Checker.Walk.iter_running him)) fa_ar_m h4s_ia hrv0s hkMs_ia
          (by
            obtain ⟨-, hm0, hp0⟩ := BeamcProofs.CertCheck.TagsWalk.startRun_facts hsr
            unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf
            exact ⟨by rw [hst2s, hmf, hm0]; simp, by rw [hst2s, hmf, hp0]; simp⟩)
          htts_ia.2.2.1).1
        exact iter_ev_lit_lt R0 him ia_m.1 fa_ar'.2.2.1 fa_ar'.1 hev_l
      have g_yi : BeamcProofs.CertCheck.Walk.Grow (y.1, y.2.1) (ar, st) :=
        BeamcProofs.CertCheck.CutWalk.walkRun_grow R0 BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows
          (BeamcProofs.CertCheck.CutWalk.barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows)
          (BeamcProofs.CertCheck.CutWalk.WalkRun.iter (BeamcProofs.CertCheck.CutWalk.WalkRun.refl (cfg := { f := (P.X g).f, pc := (P.X g).cert.cut.paths.val[pi.val], px := (P.X g).cert.paths.val[pi.val] }) (ps0 := psT) (q0 := (smf0, w1))) hi)
          (.inr fun _ hk => by cases hk)
      have hrb0s : RecBounds ar4s ps0 := by
        rw [hps0_eq]
        exact ⟨fun p hp => lt_of_lt_of_le (hrb0.lits p hp) p4s.length_le,
          fun x hx => lt_of_lt_of_le (hrb0.lit_at x hx) p4s.length_le,
          fun e he p hp => lt_of_lt_of_le (hrb0.lits_ep e he p hp) p4s.length_le,
          fun e he u hu => lt_of_lt_of_le (hrb0.alive e he u hu) p4s.length_le⟩
      have hrbT : RecBounds y.1 psT :=
        recBounds_walk R0 BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows hwT'
          (.inl hy)
          (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows
            (by
              have g2 := BeamcProofs.CertCheck.CutWalk.tgt_event_grow
                (BeamcProofs.CertCheck.CutWalk.barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows) hte
              exact ⟨g_yi.1.trans g2.1, fun h => g2.2 (g_yi.2 h)⟩) fa2.2.2.1)
          rfl hrv0s hhlit hrb0s
      have hrvT : BeamcProofs.CertCheck.ResVal.ResVal psT ar := by
        have hrv_y := BeamcProofs.CertCheck.ResVal.resVal_run R0 BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows hwT' (.inl hy) hrv0s
        exact fun e he u hu => (hrv_y e he u hu).imp
          (fun ⟨k, hk⟩ => ⟨k, BeamcProofs.CertCheck.AddSound.prefix_getElem? g_yi.1 hk⟩)
          (fun ⟨k, hk⟩ => ⟨k, BeamcProofs.CertCheck.AddSound.prefix_getElem? g_yi.1 hk⟩)
      have hfa_ar := BeamcProofs.CertCheck.Walk.facts_back'
        (BeamcProofs.CertCheck.CutWalk.tgt_event_grow
          (BeamcProofs.CertCheck.CutWalk.barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows) hte) fa2
      have hfa_y := BeamcProofs.CertCheck.Walk.facts_back' g_yi hfa_ar
      have hia_y := (BeamcProofs.CertCheck.InArenaWalk.kept_run R0 BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows
        hwT' (.inl hy) hfa_y h4s_ia hrv0s hkMs_ia
        (by
          obtain ⟨-, hm0, hp0⟩ := BeamcProofs.CertCheck.TagsWalk.startRun_facts hsr
          unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf
          exact ⟨by rw [hst2s, hmf, hm0]; simp, by rw [hst2s, hmf, hp0]; simp⟩)
        htts_ia.2.2.1).1
      have hlit_ev : ∀ (y' : BeamcProofs.RouteB.Checker.Walk.WState) (ev_cur : certcheck_mach.Ev),
          y'.2.2.2.2 = true →
          BeamcProofs.RouteB.Checker.Walk.Iter (P.X g).segs.val[ci.val]
            (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y' (ar, st, cur, ev_cur, false) →
          BeamcProofs.CertCheck.Walk.InArena (y'.1, y'.2.1) →
          ∀ stp_l l_l p_l, (ev_cur = .Branch stp_l l_l p_l ∨ ev_cur = .Fails stp_l l_l p_l) →
            l_l.val < ar.nodes.val.length := by
        rintro ⟨ay, sy, cy, ey, ry⟩ ev_cur hry hiy hiay stp_l l_l p_l hev_l
        change ry = true at hry; subst hry
        exact iter_ev_lit_lt R0 hiy hiay hfa_ar.2.2.1 hfa_ar.1 hev_l
      exact recBounds_event R0 BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows.2 hte hrvT fa2.2.2.1
        (hrbT.mono g_yi.1) (hlit_ev y (certcheck_mach.Ev.Branch a0 cc t) hy hi hia_y.1)
    exact epochOk_of_prefix hpre_ar2_arS kids2 wf2 hety hgcs_S hfloor_S
      (fun alv ha =>
        ⟨alv, by
          rw [BeamcProofs.RouteB.Cut.Word.alive_at_congr hlog_parts.2.2.2.1]
          exact alive_at_of_later hrl hlt_ep ha,
         fun u hu => ⟨hu, hrb2.alive_at_lt ha u hu⟩⟩)
      (fun now hn => by
        have hin_ep : ∃ w, (ep, w) ∈ ps'.lits_ep.val := by
          have hcl_0 : ∀ e, e < st2s.epoch.val → ∃ (ep0 : Std.U32) (w : alloc.vec.Vec (Std.U32 × Bool)), ep0.val = e ∧ (ep0, w) ∈ ps0.lits_ep.val := by
            intro e he
            rw [hst2s] at he
            unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf
            rw [hmf, hsh.epoch] at he
            cases he
          obtain ⟨e0_T, hep_T, hcl_T⟩ := lits_ep_closed_walk R0 hwT' rfl hcl_0 (.inl hy)
          have hcl_T' : ∀ e, e < y.2.1.epoch.val → ∃ (ep0 : Std.U32) (w : alloc.vec.Vec (Std.U32 × Bool)), ep0.val = e ∧ (ep0, w) ∈ psT.lits_ep.val := by
            intro e he; rw [hep_T.of_run hy] at he; exact hcl_T e he
          have hcl_1 : ∀ e, e < st2.epoch.val → ∃ (ep0 : Std.U32) (w : alloc.vec.Vec (Std.U32 × Bool)), ep0.val = e ∧ (ep0, w) ∈ ps'.lits_ep.val := by
            intro e he
            cases BeamcProofs.CertCheck.WalkRecord.tgt_event_rec R0 hte with
            | same _ _ heq hps => subst hps; rw [heq] at he; exact hcl_T' e (by rw [← hst_ep]; exact he)
            | lit _ _ _ _ _ heq _ _ hlep _ _ => rw [hlep]; rw [heq] at he; exact hcl_T' e (by rw [← hst_ep]; exact he)
          obtain ⟨ep0, w0, h0v, h0m⟩ := hcl_1 ep.val hlt_ep
          exact ⟨w0, by have : ep0 = ep := UScalar.eq_of_val_eq h0v; rwa [← this]⟩
        obtain ⟨now', hn', hnv⟩ := lits_at_of_later hrl hlt_ep hin_ep hn
        dsimp only at hn'
        refine ⟨now', ?_, fun p hp => ⟨hnv ▸ hp, hrb2.lits_at_lt hn p hp⟩⟩
        simp only [certcheck_mach.path_check.lits_at, hlog_parts.1, hlog_parts.2.2.1] at hn' ⊢
        exact hn')
      (fun step lit pol hm =>
        ⟨by
          rw [hlog_parts.2.1]
          obtain ⟨⟨A, hA, -⟩, -, -, -⟩ := hrl
          rw [hA]
          exact List.mem_append_left _ hm, hrb2.lit_at _ hm⟩)
      (by
        have hlt_e : ps'.lit_tuples = psE.lit_tuples := (rtg_litTuples hrest).symm
        have hlt_s : psS.lit_tuples = psE.lit_tuples := by
          simpa [BeamcProofs.SsaSym.Ext.Log] using congrArg (·.2.2.2.2.2.2) hlog_eq
        exact hlt_e.trans hlt_s.symm)
      (fun c' e' hc' => by
        obtain ⟨C, hC⟩ := hrl.2.2.1
        have hbp : ps'.bars.val <+: psS.bars.val := by
          rw [show psS.bars = psE.bars from by
            simpa [BeamcProofs.SsaSym.Ext.Log] using congrArg (·.1) hlog_eq, hC]
          exact List.prefix_append _ _
        exact is_prim_query_bar_of_prefix hbp hc')
      (heps.2 step0 lit0 pol0 ep hlit_S (by rw [hhep2]; exact hlt_ep))
  · obtain ⟨_, _, _, arE, stE, curE, stpE, eE, psE, qT, qE, hrun, hlogE, hpreE, -, -⟩ :=
      BeamcProofs.CertCheck.CutWalk.tgt_rest R0 hT hy hsS
    obtain ⟨st3', qT', hfm3, hrest⟩ :=
      rest_after_event hy (fun _ _ h => by cases h) hi hte hrun
    have hpre_ar2_arS : ar2.nodes.val <+: arS.nodes.val :=
      (BeamcProofs.CertCheck.CutWalk.rtg_grow R0
        BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows hrest
        (.inr fun k hk => by cases hk)).trans (hpreE.trans hpre_arS.1)
    obtain ⟨kids2, wf2, lin2⟩ := hpre_arS.2.1.2.2 ar2 hpre_ar2_arS
    obtain ⟨kidsS, wfS, -⟩ := hpre_arS.2.1.2.2 arS (List.prefix_refl _)
    obtain ⟨hside2, halt2⟩ := BeamcProofs.CertCheck.CutWalk.cutEnv_side
      (S.facts g hg).link (S.facts g hg).lits
      (entryCsr := eC') (pin := pin) (ma := P.ma g k0 pi ar0 w0)
      (Vw := BeamcProofs.CertCheck.CutWalk.ViewFacts (P.X g).f Zn' npin' ar2 st2)
      (y := (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true))
      (psT := ps') (ar := ar2) (ep := st2.epoch)
      rfl hal2 (List.prefix_refl _) hlit hnames
    obtain ⟨-, hes2, hlv2⟩ := hside2 Ew hP2
    have htyped2 : BeamcProofs.SsaSym.TypedOps (P.X g).f (BeamcProofs.SsaSym.Ext.absArena ar2) := by
      obtain ⟨_, _, arS0', psS0', wS0', fo, arSE, psSE, wSE, hsS', hwSE, -, -, hESE⟩ :=
        BeamcProofs.CertCheck.CutWalk.src_walk_of_acceptedE hr.2.1
      obtain ⟨rfl, rfl, rfl⟩ := BeamcProofs.CertCheck.CutWalk.SrcStart.det hsS hsS'
      have hpre_arS0_arSE := BeamcProofs.CertCheck.PathGrows.prefix_down
        (BeamcProofs.CertCheck.PathGrows.gt_apply hwSE BeamcProofs.CertCheck.PathGrows.gt_src_walk) hESE
      have hpre_ar2_arSE : ar2.nodes.val <+: arSE.nodes.val :=
        ((BeamcProofs.CertCheck.CutWalk.rtg_grow R0
          BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows hrest
          (.inr fun k hk => by cases hk)).trans hpreE).trans hpre_arS0_arSE
      exact BeamcProofs.CertCheck.PathGrows.typedOps_down
        (BeamcProofs.RouteB.Cut.Word.absArena_pre hpre_ar2_arSE) wf2.1
        (by have := hESE.2.1; simp only [BeamcProofs.SsaSym.Ext.absArena, List.length_map, BeamcProofs.SsaSym.NONE] at this ⊢; omega)
        hESE.2.2.1
    have hlink2 : ∀ i t v, i < ar2.nodes.val.length → Ew.valNode i = some (t, v) →
        BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena ar2) Es i = some v ∨
        BeamcProofs.RouteB.Cut.Word.DeadRaw ar2 Es i t v := by
      intro i t v hi hv
      rw [evn2] at hv
      rcases hvl i t v (Nat.lt_of_lt_of_le hi hpre_ar2_arS.length_le) hv with hden | hraw
      · left
        have hpre_abs := BeamcProofs.RouteB.Cut.Word.absArena_pre hpre_ar2_arS
        have hlen_abs : i < (BeamcProofs.SsaSym.Ext.absArena ar2).length := by
          simpa [BeamcProofs.SsaSym.Ext.absArena] using hi
        rwa [BeamcProofs.SsaSym.denote_prefix Es hpre_abs i hlen_abs] at hden
      · right
        rcases hraw with ⟨ht, hwv, ⟨u, hu, hnone⟩ | ⟨k, hk, hnone⟩⟩
        · exact ⟨ht, hwv, .inl ⟨u, by
            obtain ⟨tl, htl⟩ := hpre_ar2_arS
            rw [← htl, List.getElem?_append_left hi] at hu
            exact hu, hnone⟩⟩
        · exact ⟨ht, hwv, .inr ⟨k, by
            obtain ⟨tl, htl⟩ := hpre_ar2_arS
            rw [← htl, List.getElem?_append_left hi] at hk
            exact hk, hnone⟩⟩
    obtain ⟨arE_pb, preSE_pb, hvtE_pb⟩ :=
      BeamcProofs.CertCheck.CutWalk.prim_query_bar_bool_of_accepted hr.2.1 hsS
    have hlt_ps' : ps'.lit_tuples = (P.X g).abi.lit_tuples := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hasp_lt, _, hwT_lt⟩ := hT
      obtain ⟨-, -, -, ⟨_, hps0_lt⟩⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp_lt
      rw [BeamcProofs.CertCheck.CutWalk.tgt_event_lit_tuples hte,
        BeamcProofs.CertCheck.CutWalk.WalkRun.litTuples hwT_lt, hps0_lt]
      rfl
    have hnoDead2 : ∀ i t v, BeamcProofs.RouteB.Cut.Word.DeadRaw ar2 Es i t v →
        Ew.valNode i = some (t, v) → ∀ u, ar2.nodes.val[i]? ≠ some (.Val u) := by
      intro i t v hd hv u hiu
      have hiuS := BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre_ar2_arS hiu
      have hdS : BeamcProofs.RouteB.Cut.Word.DeadRaw arS Es i t v :=
        ⟨hd.1, hd.2.1, hd.2.2.imp
          (fun ⟨u', hu', hn⟩ => ⟨u', BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre_ar2_arS hu', hn⟩)
          (fun ⟨k', hk', hn⟩ => ⟨k', BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre_ar2_arS hk', hn⟩)⟩
      rw [evn2] at hv
      exact (hdead i t v hdS hv).2 u hiuS
    exact BeamcProofs.RouteB.Cut.Word.epochOk_of_coh_val (List.prefix_refl _)
      kids2 kids2 wf2 htyped2 hety hc2.pv hep2 hlink2
      BeamcProofs.CertCheck.BootShape.termLane lt2
      (fun p hp => ll2 p hp ar2 ⟨List.prefix_refl _, id⟩ fa2.2.2.1 fa2.2.2.2.1 fa2.1) lb2
      (fun now hn p hp => by
        rw [BeamcProofs.CertCheck.WalkRecord.litsAt_open rfl hrec' hn] at hp
        exact hp)
      (fun step0 lit0 pol0 hm => (hrec'.1 _ hm).2 rfl)
      hes2 (fun alv ha u hu => ⟨halt2 alv ha u hu, hlv2 alv ha u hu⟩) hc2.fv ci2.1
      (BeamcProofs.CertCheck.CutWalk.litTuplesOk_of_facts (S.facts g hg).lits hlit hnames.1 hlt_ps')
      (BeamcProofs.RouteB.Cut.Word.primBoolRun_of_valTypes (List.prefix_refl _) hc2.pv hlink2 hnoDead2
        BeamcProofs.CertCheck.BootShape.termLane hety
        (fun b cond v hb hop _ hres himm hvc => by
          have hlog_eq := hpre_arS.2.2.trans hlogE
          have hrec_st3 : BeamcProofs.CertCheck.WalkRecord.RecOk
              (((ar2, st3', cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true), ps', qT').1.2.1.epoch.val)
              ps' := by
            dsimp only; rw [hfm3]; exact hrec'
          obtain ⟨_, -, -, -, hrl_b⟩ := BeamcProofs.CertCheck.WalkRecord.run_rec R0 hrest
            (.inr fun k hk => by cases hk)
            (.inr ⟨.inl rfl, rfl⟩)
            hrec_st3
          obtain ⟨C, hC⟩ := hrl_b.2.2.1
          have hbp : ps'.bars.val <+: psE.bars.val := by
            rw [hC]; exact List.prefix_append _ _
          have hbars_eq : psS.bars = psE.bars := by
            simpa [BeamcProofs.SsaSym.Ext.Log] using congrArg (·.1) hlog_eq
          have hbars_s0 : psS.bars = psS0.bars := by
            simpa [BeamcProofs.SsaSym.Ext.Log] using congrArg (·.1) hpre_arS.2.2
          have hbS0 : b ∈ psS0.bars.val := by
            rw [← hbars_s0, hbars_eq]
            exact List.IsPrefix.subset hbp hb
          have hpre_ar2_arS0 : ar2.nodes.val <+: arS0.nodes.val :=
            (BeamcProofs.CertCheck.CutWalk.rtg_grow R0
              BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows hrest
              (.inr fun k hk => by cases hk)).trans hpreE
          exact hvtE_pb b cond v hbS0 hop hres himm
            (BeamcProofs.CertCheck.AddSound.prefix_getElem? (hpre_ar2_arS0.trans preSE_pb) hvc)))
  · exact fun _ _ _ _ _ e => (hrec'.1 _ (lit_ep_of_mem e)).1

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
               smfBr := fun _ _ _ h => by cases h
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
              smfBr := fun a cc tk h arS psS Es vn hety hlit hnames hvl hdead heps arS0 psS0 wS0 hsS hsrcS hterms hco' hEs => by
                cases h
                have hpx := hT.2.1
                have S1 := F.call.stat Es hety hlit hnames
                have hpre_arS : arS0.nodes.val <+: arS.nodes.val ∧
                    BeamcProofs.RouteB.Cut.Word.ArOK (P.X g).linked arS ∧
                    BeamcProofs.SsaSym.Ext.Log psS = BeamcProofs.SsaSym.Ext.Log psS0 := by
                  rcases hsrcS with ⟨b0, k0', hsy⟩ | ⟨haok, hpre0, hlog0⟩
                  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, _, -, hnp0⟩ :=
                      BeamcProofs.CertCheck.CutWalk.tgt_rest R0 hT hy hsS
                    obtain ⟨okS, preS, logS⟩ := BeamcProofs.CertCheck.CutWalk.src_sync_arena hr.2.1 hsS hsy hnp0.2
                    exact ⟨preS, okS, logS⟩
                  · exact ⟨hpre0, haok, hlog0⟩
                have hok_ar2 : BeamcProofs.RouteB.Cut.Word.Ok (P.X g).linked (P.X g).f Es ar2 ps' := by
                  obtain ⟨Zn', npin', hco2, hal2⟩ := hco'
                  exact ok_ar2_of_branch S r x86 hg G H B frame cs R0 epo init hop trav ep hI hp hx hk hl arm
                    here stays stack hr hpc hs hT hy hi hte fa2 hety hlit hnames hvl hdead heps hsS hpre_arS hco2 hal2
                by_cases hvt_bd : (P.X g).f.val_types.val.length ≤ ssa_sym.sym.NONE.val
                · refine BeamcProofs.RouteB.Checker.StaySmfBranch.smfForEs_of_branch R0
                    BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows hT hpc hpx hs hi hte hEs
                    (fun hsmf0 hw0 =>
                      ⟨walkRun_idxInBlock
                        (cfg := { f := (P.X g).f, pc := (P.X g).cert.cut.paths.val[pi.val],
                                  px := (P.X g).cert.paths.val[pi.val] })
                        (BeamcProofs.RouteB.Checker.StaySmfBranch.smf_cur_init_idxInBlock hsmf0) hw0,
                       (BeamcProofs.RouteB.Checker.StaySmfBranch.walkRun_env_len
                          (by rw [BeamcProofs.RouteB.Checker.StaySmfBranch.smf_cur_init_env_len hsmf0]; exact hvt_bd) hw0).trans
                          (BeamcProofs.RouteB.Checker.StaySmfBranch.smf_cur_init_env_len hsmf0)⟩) ?_
                  intro q0 st3 q1 hidx0 hq0_len hinv0 hsmf
                  obtain ⟨-, -, -, -, hden1⟩ := BeamcProofs.CertCheck.SmfStepDenote.smfStep_denote
                    (cfg := { f := (P.X g).f, pc := (P.X g).cert.cut.paths.val[pi.val],
                               px := (P.X g).cert.paths.val[pi.val] })
                    (st0 := st2) (evVal := fun ov => if ov.val < (P.X g).f.val_types.val.length ∧ ov.val < ssa_sym.sym.NONE.val then Es.val ov.val else none)
                    (hterms := hterms)
                    (BeamcProofs.RouteB.Checker.StaySmfBranch.smfDenote_toAdv hinv0)
                    hidx0 ⟨tgt_ev_maxNodes hpc hs hr.2.1 hr.2.2.1 (by have := hr.2.2.2.1; omega) hT hy (fun _ _ h => by cases h) hi hte, absArena_wf_of_valKids fa2.2.2.2.2⟩ rfl rfl
                    (BeamcProofs.CertCheck.SrcMustFacts.TagsSound.init _ _ _)
                    (BeamcProofs.CertCheck.SrcMustFacts.SizesSound.init _ _ _)
                    (fun _ _ _ _ _ _ _ _ _ _ _ _ ha_sm hwf_a hinv hdn hblk hb hins huses hread hisym hnoOvf hkind _ _ hwrite hidx =>
                      smf_pure_leaf (names := (P.X g).names) (link := (P.X g).link)
                        (BeamcProofs.CertCheck.StartGrows.instrSym_grows hisym).1 ha_sm hwf_a hinv hdn hblk hb hins huses hread hisym hnoOvf hkind hwrite hidx
                        hlit hnames.1 S1.raw S1.rows)
                    (fun _ _ _ _ ins _ hinv hdn hblk hb hins hidx hmk =>
                      BeamcProofs.CertCheck.SmfRowsBridge.marker_leaf_of_rowsAt
                        (names := (P.X g).names) (link := (P.X g).link) (ins := ins)
                        S1.rows hinv hdn hblk hb hins hidx
                        (match ins, hmk with
                         | .Line _, _ | .HeapCheck _, _ | .RedsCheck _, _ => trivial))
                    (fun _ _ _ _ _ _ _ _ _ _ _ hinv hdn hblk hb hterm hidx_end hnb hsb hnbeq hlen_pa _ hgather hwrite =>
                      BeamcProofs.RouteB.Checker.StaySmfBranch.smf_jump_leaf
                        S1.rows S1.uniq hinv hdn hblk hb hterm hidx_end hnb hsb hnbeq hlen_pa
                        (fun k d a hd ha =>
                          S1.raw.edge _ (List.mem_of_getElem? hb) _ _ _
                            (by rw [hterm]; exact ⟨rfl, rfl⟩) (by rwa [← hnbeq]) k a d ha hd)
                        hgather hwrite)
                    (fun ar0' a' s' sm' blk' b' cond' then_bb' then_args' else_bb' else_args'
                      arm' i6' cond_node' i7' s1' d' w' w'' took' a'' s'' sm''
                      hpre_a har0_small hwf_a' hinv' hdn' hblk' hb' hbterm' hidx_end' harm' hi6' hget' hcne'
                      hjust' hnoOvf' htail_ok' hbr_sel' htm' hraw' ht' hz' henv_sm' htb' =>
                      have hsm_bd : sm'.env.val.length ≤ ssa_sym.sym.NONE.val := by
                        rw [henv_sm', hq0_len]; exact hvt_bd
                      have htail_res :
                          BeamcProofs.RouteB.Cut.Word.KidsIn a' ∧
                          BeamcProofs.RouteB.Cut.Word.LitsIn (P.X g).linked a' ∧
                          BeamcProofs.SsaSym.TypedOps (P.X g).f (BeamcProofs.SsaSym.Ext.absArena a') := by
                        obtain ⟨_, _, _, arE_t, stE_t, curE_t, stpE_t, eE_t, psE_t, qT_t, qE_t, hrun_t, -, hpreE_t, -, -⟩ :=
                          BeamcProofs.CertCheck.CutWalk.tgt_rest R0 hT hy hsS
                        obtain ⟨_, _, _, hrest_t⟩ :=
                          rest_after_event hy (fun _ _ h => by cases h) hi hte hrun_t
                        have hpre_ar2_arS_t : ar2.nodes.val <+: arS.nodes.val :=
                          (BeamcProofs.CertCheck.CutWalk.rtg_grow R0
                            BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows hrest_t
                            (.inr fun k hk => by cases hk)).trans (hpreE_t.trans hpre_arS.1)
                        obtain ⟨kids2_t, wf2_t, lin2_t⟩ := hpre_arS.2.1.2.2 ar2 hpre_ar2_arS_t
                        have htyped2_t : BeamcProofs.SsaSym.TypedOps (P.X g).f (BeamcProofs.SsaSym.Ext.absArena ar2) := by
                          obtain ⟨_, _, arS0', psS0', wS0', fo, arSE, psSE, wSE, hsS', hwSE, -, -, hESE⟩ :=
                            BeamcProofs.CertCheck.CutWalk.src_walk_of_acceptedE hr.2.1
                          obtain ⟨rfl, rfl, rfl⟩ := BeamcProofs.CertCheck.CutWalk.SrcStart.det hsS hsS'
                          have hpre_arS0_arSE := BeamcProofs.CertCheck.PathGrows.prefix_down
                            (BeamcProofs.CertCheck.PathGrows.gt_apply hwSE BeamcProofs.CertCheck.PathGrows.gt_src_walk) hESE
                          have hpre_ar2_arSE : ar2.nodes.val <+: arSE.nodes.val :=
                            ((BeamcProofs.CertCheck.CutWalk.rtg_grow R0
                              BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows hrest_t
                              (.inr fun k hk => by cases hk)).trans hpreE_t).trans hpre_arS0_arSE
                          exact BeamcProofs.CertCheck.PathGrows.typedOps_down
                            (BeamcProofs.RouteB.Cut.Word.absArena_pre hpre_ar2_arSE) wf2_t.1
                            (by have := hESE.2.1; simp only [BeamcProofs.SsaSym.Ext.absArena, List.length_map, BeamcProofs.SsaSym.NONE] at this ⊢; omega)
                            hESE.2.2.1
                        exact smf_tail_ok_kids_lits_typed hpre_a kids2_t lin2_t htyped2_t htail_ok'
                      let hres := smf_htake_of_ok (S := (P.X g).linked) S1.raw S1.fresh S1.rows
                        (fun b0 hb0 => ⟨(P.X g).f.blocks.val[b0]'hb0, List.getElem?_eq_getElem hb0,
                          BeamcProofs.RouteB.Checker.StaySmfBranch.params_nodup_of_uniqueDefs S1.uniq
                            (List.getElem?_eq_getElem hb0)⟩)
                        (fun u hu => by
                          rw [henv_sm', hq0_len] at hu
                          simp [show ¬ (u.val < (P.X g).f.val_types.val.length) by omega])
                        (fun ov v hv => by split at hv; exact hv; cases hv) (by simp)
                        (fun blk0 idx0 b0 ins0 hb0 hins0 => by
                          have hblt0 : blk0 < (P.X g).f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb0).1
                          obtain ⟨blkR, rws, hbR, hbe, hcodeR⟩ := S1.rows blk0 hblt0
                          obtain rfl : blkR = b0 := Option.some.inj (hbR.symm.trans hb0)
                          obtain ⟨hrl, -, hback⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
                          have hilt0 : idx0 < blkR.instrs.val.length := (List.getElem?_eq_some_iff.mp hins0).1
                          obtain ⟨row0, hrowR⟩ : ∃ row0, rws[idx0]? = some row0 :=
                            ⟨_, List.getElem?_eq_getElem (by omega)⟩
                          have hlow : BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt (P.X g).names (P.X g).f (P.X g).base
                              (P.X g).entry ins0 (P.X g).link
                              (BeamcProofs.Opt.Extracted.CoreToFullSsa.resumeAt (P.X g).f (P.X g).base (P.X g).entry blkR idx0) =
                              some row0 := by
                            rcases hback idx0 row0 hrowR with ⟨ins1, hi1, hlow1⟩ | ⟨hge, -⟩
                            · have : ins1 = ins0 := Option.some.inj (hi1.symm.trans hins0)
                              subst this; exact hlow1
                            · omega
                          have hrow0 := hcodeR idx0 row0 hrowR
                          cases ins0 <;> first
                            | trivial
                            | (unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt
                                 BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge
                                 BeamcProofs.Opt.Extracted.CoreToFullSsa.instr at hlow
                               simp only [Option.some.injEq] at hlow
                               subst hlow; exact hrow0)
                            | (refine ⟨row0, instrExt_eq_instr_of_no_call_no_raw rfl rfl ?_ hlow, hrow0⟩
                               unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt at hlow
                               dsimp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge] at hlow
                               split at hlow <;> simp_all))
                        (BeamcProofs.CertCheck.SmfRowsBridge.hterm_jump_of_rowsAt S1.rows)
                        hsm_bd har0_small hwf_a' hinv' hdn' hblk' hb' hbterm' hidx_end' harm' hi6' hget' hcne'
                        hjust' hnoOvf' (ok_extend hpre_a htail_res.1
                          ⟨hwf_a', by
                            have hfrw := BeamcProofs.RouteB.Checker.JustifiesFrame.wordGrow_justifies
                              BeamcProofs.RouteB.Checker.JustifiesFrame.gtw_derive_decision hjust'
                            have := hfrw.2.2 har0_small
                            omega⟩
                          htail_res.2.1 htail_res.2.2 hety hok_ar2) hbr_sel' htm' hraw' ht' hz' htb'
                      ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1,
                       hres.2.2.2.2.2.1, hres.2.2.2.2.2.2,
                       BeamcProofs.RouteB.Checker.StaySmfBranch.smf_take_branch_env_len hsm_bd htb'⟩) hsmf
                  exact BeamcProofs.RouteB.Checker.StaySmfBranch.smfDenote_fromAdv hden1
                · have hgt : ssa_sym.sym.NONE.val < (P.X g).f.val_types.val.length := by omega
                  intro hpc_s hpx_s hs_s lits_s y_s q_s hww_s hy_s
                  obtain ⟨w1_s, ar3_s, st0_s, stM_s, env_s, rd_s, ar4_s, br_s, bf_s, trs_s, sp_s,
                    ar4s_s, st2s_s, ps0_s, al_s, smf0_s, n_s,
                    hsr_s, hal_s, hpr_s, htrs_s, hsm_s, hbf_s, hsp_s, hasp_s, hsmf0_s, hw0_s⟩ := hww_s
                  have ⟨hd_s, he_s⟩ := walkRun_done_true hw0_s (smf_cur_init_done_of_vt_gt hsmf0_s hgt)
                  have g_y_s := BeamcProofs.CertCheck.CutWalk.walkRun_grow R0
                    BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows
                    (BeamcProofs.CertCheck.CutWalk.barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows)
                    hw0_s (.inl hy_s)
                  refine ⟨fun u w hw hwne => ?_, fun hf => by rw [hd_s] at hf; cases hf⟩
                  rw [he_s] at hw
                  obtain ⟨_, _, _, w1_t, ar3_t, st_t, stM_t, env_t, rd_t, ar4_t, br_t, bf_t, trs_t, sp_t,
                    ar4s_t, st2s_t, ps0_t, al_t, smf0_t, q0_t,
                    hsr_t, hal_t, hpr_t, htrs_t, hsm_t, hbf_t, hsp_t, hasp_t, hsmf0_t, hw0_t⟩ := hT
                  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := BeamcProofs.CertCheck.CutWalk.startRun_det hsr_s hsr_t
                  have eal := BeamcProofs.CertCheck.CutWalk.AliveRun.det hal_s hal_t; subst eal
                  rw [hpr_t] at hpr_s
                  simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hpr_s
                  obtain ⟨rfl, rfl⟩ := hpr_s
                  rw [htrs_t] at htrs_s; obtain rfl := Result.ok_injective htrs_s
                  rw [hsm_t] at hsm_s; obtain rfl := Result.ok_injective hsm_s
                  rw [hbf_t] at hbf_s; obtain rfl := Result.ok_injective hbf_s
                  rw [hsp_t] at hsp_s; obtain rfl := Result.ok_injective hsp_s
                  rw [hasp_t] at hasp_s
                  have easp := Result.ok_injective hasp_s
                  simp only [Prod.mk.injEq] at easp
                  obtain ⟨rfl, rfl, rfl⟩ := easp
                  rw [hsmf0_t] at hsmf0_s; obtain rfl := Result.ok_injective hsmf0_s
                  have hden_t := hEs hpc_s hpx_s hs_s lits y q0_t
                    ⟨w1_t, ar3_t, st_t, stM_t, env_t, rd_t, ar4_t, br_t, bf_t, trs_t, sp_t,
                      ar4s_t, st2s_t, ps0_t, al_t, smf0_t, i,
                      hsr_t, hal_t, hpr_t, htrs_t, hsm_t, hbf_t, hsp_t, hasp_t, hsmf0_t, hw0_t⟩ hy
                  have ⟨_, he_t⟩ := walkRun_done_true hw0_t (smf_cur_init_done_of_vt_gt hsmf0_t hgt)
                  have hno4_t : ar4_t.overflow = false := by
                    have g1 := BeamcProofs.CertCheck.CutWalk.walkRun_grow R0
                      BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows
                      (BeamcProofs.CertCheck.CutWalk.barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows)
                      (BeamcProofs.CertCheck.CutWalk.WalkRun.iter hw0_t hi)
                      (.inr fun k hk => by cases hk)
                    have g2 : BeamcProofs.CertCheck.Walk.Grow (ar, st) (ar2, st2) :=
                      BeamcProofs.CertCheck.CutWalk.tgt_event_grow
                        (BeamcProofs.CertCheck.CutWalk.barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows) hte
                    obtain ⟨p4s, o4s, -, -⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp_t
                    exact BeamcProofs.CertCheck.LiveWalk.ovf_of_grows
                      ⟨p4s.trans (g1.1.trans g2.1), fun h => g2.2 (g1.2 (o4s h))⟩ fa2.2.2.1
                  have hsh_t := BeamcProofs.CertCheck.StartNodes.startShape_of_startRun hsr_t
                    (BeamcProofs.CertCheck.CutWalk.paired_results_grow hpr_t) hno4_t
                  have hmf_t := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm_t
                  obtain ⟨p4s_t, o4s_t, ⟨ts4s_t, tg4s_t, sz4s_t, hst2s_t⟩, -⟩ :=
                    BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp_t
                  have hno4s_t : ar4s_t.overflow = false := by
                    have g1 := BeamcProofs.CertCheck.CutWalk.walkRun_grow R0
                      BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows
                      (BeamcProofs.CertCheck.CutWalk.barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows)
                      (BeamcProofs.CertCheck.CutWalk.WalkRun.iter hw0_t hi)
                      (.inr fun k hk => by cases hk)
                    have g2 : BeamcProofs.CertCheck.Walk.Grow (ar, st) (ar2, st2) :=
                      BeamcProofs.CertCheck.CutWalk.tgt_event_grow
                        (BeamcProofs.CertCheck.CutWalk.barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows) hte
                    exact BeamcProofs.CertCheck.LiveWalk.ovf_of_grows
                      ⟨g1.1.trans g2.1, fun h => g2.2 (g1.2 h)⟩ fa2.2.2.1
                  have htts_t := BeamcProofs.CertCheck.ApplySrcProjs.apply_src_projs_tts hasp_t hno4s_t
                    (by
                      obtain ⟨homes_t, ar1_t, hch_t, -⟩ := BeamcProofs.CertCheck.HomesStart.startRun_homes hsr_t
                      have g34_t := BeamcProofs.CertCheck.CutWalk.paired_results_grow hpr_t
                      have hk_t := BeamcProofs.CertCheck.InArenaWalk.startRun_kept hsr_t g34_t hno4_t
                      unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf_t
                      exact by rw [hmf_t]; exact hk_t.1.2.2.2.1)
                    (by intro q hq; simp [BeamcProofs.CertCheck.CutWalk.startP] at hq)
                  have ht_in : ∀ t ∈ st2s_t.terms.val, t.val < ar4s_t.nodes.val.length :=
                    htts_t.1
                  exact Nat.lt_of_lt_of_le
                    (BeamcProofs.CertCheck.SmfEnvSound.smf_cur_init_envInArena ht_in hsmf0_t u w hw hwne)
                    g_y_s.1.length_le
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

set_option maxHeartbeats 1000000 in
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
  refine ⟨eC', ?_, fun ent => ?_⟩
  · refine { hop := ?_, csr := ?_, event := ?_, smfFacts := ?_ }
    · intro pi ci ar0 w0 tr hr hpc hs y psT lits y' hT hi fa hy' Zn
      exact HopMachOf.stay_hop R0 S r hg SS trav ep hI hop ⟨p, hp, hx⟩ hopRun
        (p.choice i) pi ci ar0 w0 tr hr hpc hs y psT lits y' hT hi fa hy' Zn
    · exact fun pi ci ar0 w0 tr hr hpc hs y psT lits y' hT hi hy' => silent hr hpc hs hT hi hy'
    · exact fun pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur ev1 ps' ar2 st2 cur2 hT hb hi hte fa2 nbar =>
        (event hr hpc hs hT hb hi hte fa2 nbar).1
    · intro pi ci ar0 w0 tr hr hpc hpx hs y psT lits ar st cur ev1 ps' ar2 st2 st3 cur2 q q' Zn vn npin
        hT hi hte fa2 hsmf hww hco hal hsrc hnf hvl hsmfDen hsrc_es
      by_cases hbr : ∃ a b c, ev1 = certcheck_mach.Ev.Branch a b c
      · obtain ⟨a, b, c, rfl⟩ := hbr
        obtain ⟨_, _, arS0, psS0, wS0, fo, arSE, psSE, wSE, hsS, hwSE, -, -, hESE⟩ :=
          BeamcProofs.CertCheck.CutWalk.src_walk_of_acceptedE hr.2.1
        obtain ⟨_, _, _, arE, stE, curE, stpE, eE, psE, qT, qE, hrunE, -, hpreE, -, -⟩ :=
          BeamcProofs.CertCheck.CutWalk.tgt_rest R0 hT (BeamcProofs.RouteB.Checker.Walk.iter_running hi) hsS
        obtain ⟨_, _, _, hrest⟩ :=
          rest_after_event (BeamcProofs.RouteB.Checker.Walk.iter_running hi) (fun _ _ h => by cases h) hi hte hrunE
        have hpre_ar2_arS0 : ar2.nodes.val <+: arS0.nodes.val :=
          (BeamcProofs.CertCheck.CutWalk.rtg_grow R0
            BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows hrest
            (.inr fun k hk => by cases hk)).trans hpreE
        have hsrc_es_info : ∃ (Es : BeamcProofs.SsaSym.Env)
            (arS : BeamcCore.Opt.ssa_sym.sym.Arena) (psS : certcheck_mach.path_check.P),
            arS0.nodes.val <+: arS.nodes.val ∧
            ar2.nodes.val <+: arS.nodes.val ∧
            BeamcProofs.RouteB.Cut.Word.ArOK (P.X g).linked arS ∧
            BeamcProofs.SsaSym.Ext.Log psS = BeamcProofs.SsaSym.Ext.Log psS0 ∧
            BeamcProofs.SsaSym.EnvTyped (P.X g).f Es ∧
            Es.literal = (P.X g).link.literal ∧
            (P.X g).SrcNames Es ∧
            BeamcProofs.CertCheck.CutWalk.ValLinkV arS arS vn Es ∧
            BeamcProofs.CertCheck.CutWalk.DeadIsMapGet arS psS psT vn Es ∧
            BeamcProofs.RouteB.Cut.Word.EpsOk (P.X g).linked (P.X g).f Es arS psS y.2.1.epoch.val ∧
            BeamcProofs.CertCheck.CutWalk.SmfForEs (P.X g) pi ci ar0 w0 psT Es := by
          rcases hsrc a b c rfl arS0 psS0 wS0 hsS with hsync | hleft
          · obtain ⟨_, _, arS, psS, Es, _, _, hsyn, -, -, -, -, hety, hlit, hnames, ⟨hvl_s, _⟩, hdead, -, heps_s, -, -, hfor⟩ := hsync
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, _, -, hnp0⟩ :=
              BeamcProofs.CertCheck.CutWalk.tgt_rest R0 hT (BeamcProofs.RouteB.Checker.Walk.iter_running hi) hsS
            obtain ⟨okS, preS, logS⟩ := BeamcProofs.CertCheck.CutWalk.src_sync_arena hr.2.1 hsS hsyn hnp0.2
            have hst_ep : st.epoch = y.2.1.epoch := by
              rcases y with ⟨ay, sy, cy, ey, ry⟩
              have hrunY : ry = true := BeamcProofs.RouteB.Checker.Walk.iter_running hi
              subst hrunY
              obtain ⟨stp0, _, _, _, _, _, _, hstp0, -, -, hs0, -, hbf0, -, -⟩ :=
                BeamcProofs.CertCheck.CutWalk.iter_branch_event hi
              obtain ⟨-, _, _, _, _, h1, -⟩ := BeamcProofs.CertCheck.Walk.branchFacts_shape hbf0
              have h2 := (BeamcProofs.CertCheck.SubstState.substS R0 hs0).1.1.2.2.2.2.1
              exact (congrArg (fun (x : certcheck_mach.MState) => x.epoch) h1).trans h2
            have hhep2 : y.2.1.epoch.val = st2.epoch.val := by
              cases BeamcProofs.CertCheck.WalkRecord.tgt_event_rec R0 hte with
              | same _ _ he _ => rw [he, hst_ep]
              | lit _ _ _ _ _ he _ _ _ _ _ => rw [he, hst_ep]
            exact ⟨Es, arS, psS, preS, hpre_ar2_arS0.trans preS, okS, logS, hety, hlit, hnames, hvl_s, hdead, hhep2 ▸ heps_s, hfor⟩
          · obtain ⟨_, _, _, _, arS, _, psS, _, _, _, _, _, Es, -, -, -, -, -, -, -, haok, hpre0, hlog0, -, -, -, hety, hlit, ⟨hvl_s, _⟩, hdead, -, heps_s, -, hnames, -, -, hfor⟩ := hleft
            have hst_ep : st.epoch = y.2.1.epoch := by
              rcases y with ⟨ay, sy, cy, ey, ry⟩
              have hrunY : ry = true := BeamcProofs.RouteB.Checker.Walk.iter_running hi
              subst hrunY
              obtain ⟨stp0, _, _, _, _, _, _, hstp0, -, -, hs0, -, hbf0, -, -⟩ :=
                BeamcProofs.CertCheck.CutWalk.iter_branch_event hi
              obtain ⟨-, _, _, _, _, h1, -⟩ := BeamcProofs.CertCheck.Walk.branchFacts_shape hbf0
              have h2 := (BeamcProofs.CertCheck.SubstState.substS R0 hs0).1.1.2.2.2.2.1
              exact (congrArg (fun (x : certcheck_mach.MState) => x.epoch) h1).trans h2
            have hhep2 : y.2.1.epoch.val = st2.epoch.val := by
              cases BeamcProofs.CertCheck.WalkRecord.tgt_event_rec R0 hte with
              | same _ _ he _ => rw [he, hst_ep]
              | lit _ _ _ _ _ he _ _ _ _ _ => rw [he, hst_ep]
            exact ⟨Es, arS, psS, hpre0, hpre_ar2_arS0.trans hpre0, haok, hlog0, hety, hlit, hnames, hvl_s, hdead, hhep2 ▸ heps_s, hfor⟩
        obtain ⟨Es, arS, psS, hpre0_arS, hpre_ar2_arS, haok_arS, hlog_arS, hety, hlit, hnames, hvl_s, hdead, heps_arS, hfor⟩ := hsrc_es_info
        have hinv0 := hsrc_es Es hfor
        have S1 := F.call.stat Es hety hlit hnames
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, smf0,
          -, -, -, -, -, -, -, -, hsmf0, hw0⟩ := hww
        by_cases hvt_bd : (P.X g).f.val_types.val.length ≤ ssa_sym.sym.NONE.val
        · have hidx0 : BeamcProofs.CertCheck.SmfExecLoop.IdxInBlock (P.X g).f
              (P.X g).cert.cut.paths.val[pi.val] q.1 :=
            walkRun_idxInBlock
              (cfg := { f := (P.X g).f, pc := (P.X g).cert.cut.paths.val[pi.val],
                        px := (P.X g).cert.paths.val[pi.val] })
              (BeamcProofs.RouteB.Checker.StaySmfBranch.smf_cur_init_idxInBlock hsmf0) hw0
          have hq0_len : q.1.env.val.length = (P.X g).f.val_types.val.length :=
            (BeamcProofs.RouteB.Checker.StaySmfBranch.walkRun_env_len
              (by rw [BeamcProofs.RouteB.Checker.StaySmfBranch.smf_cur_init_env_len hsmf0]; exact hvt_bd) hw0).trans
              (BeamcProofs.RouteB.Checker.StaySmfBranch.smf_cur_init_env_len hsmf0)
          obtain ⟨htm3, hraw3, ht3, hz3, hden1⟩ := BeamcProofs.CertCheck.SmfStepDenote.smfStep_denote
            (cfg := { f := (P.X g).f, pc := (P.X g).cert.cut.paths.val[pi.val],
                       px := (P.X g).cert.paths.val[pi.val] })
            (st0 := st2) (evVal := fun ov => if ov.val < (P.X g).f.val_types.val.length ∧ ov.val < ssa_sym.sym.NONE.val then Es.val ov.val else none)
            (hterms := hco.2.2.1.2.1)
            (BeamcProofs.RouteB.Checker.StaySmfBranch.smfDenote_toAdv hinv0)
            hidx0 ⟨tgt_ev_maxNodes hpc hs hr.2.1 hr.2.2.1 (by have := hr.2.2.2.1; omega) hT (BeamcProofs.RouteB.Checker.Walk.iter_running hi) (fun _ _ h => by cases h) hi hte, absArena_wf_of_valKids fa2.2.2.2.2⟩ rfl rfl
            (BeamcProofs.CertCheck.SrcMustFacts.TagsSound.init _ _ _)
            (BeamcProofs.CertCheck.SrcMustFacts.SizesSound.init _ _ _)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ ha_sm hwf_a hinv hdn hblk hb hins huses hread hisym hnoOvf hkind _ _ hwrite hidx =>
              smf_pure_leaf (names := (P.X g).names) (link := (P.X g).link)
                (BeamcProofs.CertCheck.StartGrows.instrSym_grows hisym).1 ha_sm hwf_a hinv hdn hblk hb hins huses hread hisym hnoOvf hkind hwrite hidx
                hlit hnames.1 S1.raw S1.rows)
            (fun _ _ _ _ ins _ hinv hdn hblk hb hins hidx hmk =>
              BeamcProofs.CertCheck.SmfRowsBridge.marker_leaf_of_rowsAt
                (names := (P.X g).names) (link := (P.X g).link) (ins := ins)
                S1.rows hinv hdn hblk hb hins hidx
                (match ins, hmk with
                 | .Line _, _ | .HeapCheck _, _ | .RedsCheck _, _ => trivial))
            (fun _ _ _ _ _ _ _ _ _ _ _ hinv hdn hblk hb hterm hidx_end hnb hsb hnbeq hlen_pa _ hgather hwrite =>
              BeamcProofs.RouteB.Checker.StaySmfBranch.smf_jump_leaf
                S1.rows S1.uniq hinv hdn hblk hb hterm hidx_end hnb hsb hnbeq hlen_pa
                (fun k d a hd ha =>
                  S1.raw.edge _ (List.mem_of_getElem? hb) _ _ _
                    (by rw [hterm]; exact ⟨rfl, rfl⟩) (by rwa [← hnbeq]) k a d ha hd)
                hgather hwrite)
            (fun ar0' a' s' sm' blk' b' cond' then_bb' then_args' else_bb' else_args'
            arm' i6' cond_node' i7' s1' d' w' w'' took' a'' s'' sm''
            hpre_a har0_small hwf_a' hinv' hdn' hblk' hb' hbterm' hidx_end' harm' hi6' hget' hcne'
            hjust' hnoOvf' htail_ok' hbr_sel' htm' hraw' ht' hz' henv_sm' htb' =>
            have hsm_bd : sm'.env.val.length ≤ ssa_sym.sym.NONE.val := by
              rw [henv_sm', hq0_len]; exact hvt_bd
            have hok_ar2 : BeamcProofs.RouteB.Cut.Word.Ok (P.X g).linked (P.X g).f Es ar2 ps' :=
              ok_ar2_of_branch S r x86 hg G H B frame cs R0 epo init hop trav ep hI hp hx hk hl arm
                here stays stack hr hpc hs hT (BeamcProofs.RouteB.Checker.Walk.iter_running hi) hi hte fa2
                hety hlit hnames hvl_s hdead heps_arS hsS ⟨hpre0_arS, haok_arS, hlog_arS⟩ hco hal
            have htail_res :
                BeamcProofs.RouteB.Cut.Word.KidsIn a' ∧
                BeamcProofs.RouteB.Cut.Word.LitsIn (P.X g).linked a' ∧
                BeamcProofs.SsaSym.TypedOps (P.X g).f (BeamcProofs.SsaSym.Ext.absArena a') := by
              obtain ⟨kids2_t, wf2_t, lin2_t⟩ := haok_arS.2.2 ar2 hpre_ar2_arS
              have htyped2_t : BeamcProofs.SsaSym.TypedOps (P.X g).f (BeamcProofs.SsaSym.Ext.absArena ar2) := by
                have hpre_arS0_arSE := BeamcProofs.CertCheck.PathGrows.prefix_down
                  (BeamcProofs.CertCheck.PathGrows.gt_apply hwSE BeamcProofs.CertCheck.PathGrows.gt_src_walk) hESE
                have hpre_ar2_arSE : ar2.nodes.val <+: arSE.nodes.val := hpre_ar2_arS0.trans hpre_arS0_arSE
                exact BeamcProofs.CertCheck.PathGrows.typedOps_down
                  (BeamcProofs.RouteB.Cut.Word.absArena_pre hpre_ar2_arSE) wf2_t.1
                  (by have := hESE.2.1; simp only [BeamcProofs.SsaSym.Ext.absArena, List.length_map, BeamcProofs.SsaSym.NONE] at this ⊢; omega)
                  hESE.2.2.1
              exact smf_tail_ok_kids_lits_typed hpre_a kids2_t lin2_t htyped2_t htail_ok'
            let hres := smf_htake_of_ok (S := (P.X g).linked) S1.raw S1.fresh S1.rows
              (fun b0 hb0 => ⟨(P.X g).f.blocks.val[b0]'hb0, List.getElem?_eq_getElem hb0,
                BeamcProofs.RouteB.Checker.StaySmfBranch.params_nodup_of_uniqueDefs S1.uniq
                  (List.getElem?_eq_getElem hb0)⟩)
              (fun u hu => by
                rw [henv_sm', hq0_len] at hu
                simp [show ¬ (u.val < (P.X g).f.val_types.val.length) by omega])
              (fun ov v hv => by split at hv; exact hv; cases hv) (by simp)
              (fun blk0 idx0 b0 ins0 hb0 hins0 => by
                have hblt0 : blk0 < (P.X g).f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb0).1
                obtain ⟨blkR, rws, hbR, hbe, hcodeR⟩ := S1.rows blk0 hblt0
                obtain rfl : blkR = b0 := Option.some.inj (hbR.symm.trans hb0)
                obtain ⟨hrl, -, hback⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
                have hilt0 : idx0 < blkR.instrs.val.length := (List.getElem?_eq_some_iff.mp hins0).1
                obtain ⟨row0, hrowR⟩ : ∃ row0, rws[idx0]? = some row0 :=
                  ⟨_, List.getElem?_eq_getElem (by omega)⟩
                have hlow : BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt (P.X g).names (P.X g).f (P.X g).base
                    (P.X g).entry ins0 (P.X g).link
                    (BeamcProofs.Opt.Extracted.CoreToFullSsa.resumeAt (P.X g).f (P.X g).base (P.X g).entry blkR idx0) =
                    some row0 := by
                  rcases hback idx0 row0 hrowR with ⟨ins1, hi1, hlow1⟩ | ⟨hge, -⟩
                  · have : ins1 = ins0 := Option.some.inj (hi1.symm.trans hins0)
                    subst this; exact hlow1
                  · omega
                have hrow0 := hcodeR idx0 row0 hrowR
                cases ins0 <;> first
                  | trivial
                  | (unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt
                       BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge
                       BeamcProofs.Opt.Extracted.CoreToFullSsa.instr at hlow
                     simp only [Option.some.injEq] at hlow
                     subst hlow; exact hrow0)
                  | (exact ⟨row0, instrExt_eq_instr_of_no_call_no_raw rfl rfl (instr_isSome_of_instrExt rfl trivial hlow) hlow, hrow0⟩))
              (BeamcProofs.CertCheck.SmfRowsBridge.hterm_jump_of_rowsAt S1.rows)
              hsm_bd har0_small hwf_a' hinv' hdn' hblk' hb' hbterm' hidx_end' harm' hi6' hget' hcne'
              hjust' hnoOvf' (ok_extend hpre_a htail_res.1
                ⟨hwf_a', by
                  have hfrw := BeamcProofs.RouteB.Checker.JustifiesFrame.wordGrow_justifies
                    BeamcProofs.RouteB.Checker.JustifiesFrame.gtw_derive_decision hjust'
                  have := hfrw.2.2 har0_small
                  omega⟩
                htail_res.2.1 htail_res.2.2 hety hok_ar2) hbr_sel' htm' hraw' ht' hz' htb'
            ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1,
             hres.2.2.2.2.2.1, hres.2.2.2.2.2.2,
             BeamcProofs.RouteB.Checker.StaySmfBranch.smf_take_branch_env_len hsm_bd htb'⟩) hsmf
          have hvl_ar2 : BeamcProofs.CertCheck.CutWalk.ValLinkV ar2 arS vn Es :=
            fun x t v hlt hvn => hvl_s x t v (Nat.lt_of_lt_of_le hlt hpre_ar2_arS.length_le) hvn
          have hagree := BeamcProofs.CertCheck.SmfValLinkBridge.hagree_of_valLinkV (st2 := st2) hpre_ar2_arS hvl_ar2 hdead
          obtain ⟨Ec, _, _, -, -, -, -, -, -, -, -, -, -, -, hPc⟩ := hco.2.2.2.2
          have hvf_co : BeamcProofs.CertCheck.CutWalk.ViewFacts (P.X g).f Zn npin ar2 st2 Ec.view := hPc.2.known.1
          have hagree_ev : ∀ (w ov : Std.U32) (v : FullVal),
              w ∈ st2.terms.val → ar2.nodes.val[w.val]? = some (.Val ov) →
              vn w.val = some (.Term, v) →
              (if ov.val < (P.X g).f.val_types.val.length ∧ ov.val < ssa_sym.sym.NONE.val then Es.val ov.val else none) = some v := by
            intro w ov v hmem hn hvn
            rcases hvf_co.2 w hmem with ⟨u, hu, hut⟩ | ⟨hwn, _⟩
            · have : u = ov := by rw [hn] at hu; cases hu; rfl
              subst this
              have hlt : u.val < (P.X g).f.val_types.val.length := (List.getElem?_eq_some_iff.mp hut).1
              rw [if_pos ⟨hlt, by omega⟩]
              exact hagree w u v hmem hn hvn
            · rcases hwn with ⟨_, hk⟩ | ⟨_, _, ha⟩
              · rw [hn] at hk; cases hk
              · rw [hn] at ha; cases ha
          have hty := BeamcProofs.CertCheck.SmfValLinkBridge.hty_of_valLinkV (st2 := st2) hpre_ar2_arS hvl_ar2 hdead hety hvl
          have hfm := hsmf.frame
          have hfacts := BeamcProofs.CertCheck.SmfCurSound.smfFacts_of_sound
            (f := (P.X g).f) (Zn := Zn) (npin := npin)
            htm3 hfm hagree_ev fa2.2.2.1 fa2.2.2.2.1 fa2.1 hty ht3 hz3 hnf
          exact ⟨hfacts.1, hfacts.2.1, hfacts.2.2, Es,
            BeamcProofs.RouteB.Checker.StaySmfBranch.smfDenote_fromAdv hden1, hlit, hety, hnames⟩
        · have hgt : ssa_sym.sym.NONE.val < (P.X g).f.val_types.val.length := by omega
          have hdone_m := (walkRun_done_true hw0 (smf_cur_init_done_of_vt_gt hsmf0 hgt)).1
          obtain ⟨_, _, _, _, hmay⟩ := hsmf
          unfold certcheck_mach.path_check.maybe_advance_smf at hmay
          simp [hdone_m] at hmay
          obtain ⟨hst3, hq3⟩ := hmay
          have hq3_eq : q'.1 = q.1 := (congrArg Prod.fst hq3).symm
          exact ⟨hst3 ▸ hnf, fun _ h => hst3 ▸ h,
            fun _ _ _ _ _ _ _ _ h => hst3 ▸ h,
            Es, by rwa [hq3_eq], hlit, hety, hnames⟩
      · push Not at hbr
        obtain ⟨hst3, hq3⟩ := hsmf.nonbranch hbr
        rw [hst3]
        obtain ⟨Es, hden, hlit, hety, hsn⟩ := hsmfDen
        exact ⟨hnf, fun _ h => h, fun _ _ _ _ _ _ _ _ h => h, Es, hq3 ▸ hden, hlit, hety, hsn⟩
  · -- the path itself is an accepted run
    obtain ⟨pi, ci, ar0, w0, tr, hr⟩ := EmptyWire.runAt_of (S.facts g hg) hp hx hl
    obtain ⟨hpc, hs, y, psT, lits, hT, hy, fa, vu, ⟨y', hi, hy', fa'⟩ | ⟨ar, st, cur, ev1, ps', ar2, st2, cur2, hi, hte,
      fa2⟩⟩ := walk_step hr
    · rw [silent hr hpc hs hT hi hy']
      obtain ⟨Zn, _, _, -, -, -, -, -, -, tpc⟩ := (hI pi ci ar0 w0 tr hr.1 hr.2.1 hr.2.2.1
        (by have := hr.2.2.2.1; omega) (fun j hj => (hr.2.2.2.2 j (by omega)).trans (push_same j hj)) y psT lits hT fa
        vu hy).1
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
    · have hb := (hI pi ci ar0 w0 tr hr.1 hr.2.1 hr.2.2.1 (by have := hr.2.2.2.1; omega)
        (fun j hj => (hr.2.2.2.2 j (by omega)).trans (push_same j hj)) y psT lits hT fa vu hy).1
      exact (event hr hpc hs hT hb hi hte fa2 (BeamcProofs.CertCheck.CallMove.noBarrier_of_stay (S.facts g hg).paths
        hp hx (LeftEnd.src_plain (S.facts g hg) S.trace F.segs hp hl hk) hr hpc hs hT hi hte)).2 ent

end Step

end BeamcProofs.RouteB.Checker.StayRunsOf
