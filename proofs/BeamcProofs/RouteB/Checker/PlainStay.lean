import BeamcProofs.CertCheck.LeftStep
import BeamcProofs.CertCheck.StayAt
import BeamcProofs.RouteB.Checker.AheadStay
import BeamcProofs.RouteB.Checker.CutStepGlue
import BeamcProofs.RouteB.Checker.EmptyWire
import BeamcProofs.RouteB.Checker.Pending
import BeamcProofs.RouteB.Checker.SilentOp
import BeamcProofs.RouteB.Checker.StackRun

/-!
# `StepW`'s `.plain` clause where the source stays (SRC-MOVE; LV)

At a plain step of a listed path that goes on, at no paired call, the source stays (`stay_next`; `plain_stay` in
`StepW`'s form, `LeftArm.plain_left` while it waits at a tail BIF):

* the step shows no event and the machine stays some fetches ahead (`kept_next`, by the walk's step, `walk_step`:
  `AheadStay`'s cases; the op of a silent step's call falls through or moves the frame, P4's `SilentOp.silent_op`);
* the invariant holds at the next index (`StayAt.inv_stay`);
* the source waits at no tail BIF there either (`LeftStep.leftNone_stay`);
* the next position is no cut point, `EmptyPos` there (`EmptyWire.plain_next`);
* the stack relation is kept (`CalleeRun.stackK_keep`).

Named premises: `StayRuns` (per accepted run: `Hop`, CUT-P-STEP-HOP; `StayTgt`, BRANCH-HOP, GC-TGT, OPEN-SIDE);
`StubStays` (T6, G7); `keep`, a step that stays
keeps the pending callers (`KeptStep.keeps_stay`); and `EmptyWire.plain_next`'s.
-/

namespace BeamcProofs.RouteB.Checker.PlainStay

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CallMove
open BeamcProofs.CertCheck.CutChecked (EmptyPos OnArm RunAt)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodLand (AdvOp not_edgeStep)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.Walk (Facts ValUniq)
open BeamcProofs.CertCheck.WorldAhead (Ahead)
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.AheadStay
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.EmptyInner (armRun_succ)
open BeamcProofs.RouteB.Checker.EmptyMoved (step_of_trace)
open BeamcProofs.RouteB.Checker.EmptySel (armRun_step label_end)
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.EmptyWire
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow (ProducerOf)
open BeamcProofs.RouteB.Checker.OpenTgtOf
open BeamcProofs.RouteB.Checker.Pending
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts tgtAt_facts)
open BeamcProofs.RouteB.Checker.WalkReach (AbsorbedAt)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-- Some machine reads; the lemmas used here hold for any. -/
private def reads0 : Reads := ⟨fun _ => 0, fun _ => 0, none, none, none⟩

/-! ## The walk's step -/

section Walk
variable {X : CutCtx World} {c : Nat} {π' : Nat → Nat} {i : Nat} {pi ci : Usize}
  {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {tr : List (Nat × Nat)}

/-- **The walk's step `i` of an accepted run that goes on** is silent or an event the target side accepts. -/
theorem walk_step (hr : RunAt X c π' i pi ci ar0 w0 tr) :
    ∃ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) (y : WState)
      (psT : certcheck_mach.path_check.P) (lits : certcheck_word.Lits),
      TgtAt X pi ci ar0 w0 i y psT lits ∧ y.2.2.2.2 = true ∧ Facts y.1 ∧ ValUniq y.1 ∧
      ((∃ y', Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y' ∧
          y'.2.2.2.2 = true ∧ Facts y'.1) ∨
        ∃ ar st cur ev ps' ar2 st2 cur2,
          Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
            (ar, st, cur, ev, false) ∧
          certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev =
            ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) ∧ Facts ar2) := by
  obtain ⟨-, hA, ht, hlt, -⟩ := hr
  obtain ⟨y', psT', lits, ht', hrun', fa', -⟩ := tgtAt_facts hA ht (i + 1) hlt
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, smf0, q0, hsr, hal, hpr, htrs, hsm, hbf, hsp, hasp, hsmf0, hw⟩ := ht'
  rcases WalkRun.succ_inv rfl hw with ⟨y, hwy, hi⟩ | ⟨y, ar, st1, cur, ev, ps, qu, hwy, hi, ar2, st2, st3, cur2, hte, hsmf, rfl⟩
  · have hT : TgtAt X pi ci ar0 w0 i y psT' lits :=
      ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, smf0, q0,
        hsr, hal, hpr, htrs, hsm, hbf, hsp, hasp, hsmf0, hwy⟩
    have hy := iter_running hi
    obtain ⟨fa, vu⟩ := facts_at hA ht (by omega) hT hy
    exact ⟨hpc, hsg, y, psT', lits, hT, hy, fa, vu, .inl ⟨y', hi, hrun', fa'⟩⟩
  · have hT : TgtAt X pi ci ar0 w0 i y ps lits :=
      ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, smf0, qu,
        hsr, hal, hpr, htrs, hsm, hbf, hsp, hasp, hsmf0, hwy⟩
    have hy := iter_running hi
    obtain ⟨fa, vu⟩ := facts_at hA ht (by omega) hT hy
    exact ⟨hpc, hsg, y, ps, lits, hT, hy, fa, vu, .inr ⟨ar, st1, cur, ev, psT', ar2, st2, cur2, hi, hte, fa'⟩⟩

/-- **After a `Gc` event the walk restarts at a step of the segment.** -/
theorem gc_lt (hr : RunAt X c π' i pi ci ar0 w0 tr) (hs : ci.val < X.segs.val.length) {y : WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (hT : TgtAt X pi ci ar0 w0 i y psT lits)
    (hy : y.2.2.2.2 = true) {a : opt_verify.seg.SymStep}
    (ha : X.segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some a) (hk : GcKind a.kind)
    (cap : X.segs.val[ci.val].steps.val.length ≤ opt_verify.seg.NONE.val) :
    a.next.val < X.segs.val[ci.val].steps.val.length := by
  obtain ⟨-, -, ht, hlt, -⟩ := hr
  rcases step_of_trace hT ht hy with ⟨ch, h⟩ | h
  swap
  · have := (List.getElem?_eq_some_iff.mp ha).1
    omega
  obtain ⟨hpc', hs', r⟩ := ht
  obtain ⟨⟨n', ch'⟩, h'⟩ : ∃ q, tr[i + 1]? = some q := ⟨_, List.getElem?_eq_getElem hlt⟩
  obtain ⟨a1, ha1, h1⟩ := armRun_succ r h h'
  rw [ha] at ha1
  cases ha1
  rcases h1 with ⟨-, -, rfl⟩ | ⟨_, _, _, hk', -⟩
  · obtain ⟨a', ha'⟩ := armRun_step r h'
    exact (List.getElem?_eq_some_iff.mp ha').1
  · rcases hk with ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases hk'.symm.trans h

/-- A silent iteration's step has a silent kind. -/
theorem silent_kind {s : opt_verify.seg.Segment} {choices : Slice U32} {y y' : WState} (hi : Iter s choices y y')
    (hy' : y'.2.2.2.2 = true) {stp : opt_verify.seg.SymStep} (hstp : s.steps.val[y.2.2.1.step.val]? = some stp) :
    stp.kind = .Float ∨ stp.kind = .Stutter ∨ stp.kind = .Join := by
  have hy := iter_running hi
  rcases y with ⟨ar, st, cur, ev, run⟩
  rcases y' with ⟨ar', st', cur', ev', run'⟩
  simp only at hy hy'
  subst hy hy'
  exact BeamcProofs.CertCheck.CovIter.iter_run_kind s choices stp hi hstp

end Walk

/-- **The op of a silent step's call** falls through or moves the frame (`LandPrem.adv`). -/
def SilOp (op : beamc_core.mach.MachOp) : Prop :=
  (∀ f, op ≠ .FrameEnter f) → (∀ f, op ≠ .FrameExit f) → AdvOp op = true

theorem SilOp.shape {op : beamc_core.mach.MachOp} (h : SilOp op) :
    (∀ cond l, op ≠ .Jcc cond l) ∧ (∀ f n, op ≠ .CallFunc f n) ∧ (∀ r n, op ≠ .CallInd r n) ∧ ¬ EndOp op ∧
      op ≠ .Trap ∧ (∀ s n, op ≠ .CallRt s n) ∧ ∀ n, op ≠ .GrowStack n := by
  unfold SilOp at h
  cases op <;> simp_all [AdvOp, EndOp]

/-! ## A step at no runtime call -/

section Off
variable {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}
  {thunkOf : Nat → Option MachEv.ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
  {exportOf : Nat → Nat → Nat → Option (BitVec 64)}

/-- **A silent step at a macro step** is absorbed ops and one step at no runtime call that stays. `sil`: the op of its
call falls through or moves the frame (`SilentOp.silent_op`). -/
theorem off_silent (hRB : R.B = B P R.T.st) (h0 : (R.T.st 0).frames = []) (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    (htbl : P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf) (hP : ProducerOf P) (Sh : P.Shared) {g : Nat}
    (hg : g < P.nfun) (F : FnFacts P g) (T : TableOf P g) (E0 : EntryLabel P g) {k k' : Nat × Nat}
    {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k') (he : k.2 = R.E k.1) {σa : State World}
    (run : BranchRun P R.T.st k.1) (ahead : Ahead P.runtime P.arch P.prog σa (R.T.st k.1))
    (np : (R.T.st k.1).proc.pendingExit = none)
    (keep : ∀ m, InLen R.T.len (m + 1) → StaysAt P (R.T.st m) (R.T.st (m + 1)) →
      KeepsCallers P mabi (R.T.st m) (R.T.st (m + 1))) {ci : Usize} (hs : ci.val < (P.X g).segs.val.length)
    {pin : EntryPin} {choices : Slice U32} {y y' : WState} (tpc : TgtPc (P.X g) (P.W g) pin ci (R.T.st k.1) y)
    (hi : Iter (P.X g).segs.val[ci.val] choices y y') (hy' : y'.2.2.2.2 = true)
    (sil : ∀ cl, (P.W g).C ci y.2.2.1.step.val = some cl → ¬ TailRes (P.W g) cl → SilOp cl.op)
    (ncl : ∀ cl, (P.W g).C ci y.2.2.1.step.val = some cl → ¬ HandlerClobStep (P.W g) cl y.2.2.1.step.val)
    (view : (MachEv.heapView P.arch P.prog (R.T.st k.1)).Le (MachEv.heapView P.arch P.prog (R.T.st k'.1))) :
    Kept P mabi σa (R.T.st k.1) ev (R.T.st k'.1) ∧ OffAt R k k' := by
  have I := T.inv ci hs
  have hf : (R.T.st k.1).func = g := tpc.1.trans (Sh g hg).2.2.2.2.2
  obtain ⟨stp, hstp, -⟩ := BeamcProofs.CertCheck.CutWalk.iter_silent_next hi hy'
  have hk := silent_kind hi hy' hstp
  obtain ⟨-, _, cl, d, -, -, hc, pos, -⟩ := id tpc
  -- a tail resolver's silent step is its `Float`
  have fl : TailRes (P.W g) cl → y.2.2.1.step.val = cl.pB.steps.val.length + 1 := by
    intro t
    obtain ⟨-, -, -, a, ha, h⟩ := tail_steps I hc (tailCall_of_tailRes t)
    rw [hstp] at ha
    cases ha
    rcases h with ⟨-, _, _, _, _, -, -, heq⟩ | ⟨h, -⟩ | ⟨-, h⟩
    · rw [heq] at hk
      simp at hk
    · exact h
    · rw [h] at hk
      simp at hk
  rcases pos with ⟨ha, nt, -⟩ | h | h
  · have ntail : ¬ TailRes (P.W g) cl := fun t => by
      have h1 := fl t
      have h2 := nt t
      omega
    have nl : ∀ l, cl.op ≠ .Label l := fun l h => by
      rw [label_end I hstp h hc] at hk
      simp at hk
    obtain ⟨nj, nc, ni, ne, ntr, nrt, ngs⟩ := (sil cl hc ntail).shape
    have hopc : P.prog.opAt g cl.pos.val = some cl.op := by
      unfold MachEv.Prog.opAt
      rw [T.code]
      exact cl.atOp
    have off : P.tbl.calleeAt P.prog g cl.pos.val = none := by
      cases h : P.tbl.calleeAt P.prog g cl.pos.val with
      | none => rfl
      | some cal =>
        rcases callee_op hopc h with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩
        · exact absurd e (nrt _ _)
        · exact absurd e (ngs _)
        · exact absurd e (nc _ _)
    exact kept_silent htbl hRB h0 hz thunk T hg hop he run ahead np keep hP F E0 hf hs hc ha nl nj off nc ni ne ntr
      view
  · exact kept_tail htbl hRB hop he ahead np keep F hf h (fl h.1)
      (fun _ => tail_of (τ := trajOf R) hP h0 hz (hop_succ hop he) thunk T.code hf (I.ok _ _ hc) h) view
  · rcases h.1 with hE | hCl
    · exact absurd hE (not_edgeStep I hi hy' hc)
    · exact absurd hCl (ncl cl hc)

/-- **A branch at a macro step** is absorbed ops and one step at no runtime call that stays. -/
theorem off_branch (hRB : R.B = B P R.T.st) (h0 : (R.T.st 0).frames = []) (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    (htbl : P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf) (Sh : P.Shared) {g : Nat} (hg : g < P.nfun)
    (F : FnFacts P g) (T : TableOf P g) (E0 : EntryLabel P g) {k k' : Nat × Nat} {ev : List (semM P mabi).Ev}
    (hop : R.T.hop R.B R.E k ev k') (he : k.2 = R.E k.1) {σa : State World} (run : BranchRun P R.T.st k.1)
    (ahead : Ahead P.runtime P.arch P.prog σa (R.T.st k.1)) (np : (R.T.st k.1).proc.pendingExit = none)
    (keep : ∀ m, InLen R.T.len (m + 1) → StaysAt P (R.T.st m) (R.T.st (m + 1)) →
      KeepsCallers P mabi (R.T.st m) (R.T.st (m + 1))) {ci : Usize} (hs : ci.val < (P.X g).segs.val.length)
    {pin : EntryPin} {choices : Slice U32} {y : WState} (tpc : TgtPc (P.X g) (P.W g) pin ci (R.T.st k.1) y)
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor}
    {a cc : U32} {t : Bool}
    (hi : Iter (P.X g).segs.val[ci.val] choices y (ar, st, cur, .Branch a cc t, false)) (hy : y.2.2.2.2 = true)
    (view : (MachEv.heapView P.arch P.prog (R.T.st k.1)).Le (MachEv.heapView P.arch P.prog (R.T.st k'.1))) :
    Kept P mabi σa (R.T.st k.1) ev (R.T.st k'.1) ∧ OffAt R k k' := by
  have CL := cutLabels_of F E0
  have I := T.inv ci hs
  have hf : (R.T.st k.1).func = g := tpc.1.trans (Sh g hg).2.2.2.2.2
  obtain ⟨stp, cd, th, el, hstp, hk⟩ : ∃ stp cd th el,
      (P.X g).segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some stp ∧ stp.kind = .Branch cd th el := by
    obtain ⟨ay, sy, cy, ey, ry⟩ := y
    simp only at hy
    subst hy
    obtain ⟨stp, cd, th, el, _, _, _, h1, h2, -⟩ := iter_branch_event hi
    exact ⟨stp, cd, th, el, h1, h2⟩
  obtain ⟨-, _, cl, d, -, -, hc, pos, -⟩ := id tpc
  obtain ⟨c0, hc0, o, -⟩ := I.get _ _ hstp
  rw [hc] at hc0
  cases hc0
  obtain ⟨cond, l, b, t0, e0, hj, lo, hb1, bk⟩ := branch_call o hk
  obtain ⟨hst, -⟩ := branch_then cl hj lo hb1 bk (fun err hne h => hne (T.noErr ci hs _ cl err hc h))
  have hst0 : mach_verify.segprod.stub_at (P.W g).p0 (P.W g).mf l = ok none :=
    (stub_at_congr (I.ok _ _ hc).pb.2 l).symm.trans hst
  have ha : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((R.T.st k.1).m.pc, d) cl.entry := by
    rcases pos with ⟨h, -⟩ | ⟨⟨-, h, -⟩, -⟩ | ⟨hE, -⟩
    · exact h
    · exact (h.ne_jcc _ _ hj).elim
    · rcases hE with ⟨-, -, b1, hb2, hk1⟩ | ⟨-, -, -, b1, -, hb2, hk1, -⟩ <;>
        (rw [hb1] at hb2; cases hb2; rw [bk] at hk1; cases hk1)
  exact kept_branch htbl hRB h0 hz thunk T hg hop he run ahead np keep CL hf hs hc hj hst0 ha view

end Off

/-! ## On the run -/

section Run
variable {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi} (hRB : R.B = B P R.T.st)
  (h0 : (R.T.st 0).frames = []) (hz : (R.T.st 0).m.pc = 0)
  (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
  {thunkOf : Nat → Option MachEv.ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
  {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (htbl : P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf)
  (hP : ProducerOf P) (Sh : P.Shared) {g : Nat} (hg : g < P.nfun) (F : FnFacts P g) (T : TableOf P g)
  (E0 : EntryLabel P g)
  (sf : ∀ (ci : Usize) (hs : ci.val < (P.X g).segs.val.length), SegFwd (P.X g).segs.val[ci.val])
  {k k' : Nat × Nat} {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k')
  {eC eC' : Nat → BitVec 64} {pin : EntryPin} {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm}
      {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa}
  {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets} {c : Nat} {π : Nat → Nat} {i : Nat} {σs : State World}
  (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin cm ma pw (P.W g) c π i σs (R.T.st k.1)) {p : CPath}
  (hp : p ∈ P.paths g) (hx : Extends p c π i) (hl : i + 1 < p.shape.len) (hsrc : p.shape.src i = false)
  (runs : StayRuns (P.X g) eC eC' pin c cm ma pw (P.W g) (push π i (p.choice i)) i σs (R.T.st k.1) (R.T.st k'.1))
  (stub : StubStays R k.1)
  (sil : k.2 = R.E k.1 → ∀ pi ci ar0 w0 tr, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 tr →
    ∀ (hpc : pi.val < (P.X g).cert.cut.paths.val.length) (hs : ci.val < (P.X g).segs.val.length) y psT lits y' cl,
    TgtAt (P.X g) pi ci ar0 w0 i y psT lits → Iter (P.X g).segs.val[ci.val]
      (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y y' → y'.2.2.2.2 = true →
    (P.W g).C ci y.2.2.1.step.val = some cl → ¬ TailRes (P.W g) cl → SilOp cl.op)
include hRB h0 hz thunk htbl hP Sh hg F T E0 sf hop hI hp hx hl hsrc runs stub sil

/-- **A step at which the source stays keeps the two sides together.** `σa`: the source state the machine is ahead of
(`σs` itself, or, at a tail BIF, `σs` with the process its owed step leads to). -/
theorem kept_next {σa : State World} (run : k.2 = R.E k.1 → BranchRun P R.T.st k.1)
    (ahead : Ahead P.runtime P.arch P.prog σa (R.T.st k.1)) (np : (R.T.st k.1).proc.pendingExit = none)
    (keep : ∀ m, InLen R.T.len (m + 1) → StaysAt P (R.T.st m) (R.T.st (m + 1)) →
      KeepsCallers P mabi (R.T.st m) (R.T.st (m + 1)))
    (ncl : k.2 = R.E k.1 → ∀ pi ci ar0 w0 tr, InvPath (P.X g) c π i pi ci ar0 w0 tr → ∀ y ch (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms),
      TgtPc (P.X g) (P.W g) pin ci (R.T.st k.1) y → tr[i]? = some (y.2.2.1.step.val, ch) →
        (P.W g).C ci y.2.2.1.step.val = some cl → ¬ HandlerClobStep (P.W g) cl y.2.2.1.step.val) :
    Kept P mabi σa (R.T.st k.1) ev (R.T.st k'.1) := by
  by_cases he : k.2 = R.E k.1
  swap
  · exact kept_empty hop he ahead np
  have run := run he
  have CL := cutLabels_of F E0
  obtain ⟨pi, ci, ar0, w0, tr, hr⟩ := runAt_of F hp hx hl
  obtain ⟨hpc, hs, y, psT, lits, hT, hy, fa, vu, w⟩ := walk_step hr
  have I := T.inv ci hs
  obtain ⟨eA, eP, -, -, -, eF⟩ := Sh g hg
  have hb := (hI pi ci ar0 w0 tr hr.1 hr.2.1 hr.2.2.1 (by have := hr.2.2.2.1; omega)
    (fun j hj => (hr.2.2.2.2 j (by omega)).trans (push_same j hj)) y psT lits hT fa vu hy).1
  have tpc : TgtPc (P.X g) (P.W g) pin ci (R.T.st k.1) y := by
    obtain ⟨_, _, _, -, -, -, -, -, -, h⟩ := id hb
    exact h
  have hf : (R.T.st k.1).func = g := tpc.1.trans eF
  rcases w with ⟨y', hi, hy', fa'⟩ | ⟨ar, st, cur, ev', ps', ar2, st2, cur2, hi, hte, fa2⟩
  · -- a silent step
    obtain ⟨Zn, _, _, -⟩ := id hb
    obtain ⟨_, -, -, -, view⟩ := (runs.hop pi ci ar0 w0 tr hr hpc hs y psT lits y' hT hi fa' hy' Zn).prem hy'
    rw [eA, eP] at view
    exact (off_silent hRB h0 hz thunk htbl hP Sh hg F T E0 hop he run ahead np keep hs tpc hi hy'
      (fun cl => sil he pi ci ar0 w0 tr hr hpc hs y psT lits y' cl hT hi hy') (fun cl hc => by
        obtain ⟨ch, hstep⟩ : ∃ ch, tr[i]? = some (y.2.2.1.step.val, ch) := by
          rcases step_of_trace hT hr.2.2.1 hy with h | h
          · exact h
          · have := I.lt hc; have := I.cap; omega
        exact ncl he pi ci ar0 w0 tr ⟨hr.1, hr.2.1, hr.2.2.1, by have := hr.2.2.2.1; omega,
          fun j hj => (hr.2.2.2.2 j (by omega)).trans (push_same j hj)⟩ y ch cl tpc hstep hc) view).1
  -- an event
  have nbar := noBarrier_of_stay F.paths hp hx hsrc hr hpc hs hT hi hte
  have S := runs.event pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur ev' ps' ar2 st2 cur2 hT hb hi hte fa2 nbar
  rcases event_cases hte (BeamcProofs.CertCheck.SlotRun.event_nobad hi hte) (event_nofail reads0 hs tpc hi hte) with
    ⟨_, _, _, _, h⟩ | ⟨j, rfl⟩ | ⟨a, cc, t, rfl⟩
  · exact absurd h (nbar _ _ _ _)
  · obtain ⟨stp, hstp, hk⟩ := gc_event_kind hi
    obtain ⟨a, ha, hn⟩ := BeamcProofs.CertCheck.OpenTgt.event_next hi hte (.inr ⟨j, rfl⟩)
    rw [hstp] at ha
    cases ha
    obtain ⟨-, _, cl, _, -, -, hc, -⟩ := id tpc
    obtain ⟨a', S'⟩ := stepTo_of (W := P.W g) (ci := ci) hi hte (.inr ⟨j, rfl⟩)
      (by rw [hn]; exact gc_lt hr hs hT hy hstp hk I.cap) hc
    have e := S'.at_
    rw [hstp] at e
    cases e
    exact kept_event htbl hRB h0 hz thunk T Sh hg hop he run ahead np keep CL hs tpc S' (sf ci hs) hk stub
  · have view := (S.br _ _ _ rfl).2.hop.view
    rw [eA, eP] at view
    exact (off_branch hRB h0 hz thunk htbl Sh hg F T E0 hop he run ahead np keep hs tpc hi hy view).1

end Run

/-- **A plain step where the source stays**, before the path's end: silent, the next position, the invariant and the
stack relation there. `σa`: the source state the stack relation is at (`kept_next`). -/
theorem stay_next {P : WProg World} {mabi : MachEv.Abi} (fn : ∀ g, g < P.nfun → FnFacts P g) {R : WRun P mabi}
    (hRB : R.B = B P R.T.st) (hC : R.Cut = CutAt P R.T.st)
    (hU : R.U = Raising P R.T.st) (hE : R.E = E P R.T.st R.T.len)
    (h0 : (R.T.st 0).frames = []) (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    {thunkOf : Nat → Option MachEv.ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (htbl : P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf)
    (abs : ∀ g, g < P.nfun → ∀ i, InLen R.T.len (i + 1) → ¬ B P R.T.st (i + 1) → AbsorbedAt P R.T.st g i)
    (hP : ProducerOf P) (Sh : P.Shared) {g : Nat} (hg : g < P.nfun) (T : TableOf P g) (E0 : EntryLabel P g)
    (no : (P.W g).arF.overflow = false) (lk : (P.X g).LinkOk) (lf : (P.X g).LitFacts)
    (sf : ∀ (ci : Usize) (hs : ci.val < (P.X g).segs.val.length), SegFwd (P.X g).segs.val[ci.val])
    {k k' : Nat × Nat} {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k') {k0 c i : Nat}
    (stubB : AtCut P (R.T.st k.1) → ¬ InStub P R.T.st k.1) (trav : R.Trav g c k0 i k) {π : Nat → Nat}
    (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k) {eC eC' : Nat → BitVec 64} {pin : EntryPin} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    (pre : ∀ pi ci ar0 w0 y psT lits, Accepted (P.X g) pi ci ar0 w0 → TgtAt (P.X g) pi ci ar0 w0 i y psT lits →
      (P.W g).arF.nodes.val <+: y.1.nodes.val)
    {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hl : i + 1 < p.shape.len) (hsrc : p.shape.src i = false)
    (arm : k.2 = R.E k.1 → OnArm (P.X g) eC pin c π i p (R.T.st k.1))
    (runs : StayRuns (P.X g) eC eC' pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) (push π i (p.choice i)) i σs
      (R.T.st k.1) (R.T.st k'.1))
    (opens : ∀ k', R.ATrav k0 (i + 1) k' →
      SlotOpens (P.X g) c (P.cm g k0) (push π i (p.choice i)) i (R.T.st k'.1))
    (stub : StubStays R k.1)
    (mac : k.2 = R.E k.1 → BranchRun P R.T.st k.1 ∧ ¬ InStub P R.T.st k'.1 ∧ (R.T.st k'.1).func = g ∧
      ¬ Raising P R.T.st k'.1 ∧ ¬ InWindow P R.T.st k'.1 ∧ ¬ InHandler P R.T.st k'.1)
    {σa : State World} {row : MachEv.AbiRow} {ks : List (Kont World)} (stack : StackR P mabi R row ks σa (R.T.st k.1))
    (keep : ∀ m, InLen R.T.len (m + 1) → StaysAt P (R.T.st m) (R.T.st (m + 1)) →
      KeepsCallers P mabi (R.T.st m) (R.T.st (m + 1)))
    (stubOp : ∀ m, m < k'.1 → InStub P R.T.st m → ∃ op, opOf P (R.T.st m) = some op ∧ StubBounds.StubLike op) :
    (semW P mabi R).erase ev = [] ∧ wdepthT R k' ≤ wdepthT R k ∧
      (¬ R.Cut k' ∧ (R.T.st k'.1).frames.length = (R.T.st k.1).frames.length ∧ ¬ R.U k'.1) ∧
      EmptyPos (P.X g) (P.W g) R.Cut c (push π i (p.choice i)) (i + 1) k' ∧
      BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC' pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c
        (push π i (p.choice i)) (i + 1) σs (R.T.st k'.1) ∧
      StackR P mabi R row ks σa (R.T.st k'.1) ∧ (R.T.st k'.1).func = (R.T.st k.1).func := by
  obtain ⟨⟨run, np⟩, sk, ahead, rc, nh, hd⟩ := stack
  have K := kept_next hRB h0 hz thunk htbl hP Sh hg (fn g hg) T E0 sf hop hI hp hx hl hsrc runs stub
    (fun he pi ci ar0 w0 tr hr hpc hs y psT lits y' cl hT hi hy' hc nt hfe hfx =>
      SilentOp.silent_op hRB hC hE h0 hz thunk (fn g hg) T E0 hop ep hI (fun j hj => push_same j hj)
        (fun he => (mac he).1) he pi ci ar0 w0 tr hr hpc hs y psT lits y' cl hT hi hy' hc nt hfe hfx)
    (fun he => (mac he).1) ahead np keep fun he pi ci ar0 w0 tr hp' y ch cl hpc hstep hc hCl => by
      obtain ⟨k, e⟩ := k
      have hE' : e = E P R.T.st R.T.len k := by rw [← hE]; exact he
      by_cases h0 : e = 0 ∨ R.Cut (k, e)
      · rcases (ep pi ci ar0 w0 tr hp' _ ch cl hstep hc).1 h0 with h | h | ⟨-, hcut⟩ | ⟨-, hcut⟩ | h
        · subst h
          obtain ⟨ch0, hch0⟩ := EmptyMoved.armRun_head hp'.2.2.1.2.2
          have := congrArg Prod.fst (Option.some.inj (hch0.symm.trans hstep))
          obtain ⟨-, -, hj, -⟩ := hCl; omega
        · obtain ⟨-, -, hj, -⟩ := hCl; omega
        · rw [hC] at hcut; have h1 : e + 1 = arr P R.T.st k := hcut.2
          have hle : arr P R.T.st k ≤ E P R.T.st R.T.len k := by unfold E; exact Nat.le_add_right _ _
          omega
        · rw [hC] at hcut; have h1 : e + 2 = arr P R.T.st k := hcut.2
          have hle : arr P R.T.st k ≤ E P R.T.st R.T.len k := by unfold E; exact Nat.le_add_right _ _
          omega
        · obtain ⟨-, ⟨cond, l, hop⟩, -⟩ := hCl; exact (h.2.1.ne_jcc cond l hop).elim
      · push Not at h0
        exact absurd hCl ((ep pi ci ar0 w0 tr hp' _ ch cl hstep hc).2.2.1 h0.1 h0.2).2.2
  have hfg : (R.T.st k.1).func = g := by
    obtain ⟨pi, ci, ar0, w0, tr, hr⟩ := runAt_of (fn g hg) hp hx hl
    obtain ⟨y, ch, htp, -⟩ := EmptySel.at_inv hI (pi := pi) (ci := ci) (ar0 := ar0) (w0 := w0) (tr := tr)
      ⟨hr.1, hr.2.1, hr.2.2.1, by have := hr.2.2.2.1; omega,
        fun j hj => (hr.2.2.2.2 j (by omega)).trans (push_same j hj)⟩
    exact htp.1.trans (Sh g hg).2.2.2.2.2
  have hfn : (R.T.st k'.1).func = (R.T.st k.1).func := by
    rcases id hop with ⟨-, hk, -⟩ | ⟨he, -⟩
    · rw [hk]
    · exact (mac he).2.2.1.trans hfg.symm
  obtain ⟨n1, n2⟩ := (plain_next fn hRB hC hU hE h0 hz hP thunk abs (EmptyMoved.hnd_of hP (τ := trajOf R))
    (EmptyMoved.htr_of hP h0 hz (τ := trajOf R)) hg T (cutLabels_of (fn g hg) E0) no sf stubB trav ep hI
    pre hop hp hx arm fun he => by
      obtain ⟨m1, m2, m3, m4, m5, m6⟩ := mac he
      refine ⟨m1, m2, m3, by rw [K.frames], m4, m5, m6, stubOp, fun ci cl d y h ok _ fl => ?_⟩
      obtain ⟨k, e⟩ := k
      obtain ⟨k', e'⟩ := k'
      rcases hop with ⟨h, -⟩ | ⟨-, -, hlt, -, nB, hlen, -⟩
      · exact absurd he (Nat.ne_of_lt h)
      have hlt : k < k' := hlt
      have hin : InLen R.T.len k' := fun n h => by
        have := hlen (k' - 1) (by show k' - 1 < k'; omega) n h
        omega
      rw [hRB] at nB
      exact TailCut.tail_notCut (τ := trajOf R) (fn g hg) hlt hin nB
        hfg h fl fun _ => tail_of (τ := trajOf R) hP h0 hz (hin.le hlt) thunk T.code hfg ok h).2 hl
  refine ⟨K.quiet, Nat.le_of_eq ?_, n1, n2,
    inv_stay reads0 CutStepGlue.gcGrows CutStepGlue.gcGrows.2 lk lf (fn g hg).paths hp hx hsrc hI runs
      (opens k' (.hop trav.1 hop n1.1 n1.2.1)),
    ⟨⟨K.outcome.trans run, K.alive⟩, CalleeRun.stackK_keep sk rfl K.frames K.callers.own, K.ahead,
      by rw [hfn]; exact rc, nh, hd.mach K.callers.exc⟩,
      hfn⟩
  unfold wdepthT wdepth
  rw [K.frames, K.outcome]

/-- **`StepW`'s `.plain` clause at a step where the source stays**, before the path's end, at `StackR`. -/
theorem plain_stay {P : WProg World} {mabi : MachEv.Abi} (fn : ∀ g, g < P.nfun → FnFacts P g) {R : WRun P mabi}
    (hRB : R.B = B P R.T.st) (hC : R.Cut = CutAt P R.T.st)
    (hU : R.U = Raising P R.T.st) (hE : R.E = E P R.T.st R.T.len)
    (h0 : (R.T.st 0).frames = []) (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    {thunkOf : Nat → Option MachEv.ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (htbl : P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf)
    (abs : ∀ g, g < P.nfun → ∀ i, InLen R.T.len (i + 1) → ¬ B P R.T.st (i + 1) → AbsorbedAt P R.T.st g i)
    (hP : ProducerOf P) (Sh : P.Shared) {g : Nat} (hg : g < P.nfun) (T : TableOf P g) (E0 : EntryLabel P g)
    (no : (P.W g).arF.overflow = false) (lk : (P.X g).LinkOk) (lf : (P.X g).LitFacts)
    (sf : ∀ (ci : Usize) (hs : ci.val < (P.X g).segs.val.length), SegFwd (P.X g).segs.val[ci.val])
    {k k' : Nat × Nat} {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k') {k0 c i : Nat}
    (stubB : AtCut P (R.T.st k.1) → ¬ InStub P R.T.st k.1) (trav : R.Trav g c k0 i k) {π : Nat → Nat}
    (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k) {eC eC' : Nat → BitVec 64} {pin : EntryPin} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1)) (hno : BeamcProofs.CertCheck.CutWalk.LeftNone (P.X g) c π i)
    (pre : ∀ pi ci ar0 w0 y psT lits, Accepted (P.X g) pi ci ar0 w0 → TgtAt (P.X g) pi ci ar0 w0 i y psT lits →
      (P.W g).arF.nodes.val <+: y.1.nodes.val)
    {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hl : i + 1 < p.shape.len) (hsrc : p.shape.src i = false)
    (arm : k.2 = R.E k.1 → OnArm (P.X g) eC pin c π i p (R.T.st k.1))
    (runs : StayRuns (P.X g) eC eC' pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) (push π i (p.choice i)) i σs
      (R.T.st k.1) (R.T.st k'.1))
    (opens : ∀ k', R.ATrav k0 (i + 1) k' →
      SlotOpens (P.X g) c (P.cm g k0) (push π i (p.choice i)) i (R.T.st k'.1))
    (stub : StubStays R k.1)
    (mac : k.2 = R.E k.1 → BranchRun P R.T.st k.1 ∧ ¬ InStub P R.T.st k'.1 ∧ (R.T.st k'.1).func = g ∧
      ¬ Raising P R.T.st k'.1 ∧ ¬ InWindow P R.T.st k'.1 ∧ ¬ InHandler P R.T.st k'.1)
    {row : MachEv.AbiRow} {ks : List (Kont World)} (stack : StackR P mabi R row ks σs (R.T.st k.1))
    (ent : EntryCsr P mabi eC' ks (R.T.st k'.1)) (pend : Pend P R ks k.1)
    (keep : ∀ m, InLen R.T.len (m + 1) → StaysAt P (R.T.st m) (R.T.st (m + 1)) →
      KeepsCallers P mabi (R.T.st m) (R.T.st (m + 1)))
    (stubOp : ∀ m, m < k'.1 → InStub P R.T.st m → ∃ op, opOf P (R.T.st m) = some op ∧ StubBounds.StubLike op) :
    ∃ σs' evs, (semW P mabi R).erase evs = (semW P mabi R).erase ev ∧
      (if p.shape.src i then (semW P mabi R).SrcPlus σs evs σs'
       else σs' = σs ∧ evs = [] ∧ wdepthT R k' ≤ wdepthT R k) ∧
      (if i + 1 < p.shape.len then
        (¬ R.Cut k' ∧ (R.T.st k'.1).frames.length = (R.T.st k.1).frames.length ∧ ¬ R.U k'.1) ∧
        EmptyPos (P.X g) (P.W g) R.Cut c (push π i (p.choice i)) (i + 1) k' ∧
        BeamcProofs.CertCheck.CutWalk.LeftNone (P.X g) c (push π i (p.choice i)) (i + 1) ∧
        ∃ eC' pin', BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC' pin' (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c
            (push π i (p.choice i)) (i + 1) σs' (R.T.st k'.1) ∧
          Stacked P mabi R (StackR P mabi R row) eC' ks σs' k'
       else (R.Cut k' ∧ ¬ R.U k'.1) ∧ ∃ eC' pin', CutStart P g eC' pin' p.shape.endCut σs' (R.T.st k'.1) ∧
          Stacked P mabi R (StackR P mabi R row) eC' ks σs' k') := by
  obtain ⟨q, hd, n1, n2, hI', st', -⟩ := stay_next fn hRB hC hU hE h0 hz thunk htbl abs hP Sh hg T E0 no lk lf sf hop
    stubB
    trav ep hI pre hp hx hl hsrc arm runs opens stub mac stack keep stubOp
  refine ⟨σs, [], q.symm, ?_, ?_⟩
  · rw [if_neg (by rw [hsrc]; exact Bool.false_ne_true)]
    exact ⟨rfl, rfl, hd⟩
  · rw [if_pos hl]
    exact ⟨n1, n2, BeamcProofs.CertCheck.CallMove.leftNone_stay (fn g hg).paths hp hx hsrc hno, eC', pin, hI', st', ent,
      pend_hop (noRestart htbl) hRB hop n1.2.1.ge pend⟩

end BeamcProofs.RouteB.Checker.PlainStay
