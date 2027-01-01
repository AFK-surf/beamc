import BeamcProofs.CertCheck.ArithMove
import BeamcProofs.CertCheck.CallStops
import BeamcProofs.CertCheck.DirectFrom
import BeamcProofs.CertCheck.SegprodErr
import BeamcProofs.CertCheck.SegprodGoto
import BeamcProofs.RouteB.Checker.CallResume
import BeamcProofs.RouteB.Checker.RaiseArm
import BeamcProofs.RouteB.Checker.RetClause
import BeamcProofs.RouteB.Checker.RtcallArm
import BeamcProofs.RouteB.Checker.TailCut

/-!
# `StepW`'s `.rtcall` clause, assembled (WHOLE-STEP; LV)

At a `.rtcall` step the walk is at the barrier of a producer's `CallFunc` or `CallRt` (`rt_here`, by
`DirectFrom.bar_from` and `bar_not_gc`), so the step is a macro step. The source runs silently to the call's row
(`CallStops.call_stops`), and the call then

* returned: the caller's `resume` contract, or, at a tail BIF, the source waits at its row (`RtcallArm.rtcall_arm`);
* was a builtin that raised (`UnwindArm.bif_arm`), or a packed resolver whose builtin raised (`resolver_arm`,
  RAISE-RESOLVER), or a `send` that failed (`arith_arm`, SEND-CALL-RUN): the machine is in the frame's propagation
  code (`RaiseTo`).

`landed_next`: a call that resumes at the next op and did not raise lands outside every cold stub, resolver's window and
propagation code, in the same frame.

Named premise `out` (`RtOut`): which of the four it was, from the call's row at the machine's call (`RtAt`) on an
accepted run of the step, with that case's own: `Landed` and `CallRuns` (BAR-TGT, `BifReturn.callBif_both` /
`tailBif_both`); `BifSite` (the row, the propagation block after it, the callers' return points, the source's raise of the same request); `ResolverSite`; `PrimSite`, a `ReRaise`; `ArithSite` at a `send`.

A call of the runtime's addition or subtraction (not `CallResume.NotArith`) has its own rule: its source has no row all
the step's paths stop at, so the source's half is `ArithMove`'s. Named premise `arithOut` (`ArithReads`, `ArithOut`): the
argument words represent two values, and the operation's value came back or its exception was raised (`ArithSite`).
-/

namespace BeamcProofs.RouteB.Checker.RtcallClause

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CallMove
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutShape (choiceAt)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CallResume (NotArith noArithAt_of)
open BeamcProofs.RouteB.Checker.CutCompose (low)
open BeamcProofs.RouteB.Checker.CutUnwind
open BeamcProofs.RouteB.Checker.CutUnwindEntry
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptyCall (SegsOk)
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow (ProducerOf)
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.OpenTgtOf (callee_op)
open BeamcProofs.RouteB.Checker.Pending
open BeamcProofs.RouteB.Checker.RtcallArm
open BeamcProofs.RouteB.Checker.UnwindPos
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.RouteB.Checker.WalkReach (AbsorbedAt)
open BeamcProofs.SsaSym.Ext (ResVia Quiet AtBarrier ProcKeep)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}
  {Stack : List (Kont World) → State World → MachEv.State World → Prop}

/-! ## The walk at the call -/

/-- **A `.rtcall` step is a barrier of another kind than a direct call's**, and not the term comparison's
(`B_BIFCMP`, a plain step). -/
theorem rt_kind {s : opt_verify.seg.Segment} {n : Nat} (h : kindOfStep s n = .rtcall) :
    ∃ a b imm args roots, s.steps.val[n]? = some a ∧ a.kind = .Barrier b imm args roots ∧
      b ≠ mach_verify.segprod.B_CALL_DIRECT ∧ b ≠ mach_verify.segprod.B_BIFCMP := by
  unfold kindOfStep at h
  cases hs : s.steps.val[n]? with
  | none => rw [hs] at h; cases h
  | some stp =>
    rw [hs] at h
    simp only at h
    cases hk : stp.kind with
    | Barrier b r1 r2 v =>
      simp only [hk] at h
      split at h
      · cases h
      · next h1 =>
        have e : certcheck_mach.path_check.B_CALL_DIRECT = mach_verify.segprod.B_CALL_DIRECT := by
          unfold certcheck_mach.path_check.B_CALL_DIRECT mach_verify.segprod.B_CALL_DIRECT
          rfl
        split at h
        · cases h
        · next h3 => exact ⟨stp, b, r1, r2, v, rfl, hk, fun h2 => h1 (h2.trans e.symm), h3⟩
    | End =>
      simp only [hk] at h
      split at h <;> cases h
    | _ => simp only [hk] at h; cases h

/-- **The walk `y` at a runtime call's barrier**, the machine at `σt` before it, and the producer's call `cl` that made
it. -/
structure RtAt (P : WProg World) (g : Nat) (pin : EntryPin) (σt : MachEv.State World) (ci : Usize) (y : WState)
    (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) : Prop where
  pos : TgtPc (P.X g) (P.W g) pin ci σt y
  call : (P.W g).C ci y.2.2.1.step.val = some cl
  bar : ∃ (hs : ci.val < (P.X g).segs.val.length) (a : opt_verify.seg.SymStep) (b : U32) (imm : alloc.vec.Vec U64)
    (args : alloc.vec.Vec U32) (roots : alloc.vec.Vec opt_verify.seg.Loc),
    (P.X g).segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some a ∧ a.kind = .Barrier b imm args roots ∧
    b ≠ mach_verify.segprod.B_CALL_DIRECT ∧ b ≠ mach_verify.segprod.B_BIFCMP
  op : (∃ f n, cl.op = .CallFunc f n) ∨ ∃ s n, cl.op = .CallRt s n ∧ s ≠ .Yield ∧ s ≠ .GcAlloc

/-- **At a `.rtcall` step the walk is at a runtime call's barrier.** -/
theorem rt_here {g c k0 i : Nat} (F : FnFacts P g) (T : TableOf P g) (tr : P.TraceOk) (segs : SegsOk P g)
    {π : Nat → Nat} {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World} {σt : MachEv.State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs σt)
    {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hl : i + 1 < p.shape.len) (hk : P.kind g p i = .rtcall) :
    ∃ pi ci ar0 w0 t y cl, InvPath (P.X g) c π i pi ci ar0 w0 t ∧ (∃ ch, t[i]? = some (y.2.2.1.step.val, ch)) ∧
      BeamcProofs.CertCheck.CutChecked.RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      RtAt P g pin σt ci y cl := by
  have hsrc := src_rtcall F tr segs hp (by omega) hk
  obtain ⟨xp, c', hxp, hsg, t, hpo, harm, hpe⟩ := (F.paths p).mp hp
  have lenp : p.shape.len = t.length := by rw [hpe]; rfl
  have chp : ∀ j, p.choice j = choiceAt t j := fun j => by rw [hpe]; rfl
  have cst : p.shape.startCut = c' := by rw [hpe]; rfl
  obtain ⟨pi, ci, ar0, w0, hpi, hci, hA⟩ := F.acc xp c' hsg hpo
  subst hpi hci
  obtain ⟨hc0, -, hch⟩ := hx
  have ct : PathTrace (P.X g) pi ci t := ⟨hxp, hsg, harm⟩
  have ip : InvPath (P.X g) c π i pi ci ar0 w0 t :=
    ⟨cst.symm.trans hc0, hA, ct, by omega, fun j hj => by rw [← chp]; exact hch j hj⟩
  have ra : BeamcProofs.CertCheck.CutChecked.RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t := by
    refine ⟨cst.symm.trans hc0, hA, ct, by omega, fun j hj => ?_⟩
    rw [← chp]
    unfold push
    split
    · next h => rw [h]
    · exact hch j (by omega)
  have e : p.shape.src i = BeamcProofs.CertCheck.CutShape.srcAt (P.X g).segs.val[ci.val] t
      (CutPathsOf.movesOf (P.X g).f (P.X g).segs.val[ci.val] t (P.X g).cert.cut.paths.val[pi.val]) i := by rw [hpe]; rfl
  obtain ⟨y, psT, lits, ar, st, cur, step, op, imm, args, ar2, st2, cur2, ps', ht, hy, fa, vu, hi, hte, fa2⟩ :=
    barrier_of_src hA ct (by omega) hxp hsg (e.symm.trans hsrc)
  obtain ⟨hci, -, -, hit, hch'⟩ := id ip
  have hb := hI pi ci ar0 w0 t hci hA ct hit hch' y psT lits ht fa vu hy
  have hpos : TgtPc (P.X g) (P.W g) pin ci σt y := by
    obtain ⟨_, _, _, -, -, -, -, -, -, h⟩ := hb
    exact h
  have I := T.inv ci hsg
  obtain ⟨ch, hn⟩ := (BeamcProofs.RouteB.Checker.EmptyMoved.step_of_trace ht ct hy).resolve_right (by
    obtain ⟨-, _, _, _, -, -, hc1, -⟩ := id hpos
    have := I.lt hc1
    have := I.cap
    omega)
  have hk1 : kindOfStep (P.X g).segs.val[ci.val] y.2.2.1.step.val = .rtcall := by
    have h := LeftEnd.kind_at tr segs hp hsg cst harm chp (m := i) (by omega) (by omega)
    have h2 : (t[i]'(by omega)).1 = y.2.2.1.step.val := by
      rw [List.getElem?_eq_getElem (by omega)] at hn
      exact congrArg Prod.fst (Option.some.inj hn)
    rw [h2, hk] at h
    exact h.symm
  obtain ⟨a, b, imm1, args1, roots, ha, hka, hne⟩ := rt_kind hk1
  obtain ⟨cl, hc, -⟩ := I.get _ a ha
  refine ⟨pi, ci, ar0, w0, t, y, cl, ip, ⟨ch, hn⟩, ra, hpos, hc, ⟨hsg, a, b, imm1, args1, roots, ha, hka, hne⟩, ?_⟩
  rcases bar_from I ha hka hc (fun cond l h => EmptyArrive.jcc_notBarrier (W := P.W g) I h ha hc _ _ _ _ hka) with
    h | ⟨s, n, h⟩
  · exact .inl h
  · exact .inr ⟨s, n, h, bar_not_gc I ha hka hc h⟩

/-- Such a call has no empty step first, and is no `Label` and no `Jcc`. -/
theorem RtAt.plain {g : Nat} {pin : EntryPin} {σt : MachEv.State World} {ci : Usize} {y : WState}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (A : RtAt P g pin σt ci y cl) :
    (∀ l, cl.op ≠ .Label l) ∧ (∀ cond l, cl.op ≠ .Jcc cond l) ∧ ¬ EmptyMoved.LeadCall cl := by
  rcases A.op with ⟨f, n, h⟩ | ⟨s, n, h, h1, h2⟩
  · refine ⟨fun _ e => ?_, fun _ _ e => ?_, fun e => ?_⟩
    · cases h.symm.trans e
    · cases h.symm.trans e
    · rcases e with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, _, e, -⟩ <;> cases h.symm.trans e
  · refine ⟨fun _ e => ?_, fun _ _ e => ?_, fun e => ?_⟩
    · cases h.symm.trans e
    · cases h.symm.trans e
    · rcases e with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, _, e, -⟩
      · cases h.symm.trans e
      · have := h.symm.trans e
        cases this
        exact h1 rfl
      · have := h.symm.trans e
        cases this
        exact h2 rfl
      · cases h.symm.trans e

/-- **The machine is on the absorbed ops before the call.** -/
theorem RtAt.absorb {g : Nat} (T : TableOf P g) {pin : EntryPin} {σt : MachEv.State World} {ci : Usize} {y : WState}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (A : RtAt P g pin σt ci y cl) :
    ∃ d, Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 (σt.m.pc, d) cl.entry := by
  obtain ⟨hs, a, b, imm, args, roots, ha, hk, -⟩ := A.bar
  have hc := A.call
  obtain ⟨-, _, c0, d, -, -, hc0, pos, -⟩ := A.pos
  rw [hc] at hc0
  cases hc0
  rcases pos with ⟨h, -⟩ | ⟨t, h⟩ | ⟨-, -, cond, l, _, h, -⟩
  · exact ⟨d, h⟩
  · exfalso
    obtain ⟨-, -, -, a', ha', h'⟩ := tail_steps (T.inv ci hs) hc (tailCall_of_tailRes t)
    rw [ha] at ha'
    cases ha'
    rcases h' with ⟨e, -⟩ | ⟨-, e⟩ | ⟨-, e⟩
    · rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
    · cases hk.symm.trans e
    · cases hk.symm.trans e
  · exact (A.plain.2.1 cond l h).elim

/-! ## The arm at a barrier -/

/-- **At a barrier a listed path is on the machine's arm**: the step has no condition. -/
theorem onArm_barrier {g : Nat} (F : FnFacts P g) {p : CPath} (hp : p ∈ P.paths g) {c : Nat} {π : Nat → Nat} {i : Nat}
    (hx : Extends p c π i) (hsrc : p.shape.src i = true) {eC : Nat → BitVec 64} {pin : EntryPin}
    {σt : MachEv.State World} (cap : ∀ (ci : Usize) (hs : ci.val < (P.X g).segs.val.length),
      (P.X g).segs.val[ci.val].steps.val.length ≤ opt_verify.seg.NONE.val) :
    OnArm (P.X g) eC pin c π i p σt := by
  intro pi ci ar0 w0 t hr hpc hs y psT lits ht hy stp ch hstp _ Zn E ρ φ _ _
  obtain ⟨moves, hm⟩ := src_of_run F.paths hp hx hr hs
  have hsr := hm.symm.trans hsrc
  have hl' : i + 1 < t.length := hr.2.2.2.1
  obtain ⟨_, hn⟩ := (BeamcProofs.RouteB.Checker.EmptyMoved.step_of_trace ht hr.2.2.1 hy).resolve_right (by
    have := (List.getElem?_eq_some_iff.mp hstp).1
    have := cap ci hs
    omega)
  unfold BeamcProofs.CertCheck.CutShape.srcAt at hsr
  rw [hn, show decide (i + 1 = t.length) = false from decide_eq_false (by omega)] at hsr
  simp only [Option.map_some, Option.getD_some, Bool.false_and, Bool.or_false] at hsr
  unfold BeamcProofs.CertCheck.CutShape.barrierAt at hsr
  rw [hstp] at hsr
  simp only at hsr
  constructor
  · intro cond th el hk
    rw [hk] at hsr
    cases hsr
  · intro hk
    rw [hk] at hsr
    cases hsr

/-! ## Where the call lands -/

/-- **The macro step of a call that did not raise** lands in the same frame, outside every cold stub, resolver's window
and propagation code. -/
structure Landed (R : WRun P mabi) (g : Nat) (k k' : Nat × Nat) : Prop where
  stub : ¬ InStub P R.T.st k'.1
  func : (R.T.st k'.1).func = g
  frames : (R.T.st k'.1).frames.length = (R.T.st k.1).frames.length
  prop : ¬ Raising P R.T.st k'.1
  window : ¬ InWindow P R.T.st k'.1

/-- No op the target unwinds through calls the runtime. -/
theorem propOp_notCall {arch : MachEv.Arch} {prog : MachEv.Prog} {g : Nat} {ops : List beamc_core.mach.MachOp}
    {pc pc' : Nat} (h : RunOp arch prog g ops pc pc') {op : beamc_core.mach.MachOp} (hop : ops[pc]? = some op) :
    (∀ s n, op ≠ .CallRt s n) ∧ (∀ n, op ≠ .GrowStack n) ∧ ∀ f n, op ≠ .CallFunc f n := by
  rcases h with h | ⟨op', h, hw, -⟩
  swap
  · obtain rfl : op = op' := Option.some.inj (hop.symm.trans h)
    exact ⟨(fun _ _ he => by cases he; cases hw), (fun _ he => by cases he; cases hw), (fun _ _ he => by cases he; cases hw)⟩
  cases h with
  | cmp h _ _ => rw [hop] at h; cases h; exact ⟨nofun, nofun, nofun⟩
  | jcc h _ _ => rw [hop] at h; cases h; exact ⟨nofun, nofun, nofun⟩
  | label h => rw [hop] at h; cases h; exact ⟨nofun, nofun, nofun⟩
  | jmp h _ _ => rw [hop] at h; cases h; exact ⟨nofun, nofun, nofun⟩
  | movNV h _ _ => rw [hop] at h; cases h; exact ⟨nofun, nofun, nofun⟩
  | frameExit h _ _ => rw [hop] at h; cases h; exact ⟨nofun, nofun, nofun⟩

/-- **A runtime call other than the resolver's that resumes at the next op and did not raise has landed.** `nb`: the
machine at the call, and the step it makes there, is no builtin's that raised (`MacroBounds.not_bifRaised`). -/
theorem landed_next (hRB : R.B = B P R.T.st) (h0 : (R.T.st 0).frames = []) (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    {g : Nat} (T : TableOf P g) (Sh : P.Shared) (CL : CutLabels P g) (hg : g < P.nfun) {k k' : Nat × Nat}
    {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k') (he : k.2 = R.E k.1) (run : BranchRun P R.T.st k.1)
    {pin : EntryPin} {ci : Usize} {y : WState} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (A : RtAt P g pin (R.T.st k.1) ci y cl) {cal : MachEv.Callee}
    (hcal : P.tbl.calleeAt P.prog g cl.pos.val = some cal) (nres : ¬ CutWhole.ResolverCallee cal)
    (next : (P.tbl.row cal).resumes = .next)
    (nb : ∀ i, k'.1 = i + 1 → R.T.st i = movePc (R.T.st k.1) cl.pos.val → ¬ BifRaised P R.T.st i)
    (nr : ∀ sp, cl.op ≠ .CallRt .Raise sp) (nf : ¬ AtFail P (R.T.st k'.1)) :
    Landed R g k k' := by
  have hf : (R.T.st k.1).func = g := A.pos.1.trans (Sh g hg).2.2.2.2.2
  obtain ⟨i, hki, rfl, -, hin, hsi, out, nst, -⟩ :=
    RowStep.call_step hRB h0 hz thunk T Sh CL hg hop he run A.pos A.call hcal nres
  have hfi : (R.T.st i).func = g := by rw [hsi]; exact hf
  have hci : P.tbl.calleeAt P.prog (R.T.st i).func (R.T.st i).m.pc = some cal := by
    rw [hfi, hsi]
    exact hcal
  obtain ⟨hR, -⟩ := (BeamcProofs.Sim.F0.step_call' hci (R.T.step i hin)).2
  rw [next] at hR
  obtain ⟨-, hfn, hfr, -⟩ := hR
  have hopc : P.prog.opAt g cl.pos.val = some cl.op := by
    unfold MachEv.Prog.opAt
    rw [T.code]
    exact cl.atOp
  have ops := callee_op hopc hcal
  have hopi : opOf P (R.T.st i) = some cl.op := by
    unfold opOf
    rw [hfi, hsi]
    exact hopc
  have nresi : ¬ AtResolver P (R.T.st i) := fun h => by
    obtain ⟨c1, h1, hr⟩ := h.1
    rw [hci] at h1
    cases h1
    exact nres hr
  have nb := nb i rfl hsi
  have ncmp : ∀ r imm, opOf P (R.T.st i) ≠ some (.CmpRI r imm) := by
    intro r imm h
    rw [hopi] at h
    rcases ops with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> (rw [e] at h; cases h)
  refine ⟨?_, hfn.trans hfi, ?_, raising_land ?_ ncmp
    (fun sp h => nr sp (Option.some.inj (hopi.symm.trans h))) nf, ?_⟩
  · rintro ⟨i0, sb, hi0, hat, nobk⟩
    have hi0 : i0 < i + 1 := hi0
    rcases Nat.lt_or_ge i0 i with h | h
    · exact nst ⟨i0, sb, h, hat, fun m a b => nobk m a (by show m ≤ i + 1; omega)⟩
    · obtain rfl : i0 = i := by omega
      obtain ⟨cd, l, h1, -⟩ := hat
      rw [hopi] at h1
      rcases ops with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> (rw [e] at h1; cases h1)
  · show (R.T.st (i + 1)).frames.length = _
    rw [hfr, hsi]
  · rintro (⟨i0, h1, hu, hall⟩ | ⟨i0, h1, h2, at_, -⟩)
    · have h1 : i0 < i + 1 := h1
      rcases Nat.lt_or_ge i0 i with h | h
      · obtain ⟨os, ho, -, p⟩ := hall i h (Nat.lt_succ_self i)
        have hopi' : os[(R.T.st i).m.pc]? = some cl.op := by
          have h3 := hopi
          unfold opOf MachEv.Prog.opAt at h3
          rw [ho] at h3
          exact h3
        obtain ⟨n1, n2, n3⟩ := propOp_notCall p hopi'
        rcases ops with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩
        · exact n1 _ _ e
        · exact n2 _ e
        · exact n3 _ _ e
      · obtain rfl : i0 = i := by omega
        rcases hu with (⟨l, h3, -⟩ | ⟨l, _, _, h3, -⟩) | h3
        · rw [hopi] at h3
          rcases ops with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> (rw [e] at h3; cases h3)
        · rw [hopi] at h3
          rcases ops with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> (rw [e] at h3; cases h3)
        · exact nb h3
    · have h1 : i0 < i + 1 := h1
      have h2 : i + 1 ≤ i0 + 2 := h2
      rcases Nat.lt_or_ge i0 i with h | h
      · exact out ⟨i0, h, by omega, at_, fun ⟨heq, _⟩ => by omega⟩
      · obtain rfl : i0 = i := by omega
        exact nresi at_
  · rintro ⟨i0, h1, h2, rs, -⟩
    have h1 : i0 < i + 1 := h1
    have h2 : i + 1 < i0 + 4 := h2
    rcases Nat.lt_or_ge i0 i with h | h
    · exact out ⟨i0, h, by omega, rs.1, fun ⟨_, _, z, _⟩ => rs.2 z⟩
    · obtain rfl : i0 = i := by omega
      exact nresi rs.1

/-! ## What the call did -/

/-- **The machine `s` at a call in a frame that can unwind**: the propagation block `pcs` after the call in the code
`ops`, no pending exit, and every caller returns to a point with a check. -/
structure PropAfter (P : WProg World) (s : MachEv.State World) (ops : List beamc_core.mach.MachOp) (pcs : List Nat) :
    Prop where
  len : pcs.length ∈ P.ulens
  code : P.prog.funcs[s.func]? = some ops
  block : PropCode P.arch P.prog s.func ops pcs
  first : pcs[0]? = some (s.m.pc + 1)
  quiet : s.proc.pendingExit = none
  callers : ∀ fr ∈ s.frames, ∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧ RetSite P fr.func fr.retOp

/-- **A builtin's call at `s` that raised**, with the events `ev`; the source at its row `σ1` raises for the same
request. -/
structure BifSite (P : WProg World) (s : MachEv.State World) (ev : Trace) (σ1 : State World) : Prop where
  row : ∃ cal, P.tbl.calleeAt P.prog s.func s.m.pc = some cal ∧ ¬ CutWhole.ResolverCallee cal ∧
    (P.tbl.row cal).resumes = .next ∧ (P.tbl.row cal).sem = .bifDirect
  prop : ∃ ops pcs, PropAfter P s ops pcs ∧ (∀ l, ops[s.m.pc + 1]? ≠ some (.Jcc .Eq l)) ∧
    ∀ a imm, ops[s.m.pc + 1]? = some (.CmpRI a imm) → imm.bv.signExtend 64 = MachEv.theNonValue
  /-- the exception leaves the frame: the code does not take it itself (U1) -/
  remote : ¬ LocalCheck P s.func s.m.pc
  raised : ∀ (modAtom funAtom arity : Nat) (vals : List FullVal) (outcome : BifOutcome) (w₁ : World),
    P.prog.bifOfKey (P.arch.arg s.m 1).toNat = some (modAtom, funAtom, arity) →
    MachEv.ArgsRepr (MachEv.heapView P.arch P.prog s) ((List.range arity).map (fun j => P.arch.arg s.m (2 + j))) vals →
    P.runtime.bifStep s.proc.world (P.prog.modAtom s.func) modAtom funAtom vals = (outcome, w₁, ev) →
    ∃ e trs g, outcome = .raised e ∧ eraseInternalEvents trs = eraseInternalEvents ev ∧
      RaiseFrom.RaisesFrom P.runtime P.code σ1 trs e g

/-- **A resolver at `s` that raised** (RAISE-RESOLVER): the check after it is folded, and the block
loads the non-value. -/
structure ResolverSite (P : WProg World) (mabi : MachEv.Abi) (s : MachEv.State World) (σ1 : State World) : Prop where
  at_ : AtResolver P s
  nh : ¬ AtHandlerResolver P s
  prop : ∃ ops pcs, PropAfter P s ops pcs ∧ Loads ops pcs 0 ∧
    ∃ r imm, ops[s.m.pc + 1]? = some (.CmpRI r imm) ∧ imm.bv.signExtend 64 = 0
  fold : ¬ StepAt P s.func (s.m.pc + 2)
  raised : ∀ cal, P.tbl.calleeAt P.prog s.func s.m.pc = some cal → CutUnwindEntry.RowRaises P mabi (P.tbl.row cal) σ1 s

/-- **A primitive at `s` that raised** (`ReRaise`): its check, against `0`, is folded, and the block loads the
non-value. `stub`: the call is in no cold stub. -/
structure PrimSite (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi) (s : MachEv.State World) (σ1 : State World) :
    Prop where
  op : ∃ sf, P.prog.opAt s.func s.m.pc = some (.CallRt .Prim sf)
  next : (P.tbl.row (.rt .Prim)).resumes = .next
  stub : ∀ i, InLen R.T.len i → R.T.st i = s → ¬ InStub P R.T.st i
  prop : ∃ ops pcs, PropAfter P s ops pcs ∧ Loads ops pcs 0 ∧
    ∃ r imm, ops[s.m.pc + 1]? = some (.CmpRI r imm) ∧ imm.bv.signExtend 64 = 0
  site : RetSite P s.func (s.m.pc + 1)
  nh : ¬ ∃ q : Usize, s.m.pc + 2 = q.val + 2 ∧
    BeamcCore.CertCheck.mach_verify.segprod.resolver_handler_call_at (P.W s.func).p0 (P.W s.func).mf q = ok true
  raised : CutUnwindEntry.RowRaises P mabi (P.tbl.row (.rt .Prim)) σ1 s

/-- **The runtime's addition, subtraction or send at `s` that raised** (ARITH-CALL-RUN, SEND-CALL-RUN): the code after it
is its window, if it has one, the folded check and the propagation block; the check reads the call's answer. -/
structure ArithSite (P : WProg World) (mabi : MachEv.Abi) (s : MachEv.State World) (σ1 : State World) : Prop where
  at_ : AtRtRaise P s
  row : ∃ cal, P.tbl.calleeAt P.prog s.func s.m.pc = some cal ∧ ¬ CutWhole.ResolverCallee cal ∧
    (P.tbl.row cal).resumes = .next ∧ CutUnwindEntry.RowThrows P mabi (P.tbl.row cal) σ1 s
  prop : ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat), pcs.length ∈ P.ulens ∧
    P.prog.funcs[s.func]? = some ops ∧ RunCode P.arch P.prog s.func ops pcs ∧ pcs[0]? = some (s.m.pc + 1) ∧
    (∀ l, ops[s.m.pc + 1]? ≠ some (.Jcc .Eq l)) ∧
    ∀ r v, Carries ops pcs 0 r v → r = P.arch.retReg ∧ v = MachEv.theNonValue
  quiet : s.proc.pendingExit = none
  callers : ∀ fr ∈ s.frames, ∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧ RetSite P fr.func fr.retOp
  /-- the exception leaves the frame -/
  remote : ¬ LocalCheck P s.func s.m.pc

/-- **What a call of the runtime's addition or subtraction did**, the machine at the call in `s`: the value of `o` on
`va` and `vb` came back in the word `ret`, or the operation raised. `stack`: the source's states with the world and the
frames of `σs` are related to the machine after the call. -/
inductive ArithOut (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop) (g c k0 : Nat) (π' : Nat → Nat) (i : Nat)
    (eC : Nat → BitVec 64) (pin : EntryPin) (ks : List (Kont World)) (σs : State World) (k : Nat × Nat)
    (ev : Trace) (k' : Nat × Nat) (s : MachEv.State World) (o : I64Op) (va vb : FullVal) : Prop
  | returned (land : Landed R g k k') (eC' : Nat → BitVec 64) (v : FullVal) (ret : BitVec 64)
      (val : BeamcProofs.CertCheck.ArithStep.arithRes o va vb = .ok v)
      (runs : ArithRuns (P.X g) eC eC' pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) π' i σs (R.T.st k.1)
        (R.T.st k'.1) v ret)
      (silent : eraseInternalEvents ev = [])
      (stack : σs.frame.caught = none → ∀ σ', ProcKeep σs σ' → Stack ks σ' (R.T.st k'.1))
      (ent : EntryCsr P mabi eC ks (R.T.st k.1) → EntryCsr P mabi eC' ks (R.T.st k'.1))
  | raised (e : Exception) (err : BeamcProofs.CertCheck.ArithStep.arithRes o va vb = .error e)
      (site : ∀ σ1, BeamcProofs.RouteB.Checker.RaiseFrom.RaisesFrom P.runtime P.code σ1 [] e σ1 →
        ArithSite P mabi s σ1)
      (land : ∀ σ1, BeamcProofs.RouteB.Checker.RaiseFrom.RaisesFrom P.runtime P.code σ1 [] e σ1 →
        ProcKeep σs σ1 → RaiseLand.StackLand P.code σ1 → σs.frame.caught = none →
        BeamcProofs.Top.SafeFrom (FullSsa.step P.runtime P.code) σ1 →
        UnwStacked P mabi R Stack σ1 k'.1)

/-- **What another runtime call did**, the machine at the call in `s`, the source at its row in `σ1`. `land`: where it raised,
the callers are as the unwinding needs them (`CutWhole.UnwStacked`); after a resolver's row, which the step ends with
only because it raised (`UnwindArm.resolver_arm`), it is asked at that row's end. -/
inductive RtOut (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop) (g c k0 : Nat) (π' : Nat → Nat) (i : Nat)
    (eC : Nat → BitVec 64) (pin : EntryPin) (ks : List (Kont World)) (σs σ1 : State World) (k : Nat × Nat)
    (ev : Trace) (k' : Nat × Nat) (s : MachEv.State World) : Prop
  | returned (land : Landed R g k k') (eC' : Nat → BitVec 64)
      (runs : CallRuns (P.X g) eC eC' pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) π' i σs (R.T.st k.1)
        (R.T.st k'.1) (Answered P mabi (P.X g) Stack ks (R.T.st k'.1) ev))
      (ent : EntryCsr P mabi eC ks (R.T.st k.1) → EntryCsr P mabi eC' ks (R.T.st k'.1))
  | bif (site : BifSite P s ev σ1) (land : UnwStacked P mabi R Stack σ1 k'.1)
  | resolver (site : ResolverSite P mabi s σ1)
      (land : ∀ i, R.T.st i = s → k'.1 = i + 1 → UnwStacked P mabi R Stack σ1 (i + 1))
  | prim (site : PrimSite P mabi R s σ1) (land : UnwStacked P mabi R Stack σ1 k'.1)
  | send (site : ArithSite P mabi s σ1) (land : UnwStacked P mabi R Stack σ1 k'.1)
  /-- a dynamic apply's resolver found an exported function `h` of the program and the `CallInd` entered it: both sides
  are at its entry, the caller pending -/
  | entered (callee : ∃ h σs' evs, h < P.nfun ∧ (semW P mabi R).erase evs = (semW P mabi R).erase ev ∧
      (semW P mabi R).SrcPlus σs evs σs' ∧
      (wholeChecked P mabi R Stack).Contract (wc (.cut h (P.entry h))) σs' k')

/-! ## The clause -/

/-- **`StepW`'s `.rtcall` clause.** -/
theorem rtcall_clause (R0 : Reads) (gcG : GcGrows) (fn : ∀ g, g < P.nfun → FnFacts P g) (hP : P.unw = unwW P mabi)
    (hA : UnwArch P.arch P.prog) (hW : ProducerOf P) (hRB : R.B = B P R.T.st) (hC : R.Cut = CutAt P R.T.st)
    (hU : R.U = Raising P R.T.st)
    (hE : R.E = E P R.T.st R.T.len) (h0 : (R.T.st 0).frames = []) (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    (abs : ∀ g, g < P.nfun → ∀ i, InLen R.T.len (i + 1) → ¬ B P R.T.st (i + 1) → AbsorbedAt P R.T.st g i)
    (Sh : P.Shared) (tr : P.TraceOk) (keep : RowKeepsNoExit P.arch mabi P.prog P.runtime P.tbl)
    (hz0 : mabi.excClassOf 0 = none)
    (lp : ∀ g ops, P.prog.funcs[g]? = some ops → LP (P.W g).mf (P.W g).p0.label_pos)
    (below : ∀ g ops, P.prog.funcs[g]? = some ops → LabelsBelow (P.W g).mf)
    {g : Nat} (hg : g < P.nfun) (T : TableOf P g) (segs : SegsOk P g)
    (CL : ∀ g, g < P.nfun → CutLabels P g) (CS : CallStat (P.X g)) (no : (P.W g).arF.overflow = false)
    {k k' : Nat × Nat} {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k') {k0 c i : Nat}
    (stubB : AtCut P (R.T.st k.1) → ¬ InStub P R.T.st k.1) (trav : R.Trav g c k0 i k) {π : Nat → Nat}
    (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k) {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    (pre : ∀ pi ci ar0 w0 y psT lits, Accepted (P.X g) pi ci ar0 w0 → TgtAt (P.X g) pi ci ar0 w0 i y psT lits →
      (P.W g).arF.nodes.val <+: y.1.nodes.val)
    (br : k.2 = R.E k.1 → BranchRun P R.T.st k.1) (running : (R.T.st k.1).outcome = .running)
    {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hk : P.kind g p i = .rtcall) {ks : List (Kont World)}
    (ent : EntryCsr P mabi eC ks (R.T.st k.1)) (nr : ∀ c, (P.tbl.row c).resumes ≠ .restart) (pend : Pend P R ks k.1)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step P.runtime P.code) σs)
    (nh : RaiseLand.StackLand P.code σs)
    (pos : BeamcProofs.CertCheck.CaughtPos.CaughtPos P.code σs)
    (hreg : (P.X g).abi.heap_reg ≠ BeamcCore.Opt.ssa_sym.sym.NONE →
      (P.X g).abi.heap_reg.val = (P.X g).arch.heapReg)
    (al8 : ((R.T.st k.1).m.regs (P.X g).arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, (R.T.st k.1).proc.youngLo.toNat ≤ a → a + 8 ≤ ((R.T.st k.1).m.regs (P.X g).arch.heapReg).toNat →
      (R.T.st k.1).proc.ctxAddrs a = false)
    (arithOut : ∀ ci y cl, RtAt P g pin (R.T.st k.1) ci y cl → ¬ NotArith cl → k.2 = R.E k.1 →
      (∃ pi ar0 w0 t ch, BeamcProofs.CertCheck.CutChecked.RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
        t[i]? = some (y.2.2.1.step.val, ch)) →
      ∃ o va vb, ArithReads (P.X g) pin c (P.W g) (push π i (p.choice i)) i (R.T.st k.1) o va vb ∧
        ArithOut P mabi R Stack g c k0 (push π i (p.choice i)) i eC pin ks σs k ev k'
          (movePc (R.T.st k.1) cl.pos.val) o va vb)
    (out : ∀ ci y cl σ1 tr1, RtAt P g pin (R.T.st k.1) ci y cl → NotArith cl → k.2 = R.E k.1 →
      (∃ pi ar0 w0 t ch, BeamcProofs.CertCheck.CutChecked.RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
        t[i]? = some (y.2.2.1.step.val, ch)) →
      ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1 →
      eraseInternalEvents tr1 = [] → AtBarrier (P.X g).f (P.X g).base σ1 → ProcKeep σs σ1 →
      RtOut P mabi R Stack g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k' (movePc (R.T.st k.1) cl.pos.val))
    (opens : ∀ k', R.ATrav k0 (i + 1) k' →
      SlotOpens (P.X g) c (P.cm g k0) (push π i (p.choice i)) i (R.T.st k'.1))
    (ncl : ∀ ci (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) y,
      TgtPc (P.X g) (P.W g) pin ci (R.T.st k.1) y → (P.W g).C ci y.2.2.1.step.val = some cl →
        ¬ HandlerClobStep (P.W g) cl y.2.2.1.step.val) :
    (∃ σs' evs, (semW P mabi R).erase evs = (semW P mabi R).erase ev ∧ (semW P mabi R).SrcPlus σs evs σs' ∧
      (wholeChecked P mabi R Stack).Contract (wc (.resume g c (chOf p (i + 1)))) σs' k') ∨
    RaiseTo P mabi R Stack σs k ev k' ∨
    (∃ b σs' evs, ((b = true ∧ (semW P mabi R).SrcPlus σs evs σs') ∨
        (b = false ∧ σs' = σs ∧ evs = [] ∧ wdepthT R k' ≤ wdepthT R k)) ∧
      eraseInternalEvents (ev : Trace) = eraseInternalEvents (List.append evs (oweL P σs')) ∧
      (wholeChecked P mabi R Stack).Contract (wc (.left g c (chOf p (i + 1)) b)) σs' k') ∨
    ∃ h σs' evs, h < P.nfun ∧ (semW P mabi R).erase evs = (semW P mabi R).erase ev ∧
      (semW P mabi R).SrcPlus σs evs σs' ∧
      (wholeChecked P mabi R Stack).Contract (wc (.cut h (P.entry h))) σs' k' := by
  have F := fn g hg
  have hl : i + 1 < p.shape.len := by
    have h1 := hx.2.1
    by_contra h
    exact (lastNoCall_of tr g p hp).2 (by rw [show p.shape.len - 1 = i by omega]; exact hk)
  have hsrc := src_rtcall F tr segs hp (by omega) hk
  obtain ⟨pi, ci, ar0, w0, t, y, cl, ip, ⟨ch, hn⟩, ra, A⟩ := rt_here F T tr segs hI hp hx hl hk
  obtain ⟨nl, nj, nc⟩ := A.plain
  have he : k.2 = R.E k.1 :=
    StepArm.macro_at fn hRB hC hE abs (EmptyMoved.hnd_of hW (τ := EmptyWire.trajOf R)) hg (CL g hg) stubB (fun ci h => CS.fwd ci.val h) trav hop hI ep
      ip hn A.call nl nj nc
      (fun hnt => by
        obtain ⟨hs', a0, b0, imm0, args0, roots0, ha0, hk0, -, -⟩ := A.bar
        obtain ⟨c1, hc1, o, -⟩ := (T.inv ci hs').get _ _ ha0
        rw [A.call] at hc1; cases hc1
        have hne := fun err (h : cl.r = .Err err) => T.noErr ci hs' _ _ err A.call h
        have hlen : cl.pA.steps.val = cl.pB.steps.val := by
          rcases A.op with ⟨f, n', hf⟩ | ⟨sym, n', hsym, hy, hg'⟩
          · have e := cl.eq; rw [hf] at e
            unfold mach_verify.segprod.one_op at e
            dsimp only at e
            obtain ⟨i, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
            by_cases h1 : f = i
            · rw [ite_eq_left h1] at e
              obtain ⟨⟨r0, ar1⟩, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
              have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'; rw [← e'.2.1]
            · rw [ite_eq_right h1] at e
              obtain ⟨i1, hi1, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
              by_cases h2 : f = i1
              · subst h2
                rw [ite_eq_left rfl] at e
                rcases hr : cl.r with op' | err
                · cases op' with
                  | Step kind ws =>
                    have hcl_eq : mach_verify.segprod.one_op cl.pB (P.W g).mf (P.W g).sigs (P.W g).atoms cl.arB
                        (.CallFunc f n') cl.pos cl.sp cl.start cl.onPath cl.first cl.prev cl.sub =
                        ok (.Ok (.Step kind ws), cl.pA, cl.arA, cl.sp', cl.onPath', cl.first', cl.prev', cl.sub') := by
                      rw [← hf, ← hr]; exact cl.eq
                    rw [hr] at e
                    obtain ⟨i2, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                    obtain ⟨o_cb, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                    cases o_cb with
                    | none =>
                      have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'; cases e'.1
                    | some k0 =>
                      obtain ⟨i3, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                      obtain ⟨m0, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                      obtain ⟨i4, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                      obtain ⟨i5, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                      obtain ⟨f0, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                      obtain ⟨i6, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                      obtain ⟨i7, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                      obtain ⟨n0, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                      obtain ⟨bt, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                      by_cases hbt : bt
                      · rw [ite_eq_left hbt] at e
                        obtain ⟨ba, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                        by_cases hba : ba
                        · rw [ite_eq_left hba] at e
                          obtain ⟨i8, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                          obtain ⟨bo, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                          by_cases hbo : bo
                          · rw [ite_eq_left hbo] at e
                            obtain ⟨⟨rx, ar1⟩, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                            obtain ⟨cfx, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                            cases cfx with
                            | Continue vx =>
                              obtain ⟨r0, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                              obtain ⟨s0, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                              obtain ⟨⟨ws0, ar2⟩, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                              obtain ⟨⟨roots0, ar3⟩, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                              obtain ⟨i9, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                              obtain ⟨i10, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                              obtain ⟨sm0, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                              obtain ⟨sf0, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                              obtain ⟨dm0, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                              obtain ⟨df0, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                              obtain ⟨i11, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                              obtain ⟨i12, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                              obtain ⟨v0, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                              have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'
                              rw [← e'.2.1]
                            | Break res =>
                              obtain ⟨r1, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                              have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'; rw [← e'.2.1]
                          · rw [ite_eq_right hbo] at e
                            have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'; cases e'.1
                        · rw [ite_eq_right hba] at e
                          have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'; cases e'.1
                      · rw [ite_eq_right hbt] at e
                        obtain ⟨brs, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                        by_cases hbrs : brs
                        · rw [ite_eq_left hbrs] at e
                          obtain ⟨ba, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                          by_cases hba : ba
                          · rw [ite_eq_left hba] at e
                            obtain ⟨⟨r1, ar1⟩, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                            obtain ⟨cf1, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                            cases cf1 with
                            | Continue v1 =>
                              obtain ⟨r0, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                              obtain ⟨s0, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                              obtain ⟨⟨ws0, ar2⟩, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                              obtain ⟨⟨roots0, ar3⟩, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                              obtain ⟨i9, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                              obtain ⟨i10, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                              obtain ⟨sm0, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                              obtain ⟨sf0, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                              obtain ⟨dm0, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                              obtain ⟨df0, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                              obtain ⟨i11, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                              obtain ⟨i12, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                              obtain ⟨v0, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                              have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'
                              rw [← e'.2.1]
                            | Break res =>
                              obtain ⟨r2, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                              have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'
                              rw [← e'.2.1]
                          · rw [ite_eq_right hba] at e
                            obtain ⟨⟨r1, p1, ar1⟩, hpk, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                            have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'
                            rw [← e'.2.1]
                            have hlen' : p1.steps.val = cl.pB.steps.val := by
                              unfold mach_verify.segprod.packed_export_call at hpk
                                obtain ⟨im, -, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
                                by_cases hm : im ≥ (P.W g).atoms.len
                                · rw [ite_eq_left hm] at hpk; have ep := Result.ok_injective hpk; simp at ep
                                · rw [ite_eq_right hm] at hpk
                                  obtain ⟨ifn, -, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
                                  by_cases hfn : ifn ≥ (P.W g).atoms.len
                                  · rw [ite_eq_left hfn] at hpk; have ep := Result.ok_injective hpk; simp at ep
                                  · rw [ite_eq_right hfn] at hpk
                                    obtain ⟨sm, -, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
                                    obtain ⟨sf, -, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
                                    obtain ⟨dm, -, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
                                    obtain ⟨df, -, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
                                    obtain ⟨o1, -, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
                                    cases o1 with
                                    | none =>
                                      have ep := Result.ok_injective hpk; simp only [Prod.mk.injEq] at ep; rw [← ep.2.1]
                                    | some val =>
                                      obtain ⟨⟨ws, ar2⟩, -, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
                                      obtain ⟨⟨roots, ar3⟩, -, hpk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpk
                                      have ep := Result.ok_injective hpk; simp only [Prod.mk.injEq] at ep; rw [← ep.2.1]
                            exact hlen'
                        · rw [ite_eq_right hbrs] at e
                          have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'; cases e'.1
                  | Done =>
                    exact absurd (BeamcProofs.RouteB.Checker.EventTgt.tailRes_of hr
                      (by rw [hf]; exact .inl ⟨f, n', hi1, rfl⟩)) hnt
                  | Goto q =>
                    have hcl_eq : mach_verify.segprod.one_op cl.pB (P.W g).mf (P.W g).sigs (P.W g).atoms cl.arB
                        (.CallFunc f n') cl.pos cl.sp cl.start cl.onPath cl.first cl.prev cl.sub =
                        ok (.Ok (.Goto q), cl.pA, cl.arA, cl.sp', cl.onPath', cl.first', cl.prev', cl.sub') := by
                      rw [← hf, ← hr]; exact cl.eq
                    exact absurd rfl (BeamcProofs.CertCheck.SegprodTrace.one_op_ng_CallFunc hcl_eq q)
                · have hcl_eq : mach_verify.segprod.one_op cl.pB (P.W g).mf (P.W g).sigs (P.W g).atoms cl.arB
                      (.CallFunc f n') cl.pos cl.sp cl.start cl.onPath cl.first cl.prev cl.sub =
                      ok (.Err err, cl.pA, cl.arA, cl.sp', cl.onPath', cl.first', cl.prev', cl.sub') := by
                    rw [← hf, ← hr]; exact cl.eq
                  exact absurd (hne err hr) (BeamcProofs.CertCheck.SegprodTrace.one_op_nz_CallFunc hcl_eq err rfl)
              · rw [ite_eq_right h2] at e
                by_cases hbt : f >= 4294967040#u32
                · rw [ite_eq_left hbt] at e
                  have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'; rw [← e'.2.1]
                · rw [ite_eq_right hbt] at e
                  obtain ⟨i2, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                  by_cases hge : i2 >= Slice.len (P.W g).sigs
                  · rw [ite_eq_left hge] at e
                    have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'; rw [← e'.2.1]
                  · rw [ite_eq_right hge] at e
                    obtain ⟨i4, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                    obtain ⟨⟨np, nr⟩, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                    obtain ⟨⟨r0, ar1⟩, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                    obtain ⟨cf, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                    cases cf with
                    | Continue val =>
                      obtain ⟨r1, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                      obtain ⟨cf1, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                      cases cf1 with
                      | Continue val1 =>
                        obtain ⟨⟨ws, ar2⟩, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                        obtain ⟨⟨roots, ar3⟩, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                        obtain ⟨i5, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                        obtain ⟨v, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                        have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'; rw [← e'.2.1]
                      | Break res =>
                        obtain ⟨r2, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                        have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'; rw [← e'.2.1]
                    | Break res =>
                      obtain ⟨r1, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                      have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'; rw [← e'.2.1]
          · have e := cl.eq; rw [hsym] at e
            cases sym <;> try exact absurd rfl hy <;> try exact absurd rfl hg'
            case ApplyMfa =>
              rcases hr : cl.r with op' | err
              · cases op' with
                | Step kind ws =>
                  rw [hr] at e
                  obtain ⟨-, hp, -, -⟩ := BeamcProofs.CertCheck.SegprodTrace.one_op_applyMfa_step e
                  rw [hp]
                | Done =>
                  exact absurd (BeamcProofs.RouteB.Checker.EventTgt.tailRes_of hr (by rw [hsym]; exact .inr (.inl ⟨n', rfl⟩))) hnt
                | Goto q =>
                  rw [hr] at e
                  exact absurd rfl (BeamcProofs.CertCheck.SegprodTrace.one_op_ng_CallRt e q)
              · rw [hr] at e
                rcases BeamcProofs.CertCheck.SegprodTrace.one_op_applyMfa e with
                  ⟨⟨_, _, h1⟩ | ⟨_, _, h1, -, -⟩ | ⟨_, h1, -, -⟩, -, -, -⟩
                · exact absurd (hne err hr) (BeamcProofs.CertCheck.SegprodTrace.apply_mfa_tail_nz h1 err rfl)
                · rcases BeamcProofs.CertCheck.SegprodTrace.apply_handler_call_cases h1 with
                    ⟨-, hp⟩ | ⟨_, _, _, _, e', -⟩
                  · rw [hp]
                  · cases e'
                · rcases BeamcProofs.CertCheck.SegprodTrace.apply_mfa_call_cases h1 with
                    ⟨-, hp⟩ | ⟨_, _, _, e', -⟩
                  · rw [hp]
                  · cases e'
            case ApplyFun =>
              rcases hr : cl.r with op' | err
              · cases op' with
                | Step kind ws =>
                  rw [hr] at e
                  obtain ⟨-, -, hp, -, -⟩ := BeamcProofs.CertCheck.SegprodTrace.one_op_applyFun_step e
                  rw [hp]
                | Done =>
                  exact absurd (BeamcProofs.RouteB.Checker.EventTgt.tailRes_of hr (by rw [hsym]; exact .inr (.inr ⟨n', rfl⟩))) hnt
                | Goto q =>
                  rw [hr] at e
                  exact absurd rfl (BeamcProofs.CertCheck.SegprodTrace.one_op_ng_CallRt e q)
              · rw [hr] at e
                rcases BeamcProofs.CertCheck.SegprodTrace.one_op_applyFun e with
                  ⟨⟨_, h1⟩ | ⟨_, h1, -, -⟩, -, -, -⟩
                · exact absurd (hne err hr) (BeamcProofs.CertCheck.SegprodTrace.apply_mfa_tail_nz h1 err rfl)
                · rcases BeamcProofs.CertCheck.SegprodTrace.apply_mfa_call_cases h1 with
                    ⟨-, hp⟩ | ⟨_, _, _, e', -⟩
                  · rw [hp]
                  · cases e'
            case Raise =>
              unfold mach_verify.segprod.one_op at e
              dsimp only at e
              obtain ⟨b_r, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
              cases b_r with
              | false =>
                have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'
                rw [← e'.2.1]
              | true =>
                obtain ⟨i, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                obtain ⟨i1, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                obtain ⟨n0, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                obtain ⟨⟨cls, ar1⟩, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                obtain ⟨i2, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                obtain ⟨i3, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                obtain ⟨n1, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                obtain ⟨⟨rsn, ar2⟩, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                obtain ⟨⟨r0, p1⟩, hpe, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                obtain ⟨cf, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                have hn_bar : ∀ (lo : cl.pB.steps.val.length ≤ y.2.2.1.step.val) b,
                    cl.pA.steps.val[y.2.2.1.step.val]? = some b →
                    BeamcProofs.CertCheck.SegprodTrace.Same b a0 → False := by
                  intro lo b hb same
                  have hne := BeamcProofs.CertCheck.SegprodTrace.one_op_ie_CallRt hy hg' (by rw [hsym]; exact cl.eq)
                  have s := same.1; rw [hk0] at s
                  have q := (hne.new _ _ lo hb).2
                  rw [s] at q; cases q
                cases cf with
                | Continue val =>
                  obtain ⟨⟨p2, f1⟩, hl, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                  have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'
                  cases o with
                  | stepped h _ _ _ => rw [← e'.1] at h; cases h
                  | inCall lo hb same _ => exact (hn_bar lo _ hb same).elim
                | Break res =>
                  obtain ⟨r1, hr1, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
                  have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'
                  cases o with
                  | stepped h _ _ _ =>
                    rw [← e'.1] at h
                    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hr1
                    cases res with
                    | Ok x => cases x
                    | Err e0 =>
                      obtain ⟨_, -, hr1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr1
                      rw [← Result.ok_injective hr1] at h; cases h
                  | inCall lo hb same _ => exact (hn_bar lo _ hb same).elim
            all_goals
              unfold mach_verify.segprod.one_op at e
              dsimp only at e
              obtain ⟨⟨r0, p1, ar1⟩, hx, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
              have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'
              rw [← e'.2.1, BeamcProofs.CertCheck.SegprodTrace.rt_row_call_p hx]
        cases o with
        | stepped _ _ _ _ => rw [hlen] at *; omega
        | inCall lo hb _ _ =>
          have hlt := (List.getElem?_eq_some_iff.mp hb).1
          rw [hlen] at hlt
          omega)
  obtain ⟨-, -, -, e4, e5, e6⟩ := Sh g hg
  have hfg : (R.T.st k.1).func = g := A.pos.1.trans e6
  -- where a call that landed in the frame leaves the walk
  have next_of : ∀ land : Landed R g k k', (¬ R.Cut k' ∧ (R.T.st k'.1).frames.length = (R.T.st k.1).frames.length ∧
      ¬ R.U k'.1) ∧ EmptyPos (P.X g) (P.W g) R.Cut c (push π i (p.choice i)) (i + 1) k' := fun land =>
    (EmptyWire.plain_next fn hRB hC hU hE h0 hz hW thunk abs (EmptyMoved.hnd_of hW (τ := EmptyWire.trajOf R)) hg T (CL g hg) no
      (fun ci h => CS.fwd ci.val h) stubB trav ep hI pre hop hp hx
      (fun _ => onArm_barrier F hp hx hsrc fun ci hs => (T.inv ci hs).cap) ncl
      (fun h => absurd he (Nat.ne_of_lt h)) (fun h => absurd he (Nat.ne_of_lt h)) fun _ =>
      ⟨br he, land.stub, land.func, land.frames, land.prop, land.window, fun ci cl d y h ok _ fl => by
        obtain ⟨k, e⟩ := k
        obtain ⟨k', e'⟩ := k'
        rcases hop with ⟨h, -⟩ | ⟨-, -, hlt, -, nB, hlen, -⟩
        · exact absurd he (Nat.ne_of_lt h)
        have hlt : k < k' := hlt
        have hin : InLen R.T.len k' := fun n h => by
          have := hlen (k' - 1) (by show k' - 1 < k'; omega) n h
          omega
        rw [hRB] at nB
        exact TailCut.tail_notCut (τ := EmptyWire.trajOf R) F hlt hin nB hfg h fl fun _ =>
          tail_of (τ := EmptyWire.trajOf R) hW h0 hz (hin.le hlt) thunk T.code hfg ok h⟩).2 hl
  by_cases na : NotArith cl
  swap
  · -- the runtime's addition or subtraction
    obtain ⟨o, va, vb, reads, O⟩ := arithOut ci y cl A na he ⟨pi, ar0, w0, t, ch, ra, hn⟩
    have nc := arith_free R0 gcG CS hreg al8 hnc F.paths F.acc hp hx hl hsrc hI reads (by rw [e5]; exact pos)
    rcases O with ⟨land, eC', v, ret, val, runs, silent, stack, ent'⟩ | ⟨e, err, site, above⟩
    · -- it returned: every path's source is past its own row
      have nx := next_of land
      obtain ⟨σs', trs, plus, er, pk, ln, hI'⟩ := inv_arith R0 gcG gcG.2 CS hreg al8 hnc F.paths F.acc hp hx hl hsrc hI
        reads nh.frame nc val runs (opens k' (.hop trav.1 hop nx.1.1 nx.1.2.1))
      rw [e4, e5] at plus
      have hplus : (semW P mabi R).SrcPlus σs trs σs' := by
        obtain ⟨e1, s1, es, -, h1, r, rfl⟩ := plus
        exact ⟨s1, e1, es, h1, RetArm.srcSteps_of r, rfl⟩
      refine .inl ⟨σs', trs, er.trans silent.symm, hplus, StepArm.resume_arm hg hp hx hk trav hop nx hI'
        ⟨stack nc σs' pk, ent' ent, pend_hop nr hRB hop nx.1.2.1.ge pend⟩ ln
        (CutWhole.safeFrom_of_srcPlus safe hplus)⟩
    · -- it raised, and so does the row of a path
      obtain ⟨σ1, tr1, run, er, pk, last⟩ :=
        arith_raises R0 gcG CS hreg al8 hnc F.paths F.acc hp hx hl hsrc hI reads nh.frame err
      rw [e4, e5] at run last
      have site := site σ1 last
      have above := above σ1 last pk (nh.keep pk.handlers pk.stack) nc (StackRun.safeFrom_of_resVia safe run)
      obtain ⟨cal, hcal, nres, next, throws⟩ := site.row
      obtain ⟨ops, pcs, len, code, block, first, hj0, hc0⟩ := site.prop
      have hcal' : P.tbl.calleeAt P.prog g cl.pos.val = some cal := by
        have h : P.tbl.calleeAt P.prog (R.T.st k.1).func cl.pos.val = some cal := hcal
        rwa [hfg] at h
      exact .inr (.inl (RaiseArm.raiseTo_of run er (UnwindArm.arith_arm (Stack := Stack) hP hA hRB hE CL h0 hz thunk Sh
        T hg hop he (br he) A.pos A.call hcal' nres rfl len code block first site.quiet site.callers keep next site.at_
        hj0 hc0 site.remote hz0 throws above)))
  obtain ⟨σ1, tr1, run, er, stop, pk, -⟩ :=
    call_stops R0 gcG CS F.paths F.acc hp hx hl hsrc hI (noArithAt_of T ra hn A.call na)
  have O := out ci y cl σ1 tr1 A na he ⟨pi, ar0, w0, t, ch, ra, hn⟩ run er stop pk
  rw [e4, e5] at run
  rcases O with ⟨land, eC', runs, ent'⟩ | ⟨site, above⟩ | ⟨site, above⟩ | ⟨site, above⟩ | ⟨site, above⟩ | callee
  · -- the call returned
    have nx := next_of land
    rcases rtcall_arm R0 gcG Sh hg F T tr segs CS CS.lk CS.lf hp hx hl hk trav hop nx running hI runs opens (ent' ent)
      (pend_hop nr hRB hop nx.1.2.1.ge pend) safe with h | h
    · exact .inl h
    · exact .inr (.inr (.inl h))
  · -- a builtin raised
    obtain ⟨cal, hcal, nres, next, hsem⟩ := site.row
    obtain ⟨ops, pcs, pa, hj0, hc0⟩ := site.prop
    have hcal' : P.tbl.calleeAt P.prog g cl.pos.val = some cal := by
      have h : P.tbl.calleeAt P.prog (R.T.st k.1).func cl.pos.val = some cal := hcal
      rwa [hfg] at h
    exact .inr (.inl (RaiseArm.raiseTo_of run er (UnwindArm.bif_arm (Stack := Stack) hP hA hRB hE CL h0 hz thunk Sh T
      hg hop he (br he) A.pos A.call hcal' nres rfl pa.len pa.code pa.block pa.first pa.quiet pa.callers keep next hj0
      hc0 site.remote hsem hz0 site.raised above)))
  · -- a resolver raised
    obtain ⟨ops, pcs, pa, hload, r, imm, hcmp, himm⟩ := site.prop
    obtain ⟨d, a⟩ := A.absorb T
    exact .inr (.inl (RaiseArm.raiseTo_of run er (UnwindArm.resolver_arm (Stack := Stack) hP hA hRB hE hW CL h0 hz thunk
      T hg hop he (br he) hfg a rfl site.at_ site.nh pa.len pa.code pa.block pa.first pa.quiet pa.callers keep lp below hcmp
      himm hload site.fold hz0 site.raised above)))
  · -- a primitive raised
    obtain ⟨sf, hopP⟩ := site.op
    obtain ⟨ops, pcs, pa, hload, r, imm, hcmp, himm⟩ := site.prop
    have hcal : P.tbl.calleeAt P.prog g cl.pos.val = some (.rt .Prim) := by
      have h : P.prog.opAt (R.T.st k.1).func cl.pos.val = some (.CallRt .Prim sf) := hopP
      rw [hfg] at h
      simp [MachEv.AbiTable.calleeAt, h]
    exact .inr (.inl (RaiseArm.raiseTo_of run er (UnwindArm.prim_arm (Stack := Stack) hP hA hRB hE hW CL h0 hz thunk Sh
      T hg hop he (br he) A.pos A.call hcal (by rintro (h | h | h) <;> cases h) rfl pa.len pa.code pa.block pa.first pa.quiet
      pa.callers keep site.next lp below hopP site.stub site.nh site.site hcmp himm hload hz0 site.raised above)))
  · -- a send raised
    obtain ⟨cal, hcal, nres, next, throws⟩ := site.row
    obtain ⟨ops, pcs, len, code, block, first, hj0, hc0⟩ := site.prop
    have hcal' : P.tbl.calleeAt P.prog g cl.pos.val = some cal := by
      have h : P.tbl.calleeAt P.prog (R.T.st k.1).func cl.pos.val = some cal := hcal
      rwa [hfg] at h
    exact .inr (.inl (RaiseArm.raiseTo_of run er (UnwindArm.arith_arm (Stack := Stack) hP hA hRB hE CL h0 hz thunk Sh
      T hg hop he (br he) A.pos A.call hcal' nres rfl len code block first site.quiet site.callers keep next site.at_
      hj0 hc0 site.remote hz0 throws above)))
  · -- a dynamic apply entered its export
    exact .inr (.inr (.inr callee))

end BeamcProofs.RouteB.Checker.RtcallClause
