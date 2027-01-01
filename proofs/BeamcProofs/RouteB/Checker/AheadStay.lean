import BeamcProofs.CertCheck.SegprodBifCmp
import BeamcProofs.CertCheck.TailFirst
import BeamcProofs.CertCheck.WorldAheadRow
import BeamcProofs.Opt.FullPassSound.Trace
import BeamcProofs.RouteB.Checker.CalleeKept
import BeamcProofs.RouteB.Checker.EventTgt
import BeamcProofs.RouteB.Checker.MacroEnds
import BeamcProofs.RouteB.Checker.RowStep
import BeamcProofs.RouteB.Checker.SilentRun
import BeamcProofs.RouteB.Checker.TailCut

/-!
# The macro step at which the source stays (SRC-MOVE, CUT-WORLD-AHEAD; LV)

At a step of a path that is no paired call the source stays: `SrcMoveOf.SrcStay` and `StepW`'s `.plain` arm ask that the
macro step shows no event and keeps the machine some fetches ahead of the same source state. `Kept` is that, with what
the stack relation reads of the machine (frames, outcome, no pending exit, the pending callers: `keep`, each step that
stays keeps them, `KeptStep.keeps_stay`). By the walk's step:

* a `Gc` or `B_BIFCMP` event at a runtime call (`kept_event`): the call is a yield, an allocation, a stack growth or a
  term comparison (`quiet_op`), whose row emits nothing external and leaves the world, but for its fetches
  (`Ahead.row`);
* the same event at a cold stub's `Jcc` (`kept_stub`), named premise `stub`: each step inside the stub stays (T6, G7);
* a branch (`kept_branch`) or a silent step (`kept_silent`): no runtime call, the heap view growing over the macro step
  (`BranchHop.view`, `Hop.prem`);
* an empty step (`kept_empty`).
-/

namespace BeamcProofs.RouteB.Checker.AheadStay

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.WorldAhead (Ahead)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.EmptyWire (trajOf)
open BeamcProofs.RouteB.Checker.EventTgt (rt_step)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroEmit (QuietCallee quiet_row)
open BeamcProofs.RouteB.Checker.MacroWindow (silent_off ProducerOf)
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.OpenTgtOf
open BeamcProofs.RouteB.Checker.RowStep
open BeamcProofs.RouteB.Checker.Walk (WState)
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

/-! ## The producer's runtime calls that stay -/

section Producer
variable {W : SegCalls} {ci : Usize} {s : opt_verify.seg.Segment} {y y' : WState} {a : SymStep}
  {c : Call W.mf W.sigs W.atoms}

/-- The ops whose runtime call stays. -/
def StayOp (op : beamc_core.mach.MachOp) : Prop :=
  (∃ k, op = .CallRt .Yield k) ∨ (∃ k, op = .CallRt .GcAlloc k) ∨ (∃ n, op = .GrowStack n) ∨
    ∃ k, op = .CallRt .BifCmp k

/-- **A step of the kind a runtime call handed back, or one of the steps it pushed.** -/
theorem kind_cases (S : StepTo W ci s y y' a c) (I : Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci)) :
    (∃ kind ws, c.r = .Ok (.Step kind ws) ∧ skel kind = skel a.kind) ∨
      ∃ b, c.pB.steps.val.length ≤ y.2.2.1.step.val ∧ c.pA.steps.val[y.2.2.1.step.val]? = some b ∧
        skel b.kind = skel a.kind := by
  obtain ⟨c1, h1, o, -⟩ := I.get _ _ S.at_
  rw [S.call] at h1
  cases h1
  cases o with
  | @stepped kind ws hr _ same _ => exact .inl ⟨kind, ws, hr, same.1⟩
  | @inCall lo b hb same _ => exact .inr ⟨b, lo, hb, same.1⟩

/-- **A collection step's runtime call is a yield, an allocation or a stack growth.** -/
theorem gc_op (S : StepTo W ci s y y' a c) (I : Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci))
    (ne : NoErr (W.C ci)) {sp : U32} {ro lv : alloc.vec.Vec opt_verify.seg.Loc} {rm : U32}
    (hk : a.kind = .Gc sp ro lv rm)
    (ops : (∃ sym k, c.op = .CallRt sym k ∧ sym ≠ .Raise) ∨ (∃ n, c.op = .GrowStack n) ∨
      ∃ f n, c.op = .CallFunc f n) :
    StayOp c.op := by
  have nb : ∀ op imm args roots, skel (.Barrier op imm args roots) ≠ skel a.kind := by
    intro op imm args roots h
    rw [hk] at h
    cases h
  rcases rt_step S I ne ops with ⟨kind, ws, hr⟩ | ⟨hr, ho⟩
  · have e := c.eq
    rw [hr] at e
    -- the step is the one handed back, unless the call is the packed resolver's
    have last : (∀ f n t, c.op = .CallFunc f n → mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok t → f ≠ t) →
        skel kind = skel a.kind := by
      intro nres
      have l := lastOf_callee S I hr (by
        rcases ops with ⟨sym, k, h, -⟩ | h | h
        · exact .inl ⟨sym, k, h⟩
        · exact .inr (.inl h)
        · exact .inr (.inr h)) nres
      have hj := l.2 ⟨kind, ws, hr⟩
      rcases kind_cases S I with ⟨k1, ws1, h1, h2⟩ | ⟨b, -, hb, -⟩
      · rw [hr] at h1
        cases h1
        exact h2
      · have := (List.getElem?_eq_some_iff.mp hb).1
        omega
    rcases ops with ⟨sym, k, hop, hs⟩ | h | ⟨f, n, hop⟩
    · have hl := last fun f n t h => by rw [hop] at h; cases h
      rw [hop] at e
      have row : mach_verify.segprod.rt_row_call c.pB W.mf W.sigs c.arB c.pos c.sp sym =
          ok (.Ok (.Step kind ws), c.pA, c.arA) → StayOp c.op := fun h => by
        obtain ⟨_, _, _, _, _, _, _, _, h⟩ := BeamcProofs.RouteB.E2.rt_row_call_ok h
        rcases h with ⟨_, _, -, -, ⟨-, -, -, _, _, -, -, -, _, _, -, _, _, _, _, -, -, -, ho⟩ |
          ⟨-, -, _, _, _, _, _, _, _, _, -, -, hp, -, -, -, -, -, hq⟩⟩ | ⟨-, -, ha⟩
        · cases ho
          exact absurd hl (nb _ _ _ _)
        · obtain ⟨_, _, _, ho⟩ := BeamcProofs.RouteB.E2.prim_row_call_bar hp hq
          cases ho
          exact absurd hl (nb _ _ _ _)
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, ho⟩ :=
            BeamcProofs.RouteB.E2.arith_call_ok ha
          cases ho
          exact absurd hl (nb _ _ _ _)
      cases sym with
      | Yield => exact .inl ⟨k, hop⟩
      | GcAlloc => exact .inr (.inl ⟨k, hop⟩)
      | BifCmp => exact .inr (.inr (.inr ⟨k, hop⟩))
      | Raise => exact absurd rfl hs
      | Send =>
        obtain ⟨-, -, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, ho⟩ := BeamcProofs.RouteB.E2.one_op_send e
        cases ho
        exact absurd hl (nb _ _ _ _)
      | GrowStack => exact row (one_op_callRt_growStack e)
      | ApplyMfa =>
        obtain ⟨-, -, -, _, _, _, ho⟩ := one_op_applyMfa_step e
        cases ho
        exact absurd hl (nb _ _ _ _)
      | ApplyFun =>
        obtain ⟨-, -, -, -, _, _, ho⟩ := one_op_applyFun_step e
        cases ho
        exact absurd hl (nb _ _ _ _)
      | _ => exact row (BeamcProofs.RouteB.E2.one_op_callRt_row (by exact trivial) e).1
    · exact .inr (.inr (.inl h))
    · exfalso
      have e' := e
      rw [hop] at e'
      obtain ⟨op, imm, args, roots, rfl⟩ := callFunc_bar e' kind ws rfl
      by_cases hp : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f
      · -- the resolver's call pushed nothing
        obtain ⟨_, _, _, _, _, -, -, -, -, hpA, -⟩ :=
          BeamcProofs.RouteB.E2.one_op_applyMfaPacked_barrier_or_export hp e'
        rcases kind_cases S I with ⟨k1, ws1, h1, h2⟩ | ⟨b, lo, hb, -⟩
        · rw [hr] at h1
          cases h1
          exact nb _ _ _ _ h2
        · have := (List.getElem?_eq_some_iff.mp hb).1
          rw [hpA] at this
          exact absurd lo (Nat.not_le_of_lt this)
      · exact nb _ _ _ _ (last fun f' n' t h ht e => hp (by rw [hop] at h; cases h; rw [e]; exact ht))
  · -- a tail call's resolver pushes a barrier, a `Float` and an `End`
    exfalso
    obtain ⟨-, -, -, a', ha', h⟩ := tail_steps I S.call (c := c) ⟨hr, ho⟩
    rw [S.at_] at ha'
    cases ha'
    rcases h with ⟨-, _, _, _, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> cases hk.symm.trans h

open BeamcProofs.CertCheck.SegprodBifCmp in
/-- **A `B_BIFCMP` step's runtime call is the term comparison.** -/
theorem bifcmp_op (S : StepTo W ci s y y' a c) (I : Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci))
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (hk : a.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro) (hop : RtOp c.op) : StayOp c.op := by
  obtain ⟨c1, h1, o, -⟩ := I.get _ _ S.at_
  rw [S.call] at h1
  cases h1
  cases o with
  | inCall lo hb same pre =>
    exfalso
    exact (one_op_extB hop c.eq).new _ _ lo hb |>.same same _ _ _ _ hk rfl
  | @stepped kind ws hr hj same pre =>
    have hkind : kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro := by
      have s1 := same.1
      simp only [fresh] at s1
      rw [hk] at s1
      cases kind <;> simp_all [skel]
    subst hkind
    have heq := c.eq
    rw [hr] at heq
    exact .inr (.inr (.inr (step_bifcmp_op hop heq)))

/-- The step kinds of a `Gc` event (`OpenSide.gc_event_kind`). -/
def GcKind (k : opt_verify.seg.StepKind) : Prop :=
  (∃ sp ro lv rm, k = .Gc sp ro lv rm) ∨ ∃ imm args ro, k = .Barrier mach_verify.segprod.B_BIFCMP imm args ro

/-- **A `Gc` event's call stays, or is a `Jcc`'s**, to a cold stub (`EventTgt.jcc_event`). -/
theorem quiet_op (S : StepTo W ci s y y' a c) (I : Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci))
    (ne : NoErr (W.C ci)) (hk : GcKind a.kind) : StayOp c.op ∨ ∃ cond l, c.op = .Jcc cond l := by
  have rt : (∃ sym k, c.op = .CallRt sym k ∧ sym ≠ .Raise) ∨ (∃ n, c.op = .GrowStack n) ∨
      (∃ f n, c.op = .CallFunc f n) → StayOp c.op := by
    intro ops
    rcases hk with ⟨_, _, _, _, hk⟩ | ⟨_, _, _, hk⟩
    · exact gc_op S I ne hk ops
    · refine bifcmp_op S I hk ?_
      rcases ops with ⟨_, _, h, -⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;> trivial
  rcases event_op I S.at_ (not_notEv S.plain) S.call with h | h | h | h
  · exact .inl (rt (.inl h))
  · exact .inl (rt (.inr (.inl h)))
  · exact .inl (rt (.inr (.inr h)))
  · exact .inr h

end Producer

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi}

/-- What the machine calls at such an op. -/
theorem stay_callee {g pc : Nat} {op : beamc_core.mach.MachOp} (h : StayOp op) (hop : P.prog.opAt g pc = some op) :
    ∃ cal, P.tbl.calleeAt P.prog g pc = some cal ∧ QuietCallee cal ∧ cal ≠ .rt .Raise := by
  unfold MachEv.AbiTable.calleeAt
  rw [hop]
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨_, rfl, .inl rfl, nofun⟩
  · exact ⟨_, rfl, .inr (.inl rfl), nofun⟩
  · exact ⟨_, rfl, .inr (.inr (.inr (.inl rfl))), nofun⟩
  · exact ⟨_, rfl, .inr (.inr (.inr (.inr (.inl rfl)))), nofun⟩

/-! ## One machine step -/

/-- **`s → s'` keeps every pending caller and the pending exception.** `own`: what is kept of a caller at `s`
(`CalleeRun.Kept`) is kept at `s'`; `exc`: the exception `ctx` has pending at `s` (`MachEv.ExcOf`) it has at `s'`. -/
structure KeepsCallers (P : WProg World) (mabi : MachEv.Abi) (s s' : MachEv.State World) : Prop where
  own : ∀ c, CalleeRun.SiteOk P.arch mabi P.prog c → CalleeRun.Kept P.arch mabi P.prog c s →
    CalleeRun.Kept P.arch mabi P.prog c s'
  exc : ∀ e, MachEv.ExcOf P.arch mabi P.prog s e → MachEv.ExcOf P.arch mabi P.prog s' e

theorem KeepsCallers.refl (s : MachEv.State World) : KeepsCallers P mabi s s := ⟨fun _ _ h => h, fun _ h => h⟩

theorem KeepsCallers.trans {s s1 s2 : MachEv.State World} (a : KeepsCallers P mabi s s1)
    (b : KeepsCallers P mabi s1 s2) : KeepsCallers P mabi s s2 :=
  ⟨fun c sc h => b.own c sc (a.own c sc h), fun e h => b.exc e (a.exc e h)⟩

/-- Moving the pc keeps the callers. -/
theorem kept_move {arch : MachEv.Arch} {prog : MachEv.Prog} {s t : MachEv.State World} {q : Nat}
    (h : CalleeRun.Kept arch mabi prog s t) : CalleeRun.Kept arch mabi prog s (movePc t q) :=
  ⟨h.frames, h.ctx, h.ctxAddr, h.stack, h.roots, h.procs, h.slim, h.lims⟩

theorem keeps_move {s s1 s' : MachEv.State World} {q : Nat} (e : s1 = movePc s q) (h : KeepsCallers P mabi s1 s') :
    KeepsCallers P mabi s s' := by
  subst e
  exact ⟨fun c sc k => h.own c sc (kept_move k), h.exc⟩

/-- The step from `s` is no collection's. -/
def NoMove (P : WProg World) (s : MachEv.State World) : Prop :=
  ∀ cal, P.tbl.calleeAt P.prog s.func s.m.pc = some cal → (P.tbl.row cal).collects = false

/-- **`s → s'` leaves the slot roots of every pending caller as they are.** -/
def KeepsSlots (P : WProg World) (mabi : MachEv.Abi) (s s' : MachEv.State World) : Prop :=
  ∀ c, CalleeRun.SiteOk P.arch mabi P.prog c → CalleeRun.Kept P.arch mabi P.prog c s →
    Callee.SameRoots P.arch P.prog c s s'

/-- **What a run that stays keeps**: it shows no event, the machine is some fetches ahead of the same source state, the
frames, the outcome and the missing pending exit are as they were, and the pending callers are kept. -/
structure Kept (P : WProg World) (mabi : MachEv.Abi) (σs : State World) (s : MachEv.State World) (ev : Trace)
    (s' : MachEv.State World) : Prop where
  quiet : eraseInternalEvents ev = []
  ahead : Ahead P.runtime P.arch P.prog σs s'
  alive : s'.proc.pendingExit = none
  frames : s'.frames = s.frames
  outcome : s'.outcome = s.outcome
  callers : KeepsCallers P mabi s s'

theorem Kept.trans {σs : State World} {s s1 s2 : MachEv.State World} {e1 e2 : Trace} (a : Kept P mabi σs s e1 s1)
    (b : Kept P mabi σs s1 e2 s2) : Kept P mabi σs s (e1 ++ e2) s2 where
  quiet := by rw [eraseInternalEvents_append, a.quiet, b.quiet]; rfl
  ahead := b.ahead
  alive := b.alive
  frames := b.frames.trans a.frames
  outcome := b.outcome.trans a.outcome
  callers := a.callers.trans b.callers

/-- **A step that stays**: at no runtime call, the heap view growing, or a quiet row's other than `Raise`'s, which gives
`ctx` another exception. -/
def StaysAt (P : WProg World) (s s' : MachEv.State World) : Prop :=
  (P.tbl.calleeAt P.prog s.func s.m.pc = none ∧ s'.frames = s.frames ∧ s'.outcome = s.outcome ∧
      (MachEv.heapView P.arch P.prog s).Le (MachEv.heapView P.arch P.prog s')) ∨
    ∃ c, P.tbl.calleeAt P.prog s.func s.m.pc = some c ∧ QuietCallee c ∧ c ≠ .rt .Raise

/-- **A step of the run that stays and is no collection's leaves the pending callers' slot roots**
(`KeptStep.slots_stay`). -/
def SlotsStay (R : WRun P mabi) : Prop :=
  ∀ m, InLen R.T.len (m + 1) → StaysAt P (R.T.st m) (R.T.st (m + 1)) → NoMove P (R.T.st m) →
    KeepsSlots P mabi (R.T.st m) (R.T.st (m + 1))

/-- **The macro step `k → k'` is absorbed ops and one step at no runtime call that stays** (or two when the second is a
`HandlerJump`, which is not a boundary after the `CmpRI`). -/
def OffAt (R : WRun P mabi) (k k' : Nat × Nat) : Prop :=
  (∃ i q, k' = (i + 1, 0) ∧ InLen R.T.len (i + 1) ∧ R.T.st i = movePc (R.T.st k.1) q ∧
      P.tbl.calleeAt P.prog (R.T.st i).func (R.T.st i).m.pc = none ∧ StaysAt P (R.T.st i) (R.T.st (i + 1))) ∨
    (∃ i q, k' = (i + 2, 0) ∧ InLen R.T.len (i + 2) ∧ R.T.st i = movePc (R.T.st k.1) q ∧
      P.tbl.calleeAt P.prog (R.T.st i).func (R.T.st i).m.pc = none ∧ StaysAt P (R.T.st i) (R.T.st (i + 1)) ∧
      P.tbl.calleeAt P.prog (R.T.st (i + 1)).func (R.T.st (i + 1)).m.pc = none ∧ StaysAt P (R.T.st (i + 1)) (R.T.st (i + 2)))

/-- A step at no runtime call leaves the process. -/
theorem proc_off {s s' : MachEv.State World} {tr : Trace} (h : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s')
    (off : P.tbl.calleeAt P.prog s.func s.m.pc = none) : s'.proc = s.proc := by
  cases h with
  | rtCall _ hc => rw [off] at hc; cases hc
  | _ => rfl

/-- A step at an op that is no call, end or trap leaves the frames and the outcome. -/
theorem still_step {s s' : MachEv.State World} {tr : Trace} (h : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s')
    (off : P.tbl.calleeAt P.prog s.func s.m.pc = none) {op : beamc_core.mach.MachOp}
    (hop : P.prog.opAt s.func s.m.pc = some op) (nc : ∀ f n, op ≠ .CallFunc f n) (ni : ∀ r n, op ≠ .CallInd r n)
    (ne : ¬ EndOp op) (nt : op ≠ .Trap) : s'.frames = s.frames ∧ s'.outcome = s.outcome := by
  cases h with
  | rtCall _ hc => rw [off] at hc; cases hc
  | callFunc _ h => exact absurd (Option.some.inj (hop.symm.trans h)) (nc _ _)
  | callInd _ h => exact absurd (Option.some.inj (hop.symm.trans h)) (ni _ _)
  | trap _ h => exact absurd (Option.some.inj (hop.symm.trans h)) nt
  | ret _ h => cases Option.some.inj (hop.symm.trans h); exact absurd trivial ne
  | retTop _ h => cases Option.some.inj (hop.symm.trans h); exact absurd trivial ne
  | xret _ h => cases Option.some.inj (hop.symm.trans h); exact absurd trivial ne
  | xretTop _ h => cases Option.some.inj (hop.symm.trans h); exact absurd trivial ne
  | _ => exact ⟨rfl, rfl⟩

section Table
variable {thunkOf : Nat → Option MachEv.ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
  {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
  (htbl : P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf)
include htbl

/-- **A step that stays keeps it all.** -/
theorem kept_step {σs : State World} {s s' : MachEv.State World} {tr : Trace}
    (h : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s') (q : StaysAt P s s')
    (a : Ahead P.runtime P.arch P.prog σs s) (np : s.proc.pendingExit = none)
    (keep : KeepsCallers P mabi s s') : Kept P mabi σs s tr s' := by
  rcases q with ⟨off, fr, out, view⟩ | ⟨c, hc, q, -⟩
  · have hp := proc_off h off
    obtain rfl := silent_off h off
    exact ⟨rfl, a.keep rfl rfl rfl (by rw [hp]) (by rw [hp]) (by rw [hp]) view, by rw [hp]; exact np, fr, out, keep⟩
  have run := running_of_step h
  have hrow := (BeamcProofs.Sim.F0.step_call' hc h).2
  rw [htbl] at hrow
  have next : ((MachEv.abiTable (W := World) P.arch thunkOf unpack exportOf).row c).resumes = .next := by
    rcases q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have plain : ((MachEv.abiTable (W := World) P.arch thunkOf unpack exportOf).row c).sem.ownsMailbox = false := by
    rcases q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have nb := fun j => MachEv.abiTable_noBuffer_except (W := World) P.arch thunkOf unpack exportOf c s.m j
    (by rcases q with rfl | rfl | rfl | rfl | rfl | rfl <;> nofun)
    (by rcases q with rfl | rfl | rfl | rfl | rfl | rfl <;> nofun)
    (by rcases q with rfl | rfl | rfl | rfl | rfl | rfl <;> nofun)
  have world : ∀ w₁, MachEv.RowSem.holds P.arch mabi P.prog P.runtime
      ((MachEv.abiTable (W := World) P.arch thunkOf unpack exportOf).row c).sem s tr w₁ s' →
        w₁ = s.proc.world := by
    intro w₁ hh
    rcases q with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hh.2
    all_goals exact hh.2.1
  refine ⟨quiet_row q hrow, ?_, ?_, ?_, ?_, keep⟩
  · refine Ahead.row (signals := (MachEv.abiTable (W := World) P.arch thunkOf unpack exportOf).signals) (fun h => h)
      a hrow plain ?_ np
      fun w₁ hh => ⟨rfl, rfl, .inl ⟨world w₁ hh, rfl⟩⟩
    exact fun t => absurd t (MachEv.AbiRow.not_touchesBuf (fun j => (nb j).1)
      (by rw [(nb 0).2]; exact Nat.zero_le _))
  · refine MacroEnds.rowKeepsNoExit_abiTable _ _ _ _ hrow (fun e => ?_) np
    rw [e] at plain
    cases plain
  · obtain ⟨hR, -⟩ := hrow
    rw [next] at hR
    exact hR.2.2.1
  · obtain ⟨-, hout, -⟩ := hrow
    rw [run]
    exact hout

/-- **A run of steps that stay.** -/
theorem kept_run (T : WTrace P mabi) {σs : State World} : ∀ n k,
    (∀ m, k ≤ m → m < k + n → InLen T.len (m + 1) ∧ StaysAt P (T.st m) (T.st (m + 1))) →
    Ahead P.runtime P.arch P.prog σs (T.st k) → (T.st k).proc.pendingExit = none →
    (∀ m, InLen T.len (m + 1) → StaysAt P (T.st m) (T.st (m + 1)) → KeepsCallers P mabi (T.st m) (T.st (m + 1))) →
    Kept P mabi σs (T.st k) (T.evs k n) (T.st (k + n))
  | 0, _, _, a, np, _ => ⟨rfl, a, np, rfl, rfl, .refl _⟩
  | n + 1, k, h, a, np, keep => by
    obtain ⟨hin, q⟩ := h k (Nat.le_refl k) (by omega)
    have h1 : Kept P mabi σs (T.st k) (T.ev k) (T.st (k + 1)) := kept_step htbl (T.step k hin) q a np (keep k hin q)
    have h2 := kept_run T n (k + 1) (fun m a b => h m (by omega) (by omega)) h1.ahead h1.alive keep
    rw [show k + (n + 1) = k + 1 + n by omega]
    exact h1.trans h2

omit htbl in
/-- The events of a run whose first `n` steps emit nothing. -/
theorem evs_skip (T : WTrace P mabi) : ∀ n k r, (∀ m, k ≤ m → m < k + n → T.ev m = []) →
    T.evs k (n + r) = T.evs (k + n) r
  | 0, k, r, _ => by rw [Nat.zero_add, Nat.add_zero]
  | n + 1, k, r, h => by
    rw [show n + 1 + r = (n + r) + 1 by omega]
    show T.ev k ++ T.evs (k + 1) (n + r) = _
    rw [h k (Nat.le_refl k) (by omega), List.nil_append, evs_skip T n (k + 1) r fun m a b => h m (by omega) (by omega)]
    congr 1
    omega

omit htbl in
/-- Moving the pc keeps everything. -/
theorem ahead_move {σs : State World} {s s1 : MachEv.State World} {q : Nat} (e : s1 = movePc s q)
    (a : Ahead P.runtime P.arch P.prog σs s) : Ahead P.runtime P.arch P.prog σs s1 := by
  subst e
  exact a.keep rfl rfl rfl rfl rfl rfl (viewLe_refl _)

/-- **A macro step that is the absorbed ops and one step that stays.** -/
theorem kept_one {R : WRun P mabi} {σs : State World} {k k' : Nat × Nat} {ev : List (semM P mabi).Ev} {i q : Nat}
    (hk : k' = (i + 1, 0)) (hev : ev = R.T.ev i) (hin : InLen R.T.len (i + 1)) (hsi : R.T.st i = movePc (R.T.st k.1) q)
    (st : StaysAt P (R.T.st i) (R.T.st (i + 1))) (a : Ahead P.runtime P.arch P.prog σs (R.T.st k.1))
    (np : (R.T.st k.1).proc.pendingExit = none)
    (keep : ∀ m, InLen R.T.len (m + 1) → StaysAt P (R.T.st m) (R.T.st (m + 1)) →
      KeepsCallers P mabi (R.T.st m) (R.T.st (m + 1))) :
    Kept P mabi σs (R.T.st k.1) ev (R.T.st k'.1) := by
  subst hk hev
  have h : Kept P mabi σs (R.T.st i) (R.T.ev i) (R.T.st (i + 1)) :=
    kept_step htbl (R.T.step i hin) st (ahead_move hsi a) (by rw [hsi]; exact np) (keep i hin st)
  exact ⟨h.quiet, h.ahead, h.alive, h.frames.trans (by rw [hsi]), h.outcome.trans (by rw [hsi]),
    keeps_move hsi h.callers⟩

/-- `kept_one` at an op that calls nothing, the heap view growing over the macro step; it is `OffAt`. -/
theorem kept_off {R : WRun P mabi} {σs : State World} {k k' : Nat × Nat} {ev : List (semM P mabi).Ev} {i q : Nat}
    (hk : k' = (i + 1, 0)) (hev : ev = R.T.ev i) (hin : InLen R.T.len (i + 1)) (hsi : R.T.st i = movePc (R.T.st k.1) q)
    {op : beamc_core.mach.MachOp} (hop : P.prog.opAt (R.T.st k.1).func q = some op)
    (off : P.tbl.calleeAt P.prog (R.T.st k.1).func q = none) (nc : ∀ f n, op ≠ .CallFunc f n)
    (ni : ∀ r n, op ≠ .CallInd r n) (ne : ¬ EndOp op) (nt : op ≠ .Trap)
    (view : (MachEv.heapView P.arch P.prog (R.T.st k.1)).Le (MachEv.heapView P.arch P.prog (R.T.st k'.1)))
    (a : Ahead P.runtime P.arch P.prog σs (R.T.st k.1)) (np : (R.T.st k.1).proc.pendingExit = none)
    (keep : ∀ m, InLen R.T.len (m + 1) → StaysAt P (R.T.st m) (R.T.st (m + 1)) →
      KeepsCallers P mabi (R.T.st m) (R.T.st (m + 1))) :
    Kept P mabi σs (R.T.st k.1) ev (R.T.st k'.1) ∧ OffAt R k k' := by
  have hop' : P.prog.opAt (R.T.st i).func (R.T.st i).m.pc = some op := by rw [hsi]; exact hop
  have off' : P.tbl.calleeAt P.prog (R.T.st i).func (R.T.st i).m.pc = none := by rw [hsi]; exact off
  obtain ⟨h1, h2⟩ := still_step (R.T.step i hin) off' hop' nc ni ne nt
  have st : StaysAt P (R.T.st i) (R.T.st (i + 1)) :=
    .inl ⟨off', h1, h2, by rw [hsi]; rw [hk] at view; exact view⟩
  exact ⟨kept_one htbl hk hev hin hsi st a np keep, .inl ⟨i, q, hk, hin, hsi, off', st⟩⟩

omit htbl in
/-- **An empty step.** -/
theorem kept_empty {R : WRun P mabi} {σs : State World} {k k' : Nat × Nat} {ev : List (semM P mabi).Ev}
    (hop : R.T.hop R.B R.E k ev k') (he : k.2 ≠ R.E k.1) (a : Ahead P.runtime P.arch P.prog σs (R.T.st k.1))
    (np : (R.T.st k.1).proc.pendingExit = none) : Kept P mabi σs (R.T.st k.1) ev (R.T.st k'.1) := by
  rcases hop with ⟨-, rfl, rfl, -⟩ | ⟨h, -⟩
  · exact ⟨rfl, a, np, rfl, rfl, .refl _⟩
  · exact absurd h he

/-- **Each step inside a cold stub stays** (named premise; T6, G7), the stub entered by the macro step from `k`: its
`Jcc`, at `i`, is reached with the pc alone moved. -/
def StubStays (R : WRun P mabi) (k : Nat) : Prop :=
  ∀ i sb, k ≤ i → (∃ q, R.T.st i = movePc (R.T.st k) q) → ∀ m, InStubAt P R.T.st i m sb → InLen R.T.len (m + 1) →
    StaysAt P (R.T.st m) (R.T.st (m + 1))

/-! ## The macro steps -/

section Run
variable {R : WRun P mabi} (hRB : R.B = B P R.T.st) (h0 : (R.T.st 0).frames = []) (hz : (R.T.st 0).m.pc = 0)
  (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
  {g : Nat} (T : TableOf P g) (Sh : P.Shared) (hg : g < P.nfun) {k k' : Nat × Nat} {ev : List (semM P mabi).Ev}
  (hop : R.T.hop R.B R.E k ev k') (he : k.2 = R.E k.1) (run : BranchRun P R.T.st k.1) {σs : State World}
  (ahead : Ahead P.runtime P.arch P.prog σs (R.T.st k.1)) (np : (R.T.st k.1).proc.pendingExit = none)
  (keep : ∀ m, InLen R.T.len (m + 1) → StaysAt P (R.T.st m) (R.T.st (m + 1)) →
      KeepsCallers P mabi (R.T.st m) (R.T.st (m + 1)))
include hRB h0 hz thunk T Sh hg hop he run ahead np keep

/-- **At a quiet runtime call.** -/
theorem kept_call (CL : CutLabels P g) {pin : EntryPin} {ci : Usize} {y : WState}
    (ht : TgtPc (P.X g) (P.W g) pin ci (R.T.st k.1) y) {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (hc : (P.W g).C ci y.2.2.1.step.val = some c) (q : StayOp c.op) :
    Kept P mabi σs (R.T.st k.1) ev (R.T.st k'.1) := by
  have hf : (R.T.st k.1).func = g := ht.1.trans (Sh g hg).2.2.2.2.2
  have hopc : P.prog.opAt g c.pos.val = some c.op := by
    unfold MachEv.Prog.opAt
    rw [T.code]
    exact c.atOp
  obtain ⟨cal, hcal, qc, nr⟩ := stay_callee q hopc
  have nres : ¬ CutWhole.ResolverCallee cal := by
    rintro (rfl | rfl | rfl) <;> rcases qc with h | h | h | h | h | h <;> cases h
  obtain ⟨i, -, hk', hev, hin, hsi, -⟩ := call_step hRB h0 hz thunk T Sh CL hg hop he run ht hc hcal nres
  refine kept_one htbl hk' hev hin hsi (.inr ⟨cal, ?_, qc, nr⟩) ahead np keep
  rw [hsi]
  show P.tbl.calleeAt P.prog (R.T.st k.1).func c.pos.val = _
  rw [hf]
  exact hcal

omit Sh in
/-- **At a branch**: a `Jcc` to no cold stub. `view`: `BranchHop.view`. -/
theorem kept_branch (CL : CutLabels P g) (hf : (R.T.st k.1).func = g) {ci : Usize}
    (hs : ci.val < (P.X g).segs.val.length) {j : Nat} {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (hc : (P.W g).C ci j = some c) {cond : beamc_core.mach.Cond} {l : U32} (hj : c.op = .Jcc cond l)
    (hst : mach_verify.segprod.stub_at (P.W g).p0 (P.W g).mf l = ok none) {d : I64}
    (ha : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((R.T.st k.1).m.pc, d) c.entry)
    (view : (MachEv.heapView P.arch P.prog (R.T.st k.1)).Le (MachEv.heapView P.arch P.prog (R.T.st k'.1))) :
    Kept P mabi σs (R.T.st k.1) ev (R.T.st k'.1) ∧ OffAt R k k' := by
  have hopc : P.prog.opAt g c.pos.val = some (.Jcc cond l) := by
    unfold MachEv.Prog.opAt
    rw [T.code, ← hj]
    exact c.atOp
  have off : P.tbl.calleeAt P.prog g c.pos.val = none := by simp [MachEv.AbiTable.calleeAt, hopc]
  obtain ⟨i, -, hk', hev, hin, hsi, -⟩ := op_step hRB h0 hz thunk T CL hop he run hf ha
    (fun l' h => by rw [hj] at h; cases h) (fun f h => by rw [hj] at h; cases h) fun i hki hik hsi out _ pass => by
      have hfi : (R.T.st i).func = g := by rw [hsi]; exact hf
      have hpi : (R.T.st i).m.pc = c.pos.val := by rw [hsi]; rfl
      refine b_after hg hs ((T.inv ci hs).lt hc) hc run hki hfi hpi (fun l' h => by rw [hj] at h; cases h) out pass
        ?_ ?_ ?_
      · rintro sb ⟨cd, l', h, hsb⟩
        unfold opOf at h
        rw [hfi, hpi, hopc] at h
        cases h
        rw [hfi, hst] at hsb
        cases Result.ok_injective hsb
      · rintro ⟨⟨_, h, -⟩, -⟩
        rw [hfi, hpi, off] at h
        cases h
      · rintro ⟨q, cal', l', hpq, -, -, hrh, hop1, -⟩
        obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨imm_c, hcmp1, -⟩, -, -, -⟩ :=
          BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec_tramp hrh
        have hstep := R.T.step i hik
        have hopi : P.prog.opAt (R.T.st i).func (R.T.st i).m.pc = some (.Jcc cond l) := by
          rw [hfi, hpi]; exact hopc
        obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(R.T.st i).func]? = some ops := by
          rw [hfi]; exact ⟨_, T.code⟩
        obtain ⟨b, hcond'⟩ := step_jccDefined hops hopi hstep
        cases b with
        | true =>
          obtain ⟨q_l, hlab, e⟩ := step_jccTaken hops hopi hcond' hstep
          have : opOf P (R.T.st (i + 1)) = some (.Label l) := by
            rw [e]; simp only [opOf, MachEv.Prog.opAt, hops, Option.bind_eq_bind, Option.bind_some]; exact hlab
          rw [hop1] at this; cases this
        | false =>
          have e := (BeamcProofs.RouteB.E2.step_jccNot hopi hcond' hstep).2
          have hfn1 : (R.T.st (i + 1)).func = g := by rw [e]; exact hfi
          have hpc1 : (R.T.st (i + 1)).m.pc = (R.T.st i).m.pc + 1 := by rw [e]; rfl
          have hq5 : (R.T.st i).m.pc = q.val + 5 := by omega
          rw [hfn1] at hcmp1
          have : P.prog.opAt (R.T.st i).func (q.val + 5) = some (.CmpRI (P.W g).p0.ri.cret imm_c) := by
            rw [hfi]; simp [MachEv.Prog.opAt, T.code]; exact hcmp1
          rw [← hq5, hopi] at this; cases this
  exact kept_off htbl (op := .Jcc cond l) hk' hev hin hsi (by rw [hf]; exact hopc) (by rw [hf]; exact off) nofun nofun
    id nofun view ahead np keep

omit Sh in
/-- `kept_silent` where the boundary is at the op itself. -/
theorem kept_here (hP : ProducerOf P) (F : FnFacts P g) (E0 : EntryLabel P g) (hf : (R.T.st k.1).func = g)
    {ci : Usize} (hs : ci.val < (P.X g).segs.val.length) {j : Nat} {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (hc : (P.W g).C ci j = some c) (hpc : (R.T.st k.1).m.pc = c.pos.val) (hx : ∃ f, c.op = .FrameExit f)
    (nl : ∀ l, c.op ≠ .Label l) (nj : ∀ cond l, c.op ≠ .Jcc cond l)
    (off : P.tbl.calleeAt P.prog g c.pos.val = none) (nc : ∀ f n, c.op ≠ .CallFunc f n)
    (ni : ∀ r n, c.op ≠ .CallInd r n) (ne : ¬ EndOp c.op) (nt : c.op ≠ .Trap)
    (view : (MachEv.heapView P.arch P.prog (R.T.st k.1)).Le (MachEv.heapView P.arch P.prog (R.T.st k'.1))) :
    Kept P mabi σs (R.T.st k.1) ev (R.T.st k'.1) ∧ OffAt R k k' := by
  have ha : AbsorbLJ (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((R.T.st k.1).m.pc, c.sp) c.entry := by
    rw [hpc]
    exact .refl _
  have hopc : P.prog.opAt g c.pos.val = some c.op := by
    unfold MachEv.Prog.opAt
    rw [T.code]
    exact c.atOp
  obtain ⟨k, e⟩ := k
  obtain ⟨k', e'⟩ := k'
  rcases hop with ⟨h, -⟩ | ⟨-, h2, hlt, hB, nB, hlen, hev⟩
  · exact absurd he (Nat.ne_of_lt h)
  obtain rfl : e' = 0 := h2
  have hlt : k < k' := hlt
  have hin : InLen R.T.len k' := fun n h => by
    have := hlen (k' - 1) (by show k' - 1 < k'; omega) n h
    omega
  rw [hRB] at hB nB
  have nhj : ∀ m, k ≤ m → m < k' → R.T.st m = movePc (R.T.st k) c.pos.val → ¬ HandlerJump P (R.T.st (m + 1)) := by
    rintro m - hm hsm ⟨q, cal', l', hpq, -, -, hrh, -, -⟩
    obtain ⟨f, hfx⟩ := hx
    have hfm : (R.T.st m).func = g := by rw [hsm]; exact hf
    have hpm : (R.T.st m).m.pc = c.pos.val := by rw [hsm]; rfl
    have hopm : P.prog.opAt (R.T.st m).func (R.T.st m).m.pc = some (.FrameExit f) := by
      rw [hfm, hpm, hopc, hfx]
    have hstep : MachEvStep P.arch mabi P.prog P.tbl P.runtime (R.T.st m) (R.T.ev m) (R.T.st (m + 1)) :=
      R.T.step m (hin.le hm)
    have hpc_of : ∀ {s s' : MachEv.State World} {evm : Trace},
        MachEvStep P.arch mabi P.prog P.tbl P.runtime s evm s' →
        P.prog.opAt s.func s.m.pc = some (.FrameExit f) →
        s'.func = s.func ∧ s'.m.pc = s.m.pc + 1 := by
      intro s s' evm hs hop'
      cases hs with
      | localOp _ hf' hm' _ => simp [MachEv.Prog.opAt, hf'] at hop'; cases hm' <;> simp_all
      | rtCall _ hc' _ _ => simp [MachEv.AbiTable.calleeAt, hop'] at hc'
      | frameNop _ _ _ => exact ⟨rfl, rfl⟩
      | frameExit _ _ _ post => exact ⟨rfl, post.2.2.2.2.2.1⟩
      | _ => all_goals (try rw [hop'] at *; simp_all)
    obtain ⟨hfn1, hpc1⟩ := hpc_of hstep hopm
    obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨imm_c, hcmp1, -⟩, -, -, -⟩ :=
      BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec_tramp hrh
    rw [hfn1, hfm] at hcmp1
    have hq5 : c.pos.val = q.val + 5 := by omega
    rw [hfm, hpm, hq5] at hopm
    simp only [MachEv.Prog.opAt, T.code, Option.bind_eq_bind, Option.bind_some, hcmp1] at hopm
    cases hopm
  obtain ⟨n, -, no, b1, hsi, pass⟩ := SilentRun.silent_run_at (τ := trajOf R) h0 hz thunk T hP F E0 hg hlt hin hB
    run hf
    hs hc ha nl nj off nhj
  obtain rfl : k' = k + n + 1 := by
    rcases Nat.lt_trichotomy k' (k + n + 1) with h | h | h
    · exact absurd hB (no k' hlt (by omega))
    · exact h
    · exact absurd b1 (nB _ (by show k < k + n + 1; omega) h)
  refine kept_off htbl (i := k + n) rfl ?_ hin hsi (by rw [hf]; exact hopc) (by rw [hf]; exact off) nc ni ne nt
    view ahead np keep
  have hev : ev = R.T.evs k (k + n + 1 - k) := hev
  rw [hev, show k + n + 1 - k = n + 1 by omega]
  exact evs_last R.T n k fun m h1 h2 =>
    silent_off (R.T.step m (hlen m (by show m < k + n + 1; omega))) (pass m h1 h2).call

omit Sh in
/-- **At a silent step**, a return's `FrameExit` too: an op at no runtime call, reached over absorbed ops (a folded
check among them). `view`: `Hop.prem`. -/
theorem kept_silent (hP : ProducerOf P) (F : FnFacts P g) (E0 : EntryLabel P g) (hf : (R.T.st k.1).func = g)
    {ci : Usize} (hs : ci.val < (P.X g).segs.val.length) {j : Nat} {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (hc : (P.W g).C ci j = some c) {d : I64}
    (ha : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((R.T.st k.1).m.pc, d) c.entry)
    (nl : ∀ l, c.op ≠ .Label l) (nj : ∀ cond l, c.op ≠ .Jcc cond l)
    (off : P.tbl.calleeAt P.prog g c.pos.val = none) (nc : ∀ f n, c.op ≠ .CallFunc f n)
    (ni : ∀ r n, c.op ≠ .CallInd r n) (ne : ¬ EndOp c.op) (nt : c.op ≠ .Trap)
    (view : (MachEv.heapView P.arch P.prog (R.T.st k.1)).Le (MachEv.heapView P.arch P.prog (R.T.st k'.1))) :
    Kept P mabi σs (R.T.st k.1) ev (R.T.st k'.1) ∧ OffAt R k k' := by
  have hopc : P.prog.opAt g c.pos.val = some c.op := by
    unfold MachEv.Prog.opAt
    rw [T.code]
    exact c.atOp
  have far : ¬ InRes P R.T.st k.1 → Kept P mabi σs (R.T.st k.1) ev (R.T.st k'.1) ∧ OffAt R k k' := by
    intro out
    obtain ⟨k0, e0⟩ := k
    obtain ⟨k1, e1⟩ := k'
    rcases hop with ⟨h, -⟩ | ⟨-, h2, hlt, hB, nB, hlen, hev⟩
    · exact absurd he (Nat.ne_of_lt h)
    obtain rfl : e1 = 0 := h2
    have hlt : k0 < k1 := hlt
    have hin : InLen R.T.len k1 := fun n h => by
      have := hlen (k1 - 1) (by show k1 - 1 < k1; omega) n h
      omega
    rw [hRB] at hB nB
    obtain ⟨i, hki, hik, hsi, out', pass⟩ :=
      to_call_out (τ := trajOf R) h0 hz thunk T (cutLabels_of F E0) hlt hin hB run hf ha nl out
    have hsi : R.T.st i = movePc (R.T.st k0) c.pos.val := hsi
    have hfi : (R.T.st i).func = g := by rw [hsi]; exact hf
    have hpi : (R.T.st i).m.pc = c.pos.val := by rw [hsi]; rfl
    have nst : ¬ InStub P R.T.st i := by
      rintro ⟨i0, sb, hi0, hat, nobk⟩
      rcases Nat.lt_or_ge i0 k0 with h | h
      · exact run.stub ⟨i0, sb, h, hat, fun m a b => nobk m a (by omega)⟩
      · exact onGoto_noStub (pass i0 h hi0).goto sb hat
    have hnstub : ∀ sb, ¬ AtStub P (R.T.st i) sb := fun sb hat => nst ⟨i, sb, Nat.le_refl i, hat, fun _ a b => by omega⟩
    have hnres : ¬ AtResolver P (R.T.st i) := by
      rintro ⟨⟨_, h, -⟩, -⟩
      rw [hfi, hpi, off] at h
      cases h
    have hns_i : ∀ sb, ¬ AtStub P (R.T.st i) sb := by
      rintro sb ⟨cd, l, h, -⟩
      unfold opOf at h
      rw [hfi, hpi, hopc] at h
      exact nj _ _ (Option.some.inj h)
    have h_ev_i : R.T.evs k0 (i + 1 - k0) = R.T.ev i := by
      obtain ⟨n, rfl⟩ : ∃ n, i = k0 + n := ⟨i - k0, by omega⟩
      rw [show k0 + n + 1 - k0 = n + 1 by omega]
      exact evs_last R.T n k0 fun m h1 h2 =>
        silent_off (R.T.step m (hlen m (by show m < k0 + n + 1; omega))) (pass m h1 h2).call
    by_cases hB1 : B P R.T.st (i + 1)
    · obtain rfl : k1 = i + 1 := by
        rcases Nat.lt_or_ge (i + 1) k1 with h | h
        · exact absurd hB1 (nB _ (by show k0 < i + 1; omega) h)
        · omega
      exact kept_off htbl (op := c.op) rfl (by rw [hev, h_ev_i]) hin hsi (by rw [hf]; exact hopc) (by rw [hf]; exact off)
        nc ni ne nt view ahead np keep
    · have hhj : HandlerJump P (R.T.st (i + 1)) := by
        by_contra hnhj
        exact hB1 (b_after hg hs ((T.inv ci hs).lt hc) hc run hki hfi hpi nl out' pass hns_i hnres hnhj)
      have hlt' : i + 1 < k1 := by
        rcases Nat.lt_or_ge (i + 1) k1 with h | h
        · exact h
        · have : i + 1 = k1 := by omega
          exact absurd (this ▸ hB) hB1
      have hB2 : B P R.T.st (i + 2) := MacroBounds.b_of_handler hhj
      obtain rfl : k1 = i + 2 := by
        rcases Nat.lt_or_ge (i + 2) k1 with h | h
        · exact absurd hB2 (nB _ (by show k0 < i + 2; omega) h)
        · omega
      obtain ⟨q_h, cal_h, l_h, -, -, -, -, hop1, hcond1⟩ := hhj
      obtain ⟨ops_h, hops_h⟩ : ∃ ops, P.prog.funcs[(R.T.st (i + 1)).func]? = some ops := by
        cases hf' : P.prog.funcs[(R.T.st (i + 1)).func]? with
        | some ops => exact ⟨ops, rfl⟩
        | none => simp [opOf, MachEv.Prog.opAt, hf'] at hop1
      obtain ⟨q_l, -, e_jcc⟩ := BranchHopOf.step_jccTaken hops_h hop1 hcond1 (R.T.step (i + 1) hin)
      have hop_i : P.prog.opAt (R.T.st i).func (R.T.st i).m.pc = some c.op := by rw [hsi, hf]; exact hopc
      have off_i : P.tbl.calleeAt P.prog (R.T.st i).func (R.T.st i).m.pc = none := by rw [hsi, hf]; exact off
      have off_i1 : P.tbl.calleeAt P.prog (R.T.st (i + 1)).func (R.T.st (i + 1)).m.pc = none := by
        simp [MachEv.AbiTable.calleeAt, show P.prog.opAt (R.T.st (i + 1)).func (R.T.st (i + 1)).m.pc = some (.Jcc .Eq l_h) from hop1]
      have hview_eq : MachEv.heapView P.arch P.prog (R.T.st (i + 2)) = MachEv.heapView P.arch P.prog (R.T.st (i + 1)) := by
        rw [e_jcc]; rfl
      have hview_i : (MachEv.heapView P.arch P.prog (R.T.st i)).Le (MachEv.heapView P.arch P.prog (R.T.st (i + 1))) := by
        rw [← hview_eq, hsi]; exact view
      obtain ⟨f_i, o_i⟩ := still_step (R.T.step i (hin.le (by omega))) off_i hop_i nc ni ne nt
      have st1 : StaysAt P (R.T.st i) (R.T.st (i + 1)) := .inl ⟨off_i, f_i, o_i, hview_i⟩
      have st2 : StaysAt P (R.T.st (i + 1)) (R.T.st (i + 2)) :=
        .inl ⟨off_i1, by rw [e_jcc], by rw [e_jcc], by rw [hview_eq]; exact viewLe_refl _⟩
      have k1' : Kept P mabi σs (R.T.st i) (R.T.ev i) (R.T.st (i + 1)) :=
        kept_step htbl (R.T.step i (hin.le (by omega))) st1 (ahead_move hsi ahead) (by rw [hsi]; exact np)
          (keep i (hin.le (by omega)) st1)
      have k2' : Kept P mabi σs (R.T.st (i + 1)) (R.T.ev (i + 1)) (R.T.st (i + 2)) :=
        kept_step htbl (R.T.step (i + 1) hin) st2 k1'.ahead k1'.alive (keep (i + 1) hin st2)
      have kt := k1'.trans k2'
      have hev2 : ev = R.T.ev i ++ R.T.ev (i + 1) := by
        rw [hev, show i + 2 - k0 = (i + 1 - k0) + 1 by omega]
        unfold BeamcProofs.Top.Traj.evs
        rw [List.flatMap_append]
        change R.T.evs k0 (i + 1 - k0) ++ _ = _
        rw [h_ev_i]
        simp [show k0 + (i + 1 - k0) = i + 1 by omega]
      refine ⟨?_, .inr ⟨i, c.pos.val, rfl, hin, hsi, off_i, st1, off_i1, st2⟩⟩
      rw [hev2]
      exact ⟨kt.quiet, kt.ahead, kt.alive, kt.frames.trans (by rw [hsi]), kt.outcome.trans (by rw [hsi]),
        keeps_move hsi kt.callers⟩
  by_cases hx : ∃ f, c.op = .FrameExit f
  swap
  · exact far (run.out hf T.code ha fun f h => hx ⟨f, h⟩)
  have a' := ha
  generalize hy : c.entry = y at a'
  generalize hz' : ((R.T.st k.1).m.pc, d) = z at a'
  cases a' with
  | refl =>
    have hpc : (R.T.st k.1).m.pc = c.pos.val := by
      rw [← hy] at hz'
      exact congrArg Prod.fst hz'
    exact kept_here htbl hRB h0 hz thunk T hg hop he run ahead np keep hP F E0 hf hs hc hpc hx nl nj off nc ni ne nt view
  | goto c' hx' hr _ _ _ _ =>
    subst hx'
    refine far (run.res c'.op ?_ (goto_notExit c' hr))
    have e : (R.T.st k.1).m.pc = c'.pos.val := congrArg Prod.fst hz'
    unfold opOf MachEv.Prog.opAt
    rw [hf, T.code, e]
    exact c'.atOp

omit h0 hz thunk T Sh hg run in
/-- **At a tail resolver's `Float`**: the macro step is the call's `FrameExit` (`TailCut.tail_exit`; `bnd` as there).
`view`: `Hop.prem`. -/
theorem kept_tail (F : FnFacts P g) (hf : (R.T.st k.1).func = g) {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    {d : I64} {y : WState} (h : TailAt (P.W g) c (R.T.st k.1) d y)
    (fl : y.2.2.1.step.val = c.pB.steps.val.length + 1)
    (bnd : (R.T.st k.1).m.pc = c.pos.val + 3 → B P R.T.st (k.1 + 1))
    (view : (MachEv.heapView P.arch P.prog (R.T.st k.1)).Le (MachEv.heapView P.arch P.prog (R.T.st k'.1))) :
    Kept P mabi σs (R.T.st k.1) ev (R.T.st k'.1) ∧ OffAt R k k' := by
  obtain ⟨k, e⟩ := k
  obtain ⟨k', e'⟩ := k'
  rcases hop with ⟨h, -⟩ | ⟨-, h2, hlt, -, nB, hlen, hev⟩
  · exact absurd he (Nat.ne_of_lt h)
  obtain rfl : e' = 0 := h2
  have hlt : k < k' := hlt
  have hin : InLen R.T.len k' := fun n h => by
    have := hlen (k' - 1) (by show k' - 1 < k'; omega) n h
    omega
  rw [hRB] at nB
  obtain ⟨rfl, -, -⟩ := TailCut.tail_exit (τ := trajOf R) F hlt hin nB hf h fl bnd
  obtain ⟨⟨-, -, _, n, -, -, o3, -⟩, pos⟩ := h
  have hpc : (R.T.st k).m.pc = c.pos.val + 3 := by
    rcases pos with ⟨-, h, -⟩ | ⟨h, -⟩
    · exact h
    · omega
  have hopc : P.prog.opAt (R.T.st k).func (R.T.st k).m.pc = some (.FrameExit n) := by
    unfold MachEv.Prog.opAt
    rw [hf, F.code, hpc]
    exact o3
  have hev : ev = R.T.evs k (k + 1 - k) := hev
  refine kept_off htbl (i := k) (q := (R.T.st k).m.pc) rfl ?_ hin rfl hopc (by simp [MachEv.AbiTable.calleeAt, hopc])
    nofun nofun id nofun view ahead np keep
  rw [hev, show k + 1 - k = 0 + 1 by omega]
  exact evs_last R.T 0 k fun m h1 h2 => by omega

omit Sh hg in
/-- **At a cold stub's `Jcc`**: the machine runs the stub up to where it jumps back. `stub`: each step inside it stays
(named premise; T6). -/
theorem kept_stub (CL : CutLabels P g) (hf : (R.T.st k.1).func = g) {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    {cond : beamc_core.mach.Cond} {l : U32} (hj : c.op = .Jcc cond l) {sb : mach_verify.segprod.Stub}
    (hst : mach_verify.segprod.stub_at (P.W g).p0 (P.W g).mf l = ok (some sb)) {d : I64}
    (ha : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((R.T.st k.1).m.pc, d) c.entry)
    (stub : StubStays R k.1) :
    Kept P mabi σs (R.T.st k.1) ev (R.T.st k'.1) := by
  have hopc : P.prog.opAt g c.pos.val = some (.Jcc cond l) := by
    unfold MachEv.Prog.opAt
    rw [T.code, ← hj]
    exact c.atOp
  obtain ⟨k, e⟩ := k
  obtain ⟨k', e'⟩ := k'
  rcases hop with ⟨h, -⟩ | ⟨-, h2, hlt, hB, nB, hlen, hev⟩
  · exact absurd he (Nat.ne_of_lt h)
  have hlt : k < k' := hlt
  have hin : InLen R.T.len k' := fun n h => by
    have := hlen (k' - 1) (by show k' - 1 < k'; omega) n h
    omega
  rw [hRB] at hB nB
  obtain ⟨i, hki, hik, hsi, -, pass⟩ := to_call (τ := trajOf R) h0 hz thunk T CL hlt hin hB run hf ha
    (fun l' h => by rw [hj] at h; cases h) (fun f h => by rw [hj] at h; cases h)
  have hsi : R.T.st i = movePc (R.T.st k) c.pos.val := hsi
  have hki : k ≤ i := hki
  have hik : i < k' := hik
  have hfi : (R.T.st i).func = g := by rw [hsi]; exact hf
  have hopi : P.prog.opAt (R.T.st i).func (R.T.st i).m.pc = some (.Jcc cond l) := by rw [hsi]; exact hf ▸ hopc
  have hat : AtStub P (R.T.st i) sb := ⟨cond, l, hopi, by rw [hfi]; exact hst⟩
  -- the stub's label is a boundary, so the run is inside the stub up to `k'`
  have inside : ∀ m, i < m → m < k' → ¬ AtBack P (R.T.st m) sb := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro h1 h2 hb
      exact nB m (by show k < m; omega) h2 (.inr (.inl ⟨i, sb, h1, hat, hb, fun m' a b => ih m' b a (by omega)⟩))
  have steps : ∀ m, i ≤ m → m < i + (k' - i) →
      InLen R.T.len (m + 1) ∧ StaysAt P (R.T.st m) (R.T.st (m + 1)) := by
    intro m a b
    have hm : InLen R.T.len (m + 1) := hin.le (by omega)
    refine ⟨hm, ?_⟩
    rcases Nat.lt_or_eq_of_le a with h | rfl
    · exact stub i sb hki ⟨_, hsi⟩ m ⟨h, hat, fun m' x y => inside m' x (by omega)⟩ hm
    · have off : P.tbl.calleeAt P.prog (R.T.st i).func (R.T.st i).m.pc = none := by
        simp [MachEv.AbiTable.calleeAt, hopi]
      obtain ⟨f1, f2⟩ := still_step (R.T.step i hm) off hopi nofun nofun id nofun
      refine .inl ⟨off, f1, f2, ?_⟩
      have hstep : MachEvStep P.arch mabi P.prog P.tbl P.runtime (R.T.st i) (R.T.ev i) (R.T.st (i + 1)) := R.T.step i hm
      have hfni : P.prog.funcs[(R.T.st i).func]? = some (P.W g).mf.ops.val := by rw [hfi]; exact T.code
      obtain ⟨b1, hcd⟩ := step_jccDefined hfni hopi hstep
      cases b1 with
      | false =>
        obtain ⟨-, e⟩ := BeamcProofs.RouteB.E2.step_jccNot hopi hcd hstep
        rw [e]
        exact viewLe_refl _
      | true =>
        obtain ⟨q, -, e⟩ := step_jccTaken hfni hopi hcd hstep
        rw [e]
        exact viewLe_refl _
  have h := kept_run htbl R.T (k' - i) i steps (ahead_move hsi ahead) (by rw [hsi]; exact np) keep
  rw [show i + (k' - i) = k' by omega] at h
  have hevs : ev = R.T.evs i (k' - i) := by
    have hev : ev = R.T.evs k (k' - k) := hev
    rw [hev, show k' - k = (i - k) + (k' - i) by omega]
    have := evs_skip R.T (i - k) k (k' - i) fun m a b =>
      silent_off (R.T.step m (hlen m (by show m < k'; omega))) (pass m a (by omega)).call
    rw [this, show k + (i - k) = i by omega]
  rw [hevs]
  exact ⟨h.quiet, h.ahead, h.alive, h.frames.trans (by rw [hsi]), h.outcome.trans (by rw [hsi]),
    keeps_move hsi h.callers⟩

/-- **At a `Gc` event** (`StayTgt.gc`'s steps), at a runtime call or a cold stub. -/
theorem kept_event (CL : CutLabels P g) {pin : EntryPin} {ci : Usize} {y y' : WState}
    (hs : ci.val < (P.X g).segs.val.length) (ht : TgtPc (P.X g) (P.W g) pin ci (R.T.st k.1) y) {a : SymStep}
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (S : StepTo (P.W g) ci (P.X g).segs.val[ci.val] y y' a c)
    (sf : BeamcProofs.CertCheck.BarStepOnce.SegFwd (P.X g).segs.val[ci.val]) (hk : GcKind a.kind)
    (stub : StubStays R k.1) :
    Kept P mabi σs (R.T.st k.1) ev (R.T.st k'.1) := by
  have I := T.inv ci hs
  rcases quiet_op S I (T.noErr ci hs) hk with q | ⟨cond, l, hj⟩
  · exact kept_call htbl hRB h0 hz thunk T Sh hg hop he run ahead np keep CL ht S.call q
  obtain ⟨sb, hst, -⟩ := EventTgt.jcc_event S I sf hj
  have hst0 : mach_verify.segprod.stub_at (P.W g).p0 (P.W g).mf l = ok (some sb) :=
    (stub_at_congr (I.ok _ _ S.call).pb.2 l).symm.trans hst
  obtain ⟨d, ha⟩ : ∃ d,
      Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((R.T.st k.1).m.pc, d) c.entry := by
    obtain ⟨-, _, c0, d, -, -, hc0, hpos, -⟩ := id ht
    rw [S.call] at hc0
    cases hc0
    rcases hpos with ⟨h, -⟩ | ⟨⟨-, h, -⟩, -⟩ | ⟨hE | hCl, -⟩
    · exact ⟨d, h⟩
    · exact (h.ne_jcc _ _ hj).elim
    · -- the walk is at the event's step, no `End`
      exfalso
      obtain ⟨hr, -, b1, hb1, hk1⟩ := hE
      rcases kind_cases S I with ⟨_, _, h1, -⟩ | ⟨b, -, hb, h2⟩
      · cases hr.symm.trans h1
      · rw [hb1] at hb
        cases hb
        rw [hk1] at h2
        rcases hk with ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ <;> rw [h] at h2 <;> cases h2
    · -- the walk is at the event's step, no `Float`
      exfalso
      obtain ⟨hr, -, -, b1, -, hb1, hk1, -⟩ := hCl
      rcases kind_cases S I with ⟨_, _, h1, -⟩ | ⟨b, -, hb, h2⟩
      · cases hr.symm.trans h1
      · rw [hb1] at hb
        cases hb
        rw [hk1] at h2
        rcases hk with ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ <;> rw [h] at h2 <;> cases h2
  exact kept_stub htbl hRB h0 hz thunk T hop he run ahead np keep CL (ht.1.trans (Sh g hg).2.2.2.2.2) hj hst0 ha stub

end Run
end Table

end BeamcProofs.RouteB.Checker.AheadStay
