import BeamcProofs.CertCheck.AccGrow
import BeamcProofs.RouteB.Checker.ArmPath
import BeamcProofs.RouteB.Checker.CallClause
import BeamcProofs.RouteB.Checker.EnterArm
import BeamcProofs.RouteB.Checker.LeftClause
import BeamcProofs.RouteB.Checker.PlainStay
import BeamcProofs.RouteB.Checker.RaiseClause
import BeamcProofs.RouteB.Checker.RaisingRun
import BeamcProofs.RouteB.Checker.ResumeExc
import BeamcProofs.RouteB.Checker.RtcallClause
import BeamcProofs.RouteB.Checker.RunBounds
import BeamcProofs.RouteB.Checker.UnwindStack
import BeamcProofs.RouteB.E2.CsrSlots

/-!
# `StepW`, `StepL` and `UnwStep`, assembled (WHOLE-STEP; LV)

The three step premises of `CutWhole.cutPremises_of_trace` at `StackR`, from the clause of each kind of step:

* `.plain`: `PlainStay.plain_stay`, `EdgeArm.plain_edge`; waiting at a tail BIF, `LeftArm.plain_left`;
* `.call`: `CallClause.call_clause`; `.tail`: `TailClause.tail_clause`;
* `.ret`: `RetClause.ret_clause`, `LeftClause.left_clause`;
* `.raise`: `RaiseClause.raise_step`; `.rtcall`: `RtcallClause.rtcall_clause`;

and the propagation code's steps, `CutUnwind.unwStep_of` with `UnwindStack.unw_stay`.

What the clauses ask is in three parts, each field with the clause it goes to:

* `FnStat`, `ProgStat`: of the program and its accepted certificates, no run in them;
* `RunStat`: of the run as a whole;
* `ExitFacts`, `StepFacts`: of one step, asked only where the invariant and the stack relation hold, and
  each of its fields only at the kinds of step that use it. They are facts of the path the step follows, so the
  premise `at_` is asked of a listed path on the machine's arm only (`OnArm`), which `ArmPath.arm_path` finds; at a
  branch the other arm's path extends the same position and they do not hold of it.

The fields are the open sub-items of WHOLE-STEP; the row in `RULES.md` names the owner and the source of each.
-/

namespace BeamcProofs.RouteB.Checker.WholeStep

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CallMove
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.AheadStay (KeepsCallers SlotsStay StaysAt StubStays)
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CallClause (AtDirect CallAbi CallHere)
open BeamcProofs.RouteB.Checker.CallResume (TgtRuns)
open BeamcProofs.RouteB.Checker.CalleeRun (RunSite)
open BeamcProofs.RouteB.Checker.CutBoot
open BeamcProofs.RouteB.Checker.CutCompose (low)
open BeamcProofs.RouteB.Checker.CutUnwind
open BeamcProofs.RouteB.Checker.CutUnwindEntry
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EdgeArm (EdgeStat)
open BeamcProofs.RouteB.Checker.EmptyCall (SegsOk)
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.EnterArm (Enterable XEntryAbi)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow (ProducerOf)
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.RaiseClause (RaiseAt RaiseSite)
open BeamcProofs.RouteB.Checker.RetClause (RetAbi)
open BeamcProofs.RouteB.Checker.CallResume (NotArith)
open BeamcProofs.RouteB.Checker.RtcallClause (ArithOut RtAt RtOut)
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.StubBounds (StubLike)
open BeamcProofs.RouteB.Checker.TailClause (Callees TailAbi)
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.RouteB.Checker.WalkReach (AbsorbedAt)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.Ext (ResVia Quiet AtBarrier ProcKeep)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}

/-! ## The program -/

/-- **One function `g`, its producer's calls and its accepted certificate.** -/
structure FnStat (P : WProg World) (mabi : MachEv.Abi) (sigs : Sigs) (g : Nat) : Prop where
  table : TableOf P g
  segs : SegsOk P g
  fwd : ∀ (ci : Usize) (hs : ci.val < (P.X g).segs.val.length), SegFwd (P.X g).segs.val[ci.val]
  entry : EntryLabel P g
  edge : EdgeStat (P.X g) sigs
  call : CallStat (P.X g)
  callees : Callees P mabi sigs g
  room : (P.W g).arF.overflow = false
  args : ∀ ci n (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms), (P.W g).C ci n = some cl →
    cl.pB.ri.args.val.map (·.val) = P.arch.cArgs
  rets : ∀ ci n (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms), (P.W g).C ci n = some cl →
    ∃ r, cl.pB.ri.rets.val[0]? = some r ∧ r.val = P.arch.retReg ∧ r ≠ cl.pB.ri.ctx ∧ r ≠ cl.pB.ri.sp
  /-- SP and the context register are the machine's. -/
  ri : (P.W g).p0.ri.sp.val = P.arch.spReg ∧ (P.W g).p0.ri.ctx.val = P.arch.ctxReg
  tie : ∀ (f np nr : U32) rs, (P.W g).sigs.val[f.val]? = some (np, nr) → sigs.rets f = some rs → nr.val = rs.length
  mabi : (P.X g).mabi = mabi
  /-- Every sibling arm of a listed path is listed (rule 4). -/
  good : ∀ ci, ci < (P.X g).segs.val.length → BeamcProofs.CertCheck.TgtCover.CutGood (P.X g).segs (P.X g).cert.cut ci
  /-- The checker starts from the producer's last arena. -/
  arP : (P.X g).arP = (P.W g).arF
  /-- Every contract's locations are sorted. -/
  sorted : ∀ (c : Nat) (ct : BeamcCore.Opt.certfmt.ContractExt), (P.X g).cert.contracts.val[c]? = some ct →
    certcheck_mach.path_check.locs_sorted ct = ok true
  /-- The checker's stack window lies in the machine's (ENTRY-STACK-WINDOW). -/
  window : 0 ≤ (P.X g).abi.stack_lo.val ∧ (P.X g).abi.stack_hi.val ≤ P.arch.raPush
  /-- The checker's save slots are the machine's (CHECKMACH-CSR-SLOTS). -/
  slots : (P.X g).abi.csr_slots.val.map (fun q => (q.1.val, q.2.val)) =
    BeamcProofs.RouteB.E2.CsrSlots.slotsSpec P.arch.csrs (P.prog.savedCsrMask g)
  /-- Every cut has a segment. -/
  cuts : (P.X g).cert.cut.cuts.val.length ≤ (P.X g).segs.val.length

/-- The producer's nodes are in every arena of the target walk. -/
theorem FnStat.grow {sigs : Sigs} {g : Nat} (F : FnStat P mabi sigs g) (i : Nat) :
    ∀ pi ci ar0 w0 y psT lits, Accepted (P.X g) pi ci ar0 w0 → TgtAt (P.X g) pi ci ar0 w0 i y psT lits →
      (P.W g).arF.nodes.val <+: y.1.nodes.val := by
  intro _ _ _ _ _ _ _ hA ht
  have h := grow_of_accepted CutStepGlue.gcGrows hA ht
  rw [F.arP] at h
  exact h

/-- **The program, its ABI table and its runtime.** -/
structure ProgStat (P : WProg World) (mabi : MachEv.Abi) (row : MachEv.AbiRow) (sigs : Sigs) : Prop where
  facts : ∀ g, g < P.nfun → FnFacts P g
  fn : ∀ g, g < P.nfun → FnStat P mabi sigs g
  shared : P.Shared
  trace : P.TraceOk
  unw : P.unw = unwW P mabi
  arch : UnwArch P.arch P.prog
  prod : ProducerOf P
  keep : RowKeepsNoExit P.arch mabi P.prog P.runtime P.tbl
  exc : ∀ {cl cls}, BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionClass cl = some cls →
    mabi.excClassOf (BitVec.ofNat 64 cl.val) = some cls
  exc0 : mabi.excClassOf 0 = none
  thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked
  /-- Only the packed resolver's id has its row. -/
  uniq : ∀ f : U32, P.tbl.thunkOf f.val = some .applyMfaPacked → mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f
  tbl : ∃ thunkOf unpack exportOf, P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf
  ret : RetAbi P row
  tail : TailAbi P mabi
  call : CallAbi P mabi
  xret : P.prog.funcAt P.prog.xret = none
  /-- Every function of the image has an accepted certificate. -/
  all : ∀ g ops, P.prog.funcs[g]? = some ops → g < P.nfun
  lp : ∀ g, g < P.nfun → LP (P.W g).mf (P.W g).p0.label_pos
  below : ∀ g, g < P.nfun → LabelsBelow (P.W g).mf
  /-- Every function may be entered by its x-entry. -/
  enter : ∀ f, f < P.nfun → Enterable P mabi sigs f
  xabi : XEntryAbi P mabi
  /-- Every compiled function returns one term. -/
  rets : ∀ g, g < P.nfun → (P.X g).f.ret_types.val = [.Term]
  /-- `traceRepr` always holds of `.nil` (`abiReal`: `st = .nil`). -/
  traceNil : ∀ hv w tr, mabi.traceRepr hv w tr .nil

/-! ## The run -/

/-- **The memory of a state of the run**: the heap register's bounds and the regions apart (`Separated`), the off-heap
words apart and in memory, and the heap register a multiple of 8. -/
structure MemHere (arch : MachEv.Arch) (mabi : MachEv.Abi) (prog : MachEv.Prog) (s : MachEv.State World) : Prop where
  sep : MachEv.Separated arch mabi s
  osep : MachEv.OffSeparated mabi prog s
  omem : MachEv.OffInMem prog s
  al8 : (s.m.regs arch.heapReg).toNat % 8 = 0

/-- **The run**: its boundaries, cut points and empty steps are `MacroBounds`' and `EmptySteps`', and it starts in an
empty stack at op 0. `stub`: a cold stub's ops (T6). -/
structure RunStat (R : WRun P mabi) : Prop where
  B : R.B = B P R.T.st
  Cut : R.Cut = CutAt P R.T.st
  E : R.E = E P R.T.st R.T.len
  U : R.U = Raising P R.T.st
  frames : (R.T.st 0).frames = []
  pc : (R.T.st 0).m.pc = 0
  abs : ∀ g, g < P.nfun → ∀ i, InLen R.T.len (i + 1) → ¬ MacroBounds.B P R.T.st (i + 1) → AbsorbedAt P R.T.st g i
  stub : ∀ m, InLen R.T.len m → InStub P R.T.st m → ∃ op, opOf P (R.T.st m) = some op ∧ StubLike op
  mem : ∀ m, InLen R.T.len m → MemHere P.arch mabi P.prog (R.T.st m)
  /-- A packed resolver that returned gave `beamc_xret` (`ResolverOk.xret`). -/
  xret : ∀ i, InLen R.T.len (i + 1) → Resolved P R.T.st i → AtPacked P (R.T.st i) →
    (R.T.st (i + 1)).m.regs P.arch.retReg = P.prog.xret
  /-- A step that stays keeps the pending callers. -/
  keep : ∀ m, InLen R.T.len (m + 1) → StaysAt P (R.T.st m) (R.T.st (m + 1)) →
    KeepsCallers P mabi (R.T.st m) (R.T.st (m + 1))
  /-- One that is no collection's leaves their slot roots as they are. -/
  slots : SlotsStay R
  /-- The prophecy `cm` is right at a slot a step of a traversal opens (`RunProph.slotOpens_run`). -/
  opens : ∀ {g k0 i : Nat} {k' : Nat × Nat}, R.ATrav k0 (i + 1) k' → ∀ (c : Nat) (π' : Nat → Nat),
    SlotOpens (P.X g) c (P.cm g k0) π' i (R.T.st k'.1)

/-- **A traversal's position is in no cold stub** (`RunBounds`). -/
theorem RunStat.noStub {row : MachEv.AbiRow} {sigs : Sigs} (S : ProgStat P mabi row sigs) (r : RunStat R)
    {g c k0 i : Nat} {k k' : Nat × Nat} {ev : List (semM P mabi).Ev} (trav : R.Trav g c k0 i k)
    (hop : R.T.hop R.B R.E k ev k') : ¬ InStub P R.T.st k.1 :=
  RunBounds.trav_noStub S.prod r.B r.U r.stub trav (WTrace.hop_in hop).1

/-- **What a macro step asks of the boundary `k` it starts at** (`BranchRun`): the traversal says it, and the walk's
position there that the machine is at no unwinding jump (`RaisingRun.unw_of`). -/
theorem RunStat.branch {row : MachEv.AbiRow} {sigs : Sigs} (S : ProgStat P mabi row sigs) (r : RunStat R)
    {g c k0 i : Nat} {k k' : Nat × Nat} {ev : List (semM P mabi).Ev} (hg : g < P.nfun) (trav : R.Trav g c k0 i k)
    (hop : R.T.hop R.B R.E k ev k') {eC : Nat → BitVec 64} {pin : EntryPin} {π : Nat → Nat} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1)) (hpx : ∃ p ∈ P.paths g, Extends p c π i) : BranchRun P R.T.st k.1 := by
  have nr : ¬ Raising P R.T.st k.1 := by
    rw [← r.U]
    exact trav.2.2
  have np := not_inProp_of nr
  have hb : MacroBounds.B P R.T.st k.1 := by
    rw [← r.B]
    exact RunBounds.atrav_boundary trav.1
  obtain ⟨ci, y, hpc⟩ := RaisingRun.tgtPc_here (S.facts g hg) hI hpx
  have hres : ∀ op, opOf P (R.T.st k.1) = some op → (∀ f, op ≠ .FrameExit f) → ¬ InRes P R.T.st k.1 := by
    intro op ho nx
    refine RunBounds.not_inRes (τ := EmptyWire.trajOf R) S.prod (WTrace.hop_in hop).1 (fun g hg => ?_)
      (fun g hg => cutLabels_of (S.facts g hg) (S.fn g hg).entry) S.uniq hb np ho nx
    obtain ⟨ops, hops⟩ := Option.ne_none_iff_exists'.mp hg
    exact (S.fn g (S.all g ops hops)).table
  have hnd : ¬ MacroBounds.HandlerJump P (R.T.st k.1) := by
    rintro ⟨l, hopk, ⟨q, hpq, hrh⟩, -⟩
    have hf : (R.T.st k.1).func = g := hpc.1.trans (S.shared g hg).2.2.2.2.2
    rw [hf] at hrh
    obtain ⟨hcmp, -, -, hjcc, -, -⟩ := BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec hrh
    have at_ : ∀ m, P.prog.opAt g m = (P.W g).mf.ops.val[m]? := by
      intro m; simp [MachEv.Prog.opAt, (S.fn g hg).table.code]
    have oc : P.prog.opAt g (q.val + 1) = some (.CmpRI (P.W g).p0.ri.cret 0#i32) := by rw [at_]; exact hcmp
    have oj : P.prog.opAt g (q.val + 2) = some (.Jcc .Eq l) := by
      rw [← hf, ← hpq]; exact hopk
    have hrun : (R.T.st k.1).outcome = .running := RunBounds.hop_running hop
    obtain ⟨i1, hk1, hf1, hp1⟩ := MacroPred.pred_at (τ := EmptyWire.trajOf R) r.frames r.pc
      (WTrace.hop_in hop).1 hrun hf hpq
      (by simp [MachEv.AbiTable.calleeAt, oj]) (fun _ h => by cases oj.symm.trans h)
      (by rintro ⟨-, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ <;> cases oc.symm.trans h)
    change (R.T.st i1).func = g at hf1
    change (R.T.st i1).m.pc = q.val + 1 at hp1
    have hrun1 : (R.T.st i1).outcome = .running :=
      MacroPred.edge_running (R.T.step i1 (fun n hn => Nat.lt_of_lt_of_le (by omega) ((WTrace.hop_in hop).1 n hn)))
    -- from `TgtPc`, `ops[q]` is a resolver call (`ResCall`)
    obtain ⟨-, hs, c, d, -, I, hc, pos, -⟩ := hpc
    have hop1 : (P.W g).mf.ops.val[(R.T.st k.1).m.pc]? = some (.Jcc .Eq l) := by
      rw [← at_, ← hf]; exact hopk
    have hres0 : ∃ rop, BeamcProofs.CertCheck.SegprodTrace.ResCall rop ∧ P.prog.opAt g q.val = some rop := by
      rcases pos with ⟨ab, -, -⟩ | tl | ed
      · generalize hy : c.entry = y' at ab
        cases ab with
        | refl =>
          have hp' : c.pos.val = (R.T.st k.1).m.pc := congrArg Prod.fst hy
          have hcop : c.op = .Jcc .Eq l := Option.some.inj (c.atOp.symm.trans (by rw [hp']; exact hop1))
          have hok := (S.fn g hg).table.inv ci hs |>.ok _ _ hc
          have hnp_r : c.pA.steps.val.length = c.pB.steps.val.length := by
            have := c.eq; rw [hcop] at this
            by_cases he : ∃ tgt, c.r = .Ok (.Goto tgt)
            · obtain ⟨tgt, hr⟩ := he
              rw [hr] at this
              rcases BeamcProofs.CertCheck.SegprodTrace.one_op_jcc_split this with
                ⟨-, -, -, -, -, -, -, -, -, hlen⟩ | ⟨-, -, -, -, -, -, -, -, -, hlen⟩ | ⟨_, _, _⟩
              · exact hlen
              · exact hlen
              · exact rfl
            · cases hr' : c.r with
              | Err e =>
                rw [hr'] at this
                unfold mach_verify.segprod.one_op at this
                simp [hcop] at this
              | Ok r' =>
                cases r' with
                | Goto tgt => exact absurd ⟨tgt, hr'⟩ he
                | Done =>
                  rw [hr'] at this
                  unfold mach_verify.segprod.one_op at this
                  simp [hcop] at this
                | Step st ws =>
                  rw [hr'] at this
                  unfold mach_verify.segprod.one_op at this
                  simp [hcop] at this
          cases hr' : c.r with
          | Err e =>
            have := c.eq; rw [hcop, hr'] at this
            unfold mach_verify.segprod.one_op at this; simp [hcop] at this
          | Ok r' =>
            cases r' with
            | Done =>
              have := c.eq; rw [hcop, hr'] at this
              unfold mach_verify.segprod.one_op at this; simp [hcop] at this
            | Step st ws =>
              have := c.eq; rw [hcop, hr'] at this
              unfold mach_verify.segprod.one_op at this; simp [hcop] at this
            | Goto tgt =>
              rcases RaisingRun.checkAt_absorbed c hcop hr' hnp_r hok with
                ⟨q', imm, hpos', K, o1⟩ | ⟨hac, hpb⟩ | ⟨q', rop, hpos', hrc, hop_r, hrhc, -⟩
              · exfalso
                have hqeq : q' = q := UScalar.eq_of_val_eq (by omega)
                subst hqeq
                have hj' : (P.W g).mf.ops.val[q'.val + 2]? = some (.Jcc .Eq l) := by
                  rw [← hpq]; exact hop1
                cases Option.some.inj (K.jcc.symm.trans hj')
                obtain ⟨-, -, -, -, hnp, -⟩ := BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec hrh
                exact Bool.noConfusion (Aeneas.Std.Result.ok_injective (K.prop.symm.trans hnp))
              · exfalso
                obtain ⟨-, l1, -, hjcc', hnp, -⟩ := BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec hrh
                rw [hpq] at hop1
                cases Option.some.inj (hjcc'.symm.trans hop1)
                exact Bool.noConfusion (Aeneas.Std.Result.ok_injective (hpb.symm.trans hnp))
              · have hqeq : q' = q := UScalar.eq_of_val_eq (by omega)
                subst hqeq
                exact ⟨rop, hrc, by rw [at_]; exact hop_r⟩
        | goto ca hx hr nps ok' _ _ =>
          have hp' : ca.pos.val = (R.T.st k.1).m.pc := congrArg Prod.fst hx
          have hop2 : ca.op = .Jcc .Eq l := Option.some.inj (ca.atOp.symm.trans (by rw [hp']; exact hop1))
          rcases RaisingRun.checkAt_absorbed ca hop2 hr nps ok' with
            ⟨q', imm, hpos', K, o1⟩ | ⟨hac, hpb⟩ | ⟨q', rop, hpos', hrc, hop_r, hrhc, -⟩
          · exfalso
            have hqeq : q' = q := UScalar.eq_of_val_eq (by omega)
            subst hqeq
            have hj' : (P.W g).mf.ops.val[q'.val + 2]? = some (.Jcc .Eq l) := by
              rw [← hpq]; exact hop1
            cases Option.some.inj (K.jcc.symm.trans hj')
            obtain ⟨-, -, -, -, hnp, -⟩ := BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec hrh
            exact Bool.noConfusion (Aeneas.Std.Result.ok_injective (K.prop.symm.trans hnp))
          · exfalso
            obtain ⟨-, l1, -, hjcc', hnp, -⟩ := BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec hrh
            rw [hpq] at hop1
            cases Option.some.inj (hjcc'.symm.trans hop1)
            exact Bool.noConfusion (Aeneas.Std.Result.ok_injective (hpb.symm.trans hnp))
          · have hqeq : q' = q := UScalar.eq_of_val_eq (by omega)
            subst hqeq
            exact ⟨rop, hrc, by rw [at_]; exact hop_r⟩
      · obtain ⟨⟨-, -, _, n, -, -, h3, h4⟩, ⟨-, hp', -⟩ | ⟨-, hp', -⟩⟩ := tl
        · rw [hp'] at hop1; cases hop1.symm.trans h3
        · rw [hp'] at hop1; cases hop1.symm.trans h4
      · obtain ⟨-, -, -, _, l', -, -, hp'⟩ := ed
        rcases (I.ok _ _ hc).pb.1.labOk l' with h | ⟨_, h⟩
        · have lt := (List.getElem?_eq_some_iff.mp hop1).1
          have le := (P.W g).mf.ops.property
          rw [hp', h, HeapStepRun.nopos_val] at lt; omega
        · rw [← hp', hop1] at h; cases h
    obtain ⟨rop, hrc, hop0⟩ := hres0
    have hcal0 : ∃ cal, P.tbl.calleeAt P.prog g q.val = some cal ∧ ResolverCallee cal := by
      rcases hrc with ⟨f, k', hf', rfl⟩ | ⟨k', rfl⟩ | ⟨k', rfl⟩
      · exact ⟨.thunk .applyMfaPacked, by simp [MachEv.AbiTable.calleeAt, hop0, S.thunk f hf'], .inl rfl⟩
      · exact ⟨.rt .ApplyMfa, by simp [MachEv.AbiTable.calleeAt, hop0], .inr (.inl rfl)⟩
      · exact ⟨.rt .ApplyFun, by simp [MachEv.AbiTable.calleeAt, hop0], .inr (.inr rfl)⟩
    obtain ⟨i0, hi0, hf0, hp0⟩ : ∃ i0, i1 = i0 + 1 ∧ (R.T.st i0).func = g ∧ (R.T.st i0).m.pc = q.val := by
      cases i1 with
      | zero =>
        change (R.T.st 0).m.pc = q.val + 1 at hp1
        rw [r.pc] at hp1; omega
      | succ i0 =>
        have hin0 : InLen R.T.len (i0 + 1) := fun n hn => Nat.lt_of_lt_of_le (by omega) ((WTrace.hop_in hop).1 n hn)
        have st0 := R.T.step i0 hin0
        have hfo0 := MacroPred.framesOk_run (τ := EmptyWire.trajOf R) r.frames i0
          (fun n hn => Nat.le_trans (Nat.le_succ i0) (hin0 n hn))
        rcases MacroPred.pred_step st0 hfo0 hrun1
            (by rw [hf1, hp1]; simp [MachEv.AbiTable.calleeAt, oc]) (by omega)
            (by rw [hf1, hp1]; intro _ h; cases oc.symm.trans h) with
          ⟨a, b⟩ | ⟨pc, a, b⟩
        · exact ⟨i0, rfl, a.trans hf1, by omega⟩
        · obtain rfl : pc = q.val := by omega
          obtain ⟨cal, hcal, -⟩ := hcal0
          exfalso
          have := b.1; rw [hf1] at this; rw [this] at hcal; cases hcal
    exact hres (.Jcc .Eq l) hopk (by nofun)
      ⟨i0, by omega, by omega, ⟨by rw [hf0, hp0]; exact hcal0, q, by rw [hp0], .inl (.inr (by rw [hf0]; exact hrh))⟩, by omega⟩
  refine ⟨hres, r.noStub S trav hop, np,
    RaisingRun.unw_of (τ := EmptyWire.trajOf R) S.prod r.frames r.pc (WTrace.hop_in hop).1 (RunBounds.hop_running hop)
      hg (S.fn g hg).table (hpc.1.trans (S.shared g hg).2.2.2.2.2) hpc nr, hnd⟩

/-- **The word at a tail resolver's `TailJmpInd`** (`RunBounds.xret_tail`). -/
theorem RunStat.tailXret {row : MachEv.AbiRow} {sigs : Sigs} (S : ProgStat P mabi row sigs) (r : RunStat R)
    {g : Nat} (hg : g < P.nfun) {k k' : Nat × Nat} {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k')
    (hf : (R.T.st k.1).func = g) (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (ok' : CallOk (P.W g).p0 cl)
    (tl : TailRes (P.W g) cl) {f n : U32} (hop' : cl.op = .CallFunc f n) (hp : (R.T.st k.1).m.pc = cl.pos.val + 4) :
    (R.T.st k.1).m.regs cl.pB.ri.cret.val = P.prog.xret :=
  RunBounds.xret_tail (τ := EmptyWire.trajOf R) S.prod S.arch r.frames r.pc (WTrace.hop_in hop).1
    (RunBounds.hop_running hop) S.thunk r.xret (S.fn g hg).table hf ok' tl hop' hp

/-- **What a plain step and a return ask of one step** `k → k'` of the run, whether or not the source waits at a tail
BIF: position `(c, π, i)` of function `g`'s traversal from `k0`, on the listed path `p`. -/
structure ExitFacts (R : WRun P mabi) (g c k0 : Nat) (π : Nat → Nat) (i : Nat) (p : CPath) (eC : Nat → BitVec 64)
    (pin : EntryPin) (ks : List (Kont World)) (σs : State World) (k k' : Nat × Nat) : Prop where
  /-- The walk's step is the machine's; a collection in it moves the entry words with the callers' roots. -/
  runs : P.kind g p i = .plain → i + 1 < p.shape.len → ∃ eC',
    StayRuns (P.X g) eC eC' pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) (push π i (p.choice i)) i σs (R.T.st k.1)
      (R.T.st k'.1) ∧ (EntryCsr P mabi eC ks (R.T.st k.1) → EntryCsr P mabi eC' ks (R.T.st k'.1))
  stub : P.kind g p i = .plain → i + 1 < p.shape.len → StubStays R k.1
  next : P.kind g p i = .plain → i + 1 < p.shape.len → k.2 = R.E k.1 →
    ¬ InStub P R.T.st k'.1 ∧ (R.T.st k'.1).func = g ∧ ¬ Raising P R.T.st k'.1 ∧ ¬ InWindow P R.T.st k'.1
  /-- Where the machine is at a function's first op: that function's entry regions. -/
  regions : ∀ f, f < P.nfun → (R.T.st k'.1).func = f →
    (R.T.st k'.1).m.pc = 0 → (R.T.st k'.1).outcome = .running →
      EntryRegions (P.X f) (R.T.st k'.1) ((R.T.st k'.1).m.regs P.arch.spReg) (R.T.st k'.1).proc.ctxAddr

/-- **What `StepW` asks of one step.** -/
structure StepFacts (R : WRun P mabi) (row : MachEv.AbiRow) (g c k0 : Nat) (π : Nat → Nat) (i : Nat) (p : CPath)
    (eC : Nat → BitVec 64) (pin : EntryPin) (ks : List (Kont World)) (σs : State World) (k : Nat × Nat) (ev : Trace)
    (k' : Nat × Nat) : Prop extends ExitFacts R g c k0 π i p eC pin ks σs k k' where
  /-- At a call the entry words are at the callee-saved registers' homes (`csr_homes_ok`). -/
  homes : P.kind g p i = .call → ∀ r ∈ P.arch.csrs, Callee.homeCsr P.arch P.prog (R.T.st k.1) r = eC r
  site : P.kind g p i = .call → ∀ q f n, AtDirect P g (R.T.st k.1) q f n →
    RunSite P.arch P.prog (movePc (R.T.st k.1) q)
  /-- The walk after the call holds where the callee returned. -/
  resume : P.kind g p i = .call → ∀ {pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl f n},
    CallHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm
      args cl f n → ∀ ct kr, R.Returns k kr → R.Trav g c k0 (i + 1) (kr, 0) →
    TgtBack P mabi row ⟨g, c, chOf p (i + 1), eC, pin, k0, k, movePc (R.T.st k.1) cl.pos.val, ct⟩ (R.T.st kr) →
    ∀ ts vs, ResTys P ⟨g, c, chOf p (i + 1), eC, pin, k0, k, movePc (R.T.st k.1) cl.pos.val, ct⟩ ts →
    ts = [.Term] → RetRepr (MachEv.heapView P.arch P.prog (R.T.st kr)) ((R.T.st kr).m.regs P.arch.retReg) ts vs →
    TgtRuns (P.X g) eC (Callee.homeCsr P.arch P.prog (R.T.st kr)) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g)
      (push π i (p.choice i)) i σs (R.T.st k.1) (R.T.st kr)
  /-- At the call the producer has there. -/
  raise : P.kind g p i = .raise → ∀ ci m (cl : BeamcProofs.CertCheck.SegprodTrace.Call (P.W g).mf (P.W g).sigs
      (P.W g).atoms), (P.W g).C ci m = some cl → ∀ n, cl.op = .CallRt .Raise n →
    RaiseSite P mabi g (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1)
  /-- After the raise's row the callers and the entry words are where the source's raise has them. -/
  raiseLand : P.kind g p i = .raise → ∀ ci y cl σ1 tr1 cls o x, RaiseAt P g eC pin (R.T.st k.1) ci y cl →
    k.2 = R.E k.1 → BranchRun P R.T.st k.1 →
    ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1 → ProcKeep σs σ1 →
    ((P.X g).code.blocks σ1.currentModule)[σ1.frame.point.pc]? = some (.control (.throwException cls o (.constant .nil))) →
    o.read σ1.frame.regs = some x → UnwStacked P mabi R (StackR P mabi R row) σ1 k'.1
  /-- What a call of the runtime's addition or subtraction did. -/
  arith : P.kind g p i = .rtcall → ∀ ci y cl, RtAt P g pin (R.T.st k.1) ci y cl → ¬ NotArith cl → k.2 = R.E k.1 →
    (∃ pi ar0 w0 t ch, BeamcProofs.CertCheck.CutChecked.RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      t[i]? = some (y.2.2.1.step.val, ch)) →
    ∃ o va vb, ArithReads (P.X g) pin c (P.W g) (push π i (p.choice i)) i (R.T.st k.1) o va vb ∧
      ArithOut P mabi R (StackR P mabi R row) g c k0 (push π i (p.choice i)) i eC pin ks σs k ev k'
        (movePc (R.T.st k.1) cl.pos.val) o va vb
  /-- What another runtime call did. -/
  out : P.kind g p i = .rtcall → ∀ ci y cl σ1 tr1, RtAt P g pin (R.T.st k.1) ci y cl → NotArith cl → k.2 = R.E k.1 →
    (∃ pi ar0 w0 t ch, BeamcProofs.CertCheck.CutChecked.RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      t[i]? = some (y.2.2.1.step.val, ch)) →
    ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1 →
    eraseInternalEvents tr1 = [] → AtBarrier (P.X g).f (P.X g).base σ1 → ProcKeep σs σ1 →
    RtOut P mabi R (StackR P mabi R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
      (movePc (R.T.st k.1) cl.pos.val)

/-! ## The three premises -/

/-- **`StepW` at `StackR`.** -/
theorem stepW_of (R0 : Reads) {row : MachEv.AbiRow} {sigs : Sigs} (S : ProgStat P mabi row sigs) (r : RunStat R)
    (at_ : ∀ g eC pin c π i σs k ev k' ks k0, g < P.nfun → R.Trav g c k0 i k →
      EmptyPos (P.X g) (P.W g) R.Cut c π i k →
      BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
        (R.T.st k.1) →
      LeftNone (P.X g) c π i → Stacked P mabi R (StackR P mabi R row) eC ks σs k →
      BeamcProofs.Top.SafeFrom (FullSsa.step P.runtime P.code) σs → R.T.hop R.B R.E k ev k' →
      ∀ p ∈ P.paths g, Extends p c π i → OnArm (P.X g) eC pin c π i p (R.T.st k.1) →
        StepFacts R row g c k0 π i p eC pin ks σs k ev k') :
    StepW P mabi R (StackR P mabi R row) := by
  intro g eC pin c π i σs k ev k' ks k0 hg trav ep hI hno hs hsafe hpx hstep
  have hop : R.T.hop R.B R.E k ev k' := hstep
  have stubB : AtCut P (R.T.st k.1) → ¬ InStub P R.T.st k.1 := fun _ => r.noStub S trav hop
  have F := S.facts g hg
  have G := S.fn g hg
  have CL := cutLabels_of F G.entry
  have br := fun _ : k.2 = R.E k.1 => r.branch S hg trav hop hI hpx
  obtain ⟨p, hp, hx, arm⟩ := ArmPath.arm_path S.facts r.B r.Cut r.E r.frames r.pc S.thunk r.abs (EmptyMoved.hnd_of S.prod (τ := EmptyWire.trajOf R)) hg G.table CL G.room
    G.good G.fwd hop br trav hI (G.grow i) hpx
  have A := at_ g eC pin c π i σs k ev k' ks k0 hg trav ep hI hno hs hsafe hop p hp hx arm
  have ctx : pin.ctx = (R.T.st k.1).proc.ctxAddr := RaisingRun.pinCtx_here F hI hpx
  have M := r.mem k.1 (WTrace.hop_in hop).1
  have M' := r.mem k'.1 (WTrace.hop_in hop).2
  obtain ⟨_, _, _, htbl⟩ := S.tbl
  refine ⟨p, hp, hx, fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  · rcases Nat.lt_or_ge (i + 1) p.shape.len with hl | hl
    · obtain ⟨_, runs, ent⟩ := A.runs hk hl
      exact PlainStay.plain_stay S.facts r.B r.Cut r.U r.E r.frames r.pc S.thunk htbl r.abs S.prod S.shared hg G.table
        G.entry G.room F.link F.lits G.fwd hop stubB trav ep hI hno (G.grow i) hp hx hl
        (LeftEnd.src_plain F S.trace G.segs hp hl hk) (fun _ => arm) runs
        (fun _ h => r.opens h _ _) (A.stub hk hl)
        (fun he => ⟨br he, A.next hk hl he⟩) hs.1 (ent hs.2.1) hs.2.2 r.keep
    · have hl : ¬ i + 1 < p.shape.len := Nat.not_lt.mpr hl
      exact EdgeArm.plain_edge R0 CutStepGlue.gcGrows S.facts r.B r.Cut r.U r.E r.frames r.pc S.thunk r.abs
        (EmptyMoved.hnd_of S.prod (τ := EmptyWire.trajOf R)) S.shared hg
        G.table CL F.link F.lits G.ri G.edge G.fwd S.trace G.segs hop stubB trav ep hI hno br hp hx hl hk
        (by rw [(S.shared g hg).1]; exact M.al8)
        (by rw [(S.shared g hg).1, G.mabi]; exact M'.sep) (by rw [(S.shared g hg).2.1, G.mabi]; exact M'.osep)
        (by rw [(S.shared g hg).2.1]; exact M'.omem) hs.1 hs.2.1 S.ret.nr S.ret.fc hs.2.2
  · rcases hk with hk | hk
    · exact CallClause.call_clause R0 CutStepGlue.gcGrows S.facts r.B r.Cut r.U r.E r.frames r.pc S.thunk r.abs (EmptyMoved.hnd_of S.prod (τ := EmptyWire.trajOf R)) S.shared
        S.trace S.ret.nr S.call hg G.table G.segs CL G.call G.edge G.ri G.callees G.room G.args
        (fun ci n cl h => (G.rets ci n cl h).imp fun _ h => ⟨h.1, h.2.1⟩) G.tie hop stubB trav ep hI (G.grow i)
        br hp hx hk M.al8 hs ctx (A.site hk) (fun _ _ _ _ => M.sep) (A.resume hk) S.rets (A.homes hk)
        (fun _ h => r.opens h _ _) A.regions
        ⟨M'.sep, M'.osep, M'.omem⟩
    · exact TailClause.tail_clause R0 CutStepGlue.gcGrows S.facts r.B r.Cut r.U r.E r.frames r.pc S.thunk r.abs (EmptyMoved.hnd_of S.prod (τ := EmptyWire.trajOf R)) S.shared
        S.trace S.ret.nr S.tail hg G.table G.segs G.fwd CL F.link F.lits G.edge G.ri G.callees G.room G.args hop stubB
        trav ep hI hno (G.grow i) br hp hx hk M.al8
        (fun a h1 h2 => M.sep.2.2.2.2.2 a h1 (h2.trans M.sep.1)) hs ctx A.regions
        ⟨M'.sep, M'.osep, M'.omem⟩
  · exact RetClause.ret_clause R0 CutStepGlue.gcGrows S.facts r.B r.Cut r.U r.E r.frames r.pc S.thunk r.abs (EmptyMoved.hnd_of S.prod (τ := EmptyWire.trajOf R)) S.shared
      S.trace S.ret (fun g hg => ⟨(S.fn g hg).table, (S.fn g hg).segs, (S.fn g hg).fwd⟩) hg CL F.link F.lits G.edge
      G.room G.rets (S.prod.cret g) G.mabi S.xret hop stubB trav ep hI hno (G.grow i) br hp hx hk M.al8
      (fun a h1 h2 => M.sep.2.2.2.2.2 a h1 (h2.trans M.sep.1)) hs
      (r.tailXret S hg hop)
      (RaisingRun.retSafe_of S.prod S.thunk r.frames) (S.rets g hg)
  · exact RaiseClause.raise_step R0 CutStepGlue.gcGrows S.facts S.unw S.arch S.prod r.B r.Cut r.E r.frames r.pc S.thunk
      r.abs S.shared S.trace S.keep S.exc hg G.table G.segs G.fwd
      (fun g hg => cutLabels_of (S.facts g hg) (S.fn g hg).entry) F.link F.lits G.edge G.room G.args hop stubB trav
      ep hI hno (G.grow i) br hp hx hk M.al8
      (fun a h1 h2 => M.sep.2.2.2.2.2 a h1 (h2.trans M.sep.1)) (A.raise hk) hs.1.2.2.2.2.1
      (A.raiseLand hk)
  · exact RtcallClause.rtcall_clause R0 CutStepGlue.gcGrows S.facts S.unw S.arch S.prod r.B r.Cut r.U r.E r.frames r.pc
      S.thunk r.abs S.shared S.trace S.keep S.exc0 (fun g ops h => S.lp g (S.all g ops h))
      (fun g ops h => S.below g (S.all g ops h)) hg G.table G.segs
      (fun g hg => cutLabels_of (S.facts g hg) (S.fn g hg).entry) G.call G.room hop stubB trav ep hI (G.grow i)
      br hs.1.1.1 hp hx hk hs.2.1 S.ret.nr hs.2.2 hsafe hs.1.2.2.2.2.1 hs.1.2.2.2.2.2.pos
      (fun h => G.edge.heap (by rwa [show BeamcCore.CertCheck.ssa_sym.sym.NONE = BeamcCore.Opt.ssa_sym.sym.NONE by
        rw [BeamcCore.CertCheck.ssa_sym.sym.NONE, BeamcCore.Opt.ssa_sym.sym.NONE]]))
      (by rw [(S.shared g hg).1]; exact M.al8)
      (by rw [(S.shared g hg).1]; exact fun a h1 h2 => M.sep.2.2.2.2.2 a h1 (h2.trans M.sep.1))
      (A.arith hk) (A.out hk) (fun _ h => r.opens h _ _)

/-- **`StepL` at `StackR`.** -/
theorem stepL_of (R0 : Reads) {row : MachEv.AbiRow} {sigs : Sigs} (S : ProgStat P mabi row sigs) (r : RunStat R)
    (at_ : ∀ g eC pin c π i σs k ev k' ks k0, g < P.nfun → R.Trav g c k0 i k →
      EmptyPos (P.X g) (P.W g) R.Cut c π i k →
      BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
        (R.T.st k.1) →
      LeftAll (P.X g) c π i → Stacked P mabi R (StackL P mabi (StackR P mabi R row)) eC ks σs k →
      R.T.hop R.B R.E k ev k' → ∀ p ∈ P.paths g, Extends p c π i → OnArm (P.X g) eC pin c π i p (R.T.st k.1) →
        ExitFacts R g c k0 π i p eC pin ks σs k k') :
    StepL P mabi R (StackR P mabi R row) := by
  intro g eC pin c π i σs k ev k' ks k0 hg trav ep hI la hs hpx hstep
  have hop : R.T.hop R.B R.E k ev k' := hstep
  have stubB : AtCut P (R.T.st k.1) → ¬ InStub P R.T.st k.1 := fun _ => r.noStub S trav hop
  have F := S.facts g hg
  have G := S.fn g hg
  have br := fun _ : k.2 = R.E k.1 => r.branch S hg trav hop hI hpx
  obtain ⟨p, hp, hx, arm⟩ := ArmPath.arm_path S.facts r.B r.Cut r.E r.frames r.pc S.thunk r.abs (EmptyMoved.hnd_of S.prod (τ := EmptyWire.trajOf R)) hg G.table
    (cutLabels_of F G.entry) G.room G.good G.fwd hop br trav hI (G.grow i) hpx
  have A := at_ g eC pin c π i σs k ev k' ks k0 hg trav ep hI la hs hop p hp hx arm
  have M := r.mem k.1 (WTrace.hop_in hop).1
  have M' := r.mem k'.1 (WTrace.hop_in hop).2
  obtain ⟨_, _, _, htbl⟩ := S.tbl
  have hret := LeftEnd.left_ret R0 CutStepGlue.gcGrows F G.table S.trace G.segs hp hx la
  refine ⟨p, hp, hx, hret, fun hk => ?_, fun hk => ?_⟩
  · have hl : i + 1 < p.shape.len := by
      by_contra hl
      have hi := hx.2.1
      rcases nextEnd_spec P g p (s := i) (by omega) with ⟨a, b, -, -⟩ | ⟨a, -⟩
      · rw [show nextEnd P g p i = i by omega, hk] at hret
        cases hret
      · rw [show nextEnd P g p i = i by omega, hk] at hret
        cases hret
    obtain ⟨_, runs, ent⟩ := A.runs hk hl
    exact (LeftArm.plain_left R0 CutStepGlue.gcGrows S.trace S.arch S.all
      (fun f h => ⟨(S.enter f h).cut.lt, (S.enter f h).cut.pc0⟩) S.facts r.B r.Cut r.U r.E r.frames r.pc S.thunk htbl
      r.abs
      S.prod S.shared hg G.table G.entry G.room F.link F.lits G.fwd hop stubB trav ep hI (G.grow i) hp hx hk
      (fun _ => arm) runs (fun _ h => r.opens h _ _) (A.stub hk hl) (fun he => ⟨br he, A.next hk hl he⟩) G.segs la hs.1
      (ent hs.2.1) hs.2.2 r.keep).2
  · exact LeftClause.left_clause R0 CutStepGlue.gcGrows S.facts r.B r.Cut r.U r.E r.frames r.pc S.thunk r.abs S.shared
      S.trace S.ret S.prod S.arch S.tail S.xabi
      (fun g hg => ⟨(S.fn g hg).table, (S.fn g hg).segs, (S.fn g hg).fwd⟩) hg
      (cutLabels_of F G.entry) F.link F.lits G.edge G.room G.rets G.args G.ri S.enter r.keep r.slots G.mabi S.xret hop
      stubB trav ep hI la (G.grow i)
      br hp hx hk M.al8 S.rets hs (r.tailXret S hg hop)
      (RaisingRun.retSafe_of S.prod S.thunk r.frames) (RaisingRun.pinCtx_here F hI hpx) M.sep A.regions
      ⟨M'.sep, M'.osep, M'.omem⟩

/-- On any `.next [] s` result of `unwind`, the landed frame carries `exc` in `caught`. -/
private theorem unwind_next_caught {pr : Process World} {exc : Exception} {s : State World} :
    ∀ (stack : List Continuation) (frame : Frame),
      unwind pr exc frame stack = .next [] s → ∃ h, s.frame.caught = some (h, exc)
  | [], frame, h => by
    cases hf : frame.handlers with
    | nil => unfold unwind at h; simp [hf] at h
    | cons hd tl =>
      unfold unwind at h; simp [hf] at h
      subst h; exact ⟨hd, rfl⟩
  | c :: rest, frame, h => by
    cases hf : frame.handlers with
    | cons hd tl =>
      unfold unwind at h; simp [hf] at h
      subst h; exact ⟨hd, rfl⟩
    | nil =>
      cases hc : c.callHandler with
      | some xh =>
        unfold unwind at h; simp [hf, hc] at h
        subst h; exact ⟨xh, rfl⟩
      | none =>
        unfold unwind at h; simp [hf, hc] at h
        exact unwind_next_caught rest c.frame h

/-- The exception raised by `RaisesFrom` is uniquely determined by `σs`. -/
private theorem raisesFrom_exc_eq {σs g1 g2 : State World} {pre1 pre2 : Trace} {e1 e2 : Exception}
    (h1 : RaiseFrom.RaisesFrom P.runtime P.code σs pre1 e1 g1)
    (h2 : RaiseFrom.RaisesFrom P.runtime P.code σs pre2 e2 g2) : e1 = e2 := by
  have h := h1.step.symm.trans h2.step
  rcases CutUnwind.unwind_shape g1.stack g1.frame (pr := g1.process) (exc := e1) with hd1 | ⟨s1, hn1⟩ <;>
  rcases CutUnwind.unwind_shape g2.stack g2.frame (pr := g2.process) (exc := e2) with hd2 | ⟨s2, hn2⟩
  · rw [hd1, hd2] at h; simp [TracedStep.prepend] at h; exact h.2
  · rw [hd1, hn2] at h; simp [TracedStep.prepend] at h
  · rw [hn1, hd2] at h; simp [TracedStep.prepend] at h
  · rw [hn1, hn2] at h; simp [TracedStep.prepend] at h
    obtain ⟨_, hc1⟩ := unwind_next_caught g1.stack g1.frame hn1
    obtain ⟨_, hc2⟩ := unwind_next_caught g2.stack g2.frame hn2
    rw [h.2] at hc1
    exact congrArg Prod.snd (Option.some.inj (hc1.symm.trans hc2))

/-- **`UnwStep` at `StackR`**, handling all three `j + 1 = L` outcomes:
- `ks = []`: ends the run (`Exit`, `CutUnwind.unwStep_exit` + `RaisesFrom.ends`);
- `ks = K :: ks'`, `K.cont.callHandler = none`: returns into the caller's propagation code
  (`UnwindStack.unw_ret`);
- `ks = K :: ks'`, `K.cont.callHandler = some xh`: lands at the caller's handler resume point
  (`ResumeExc.unw_ret_step_inv`, using `ResumeOk`'s 5th conjunct `ResumeExcArm`), parameterized on
  `hsafe` (source safety at `landed`) and `hlc` (a call with a handler has a local check,
  `LocalCheck`, closing `¬ Raising` via `ResumeExc.not_raising_of_ret_local`). -/
theorem unwStep_at_exc {row : MachEv.AbiRow} {sigs : Sigs} (S : ProgStat P mabi row sigs) (r : RunStat R)
    (hlc : ∀ σs n (K : Kont World) (ks : List (Kont World)) eC g,
      UnwStacked P mabi R (StackR P mabi R row) σs n →
      Stacked P mabi R (StackR P mabi R row) eC (K :: ks) g (n, 0) →
      K.cont.callHandler.isSome = true → LocalCheck P K.call.func K.call.m.pc) :
    UnwStep P mabi R (StackR P mabi R row) := by
  obtain ⟨_, _, _, htbl⟩ := S.tbl
  have enter := UnwindPos.enter_of S.unw S.arch r.B r.E S.prod
    (fun g hg => cutLabels_of (S.facts g hg) (S.fn g hg).entry)
    (fun g ops h => S.lp g (S.all g ops h))
    (fun g ops h => S.below g (S.all g ops h)) r.stub
  intro L j σs k ev k' hL hj hu hp hst hs
  have hs' : R.T.hop R.B R.E k ev k' := hs
  have hE := hp.1 hj
  have hB1 : (∀ n, R.T.len = some n → k.1 < n) → R.B (k.1 + 1) := fun hl => (hp.2 0 (by omega) hl).1
  unfold WTrace.hop at hs'
  rcases hs' with ⟨hlt, -⟩ | ⟨-, hk'2, hlt, -, hnoB, hlen, hev⟩
  · omega
  have hk1 : k'.1 = k.1 + 1 := by
    by_contra hne
    exact hnoB (k.1 + 1) (by omega) (by omega) (hB1 (hlen k.1 hlt))
  have hin : InLen R.T.len (k.1 + 1) := hlen k.1 hlt
  have hstep := R.T.step k.1 hin
  have hev' : ev = R.T.ev k.1 := by
    rw [hev, hk1, show k.1 + 1 - k.1 = 1 by omega]
    simp only [WTrace.evs, List.append_nil]
    exact rfl
  refine ⟨fun hj1 => ?_, fun hj1 => ?_⟩
  · have hmid := (unwStep_of_gen P mabi S.unw S.arch hL hj hu hstep
      (fun h => absurd h (by omega))).1 hj1
    rw [← hk1, ← hev'] at hmid
    refine ⟨hmid.1, ⟨hmid.2.1, by rw [hk1]; exact hp.next hin, ?_⟩, hmid.2.2⟩
    obtain ⟨n, x⟩ := k
    obtain ⟨n', x'⟩ := k'
    obtain rfl : n' = n + 1 := hk1
    rw [S.unw] at hu
    exact UnwindStack.unw_op S.arch S.ret r.B htbl r.keep hj1 hu hs hst
  · obtain ⟨pre, e, g, ks, eC, rf, nil, ⟨st, ent, pend⟩, fr, hsafe_s⟩ := hst
    have hst0 : UnwStacked P mabi R (StackR P mabi R row) σs k.1 :=
      ⟨pre, e, g, ks, eC, rf, nil, ⟨st, ent, pend⟩, fr, hsafe_s⟩
    cases ks with
    | nil =>
      have hg_nil : g.stack = [] := by
        have h := st.2.1.1
        unfold StackW at h
        generalize (R.T.st k.1).frames = fs at h
        generalize g.stack = cs at h ⊢
        cases h
        rfl
      have hlast := unwStep_exit P mabi S.unw hj hj1 hu hstep (RetMach.no_frames st) (rf.ends hg_nil)
      rw [← hk1, ← hev'] at hlast
      obtain ⟨σs', evs, hmv, hend⟩ := hlast
      refine ⟨σs', evs, hmv.imp (srcPlus_W R) id, ?_⟩
      rcases hend with ⟨hx, heq⟩ | ⟨L', hσ, ⟨hL', hu'⟩, heq⟩
      · exact .inl ⟨hx, heq⟩
      · exfalso
        have hu_k := hu
        rw [S.unw] at hu_k
        have hr := UnwindPos.code_last (by omega : j + 1 = L) hu_k
        have hfrs : (R.T.st k.1).frames = [] := RetMach.no_frames st
        obtain ⟨-, hret_s⟩ := ret_step hstep hr
        rcases hret_s with ⟨_, _, _, hfs, -⟩ | ⟨-, hout⟩
        · rw [hfrs] at hfs; cases hfs
        · rw [← hk1] at hout
          rw [S.unw] at hu'
          have hrun := (StackRun.unwW_running hu').1
          have hout' := congrArg MachEv.State.outcome hout
          simp only at hout'
          rw [hrun] at hout'
          cases hout'
    | cons K ks =>
      cases hch : K.cont.callHandler with
      | none =>
        have hlast := (unwStep_of_gen P mabi S.unw S.arch hL hj hu hstep (fun _ _ _ _ hfrs _ => by
          have hf := RetMach.top_frame st
          rw [hf] at hfrs
          cases hfrs)).2 hj1
        rw [← hk1, ← hev'] at hlast
        obtain ⟨σs', evs, hmv, hend⟩ := hlast
        refine ⟨σs', evs, hmv.imp (srcPlus_W R) id, ?_⟩
        rcases hend with ⟨hx, heq⟩ | ⟨L', hσ, ⟨hL', hu'⟩, heq⟩
        · exact .inl ⟨hx, heq⟩
        · refine .inr (.inl ⟨L', ?_, heq⟩)
          show WContract P R (StackR P mabi R row) (wc (.unwind L')) σs' k'
          simp only [WContract, dec_wc]
          obtain rfl : j = L - 1 := by omega
          refine ⟨hL', hu', by rw [hk1]; exact enter L σs σs' L' k.1 hin hu hp hL' (by rw [← hk1]; exact hu'), ?_⟩
          rw [hσ] at hu' ⊢
          obtain ⟨n, x⟩ := k
          obtain ⟨n', x'⟩ := k'
          obtain rfl : n' = n + 1 := hk1
          rw [S.unw] at hu hu'
          have hr_n := UnwindPos.code_last hj1 hu
          exact (UnwindHandler.unw_ret_step S.ret r.B hr_n hs
              (StackRun.unwW_running hu').1 rf nil hsafe_s st ent pend (fr K rfl)).1 hch
      | some xh =>
        have hu_k := hu
        rw [S.unw] at hu_k
        have hr := UnwindPos.code_last (by omega : j + 1 = L) hu_k
        obtain ⟨e_u, ops_u, pcs_u, hju, ⟨pre_u, g_u, hsrc_u⟩, hlen_u, hops_u, hpc_u, hpcj_u, -, ⟨hret_u, -⟩, -, -, -, hexc_u, -⟩ := hu_k
        have he_eq : e_u = e := raisesFrom_exc_eq hsrc_u rf
        subst he_eq
        have hnv : (R.T.st k.1).m.regs P.arch.retReg = MachEv.theNonValue := by
          refine hret_u.resolve_right fun ⟨m, hm, hle, d, imm, h⟩ => ?_
          have hgl := hpc_u.ret
          obtain ⟨last, hlast, hlastOp⟩ := hgl
          have hjl' : j = pcs_u.length - 1 := by omega
          rw [List.getLast?_eq_getElem?, ← hjl', List.getElem?_eq_getElem hju] at hlast
          have := Option.some.inj hlast
          subst this
          obtain rfl : m = j := by omega
          rw [hlastOp] at h
          cases h
        obtain ⟨e', hexc', hc1, hc2⟩ := hexc_u
        have hrun' : (R.T.st (k.1 + 1)).outcome = .running := by
          obtain ⟨-, hret_s⟩ := ret_step hstep hr
          rcases hret_s with ⟨_, _, _, _, -, hpost⟩ | ⟨hfrs, -⟩
          · rw [hpost]; exact st.1.1
          · rw [RetMach.top_frame st] at hfrs; cases hfrs
        have he_x : k.2 = R.E k.1 := by
          rcases id hs with ⟨-, h, -⟩ | ⟨h, -⟩
          · have := congrArg Prod.fst h; simp at this; omega
          · exact h
        have hhop_k : R.T.hop R.B R.E (k.1, k.2) ev (k.1 + 1, k'.2) := by
          have : (k.1 + 1, k'.2) = k' := by ext <;> [exact hk1.symm; rfl]
          rwa [this]
        have hfr_eq : (R.T.st k.1).frames = CalleeRun.frameOf P.arch K.call :: K.call.frames :=
          RetMach.top_frame st
        have hsp_eq : (R.T.st (k.1 + 1)).frames.length = K.call.frames.length := by
          obtain ⟨-, hret_s⟩ := ret_step hstep hr
          rcases hret_s with ⟨_, _, _, hfs, -, hpost⟩ | ⟨hfs, -⟩
          · rw [hfr_eq] at hfs; cases hfs; rw [hpost]
          · rw [hfr_eq] at hfs; cases hfs
        obtain ⟨hKg, htravK, hretK, -⟩ := Pending.pend_ret S.ret.nr r.B hhop_k he_x hsp_eq pend
        have hresK : ResumeOk P mabi R row K := by
          have hsw := st.2.1.1
          unfold StackW at hsw
          generalize (R.T.st k.1).frames = fs at hsw
          generalize g.stack = cs at hsw
          cases hsw with
          | cons _ _ _ _ r _ => exact r
        have hret_pos : (R.T.st (k.1 + 1)).func = K.call.func ∧ (R.T.st (k.1 + 1)).m.pc = K.call.m.pc + 1 := by
          obtain ⟨-, hret_s⟩ := ret_step hstep hr
          rcases hret_s with ⟨_, _, _, hfs, hretpost, hpost⟩ | ⟨hfs, -⟩
          · rw [hfr_eq] at hfs; cases hfs
            rw [hpost]; exact ⟨rfl, hretpost.2.2.2.1⟩
          · rw [hfr_eq] at hfs; cases hfs
        have hlc' : LocalCheck P (R.T.st (k.1 + 1)).func K.call.m.pc := by
          rw [hret_pos.1]
          exact hlc σs k.1 K ks eC g hst0 ⟨st, ent, pend⟩ (by rw [hch]; rfl)
        have hnp' : ¬ Raising P R.T.st (k.1 + 1) :=
          ResumeExc.not_raising_of_ret_local S.prod hin hr hlc' hret_pos.2
        obtain ⟨htrav', hemp'⟩ := EmptyCall.resume_pos S.ret.nr S.trace r.Cut r.U hresK.1 (S.fn K.g hKg).segs
          (S.fn K.g hKg).table (S.fn K.g hKg).fwd htravK hretK hnp'
        have hexc_e : MachEv.ExcOf P.arch mabi P.prog (R.T.st k.1) e_u :=
          ⟨by rw [← hc1]; exact hexc'.1, by rw [← hc2]; exact hexc'.2.1,
            by rw [nil]; exact S.traceNil _ _ _⟩
        obtain ⟨rest', hgs', hlow, hev_nil, hpc', hnv', hexc', hstk', -, hinv'⟩ :=
          (ResumeExc.unw_ret_step_inv S.ret r.B hr hhop_k hrun' rf nil hsafe_s st ent pend
            (fr K rfl) hnv hresK.2.2.2.2 (fun _ => hretK) (fun _ => htrav')
            (fun xh' rest' hxh' hgs' m tr s seg =>
              hsafe_s (m + 1) (pre ++ tr) s (.cons (rf.lands hgs' hxh') seg))).2 xh hch hexc_e
        refine ⟨⟨RaiseFrom.landed K.cont xh e_u, rest', g.process⟩, pre,
          .inl ⟨_, pre, [], hlow, .refl _, (List.append_nil _).symm⟩,
          .inr (.inr ⟨WCut.resume K.g K.c K.ch, hresK.1, ?_, ?_⟩)⟩
        · show WContract P R (StackR P mabi R row) (wc (.resume K.g K.c K.ch)) _ k'
          simp only [WContract, dec_wc]
          have hk'_eq : k' = (k.1 + 1, 0) := Prod.ext hk1 hk'2
          rw [hk'_eq]
          exact ⟨hresK.1, K.k0, Callee.homeCsr P.arch P.prog (R.T.st (k.1 + 1)), K.pin, ks,
            htrav', hemp', hinv', hstk', hresK.2.1,
            fun m tr s seg => hsafe_s (m + 1) (pre ++ tr) s (.cons hlow seg)⟩
        · rw [preOf_of_raisesFrom rf]
          have hnil : (ev : Trace) = [] := hev_nil
          rw [hnil]
          exact congrArg eraseInternalEvents (List.append_nil pre)

end BeamcProofs.RouteB.Checker.WholeStep
