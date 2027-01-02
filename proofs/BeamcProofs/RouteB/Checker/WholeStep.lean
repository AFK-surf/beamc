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
open BeamcProofs.RouteB.Checker.CallResume (NotArith NotFunArity)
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
  /-- A packed resolver that returned gave `beamc_xret` (non-tail, or tail builtin; `ResolverKey.xret_owed`). -/
  xret : ∀ i, InLen R.T.len (i + 1) → Resolved P R.T.st i → AtPacked P (R.T.st i) →
    RunBounds.XretResolver P (R.T.st i) →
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

open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.RouteB.Checker.CutWholeRuns (edgeW)

set_option maxHeartbeats 800000 in
theorem h1_cut_of_handler {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {rpos : Usize} {h1 : U32}
    (h : mach_verify.segprod.resolver_handler_call_at p mf rpos = ok true)
    (hj : mf.ops.val[rpos.val + 6]? = some (.Jcc .Eq h1)) :
    ∃ cc, mach_verify.segprod.cut_of p h1 = ok cc ∧ cc ≠ opt_verify.seg.NONE := by
  obtain ⟨-, l_rerr, l_chk, h1', -, -, -, -, -, -, -, hj2, -, -⟩ :=
    BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec_tramp h
  have heq : h1 = h1' := by
    rw [hj2] at hj
    exact (beamc_core.mach.MachOp.Jcc.inj (Option.some.inj hj)).2.symm
  subst heq
  unfold mach_verify.segprod.resolver_handler_call_at at h
  dsimp only at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h; · cases Result.ok_injective h
  obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨p1, _⟩, hcmp0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i3, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨l_rerr', -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i4, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨p2, _⟩, hcall, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i5, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo3, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨l_chk', -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i6, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo4, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨p3, _⟩, hcmp1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo5, hmo5, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨h1_b, hh1_b, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨p4, tramp_ok⟩, htramp, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨not_stub, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rerr_not_stub, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i7, hi7, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i8, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i9, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h; swap; · cases Result.ok_injective h
  split at h; swap; · cases Result.ok_injective h
  split at h; swap; · cases Result.ok_injective h
  split at h; swap; · cases Result.ok_injective h
  rename_i htrampt
  split at h; swap; · cases Result.ok_injective h
  split at h; swap; · cases Result.ok_injective h
  rename_i hi7_ne
  have hmo5_get : mf.ops.val[rpos.val + 6]? = some mo5 := by
    rw [alloc.vec.Vec.index_slice_index] at hmo5
    obtain ⟨hlt, eop⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hmo5
    have a := UScalar.add_equiv rpos 6#usize
    rw [hi] at a; simp at a
    rw [show rpos.val + 6 = i.val by omega]
    change mf.ops.slice.val[i.val]? = some mo5
    rw [List.getElem?_eq_getElem hlt, ← eop]
  rw [hj] at hmo5_get
  cases Option.some.inj hmo5_get
  simp only at hh1_b
  have hh1_eq : h1_b = h1 := (Result.ok_injective hh1_b).symm
  subst hh1_eq
  have hp4_cut : p4.cut_of = p.cut_of := by
    have hp1 : p1.cut_of = p.cut_of := by
      cases mo <;> simp only at hcmp0 <;> first | (cases Result.ok_injective hcmp0; rfl) | (
        obtain ⟨_, _, hcmp0⟩ := (bind_eq_ok _ _ _).mp hcmp0
        cases Result.ok_injective hcmp0; rfl)
    have hp2 : p2.cut_of = p1.cut_of := by
      cases mo2 <;> cases Result.ok_injective hcall <;> rfl
    have hp3 : p3.cut_of = p2.cut_of := by
      cases mo4 <;> simp only at hcmp1 <;> first | (cases Result.ok_injective hcmp1; rfl) | (
        obtain ⟨_, _, hcmp1⟩ := (bind_eq_ok _ _ _).mp hcmp1
        cases Result.ok_injective hcmp1; rfl)
    have hp4_p3 : p4.cut_of = p3.cut_of := by
      have htr : tramp_ok = true := by simpa using htrampt
      rw [htr] at htramp
      split at htramp
      · split at htramp
        · obtain ⟨_, _, htramp⟩ := (bind_eq_ok _ _ _).mp htramp
          obtain ⟨⟨_, _⟩, _, htramp⟩ := (bind_eq_ok _ _ _).mp htramp
          have hpe := (Prod.mk.inj (Result.ok_injective htramp)).1.symm
          rw [hpe]
        · cases Result.ok_injective htramp
      · cases Result.ok_injective htramp
    exact hp4_p3.trans (hp3.trans (hp2.trans hp1))
  exact ⟨i7, by unfold mach_verify.segprod.cut_of at hi7 ⊢; rwa [hp4_cut] at hi7,
    by simpa [bne_iff_ne] using hi7_ne⟩

theorem handler_ops_at (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} {i j : Nat}
    (hin : InLen τ.len j) (hij : i < j) (hj9 : j < i + 9)
    (hres : AtHandlerResolver P (τ.st i)) (z : (τ.st (i + 1)).m.regs P.arch.retReg = 0) :
    ∃ (l_rerr l_chk h1 : U32) (d_nv : U8) (imm_nv : U64) (imm_chk : I32),
      mach_verify.segprod.stub_at (P.W (τ.st i).func).p0 (P.W (τ.st i).func).mf l_rerr = ok none ∧
      mach_verify.segprod.cut_of (P.W (τ.st i).func).p0 l_rerr = ok opt_verify.seg.NONE ∧
      mach_verify.segprod.cut_of (P.W (τ.st i).func).p0 l_chk = ok opt_verify.seg.NONE ∧
      ∀ m, i < m → m ≤ j →
        (τ.st m).func = (τ.st i).func ∧
        ((m = i + 1 ∧ opOf P (τ.st m) = some (.CmpRI (P.W (τ.st i).func).p0.ri.cret 0#i32) ∧ (τ.st m).m.pc ≠ 0) ∨
         (m = i + 2 ∧ opOf P (τ.st m) = some (.Jcc .Eq l_rerr) ∧ (τ.st m).m.pc ≠ 0) ∨
         (m = i + 3 ∧ opOf P (τ.st m) = some (.Label l_rerr)) ∨
         (m = i + 4 ∧ opOf P (τ.st m) = some (.MovRI d_nv imm_nv) ∧ (τ.st m).m.pc ≠ 0) ∨
         (m = i + 5 ∧ opOf P (τ.st m) = some (.Jmp l_chk) ∧ (τ.st m).m.pc ≠ 0) ∨
         (m = i + 6 ∧ opOf P (τ.st m) = some (.Label l_chk)) ∨
         (m = i + 7 ∧ opOf P (τ.st m) = some (.CmpRI (P.W (τ.st i).func).p0.ri.cret imm_chk) ∧ (τ.st m).m.pc ≠ 0) ∨
         (m = i + 8 ∧ opOf P (τ.st m) = some (.Jcc .Eq h1) ∧ (τ.st m).m.pc ≠ 0)) := by
  obtain ⟨⟨c, hcal, hcr⟩, q, hq, hshape⟩ := hres
  obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hcal (τ.step i (hin.le (by omega)))
  obtain ⟨hres', -, -⟩ := hrow
  rw [hP.next c hcr] at hres'
  obtain ⟨hpc1, hfn1, -⟩ := hres'
  obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(τ.st i).func]? = some ops := by
    cases hf' : P.prog.funcs[(τ.st i).func]? with
    | some ops => exact ⟨ops, rfl⟩
    | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf'] at hcal
  have hmf := hP.ops _ _ hops
  obtain ⟨hlp, hbelow, huniq, hrets0⟩ := hP.tramp _ _ hops
  subst hmf
  obtain ⟨hcmp0, l_rerr, l_chk, h1, lp_rerr, d_nv, imm_nv, imm_chk,
    hj1, hlp_rerr, hlbl_rerr, hd_nv, hmov, himm_nv, hjmp, hlbl_chk, hcmp1, himm_chk, hj2⟩ :=
    MacroWindow.resolver_tramp_spec hshape hlp hbelow
  obtain ⟨l_rerr', l_chk', hj1', hlbl_chk', hrns, hrc, hcc⟩ :=
    BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_not_cut_stub hshape
  have heq_lr : l_rerr' = l_rerr := by
    rw [hj1] at hj1'
    exact (beamc_core.mach.MachOp.Jcc.inj (Option.some.inj hj1')).2.symm
  have heq_lc : l_chk' = l_chk := by
    rw [hlbl_chk] at hlbl_chk'
    exact (beamc_core.mach.MachOp.Label.inj (Option.some.inj hlbl_chk')).symm
  rw [heq_lr] at hrns hrc; rw [heq_lc] at hcc
  have at_ : ∀ m, P.prog.opAt (τ.st i).func m = (P.W (τ.st i).func).mf.ops.val[m]? := by
    intro m; simp [MachEv.Prog.opAt, hops]
  have hnv_bv : imm_nv.bv = BeamcProofs.Sim.MachEv.theNonValue := by
    rw [himm_nv]
    unfold BeamcCore.CertCheck.abi.TERM_THE_NON_VALUE BeamcProofs.Sim.MachEv.theNonValue
    decide
  have ho1 : opOf P (τ.st (i + 1)) = some (.CmpRI (P.W (τ.st i).func).p0.ri.cret 0#i32) := by
    change P.prog.opAt (τ.st (i + 1)).func (τ.st (i + 1)).m.pc = _
    rw [hfn1, hpc1, at_, hq]; exact hcmp0
  refine ⟨l_rerr, l_chk, h1, d_nv, imm_nv, imm_chk, hrns, hrc, hcc, fun m h1m h2m => ?_⟩
  rcases Nat.lt_or_ge m (i + 2) with hm | hm
  · obtain rfl : m = i + 1 := by omega
    exact ⟨hfn1, .inl ⟨rfl, ho1, by rw [hpc1, hq]; omega⟩⟩
  obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho1 (τ.step (i + 1) (hin.le (by omega)))
  have f2 : (τ.st (i + 2)).func = (τ.st i).func := by rw [e2]; exact hfn1
  have p2 : (τ.st (i + 2)).m.pc = (τ.st i).m.pc + 2 := by
    rw [e2]; simp [MState.adv, MState.setFlags, hpc1]
  have ho2 : opOf P (τ.st (i + 2)) = some (.Jcc .Eq l_rerr) := by
    change P.prog.opAt (τ.st (i + 2)).func (τ.st (i + 2)).m.pc = _
    rw [f2, p2, at_, hq]; exact hj1
  rcases Nat.lt_or_ge m (i + 3) with hm | hm
  · obtain rfl : m = i + 2 := by omega
    exact ⟨f2, .inr (.inl ⟨rfl, ho2, by rw [p2]; omega⟩)⟩
  have hcond2 : (τ.st (i + 2)).m.condition .Eq = some true := by
    rw [e2]; simp only [MState.condition, MState.setFlags, MState.adv, cmpCond]
    rw [hP.cret, z]; simp
  obtain ⟨q3, hq3_lbl, e3⟩ :=
    MacroWindow.local_step_jccTaken (by rw [f2]; exact hops) ho2 hcond2 (τ.step (i + 2) (hin.le (by omega)))
  have hq3_eq : q3 = lp_rerr.val := by
    obtain ⟨l', hl', heq⟩ := hlp.2 l_rerr.val lp_rerr hlp_rerr hlbl_rerr
    rcases heq with heq | _
    · exact huniq l_rerr q3 lp_rerr.val hq3_lbl (by rwa [UScalar.eq_of_val_eq heq] at hl')
    · have := hbelow q3 l_rerr hq3_lbl; have := hlp.1; omega
  have f3 : (τ.st (i + 3)).func = (τ.st i).func := by rw [e3]; exact f2
  have p3 : (τ.st (i + 3)).m.pc = lp_rerr.val := by rw [e3]; exact hq3_eq
  have ho3 : opOf P (τ.st (i + 3)) = some (.Label l_rerr) := by
    change P.prog.opAt (τ.st (i + 3)).func (τ.st (i + 3)).m.pc = _
    rw [f3, p3, at_, ← hq3_eq]; exact hq3_lbl
  rcases Nat.lt_or_ge m (i + 4) with hm | hm
  · obtain rfl : m = i + 3 := by omega
    exact ⟨f3, .inr (.inr (.inl ⟨rfl, ho3⟩))⟩
  have e4 := MacroWindow.local_step_label (by rw [f3]; exact hops) ho3 (τ.step (i + 3) (hin.le (by omega)))
  have f4 : (τ.st (i + 4)).func = (τ.st i).func := by rw [e4]; exact f3
  have p4 : (τ.st (i + 4)).m.pc = lp_rerr.val + 1 := by rw [e4]; simp [MState.adv, p3]
  have ho4 : opOf P (τ.st (i + 4)) = some (.MovRI d_nv imm_nv) := by
    change P.prog.opAt (τ.st (i + 4)).func (τ.st (i + 4)).m.pc = _
    rw [f4, p4, at_]; exact hmov
  rcases Nat.lt_or_ge m (i + 5) with hm | hm
  · obtain rfl : m = i + 4 := by omega
    exact ⟨f4, .inr (.inr (.inr (.inl ⟨rfl, ho4, by rw [p4]; omega⟩)))⟩
  have e5 := MacroWindow.local_step_movRI (by rw [f4]; exact hops) ho4 (τ.step (i + 4) (hin.le (by omega)))
  have f5 : (τ.st (i + 5)).func = (τ.st i).func := by rw [e5]; exact f4
  have p5 : (τ.st (i + 5)).m.pc = lp_rerr.val + 2 := by rw [e5]; simp [MState.adv, MState.set]; omega
  have ho5 : opOf P (τ.st (i + 5)) = some (.Jmp l_chk) := by
    change P.prog.opAt (τ.st (i + 5)).func (τ.st (i + 5)).m.pc = _
    rw [f5, p5, at_]; exact hjmp
  rcases Nat.lt_or_ge m (i + 6) with hm | hm
  · obtain rfl : m = i + 5 := by omega
    exact ⟨f5, .inr (.inr (.inr (.inr (.inl ⟨rfl, ho5, by rw [p5]; omega⟩))))⟩
  obtain ⟨q6, hq6_lbl, e6⟩ :=
    MacroWindow.local_step_jmp (by rw [f5]; exact hops) ho5 (τ.step (i + 5) (hin.le (by omega)))
  have hq6_eq : q6 = q.val + 4 := huniq l_chk q6 (q.val + 4) hq6_lbl hlbl_chk
  have f6 : (τ.st (i + 6)).func = (τ.st i).func := by rw [e6]; exact f5
  have p6 : (τ.st (i + 6)).m.pc = q.val + 4 := by rw [e6]; exact hq6_eq
  have ho6 : opOf P (τ.st (i + 6)) = some (.Label l_chk) := by
    change P.prog.opAt (τ.st (i + 6)).func (τ.st (i + 6)).m.pc = _
    rw [f6, p6, at_]; exact hlbl_chk
  rcases Nat.lt_or_ge m (i + 7) with hm | hm
  · obtain rfl : m = i + 6 := by omega
    exact ⟨f6, .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, ho6⟩)))))⟩
  have e7 := MacroWindow.local_step_label (by rw [f6]; exact hops) ho6 (τ.step (i + 6) (hin.le (by omega)))
  have f7 : (τ.st (i + 7)).func = (τ.st i).func := by rw [e7]; exact f6
  have p7 : (τ.st (i + 7)).m.pc = q.val + 5 := by rw [e7]; simp [MState.adv, p6]
  have ho7 : opOf P (τ.st (i + 7)) = some (.CmpRI (P.W (τ.st i).func).p0.ri.cret imm_chk) := by
    change P.prog.opAt (τ.st (i + 7)).func (τ.st (i + 7)).m.pc = _
    rw [f7, p7, at_]; exact hcmp1
  rcases Nat.lt_or_ge m (i + 8) with hm | hm
  · obtain rfl : m = i + 7 := by omega
    exact ⟨f7, .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, ho7, by rw [p7]; omega⟩))))))⟩
  obtain rfl : m = i + 8 := by omega
  obtain ⟨-, e8⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho7 (τ.step (i + 7) (hin.le (by omega)))
  have f8 : (τ.st (i + 8)).func = (τ.st i).func := by rw [e8]; exact f7
  have p8 : (τ.st (i + 8)).m.pc = q.val + 6 := by
    rw [e8]; simp [MState.adv, MState.setFlags, p7]
  have ho8 : opOf P (τ.st (i + 8)) = some (.Jcc .Eq h1) := by
    change P.prog.opAt (τ.st (i + 8)).func (τ.st (i + 8)).m.pc = _
    rw [f8, p8, at_]; exact hj2
  exact ⟨f8, .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, ho8, by rw [p8]; omega⟩))))))⟩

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
  have hnd : ¬ InHandler P R.T.st k.1 := by
    rintro ⟨q, hq1, hq9, hresq, hz⟩
    have res_call_h : ∀ {s : MachEv.State World} {op : beamc_core.mach.MachOp},
        AtHandlerResolver P s → opOf P s = some op →
        (∃ f n, op = .CallFunc f n) ∨ (∃ n, op = .CallRt .ApplyMfa n) ∨ ∃ n, op = .CallRt .ApplyFun n := by
      rintro s op ⟨⟨c, hcal, hr⟩, -⟩ ho
      have ho' : P.prog.opAt s.func s.m.pc = some op := ho
      unfold MachEv.AbiTable.calleeAt at hcal
      rw [ho'] at hcal
      split at hcal
      · rename_i sym n e
        cases hcal
        rcases hr with h | h | h
        · cases h
        · cases h; exact .inr (.inl ⟨n, Option.some.inj e⟩)
        · cases h; exact .inr (.inr ⟨n, Option.some.inj e⟩)
      · cases hcal
        rcases hr with h | h | h <;> cases h
      · rename_i f n e
        exact .inl ⟨f, n, Option.some.inj e⟩
      · cases hcal
    obtain ⟨l_rerr, l_chk, h1l, d_nv, imm_nv, imm_chk, hrns, hrc, hcc, hops_q⟩ :=
      handler_ops_at S.prod (τ := EmptyWire.trajOf R) (WTrace.hop_in hop).1 hq1 (by omega : k.1 < q + 9) hresq hz
    have hops_q' : ∀ m, q < m → m ≤ k.1 →
        (R.T.st m).func = (R.T.st q).func ∧
        ((m = q + 1 ∧ opOf P (R.T.st m) = some (.CmpRI (P.W (R.T.st q).func).p0.ri.cret 0#i32) ∧ (R.T.st m).m.pc ≠ 0) ∨
         (m = q + 2 ∧ opOf P (R.T.st m) = some (.Jcc .Eq l_rerr) ∧ (R.T.st m).m.pc ≠ 0) ∨
         (m = q + 3 ∧ opOf P (R.T.st m) = some (.Label l_rerr)) ∨
         (m = q + 4 ∧ opOf P (R.T.st m) = some (.MovRI d_nv imm_nv) ∧ (R.T.st m).m.pc ≠ 0) ∨
         (m = q + 5 ∧ opOf P (R.T.st m) = some (.Jmp l_chk) ∧ (R.T.st m).m.pc ≠ 0) ∨
         (m = q + 6 ∧ opOf P (R.T.st m) = some (.Label l_chk)) ∨
         (m = q + 7 ∧ opOf P (R.T.st m) = some (.CmpRI (P.W (R.T.st q).func).p0.ri.cret imm_chk) ∧ (R.T.st m).m.pc ≠ 0) ∨
         (m = q + 8 ∧ opOf P (R.T.st m) = some (.Jcc .Eq h1l) ∧ (R.T.st m).m.pc ≠ 0)) := hops_q
    obtain ⟨hf_kq, ho_k⟩ := hops_q' k.1 hq1 (Nat.le_refl _)
    have hfg : (R.T.st k.1).func = g := hpc.1.trans (S.shared g hg).2.2.2.2.2
    have hfq : (R.T.st q).func = g := hf_kq.symm.trans hfg
    change mach_verify.segprod.stub_at (P.W (R.T.st q).func).p0 (P.W (R.T.st q).func).mf l_rerr = ok none at hrns
    change mach_verify.segprod.cut_of (P.W (R.T.st q).func).p0 l_rerr = ok opt_verify.seg.NONE at hrc
    change mach_verify.segprod.cut_of (P.W (R.T.st q).func).p0 l_chk = ok opt_verify.seg.NONE at hcc
    rw [hfq] at hrns hrc hcc
    rcases hb with ⟨⟨hlt, e, he, hpc'⟩, -⟩ | ⟨i_s, sb, hi_s, hat_s, hbk_s, hno_s⟩ | ⟨i_w, hres_w, hi_w⟩ | h |
        ⟨i_m, hk_eq, ⟨-, -, -, -, nhj⟩ | ⟨op', ho', he⟩ | ⟨q', c', l', hpq', -, -, hrh', hop', -⟩ | hchk⟩
    · have he' : e < (P.X g).cert.cut.cuts.val.length := by rwa [← hfg]
      have hpc'' : (R.T.st k.1).m.pc = cutPc (P.X g) e := by rwa [← hfg]
      have at_ : ∀ m, P.prog.opAt g m = (P.W g).mf.ops.val[m]? := by
        intro m; simp [MachEv.Prog.opAt, (S.fn g hg).table.code]
      have cut_lbl_ne0 : ∀ {op_k : beamc_core.mach.MachOp}, opOf P (R.T.st k.1) = some op_k →
          (R.T.st k.1).m.pc ≠ 0 → ∃ l', op_k = .Label l' := by
        intro op_k hok hne0
        have hok' : (P.W g).mf.ops.val[cutPc (P.X g) e]? = some op_k := by
          change P.prog.opAt (R.T.st k.1).func (R.T.st k.1).m.pc = some op_k at hok
          rw [hfg, hpc'', at_] at hok; exact hok
        have hcl := cutLabels_of (S.facts g hg) (S.fn g hg).entry e he'
        obtain ⟨l', hl'⟩ := hcl.1 (by rwa [← hpc''])
        rw [hl'] at hok'
        exact ⟨l', (Option.some.inj hok').symm⟩
      have cut_lbl_eq : ∀ {l' : U32}, opOf P (R.T.st k.1) = some (.Label l') →
          ∃ cc, mach_verify.segprod.cut_of (P.W g).p0 l' = ok cc ∧ cc ≠ opt_verify.seg.NONE := by
        intro l' hok
        have hok' : (P.W g).mf.ops.val[cutPc (P.X g) e]? = some (.Label l') := by
          change P.prog.opAt (R.T.st k.1).func (R.T.st k.1).m.pc = some (.Label l') at hok
          rw [hfg, hpc'', at_] at hok; exact hok
        exact (cutLabels_of (S.facts g hg) (S.fn g hg).entry e he').2 l' hok'
      rcases ho_k with ⟨_, ho, hne0⟩ | ⟨_, ho, hne0⟩ | ⟨_, ho⟩ | ⟨_, ho, hne0⟩ | ⟨_, ho, hne0⟩ | ⟨_, ho⟩ |
          ⟨_, ho, hne0⟩ | ⟨_, ho, hne0⟩
      · obtain ⟨_, h⟩ := cut_lbl_ne0 ho hne0; cases h
      · obtain ⟨_, h⟩ := cut_lbl_ne0 ho hne0; cases h
      · obtain ⟨cc, hcc_l, hne_l⟩ := cut_lbl_eq ho
        rw [hrc] at hcc_l; exact hne_l (Result.ok_injective hcc_l).symm
      · obtain ⟨_, h⟩ := cut_lbl_ne0 ho hne0; cases h
      · obtain ⟨_, h⟩ := cut_lbl_ne0 ho hne0; cases h
      · obtain ⟨cc, hcc_l, hne_l⟩ := cut_lbl_eq ho
        rw [hcc] at hcc_l; exact hne_l (Result.ok_injective hcc_l).symm
      · obtain ⟨_, h⟩ := cut_lbl_ne0 ho hne0; cases h
      · obtain ⟨_, h⟩ := cut_lbl_ne0 ho hne0; cases h
    · rcases Nat.lt_or_ge i_s q with hlt_s | hge_s
      · have hst_q : InStub P R.T.st q := ⟨i_s, sb, hlt_s, hat_s, fun m a b => hno_s m a (by omega)⟩
        obtain ⟨op_q, ho_q, hsl⟩ := r.stub q (fun n hn => by have := (WTrace.hop_in hop).1 n hn; omega) hst_q
        rcases res_call_h hresq ho_q with ⟨f, n, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> subst h
        · simp [BeamcProofs.RouteB.Checker.StubBounds.StubLike] at hsl
          exact hsl.1 f n rfl rfl
        · simp [BeamcProofs.RouteB.Checker.StubBounds.StubLike] at hsl
        · simp [BeamcProofs.RouteB.Checker.StubBounds.StubLike] at hsl
      · rcases Nat.eq_or_lt_of_le hge_s with rfl | hgt_s
        · obtain ⟨_, _, ho_s, -⟩ := hat_s
          rcases res_call_h hresq ho_s with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
        · obtain ⟨hf_s, ho_s⟩ := hops_q' i_s hgt_s (by omega)
          obtain ⟨_, _, ho_at, hst_at⟩ := hat_s
          rcases ho_s with ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho⟩ | ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho⟩ |
              ⟨_, ho, _⟩ | ⟨_, ho, _⟩
          · rw [ho] at ho_at; cases ho_at
          · rw [ho] at ho_at
            have := (beamc_core.mach.MachOp.Jcc.inj (Option.some.inj ho_at)).2
            subst this; rw [hf_s, hfq, hrns] at hst_at; cases Result.ok_injective hst_at
          · rw [ho] at ho_at; cases ho_at
          · rw [ho] at ho_at; cases ho_at
          · rw [ho] at ho_at; cases ho_at
          · rw [ho] at ho_at; cases ho_at
          · rw [ho] at ho_at; cases ho_at
          · omega
    · rcases Nat.lt_or_ge i_w q with hlt_w | hge_w
      · have hq_le : q ≤ i_w + 3 := by rcases hi_w with h | ⟨h, _⟩ <;> omega
        obtain ⟨_, _, -, op_w, ho_w, h4_w⟩ :=
          MacroWindow.resolver_at S.prod (τ := EmptyWire.trajOf R) (j := q)
            (fun n hn => by have := (WTrace.hop_in hop).1 n hn; omega) hres_w hlt_w (by omega)
        have ho_w' : opOf P (R.T.st q) = some op_w := ho_w
        rcases res_call_h hresq ho_w' with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> subst h <;>
          (rcases h4_w with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, ⟨_, _, h⟩ | ⟨_, h⟩⟩ <;> cases h)
      · rcases Nat.eq_or_lt_of_le hge_w with rfl | hgt_w
        · exact hres_w.2 hz
        · have hne_w := (MacroWindow.handler_state S.prod (τ := EmptyWire.trajOf R) (j := i_w)
            (fun n hn => by have := (WTrace.hop_in hop).1 n hn; omega) hgt_w
            (by rcases hi_w with h | ⟨h, _⟩ <;> omega) hresq hz).2.1
          obtain ⟨c_w, hcal_w, -⟩ := hres_w.1.1
          change P.tbl.calleeAt P.prog (R.T.st i_w).func (R.T.st i_w).m.pc = none at hne_w
          rw [hne_w] at hcal_w; cases hcal_w
    · exact np h
    · exact nhj ⟨q, hq1, hq9, hresq, hz⟩
    · rcases Nat.eq_or_lt_of_le (show q ≤ i_m by omega) with rfl | hgt_m
      · rcases res_call_h hresq ho' with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> subst h <;> cases he
      · obtain ⟨_, ho_m⟩ := hops_q' i_m hgt_m (by omega)
        rcases ho_m with ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho⟩ | ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho⟩ |
            ⟨_, ho, _⟩ | ⟨_, ho, _⟩ <;>
          (rw [ho] at ho'; cases Option.some.inj ho'; cases he)
    · rcases Nat.eq_or_lt_of_le (show q ≤ i_m by omega) with rfl | hgt_m
      · rcases res_call_h hresq hop' with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      · obtain ⟨hf_m, ho_m⟩ := hops_q' i_m hgt_m (by omega)
        rcases ho_m with ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho⟩ | ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho⟩ |
            ⟨_, ho, _⟩ | ⟨_, ho, _⟩
        · rw [ho] at hop'; cases hop'
        · rw [ho] at hop'
          have := (beamc_core.mach.MachOp.Jcc.inj (Option.some.inj hop')).2
          subst this
          have hfn_m : P.prog.funcs[(R.T.st i_m).func]? = some (P.W (R.T.st i_m).func).mf.ops.val := by
            rw [hf_m, hfq]; exact (S.fn g hg).table.code
          have hj_m : (P.W (R.T.st i_m).func).mf.ops.val[q'.val + 6]? = some (.Jcc .Eq l_rerr) := by
            have : P.prog.opAt (R.T.st i_m).func (R.T.st i_m).m.pc = some (.Jcc .Eq l_rerr) := ho
            rw [hpq'] at this
            simp only [MachEv.Prog.opAt, hfn_m, Option.bind_eq_bind, Option.bind_some] at this
            exact this
          obtain ⟨cc, hcc_r, hne_r⟩ := h1_cut_of_handler hrh' hj_m
          rw [hf_m, hfq, hrc] at hcc_r
          exact hne_r (Result.ok_injective hcc_r).symm
        · rw [ho] at hop'; cases hop'
        · rw [ho] at hop'; cases hop'
        · rw [ho] at hop'; cases hop'
        · rw [ho] at hop'; cases hop'
        · rw [ho] at hop'; cases hop'
        · omega
    · rcases hchk with ⟨i0, heq, ⟨⟨c0, hcal0, hcr0⟩, q0, hq0, hsh0⟩, hz0⟩
      have hlen_k : InLen (EmptyWire.trajOf R).len k.1 := (WTrace.hop_in hop).1
      obtain ⟨hpc6, hfn6, -⟩ := MacroWindow.handler_chk S.prod (τ := EmptyWire.trajOf R)
        (by rw [← heq]; exact hlen_k) ⟨⟨c0, hcal0, hcr0⟩, q0, hq0, hsh0⟩ hz0
      dsimp only [EmptyWire.trajOf] at hpc6 hfn6
      obtain ⟨-, hres0⟩ := BeamcProofs.Sim.F0.step_call' hcal0 (R.T.step i0 (hlen_k.le (by omega)))
      obtain ⟨hres0', -, -⟩ := hres0
      rw [S.prod.next c0 hcr0] at hres0'
      obtain ⟨-, hfn0, -⟩ := hres0'
      obtain ⟨ops0, hops0⟩ : ∃ ops, P.prog.funcs[(R.T.st i0).func]? = some ops := by
        cases hf' : P.prog.funcs[(R.T.st i0).func]? with
        | some ops => exact ⟨ops, rfl⟩
        | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf'] at hcal0
      have hmf0 := S.prod.ops _ _ hops0
      obtain ⟨hlp0, hbelow0, -, -⟩ := S.prod.tramp _ _ hops0
      obtain ⟨_, -, l_chk0, -, -, -, -, imm_chk0, -, -, -, -, -, -, -, hlbl_chk0, hcmp_chk0, -, -⟩ :=
        MacroWindow.resolver_tramp_spec hsh0 hlp0 hbelow0
      have hfn_i0 : (R.T.st i0).func = g := (hfn6.trans hfn0).symm.trans (by rw [← heq]; exact hfg)
      have hop_k : opOf P (R.T.st k.1) = some (.Label l_chk0) := by
        rw [heq]
        show P.prog.opAt (R.T.st (i0 + 6)).func (R.T.st (i0 + 6)).m.pc = _
        rw [hfn6.trans hfn0, hpc6, hq0]
        simp [MachEv.Prog.opAt, hops0, hmf0, hlbl_chk0]
      rcases ho_k with ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho⟩ | ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho⟩ |
          ⟨_, ho, _⟩ | ⟨_, ho, _⟩
      · rw [ho] at hop_k; cases hop_k
      · rw [ho] at hop_k; cases hop_k
      · obtain ⟨⟨cq, hcalq, hcrq⟩, qq, hqq, hshq⟩ := hresq
        obtain ⟨opsq, hopsq⟩ : ∃ ops, P.prog.funcs[(R.T.st q).func]? = some ops := by
          cases hf' : P.prog.funcs[(R.T.st q).func]? with
          | some ops => exact ⟨ops, rfl⟩
          | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf'] at hcalq
        have hmfq := S.prod.ops _ _ hopsq
        obtain ⟨hlpq, hbelowq, huniq_q, -⟩ := S.prod.tramp _ _ hopsq
        obtain ⟨_, l_rerr', -, -, lp_rerr', d_nv', imm_nv', -, hj1', hlp_rerr', hlbl_rerr', -, hmov', -, -, -, -, -, -⟩ :=
          MacroWindow.resolver_tramp_spec hshq hlpq hbelowq
        have hl_eq : l_rerr = l_rerr' := by
          have := (hops_q' (q + 2) (by omega) (by omega)).2
          rcases this with ⟨he, _, _⟩ | ⟨_, ho2, _⟩ | ⟨he, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
          all_goals (try omega)
          have hfn2 : (R.T.st (q + 2)).func = g := (hops_q' (q + 2) (by omega) (by omega)).1.trans hfq
          obtain ⟨-, hresq'⟩ := BeamcProofs.Sim.F0.step_call' hcalq (R.T.step q (hlen_k.le (by omega)))
          obtain ⟨hresq'', -, -⟩ := hresq'
          rw [S.prod.next cq hcrq] at hresq''
          have hpc1_q : (R.T.st (q + 1)).m.pc = qq.val + 1 := by
            simpa [hqq, MState.goto] using hresq''.1
          have ho1_q : P.prog.opAt (R.T.st (q + 1)).func (R.T.st (q + 1)).m.pc =
              some (.CmpRI (P.W (R.T.st q).func).p0.ri.cret 0#i32) := by
            have h1' := (hops_q' (q + 1) (by omega) (by omega)).2
            rcases h1' with ⟨_, h1', _⟩ | ⟨he, _, _⟩ | ⟨he, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
            · exact h1'
            all_goals omega
          obtain ⟨-, e2_q⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho1_q (R.T.step (q + 1) (hlen_k.le (by omega)))
          have hpc2_q : (R.T.st (q + 2)).m.pc = qq.val + 2 := by
            rw [e2_q]; simp [MState.adv, MState.setFlags, hpc1_q]
          have ho2' : (P.W (R.T.st q).func).mf.ops.val[qq.val + 2]? = some (.Jcc .Eq l_rerr) := by
            have : P.prog.opAt (R.T.st (q + 2)).func (R.T.st (q + 2)).m.pc = some (.Jcc .Eq l_rerr) := ho2
            rw [hfn2, hpc2_q, ← hfq] at this
            simpa [MachEv.Prog.opAt, hopsq, hmfq] using this
          exact (beamc_core.mach.MachOp.Jcc.inj (Option.some.inj (ho2'.symm.trans hj1'))).2
        have hpc_k_eq : (R.T.st k.1).m.pc = lp_rerr'.val := by
          have ho_r : (P.W (R.T.st q).func).mf.ops.val[(R.T.st k.1).m.pc]? = some (.Label l_rerr') := by
            have : P.prog.opAt (R.T.st k.1).func (R.T.st k.1).m.pc = some (.Label l_rerr) := ho
            rw [hfg, ← hfq, hl_eq] at this
            simpa [MachEv.Prog.opAt, hopsq, hmfq] using this
          obtain ⟨l', hl', heq'⟩ := hlpq.2 l_rerr'.val lp_rerr' hlp_rerr' hlbl_rerr'
          rcases heq' with heq' | hlast
          · exact huniq_q l_rerr' _ lp_rerr'.val ho_r (by rwa [UScalar.eq_of_val_eq heq'] at hl')
          · have := hbelowq (R.T.st k.1).m.pc l_rerr' ho_r; have := hlpq.1; omega
        have hpc_k_eq0 : (R.T.st k.1).m.pc = q0.val + 4 := by
          rw [heq, hpc6, hq0]
        have hnext_mov : (P.W g).mf.ops.val[(R.T.st k.1).m.pc + 1]? = some (.MovRI d_nv' imm_nv') := by
          rw [hpc_k_eq, ← hfq]; exact hmov'
        have hnext_cmp : (P.W g).mf.ops.val[(R.T.st k.1).m.pc + 1]? =
            some (.CmpRI (P.W g).p0.ri.cret imm_chk0) := by
          rw [hpc_k_eq0, ← hfn_i0]; exact hcmp_chk0
        rw [hnext_mov] at hnext_cmp; cases hnext_cmp
      · rw [ho] at hop_k; cases hop_k
      · rw [ho] at hop_k; cases hop_k
      · omega
      · omega
      · omega
  refine ⟨hres, r.noStub S trav hop, np,
    RaisingRun.unw_of (τ := EmptyWire.trajOf R) S.prod S.thunk r.frames r.pc (WTrace.hop_in hop).1 (RunBounds.hop_running hop)
      hg (S.fn g hg).table (hpc.1.trans (S.shared g hg).2.2.2.2.2) hpc nr, hnd⟩

/-- **The word at a tail builtin resolver's `TailJmpInd`** (`RunBounds.xret_tail`). -/
theorem RunStat.tailXret {row : MachEv.AbiRow} {sigs : Sigs} (S : ProgStat P mabi row sigs) (r : RunStat R)
    {g : Nat} (hg : g < P.nfun) {k k' : Nat × Nat} {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k')
    (hf : (R.T.st k.1).func = g) (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (ok' : CallOk (P.W g).p0 cl)
    (tl : TailRes (P.W g) cl) {f n : U32} (hop' : cl.op = .CallFunc f n) (hp : (R.T.st k.1).m.pc = cl.pos.val + 4)
    (hbif : ∃ (ci : Usize) (j : Nat), ci.val < (P.X g).segs.val.length ∧ (P.W g).C ci j = some cl ∧
      RunBounds.TailBif P g cl) :
    (R.T.st k.1).m.regs cl.pB.ri.cret.val = P.prog.xret :=
  RunBounds.xret_tail (τ := EmptyWire.trajOf R) S.prod S.arch r.frames r.pc (WTrace.hop_in hop).1
    (RunBounds.hop_running hop) S.thunk r.xret (S.fn g hg).table hf ok' tl hop' hp hbif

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
    ¬ InStub P R.T.st k'.1 ∧ (R.T.st k'.1).func = g ∧ ¬ Raising P R.T.st k'.1 ∧ ¬ InWindow P R.T.st k'.1 ∧
      ¬ InHandler P R.T.st k'.1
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
  /-- A direct call has no local exception check or label trampoline. -/
  nlc : P.kind g p i = .call → ∀ q f n, AtDirect P g (R.T.st k.1) q f n →
    ¬ MacroBounds.LocalCheckOrLabel P g q
  /-- The walk after the call holds where the callee returned. -/
  resume : P.kind g p i = .call → ∀ {pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl f n},
    CallHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm
      args cl f n → ∀ ct kr, R.Returns k kr → R.Trav g c k0 (i + 1) (kr, 0) →
    TgtBack P mabi row ⟨g, c, chOf p (i + 1), eC, pin, k0, k, movePc (R.T.st k.1) cl.pos.val, ct⟩ (R.T.st kr) →
    ∀ ts vs, ResTys P ⟨g, c, chOf p (i + 1), eC, pin, k0, k, movePc (R.T.st k.1) cl.pos.val, ct⟩ ts →
    ts = [.Term] →
    (RetRepr (MachEv.heapView P.arch P.prog (R.T.st kr)) ((R.T.st kr).m.regs P.arch.retReg) ts vs ∨
      ((R.T.st kr).m.regs P.arch.retReg = MachEv.theNonValue ∧ LocalCheck P g cl.pos.val)) →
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
  /-- What a call of `IsFunctionArity` (`CallRt Prim`, code `2`) did. -/
  funArity : P.kind g p i = .rtcall → ∀ ci y cl, RtAt P g pin (R.T.st k.1) ci y cl → ¬ NotFunArity cl →
    k.2 = R.E k.1 →
    (∀ land : BeamcProofs.RouteB.Checker.RtcallClause.Landed R g k k', (¬ R.Cut k' ∧ (R.T.st k'.1).frames.length = (R.T.st k.1).frames.length ∧
      ¬ R.U k'.1) ∧ EmptyPos (P.X g) (P.W g) R.Cut c (push π i (p.choice i)) (i + 1) k') →
    (∃ pi ar0 w0 t ch, BeamcProofs.CertCheck.CutChecked.RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      t[i]? = some (y.2.2.1.step.val, ch)) →
    ∃ σs' evs, (semW P mabi R).erase evs = (semW P mabi R).erase ev ∧ (semW P mabi R).SrcPlus σs evs σs' ∧
      (wholeChecked P mabi R (StackR P mabi R row)).Contract (wc (.resume g c (chOf p (i + 1)))) σs' k'
  /-- What another runtime call did. -/
  out : P.kind g p i = .rtcall → ∀ ci y cl σ1 tr1, RtAt P g pin (R.T.st k.1) ci y cl → NotArith cl →
    NotFunArity cl → k.2 = R.E k.1 →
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
  obtain ⟨p, hp, hx, arm⟩ := ArmPath.arm_path S.facts S.prod.ops r.B r.Cut r.E r.frames r.pc S.thunk r.abs (EmptyMoved.hnd_of S.prod (τ := EmptyWire.trajOf R)) (EmptyMoved.htr_of S.prod r.frames r.pc (τ := EmptyWire.trajOf R)) hg G.table CL G.room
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
        (fun m hm hst => r.stub m (fun n hn => Nat.le_of_lt (Nat.lt_of_lt_of_le hm ((WTrace.hop_in hop).2 n hn))) hst)
    · have hl : ¬ i + 1 < p.shape.len := Nat.not_lt.mpr hl
      exact EdgeArm.plain_edge R0 CutStepGlue.gcGrows S.facts r.B r.Cut r.U r.E r.frames r.pc S.thunk S.prod.ops r.abs
        (EmptyMoved.hnd_of S.prod (τ := EmptyWire.trajOf R))
        (EmptyMoved.htr_of S.prod r.frames r.pc (τ := EmptyWire.trajOf R)) S.shared hg
        G.table CL F.link F.lits G.ri G.edge G.fwd S.trace G.segs hop stubB trav ep hI hno br hp hx hl hk
        (by rw [(S.shared g hg).1]; exact M.al8)
        (by rw [(S.shared g hg).1, G.mabi]; exact M'.sep) (by rw [(S.shared g hg).2.1, G.mabi]; exact M'.osep)
        (by rw [(S.shared g hg).2.1]; exact M'.omem) hs.1 hs.2.1 S.ret.nr S.ret.fc hs.2.2
  · rcases hk with hk | hk
    · exact CallClause.call_clause R0 CutStepGlue.gcGrows S.facts r.B r.Cut r.U r.E r.frames r.pc S.thunk S.prod.ops r.abs (EmptyMoved.hnd_of S.prod (τ := EmptyWire.trajOf R)) (EmptyMoved.htr_of S.prod r.frames r.pc (τ := EmptyWire.trajOf R)) S.shared
        S.trace S.ret.nr S.call hg G.table G.segs CL G.call G.edge G.ri G.callees G.room G.args
        (fun ci n cl h => (G.rets ci n cl h).imp fun _ h => ⟨h.1, h.2.1⟩) G.tie hop stubB trav ep hI (G.grow i)
        br hp hx hk M.al8 hs ctx (A.nlc hk) (A.site hk) (fun _ _ _ _ => M.sep) (A.resume hk) S.rets (A.homes hk)
        (fun _ h => r.opens h _ _) A.regions
        ⟨M'.sep, M'.osep, M'.omem⟩
    · exact TailClause.tail_clause R0 CutStepGlue.gcGrows S.facts r.B r.Cut r.U r.E r.frames r.pc S.thunk S.prod.ops r.abs (EmptyMoved.hnd_of S.prod (τ := EmptyWire.trajOf R)) (EmptyMoved.htr_of S.prod r.frames r.pc (τ := EmptyWire.trajOf R)) S.shared
        S.trace S.ret.nr S.tail hg G.table G.segs G.fwd CL F.link F.lits G.edge G.ri G.callees G.room G.args hop stubB
        trav ep hI hno (G.grow i) br hp hx hk M.al8
        (fun a h1 h2 y hy1 hy2 => M.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) M.sep.1)) hs ctx A.regions
        ⟨M'.sep, M'.osep, M'.omem⟩
  · exact RetClause.ret_clause R0 CutStepGlue.gcGrows S.facts r.B r.Cut r.U r.E r.frames r.pc S.thunk S.prod.ops r.abs (EmptyMoved.hnd_of S.prod (τ := EmptyWire.trajOf R)) (EmptyMoved.htr_of S.prod r.frames r.pc (τ := EmptyWire.trajOf R)) S.shared
      S.trace S.ret (fun g hg => ⟨(S.fn g hg).table, (S.fn g hg).segs, (S.fn g hg).fwd⟩) hg CL F.link F.lits G.edge
      G.room G.rets (S.prod.cret g) G.mabi S.xret hop stubB trav ep hI hno (G.grow i) br hp hx hk M.al8
      (fun a h1 h2 y hy1 hy2 => M.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) M.sep.1)) hs
      (r.tailXret S hg hop)
      (RaisingRun.retSafe_of S.prod S.thunk r.frames) (S.rets g hg)
  · exact RaiseClause.raise_step R0 CutStepGlue.gcGrows S.facts S.unw S.arch S.prod r.B r.Cut r.E r.frames r.pc S.thunk
      r.abs S.shared S.trace S.keep S.exc hg G.table G.segs G.fwd
      (fun g hg => cutLabels_of (S.facts g hg) (S.fn g hg).entry) F.link F.lits G.edge G.room G.args hop stubB trav
      ep hI hno (G.grow i) br hp hx hk M.al8
      (fun a h1 h2 y hy1 hy2 => M.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) M.sep.1)) (A.raise hk) hs.1.2.2.2.2.1
      (A.raiseLand hk)
  · exact RtcallClause.rtcall_clause R0 CutStepGlue.gcGrows S.facts S.unw S.arch S.prod r.B r.Cut r.U r.E r.frames r.pc
      S.thunk r.abs S.shared S.trace S.keep S.exc0 (fun g ops h => S.lp g (S.all g ops h))
      (fun g ops h => S.below g (S.all g ops h)) hg G.table G.segs
      (fun g hg => cutLabels_of (S.facts g hg) (S.fn g hg).entry) G.call G.room hop stubB trav ep hI (G.grow i)
      br hs.1.1.1 hp hx hk hs.2.1 S.ret.nr hs.2.2 hsafe hs.1.2.2.2.2.1 hs.1.2.2.2.2.2.pos
      (fun h => G.edge.heap (by rwa [show BeamcCore.CertCheck.ssa_sym.sym.NONE = BeamcCore.Opt.ssa_sym.sym.NONE by
        rw [BeamcCore.CertCheck.ssa_sym.sym.NONE, BeamcCore.Opt.ssa_sym.sym.NONE]]))
      (by rw [(S.shared g hg).1]; exact M.al8)
      (by rw [(S.shared g hg).1]; exact fun a h1 h2 y hy1 hy2 => M.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) M.sep.1))
      (A.arith hk) (A.funArity hk) (A.out hk) (fun _ h => r.opens h _ _)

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
  obtain ⟨p, hp, hx, arm⟩ := ArmPath.arm_path S.facts S.prod.ops r.B r.Cut r.E r.frames r.pc S.thunk r.abs (EmptyMoved.hnd_of S.prod (τ := EmptyWire.trajOf R)) (EmptyMoved.htr_of S.prod r.frames r.pc (τ := EmptyWire.trajOf R)) hg G.table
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
      (ent hs.2.1) hs.2.2 r.keep (fun m hm hst => r.stub m (fun n hn => Nat.le_of_lt (Nat.lt_of_lt_of_le hm ((WTrace.hop_in hop).2 n hn))) hst)).2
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
      K.cont.callHandler.isSome = true → LocalCheck P K.call.func K.call.m.pc)
    (hnlc : ∀ σs n (K : Kont World) (ks : List (Kont World)) eC g,
      UnwStacked P mabi R (StackR P mabi R row) σs n →
      Stacked P mabi R (StackR P mabi R row) eC (K :: ks) g (n, 0) →
      K.cont.callHandler = none → ¬ LocalCheck P K.call.func K.call.m.pc) :
    UnwStep P mabi R (StackR P mabi R row) := by
  obtain ⟨_, _, _, htbl⟩ := S.tbl
  have retCall : ∀ k (fr : BeamcProofs.Sim.MachFrame), InLen R.T.len k → fr ∈ (R.T.st k).frames →
      (∃ f n, P.prog.opAt fr.func (fr.retOp - 1) = some (.CallFunc f n)) ∨
        ∃ r n, P.prog.opAt fr.func (fr.retOp - 1) = some (.CallInd r n) := by
    intro k
    induction k with
    | zero => intro fr _ hfr; rw [r.frames] at hfr; cases hfr
    | succ k ih =>
      intro fr hin hfr
      have hst := R.T.step k hin
      have hst_fn : ∀ {s s' ev}, CutWholeRuns.edgeW P mabi s ev s' → ∀ fr ∈ s'.frames,
          fr ∈ s.frames ∨ (∃ f n, P.prog.opAt fr.func (fr.retOp - 1) = some (.CallFunc f n)) ∨
            ∃ r n, P.prog.opAt fr.func (fr.retOp - 1) = some (.CallInd r n) := by
        intro s s' ev h fr hfr
        cases h with
        | callFunc _ hop _ _ _ _ =>
          rcases List.mem_cons.mp hfr with rfl | hmem
          · exact .inr (.inl ⟨_, _, by simpa using hop⟩)
          · exact .inl hmem
        | callInd _ hop _ _ _ _ =>
          rcases List.mem_cons.mp hfr with rfl | hmem
          · exact .inr (.inr ⟨_, _, by simpa using hop⟩)
          · exact .inl hmem
        | ret _ _ hfrs _ _ _ => exact .inl (by rw [hfrs]; exact List.mem_cons_of_mem _ hfr)
        | xret _ _ _ hfrs _ _ _ => exact .inl (by rw [hfrs]; exact List.mem_cons_of_mem _ hfr)
        | rtCall _ _ _ hrow =>
          exact .inl (by
            unfold MachEv.RowSat at hrow
            generalize (P.tbl.row _).resumes = res at hrow
            cases res with
            | next => exact hrow.1.2.2.1 ▸ hfr
            | restart => simp [hrow.1.2.1] at hfr
            | poll => exact hrow.1.2.2.1 ▸ hfr)
        | _ => all_goals (try exact .inl hfr); (try exact .inl (by simpa using hfr))
      rcases hst_fn hst fr hfr with hmem | hcall
      · exact ih fr (hin.le (by omega)) hmem
      · exact hcall
  have enter := UnwindPos.enter_of S.unw S.arch r.B r.E S.prod
    (fun g hg => cutLabels_of (S.facts g hg) (S.fn g hg).entry)
    (fun g ops h => S.lp g (S.all g ops h))
    (fun g ops h => S.below g (S.all g ops h)) r.stub retCall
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
      (fun h => absurd h (by omega)) (fun h => absurd h (by omega))).1 hj1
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
          cases hfrs) (fun _ fr rest hfrs => by
          have hf := RetMach.top_frame st
          rw [hf] at hfrs
          cases hfrs
          have hu_k := hu
          rw [S.unw] at hu_k
          rcases UnwindPos.code_frames hu_k _ (by rw [hf]; exact List.mem_cons_self ..) with hp | hlc_k
          · exact hp
          · exfalso
            exact hnlc σs k.1 K ks eC g hst0 ⟨st, ent, pend⟩ hch (by simpa [CalleeRun.frameOf] using hlc_k))).2 hj1
        rw [← hk1, ← hev'] at hlast
        obtain ⟨σs', evs, hmv, hend⟩ := hlast
        refine ⟨σs', evs, hmv.imp (srcPlus_W R) id, ?_⟩
        rcases hend with ⟨hx, heq⟩ | ⟨L', hσ, ⟨hL', hu'⟩, heq⟩
        · exact .inl ⟨hx, heq⟩
        · refine .inr (.inl ⟨L', ?_, heq⟩)
          show WContract P R (StackR P mabi R row) (wc (.unwind L')) σs' k'
          simp only [WContract, dec_wc]
          obtain rfl : j = L - 1 := by omega
          refine ⟨hL', hu', ?_, ?_⟩
          · rw [hk1]
            refine enter L σs σs' L' k.1 hin hu hp hL' (by rw [← hk1]; exact hu')
              (fun fr rest hfrs => ?_)
            have hf := RetMach.top_frame st
            rw [hf] at hfrs
            cases hfrs
            have hu_k := hu
            rw [S.unw] at hu_k
            rcases UnwindPos.code_frames hu_k _ (by rw [hf]; exact List.mem_cons_self ..) with hp | hlc_k
            · exact hp
            · exfalso
              exact hnlc σs k.1 K ks eC g hst0 ⟨st, ent, pend⟩ hch (by simpa [CalleeRun.frameOf] using hlc_k)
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
        have hlc' : MacroBounds.LocalCheckOrLabel P (R.T.st (k.1 + 1)).func K.call.m.pc := by
          rw [hret_pos.1]
          exact hlc σs k.1 K ks eC g hst0 ⟨st, ent, pend⟩ (by rw [hch]; rfl)
        have hnp' : ¬ Raising P R.T.st (k.1 + 1) :=
          ResumeExc.not_raising_of_ret_localOrLabel S.prod hin hr hlc' hret_pos.2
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
