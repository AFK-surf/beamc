import BeamcProofs.CertCheck.BarNcWalk
import BeamcProofs.CertCheck.CsrHomesOk
import BeamcProofs.CertCheck.MovedCrossOf
import BeamcProofs.RouteB.Checker.ArithCode
import BeamcProofs.RouteB.Checker.RtOutMakeFun
import BeamcProofs.RouteB.Checker.RtOutRun
import BeamcProofs.RouteB.Checker.RtcallClause

/-!
# What a `BifAdd` / `BifSub` call did, on the run (`StepFacts.arith`; ARITH-CALL-RUN; LV)

At a `.rtcall` step whose call is `CallRt BifAdd` / `BifSub`, the machine's row runs OTP's mixed arithmetic on its two
arguments (`MachEv.RowSem.arith`), which neither collects nor suspends and leaves the world alone:

* `arithRes o va vb = .ok v`: the call returns a word representing `v` in `retReg`, lands at `pc + 1`, and runs
  silently; the target half uses `BarNcWalk.coh_barrier_nc` and `MovedCrossOf.movedCross_ncbar`.
* `arithRes o va vb = .error e`: the call returns `theNonValue` with `ExcOf ... e` (`rowThrows_arith`), and the folded
  window after it (`ArithCode.arith_code` + `ArithCode.fails_out_inv`) is an `ArithSite`.

The consumer is `StepsOwed.steps_owed`.
-/

namespace BeamcProofs.RouteB.Checker.RtOutArith

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.ArithStep (arithOp arithRes)
open BeamcProofs.CertCheck.BarrierRow (IsArith)
open BeamcProofs.CertCheck.BarNcWalk (NcMach coh_barrier_nc)
open BeamcProofs.CertCheck.CallMove
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutWalk (movedCross_ncbar)
open BeamcProofs.CertCheck.RetWord (pwOf)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.Walk (CohAtP Facts)
open BeamcProofs.CertCheck.WorldAhead (Ahead effect_of_quiet)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.ArithCode (arith_code fails_out_inv)
open BeamcProofs.RouteB.Checker.BarTgtRun (RetsOpen barrier_at)
open BeamcProofs.RouteB.Checker.CallHomes (homes_bar)
open BeamcProofs.RouteB.Checker.CallResume (NotArith seen_back)
open BeamcProofs.RouteB.Checker.Callee (homeCsr)
open BeamcProofs.RouteB.Checker.CutUnwind (PropSite RetSite)
open BeamcProofs.RouteB.Checker.CutUnwindEntry (rowThrows_arith)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptyMoved (step_of_trace)
open BeamcProofs.RouteB.Checker.EntryCsrOf (entryCsr_congr)
open BeamcProofs.RouteB.E2.CsrSlots (slotsSpec)
open BeamcProofs.RouteB.Checker.GcBifRun (BifStat)
open BeamcProofs.RouteB.Checker.GcRun (EpochOpens entry_inline row_run)
open BeamcProofs.RouteB.Checker.HeapMovesRun (MoveStat)
open BeamcProofs.RouteB.Checker.MachInv (RegHolds wArena)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.RtOutRun (bar_here cast64_inj)
open BeamcProofs.RouteB.Checker.RtcallClause
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.StayRunsOf (atrav_next macro_at)
open BeamcProofs.RouteB.Checker.StoreRun (RunHere limFacts_of tblFacts_of)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Sim.F0.CertBridge (MfIn)
open BeamcProofs.Sim.MachEv (Arch ArgsRepr heapView)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.Ext (ProcKeep)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-! ## The row and producer step -/

/-- `BifAdd` / `BifSub` in `RT_ENTRIES`: `result = .Arith`, non-collecting, `barrier = B_ADD` / `B_SUB`,
and `fail_sentinel = some TERM_THE_NON_VALUE`. -/
theorem arith_row {sym : beamc_core.mach.RtSym} (hs : sym = .BifAdd ∨ sym = .BifSub)
    {nt : BeamcCore.Mach.abi_names.native_thunk.NativeThunk}
    (hnt : abi_names.native_thunk.NativeThunk.from_rt sym = ok nt)
    {r : BeamcCore.Verify.mach_verify.linear.table.RtEntry}
    (hrow : mach_verify.linear.table.rt_row nt = ok (some r)) :
    r.result = .Arith ∧ IsArith r.barrier ∧
      arithOp r.barrier = (match sym with | .BifAdd => I64Op.add | _ => I64Op.sub) ∧
      r.fail_sentinel = some abi.TERM_THE_NON_VALUE := by
  have hnt' : nt = (match sym with | .BifAdd => .BifAdd | _ => .BifSub) := by
    rcases hs with rfl | rfl <;>
    · unfold abi_names.native_thunk.NativeThunk.from_rt at hnt
      simpa using (Result.ok_injective hnt).symm
  obtain ⟨a, ha, hmem, hkey⟩ := BeamcProofs.RouteB.E2.rt_row_sound hrow
  unfold mach_verify.linear.table.RT_ENTRIES at ha
  simp [BeamcProofs.RouteB.E2.ctx_exc, BeamcProofs.RouteB.E2.ctx_stack_limit, BeamcProofs.RouteB.E2.ctx_saved_sp,
    lift] at ha
  subst ha
  simp [Std.Array.make] at hmem
  rcases hs with rfl | rfl <;>
  · dsimp only at hnt'
    subst hnt'
    rcases hmem with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;>
      simp_all [IsArith, arithOp, mach_verify.segprod.B_ADD, mach_verify.segprod.B_SUB,
        mach_verify.linear.table.BAR_ADD, mach_verify.linear.table.BAR_SUB]

/-- For `BifAdd` / `BifSub`, `call_exc_value` accepts only `TERM_THE_NON_VALUE`. -/
theorem arith_exc_value {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {q : Usize} {sym : beamc_core.mach.RtSym} {n0 : U32} {k : U64}
    (hs : sym = .BifAdd ∨ sym = .BifSub) (hat : mf.ops.val[q.val]? = some (.CallRt sym n0))
    (h : mach_verify.segprod.call_exc_value p mf q k = ok true) : k = abi.TERM_THE_NON_VALUE := by
  unfold mach_verify.segprod.call_exc_value at h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, e⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hmo
  rw [List.getElem?_eq_getElem hlt, ← e] at hat
  cases hat
  dsimp only at h
  have h : mach_verify.segprod.rt_exc_value p mf q sym k = ok true := by
    rcases hs with rfl | rfl <;> exact h
  unfold mach_verify.segprod.rt_exc_value at h
  obtain ⟨nt, hnt, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none => simp at h
  | some r =>
    obtain ⟨hres, -, -, hfs⟩ := arith_row hs hnt ho
    simp only [hfs, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq, read_discriminant] at h
    exact (by simpa [hres] using h : abi.TERM_THE_NON_VALUE = k).symm

/-- **Back from a `BifAdd` / `BifSub` that returned a value, the machine is at no check that fails.** -/
theorem noFail_arith {P : WProg World} {g q0 : Nat} {s : MachEv.State World} {sym : beamc_core.mach.RtSym}
    {n0 : U32} {v : FullVal} (hs : sym = .BifAdd ∨ sym = .BifSub) (hf : s.func = g) (hp : s.m.pc = q0 + 1)
    (hcode : P.prog.funcs[g]? = some (P.W g).mf.ops.val)
    (hat : (P.W g).mf.ops.val[q0]? = some (.CallRt sym n0))
    (hv : FullRepr (heapView P.arch P.prog s) (s.m.regs P.arch.retReg) v) : ¬ AtFail P s := by
  subst hf
  rintro ⟨-, q, l, im, K, hpc, ho, hreg⟩
  obtain ⟨im', k, hcmp, ⟨i1, h1, h2⟩, exc⟩ := K.cmp
  have hq : q.val = q0 := by omega
  have hat' : (P.W s.func).mf.ops.val[q.val]? = some (.CallRt sym n0) := by rwa [hq]
  have hk := arith_exc_value hs hat' (exc (P.W s.func).p0 rfl fun r n h => by rw [hat'] at h; cases h)
  subst hk
  have eim : im' = im := by
    unfold opOf MachEv.Prog.opAt at ho
    rw [hcode, hpc] at ho
    simp only [Option.bind_eq_bind, Option.bind_some] at ho
    have e := hcmp.symm.trans ho
    cases e
    rfl
  have him : im'.bv.signExtend 64 = MachEv.theNonValue := by
    rw [← BeamcProofs.CertCheck.SegprodSound.imm_cast_bv h1 h2]
    exact BeamcProofs.RouteB.Checker.PropCodeOf.nv_bv
  rw [hreg, ← eim, him] at hv
  exact FullRepr.not_theNonValue hv

/-- A `CallRt` that is not `NotArith` is `CallRt BifAdd` or `CallRt BifSub`. -/
theorem sym_of_not_notArith {W : SegCalls} {cl : Call W.mf W.sigs W.atoms} (hna : ¬ NotArith cl) :
    ∃ sym n, cl.op = .CallRt sym n ∧ (sym = .BifAdd ∨ sym = .BifSub) := by
  cases h : cl.op with
  | CallRt sym n =>
    by_cases ha : sym = .BifAdd ∨ sym = .BifSub
    · exact ⟨sym, n, rfl, ha⟩
    · exfalso
      apply hna
      intro s' n' h'
      rw [h] at h'
      cases h'
      exact ⟨fun e => ha (.inl e), fun e => ha (.inr e)⟩
  | _ =>
    exfalso
    apply hna
    intro s' n' h'
    rw [h] at h'
    cases h'

/-- What `arith_call` checked of the window after the call: `restored_check` found `q` and `fails_out` accepted it. -/
theorem arith_call_window {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Usize} {s : I64} {op : U32}
    {o : mach_verify.segprod.Op} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : mach_verify.segprod.arith_call p mf ar pos s op = ok (.Ok o, ar')) :
    ∃ (q : Usize) (l : U32), ArithWindow mf.ops.val p.ri.cret pos.val q.val l ∧
      mach_verify.segprod.prop_block p mf l = ok true ∧
      ∀ i, pos.val < i → i < q.val → ∀ d : U8, ((∃ s', mf.ops.val[i]? = some (.MovRR d s')) ∨
        ∃ b o', mf.ops.val[i]? = some (.Load d b o')) → d ≠ p.ri.heap := by
  unfold mach_verify.segprod.arith_call at h
  try dsimp only at h
  obtain ⟨q, hq, h⟩ := (bind_eq_ok _ _ _).mp h
  have hne : q ≠ mach_verify.segprod.NOPOS := by
    intro e
    subst e
    simp at h
  simp only [hne, beq_iff_eq, ↓reduceIte] at h
  obtain ⟨b0, hb0, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b0 with
  | false =>
    simp at h
  | true =>
    obtain ⟨l, hw⟩ := restored_check_window hq hne
    rw [BeamcProofs.Ssa.deref_val] at hw
    have hjcc : mf.ops.val[q.val]? = some (.Jcc .Eq l) := by
      obtain ⟨_, _, _, _, _, _, _, _, hj⟩ := hw
      exact hj
    obtain ⟨hprop, hfree⟩ := fails_out_inv hb0 hjcc
    exact ⟨q, l, hw, hprop, hfree⟩

/-- At an `ArithWindow` whose branch jumps to `prop_block`, there is no `LocalCheck`. -/
theorem not_localCheck_of_arithWindow {P : WProg World} {g : Nat} {pos q : Usize} {l : U32}
    (hw : ArithWindow (P.W g).mf.ops.val (P.W g).p0.ri.cret pos.val q.val l)
    (hprop : mach_verify.segprod.prop_block (P.W g).p0 (P.W g).mf l = ok true) :
    ¬ LocalCheck P g pos.val := by
  rintro ⟨q', l', -, -, hj2, hnp⟩
  obtain ⟨i0, r, imm, start, hle, loads, hcmp, -, hjcc⟩ := hw
  rcases start with ⟨hi0, -⟩ | ⟨hi0, hm⟩
  · by_cases hlen : q.val = pos.val + 2
    · rw [hlen] at hjcc
      rw [hjcc] at hj2
      cases hj2
      exact hnp hprop
    · by_cases hlen3 : q.val = pos.val + 3
      · rw [show q.val - 1 = pos.val + 2 by omega] at hcmp
        rw [hcmp] at hj2
        cases hj2
      · obtain ⟨d, b, o, ho, -⟩ := loads (pos.val + 2) (by omega) (by omega)
        rw [ho] at hj2
        cases hj2
  · by_cases hlen : q.val = pos.val + 3
    · rw [show q.val - 1 = pos.val + 2 by omega] at hcmp
      rw [hcmp] at hj2
      cases hj2
    · obtain ⟨d, b, o, ho, -⟩ := loads (pos.val + 2) (by omega) (by omega)
      rw [ho] at hj2
      cases hj2

/-- The producer's step at `CallRt BifAdd` / `BifSub`: a single `Barrier B_ADD/B_SUB [] [a, b, sp] []` step
from `arith_call`. -/
theorem arith_step {W : SegCalls} {ci : Usize} {steps : List SymStep} {j : Nat}
    {c : Call W.mf W.sigs W.atoms} {a : SymStep}
    (I : Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci))
    (hc : W.C ci j = some c) {sym : beamc_core.mach.RtSym} {n0 : U32}
    (hop : c.op = .CallRt sym n0) (hs : sym = .BifAdd ∨ sym = .BifSub) {o : mach_verify.segprod.Op}
    (hr : c.r = .Ok o) (ha : steps[j]? = some a) :
    ∃ bar imm args roots ws r1 r2 na nb nsp ar1 ar2 ar3,
      IsArith bar ∧ arithOp bar = (match sym with | .BifAdd => I64Op.add | _ => I64Op.sub) ∧
      o = .Step (.Barrier bar imm args roots) ws ∧
      a.kind = .Barrier bar imm args roots ∧
      c.pB.ri.args.val[1]? = some r1 ∧
      mach_verify.segprod.reg c.pB c.arB r1 c.sp = ok (na, ar1) ∧
      c.pB.ri.args.val[2]? = some r2 ∧
      mach_verify.segprod.reg c.pB ar1 r2 c.sp = ok (nb, ar2) ∧
      mach_verify.segprod.call_clobbers c.pB ar2
        (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 c.pB.ri.cret])) = ok (ws, ar3) ∧
      mach_verify.segprod.sp_node ar3 c.sp = ok (nsp, c.arA) ∧
      args.val = [na, nb, nsp] ∧ imm.val = [] ∧ roots.val = [] := by
  have e := c.eq
  rw [hr, hop] at e
  have hrc : mach_verify.segprod.rt_row_call c.pB W.mf W.sigs c.arB c.pos c.sp sym = ok (.Ok o, c.pA, c.arA) := by
    rcases hs with rfl | rfl <;>
      exact (BeamcProofs.RouteB.E2.one_op_callRt_row (sym := _) (by simp [BeamcProofs.RouteB.E2.RowSym]) e).1
  obtain ⟨nt, r, hnt, hrow, -, -, -, -, hrun⟩ := BeamcProofs.RouteB.E2.rt_row_call_ok hrc
  obtain ⟨hres, hia, hopB, -⟩ := arith_row hs hnt hrow
  rcases hrun with ⟨_, _, _, _, _, ⟨h1, -⟩ | ⟨h1, -⟩⟩ | ⟨-, hp, har⟩
  · rw [hres] at h1; cases h1
  · rw [hres] at h1; cases h1
  obtain ⟨r1, r2, na, ar1, nb, ar2, ws, ar3, nsp, imm, args, roots, hr1, hreg1, hr2, hreg2, hcc, hsp,
    hargs, himm, hroots, rfl⟩ := BeamcProofs.RouteB.E2.arith_call_ok har
  obtain ⟨hk, -, hw⟩ := BeamcProofs.RouteB.Checker.GuardPreRun.kind_of_step I hc ha hr (by rw [hp])
  exact ⟨r.barrier, imm, args, roots, ws, r1, r2, na, nb, nsp, ar1, ar2, ar3, hia, by rcases hs with rfl | rfl <;> exact hopB, rfl, hk,
    hr1, hreg1, hr2, hreg2, hcc, hsp, hargs, himm, hroots⟩

/-! ## Non-collecting barrier homes and `EntryCsr` -/

/-- A non-collecting barrier that `barrier_gc_step` accepted passed `csr_homes_ok`, inside the frame. -/
theorem barrier_nc_homes {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st1 : certcheck_mach.MState} {op : U32}
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    {ws : Slice opt_verify.seg.Write} {c : alloc.vec.Vec (U32 × U8 × U32)}
    (h : certcheck_mach.barrier_gc_step ar st (.Barrier op imm args roots) ws = ok (some c, ar1, st1))
    (nc : certcheck_mach.barrier_collects op = ok false) :
    certcheck_mach.csr_homes_ok ar st true = ok true := by
  unfold certcheck_mach.barrier_gc_step at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [nc] at hb
  cases Result.ok_injective hb
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have e := Result.ok_injective h
    simp at e
  | true =>
    unfold certcheck_mach.noncollect_ok at hb1
    obtain ⟨be, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
    cases be with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hb1
      cases Result.ok_injective hb1
    | true =>
      simpa only [↓reduceIte] using hb1

/-- **At a non-collecting barrier the homes hold the entry words** (via `noncollect_ok` → `csr_homes_ok`). -/
theorem homes_ncbar (R0 : Reads) (gcG : GcGrows) {X : CutCtx World} {eC : Nat → BitVec 64} {pin : EntryPin}
    {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {i : Nat} {y : WState}
    {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    {seg : opt_verify.seg.Segment} {choices : Slice U32} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op : U32} {imm : alloc.vec.Vec U64}
    {args : alloc.vec.Vec U32} (hi : Iter seg choices y (ar, st, cur, .Barrier step op imm args, false)) {a : SymStep}
    (ha : seg.steps.val[step.val]? = some a) {op0 : U32} {imm0 : alloc.vec.Vec U64} {xs : alloc.vec.Vec U32}
    {ro : alloc.vec.Vec opt_verify.seg.Loc} (hka : a.kind = .Barrier op0 imm0 xs ro)
    (hnc : certcheck_mach.barrier_collects op0 = ok false)
    (hte : certcheck_mach.path_check.tgt_event ar seg st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (fa2 : Facts ar2) (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar))
    (nnv2 : BeamcProofs.CertCheck.Extend.NoNewVal (wArena ar) (wArena ar2))
    {ma : BeamcProofs.SsaSym.W.Openings} {Zn : BeamcProofs.CertCheck.Region.Zones} {npin np : Nat → Option (BitVec 64)}
    {hv : HeapView} {cm : Nat → Nat → Option Memory}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {ls : certcheck_word.Lits} {s : MachEv.State World}
    {P : MachEv.Prog}
    (coh : CohAtP (CutEnvV X eC pin ma Zn npin y psT) Zn (Reads.ofState s.m) hv cm ma vn np ls (y.1, y.2.1))
    (slots : X.abi.csr_slots.val.map (fun p => (p.1.val, p.2.val)) = slotsSpec Arch.x86.csrs (P.savedCsrMask s.func))
    (fit : 8 * (P.saved Arch.x86 s.func).length ≤ P.frameSize s.func)
    (up : P.saved Arch.x86 s.func ≠ [] →
      s.entered = true ∧ pin.sp = s.m.regs Arch.x86.spReg + BitVec.ofNat 64 (P.frameSize s.func)) :
    ∀ r ∈ Arch.x86.csrs, homeCsr Arch.x86 P s r = eC r := by
  obtain ⟨vals, ar1, res, terms, -, l1, -, hf, -⟩ := BeamcProofs.CertCheck.EventBarrier.barParts_of hte
  have g1 : BeamcProofs.CertCheck.Walk.Grow (ar, st) (ar1, st) := ⟨l1.1, l1.2.1⟩
  have g2 := BeamcProofs.CertCheck.CutWalk.finishBarrier_grow gcG.2 hf
  have fa1 : Facts ar1 := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar1, st)) (b := (ar2, st2)) g2 fa2
  have fa : Facts ar := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar1, st)) g1 fa1
  have hP : BeamcProofs.CertCheck.Walk.FrameStable (CutEnvV X eC pin ma Zn npin y psT) :=
    BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _
  have c1 := stop_coh hP hi fa nnv coh
  have c2 := BeamcProofs.CertCheck.FinishBarrierWalk.cohAtP_grow_pin hP (Reads.ofState s.m) c1 g1 fa1
    (nnv2.split (BeamcProofs.CertCheck.Coh.wArena_prefix g1.1) (BeamcProofs.CertCheck.Coh.wArena_prefix g2.1)).1
    (fun _ => none) (fun _ _ h => by cases h)
  have tab : BeamcProofs.CertCheck.CsrHomesAt.HomesTab X.abi.csr_slots.val (ar1, st) :=
    (BeamcProofs.CertCheck.CsrHomesAt.homesTab_step (BeamcProofs.RouteB.Checker.CallHomes.stop_step R0 ls hi)
      (BeamcProofs.CertCheck.CsrHomesWalk.homesTab_tgtAt R0 gcG ht
        (.inl (BeamcProofs.RouteB.Checker.Walk.iter_running hi)))).keep rfl ⟨g1.1, g1.2⟩
  obtain ⟨stp, ws, c, arA, stA, _, _, _, hstp, hgc, -⟩ :=
    BeamcProofs.CertCheck.FinishBarrierRun.finish_barrier_spec1 hf
      fun _ _ _ _ _ _ h => BeamcProofs.CertCheck.BarrierSorted.barrierGc_sorted R0 h c1.1.1
  rw [← Option.some.inj (ha.symm.trans hstp), hka] at hgc
  exact BeamcProofs.RouteB.Checker.CallHomes.homes_words c2 fa1 tab (barrier_nc_homes hgc hnc) slots fit up

/-- **A non-collecting row that resumes at the next op and writes no stack slots keeps every CSR's home** (register
or save slot). -/
theorem homeCsr_nc_any {prog : MachEv.Prog} {runtime : Runtime World} {signals} {row : MachEv.AbiRow}
    {t t' : MachEv.State World} {tr : Trace} (sat : MachEv.RowSat Arch.x86 mabi prog runtime signals row t tr t')
    (hc : row.collects = false) (next : row.resumes = .next) (nw : ∀ m, row.writtenSlots m = [])
    (fc : Callee.FrameCert Arch.x86 prog)
    (spLo : t.stackLo.toNat ≤ (t.m.regs Arch.x86.spReg).toNat)
    (spTop : (t.m.regs Arch.x86.spReg).toNat + prog.frameSize t.func ≤ t.stackTop.toNat)
    (spAl : (t.m.regs Arch.x86.spReg).toNat % 8 = 0)
    (room : (t.m.regs Arch.x86.spReg).toNat + prog.frameSize t.func < 2 ^ 64)
    {r : Nat} (hr : r ∈ Arch.x86.csrs) :
    homeCsr Arch.x86 prog t' r = homeCsr Arch.x86 prog t r := by
  unfold MachEv.RowSat at sat
  obtain ⟨hres, -, -, -, -, -, -, -, -, -, -, -, hstk, hh, -⟩ := sat
  rw [next] at hres
  obtain ⟨-, hf, -, he, hsp⟩ := hres
  rw [hc, if_neg Bool.false_ne_true] at hh
  have hmem := hstk next
  unfold homeCsr
  have h1' : t'.entered = t.entered := he
  have h2' : t'.func = t.func := hf
  have h3' : t'.m.regs Arch.x86.spReg = t.m.regs Arch.x86.spReg := hsp
  cases h1 : t.entered with
  | false =>
    rw [BeamcProofs.RouteB.E2.frameLoc_zero_unentered (by rw [h1', h1]),
        BeamcProofs.RouteB.E2.frameLoc_zero_unentered h1]
    exact hh.1 r hr
  | true =>
    rw [BeamcProofs.RouteB.E2.frameLoc_zero_entered (by rw [h1', h1]),
        BeamcProofs.RouteB.E2.frameLoc_zero_entered h1, h2', h3']
    cases hs : MachEv.saveSlot Arch.x86 prog t.func (t.m.regs Arch.x86.spReg) r with
    | none =>
      exact hh.1 r hr
    | some b =>
      obtain ⟨o, rfl, -, hfit, ho8⟩ := BeamcProofs.RouteB.Checker.Callee.saveSlot_in Callee.saveLayout_x86 fc hs
      have htn : (t.m.regs Arch.x86.spReg + BitVec.ofNat 64 o).toNat = (t.m.regs Arch.x86.spReg).toNat + o := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hba : BitVec.ofNat 64 ((t.m.regs Arch.x86.spReg).toNat + o) =
          t.m.regs Arch.x86.spReg + BitVec.ofNat 64 o := by
        rw [← htn, BitVec.ofNat_toNat]
        simp
      rcases hmem ((t.m.regs Arch.x86.spReg).toNat + o) ⟨by omega, by omega⟩ (by omega) with
        ⟨_, _, hm, -⟩ | h | ⟨hcol, -⟩
      · rw [nw] at hm; cases hm
      · show t'.m.mem.read64 _ = t.m.mem.read64 _
        rwa [hba] at h
      · rw [hc] at hcol; cases hcol

/-- **`EntryCsr` across a non-collecting arithmetic row.** -/
theorem entry_arith {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}
    (S : ProgStat P abiReal row sigs) (x86 : P.arch = Arch.x86) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl) {t0 t t' : MachEv.State World}
    {q : Nat} (ht : t = movePc t0 q) (here : RunHere P dep t) {tr : Trace} {cal : MachEv.Callee}
    (hcal : P.tbl.calleeAt P.prog t.func t.m.pc = some cal) (next : (P.tbl.row cal).resumes = .next)
    (hc : (P.tbl.row cal).collects = false)
    (sat : MachEv.RowSat P.arch abiReal P.prog P.runtime P.tbl.signals (P.tbl.row cal) t tr t')
    {eC : Nat → BitVec 64} (homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog t r = eC r)
    (hkeep : ∀ r ∈ Arch.x86.csrs, homeCsr Arch.x86 P.prog t' r = homeCsr Arch.x86 P.prog t r)
    {ks : List (Kont World)} {σs : State World} (stack : CalleeRun.StackK P abiReal R row
      (CalleeRun.SiteOk P.arch abiReal P.prog) (Callee.AtCall P.arch P.prog) ks σs t0)
    (ent : EntryCsr P abiReal eC ks t0) :
    EntryCsr P abiReal (homeCsr P.arch P.prog t') ks t' := by
  have fc := S.ret.fc
  refine entryCsr_congr (fun r hr => ?_) fc ?_ (fun kt hkt => ?_) ent
  · rw [x86] at hr ⊢
    rw [hkeep r hr]
    have h := homes r (x86.symm ▸ hr)
    rwa [x86] at h
  · have hle := sat.viewLe_of_nc hc fun _ => here.extra
    rwa [ht] at hle
  · obtain ⟨site, top'⟩ := BeamcProofs.RouteB.Checker.GcRun.top_of_stack stack kt hkt
    have sr0 : Callee.SameRoots P.arch P.prog kt.call t0 t := by
      rw [ht]
      exact .of_mem rfl
    have top'' := AheadStay.kept_move (q := q) top'
    rw [← ht] at top''
    have sr1 : Callee.SameRoots P.arch P.prog kt.call t t' := by
      cases P with
      | mk arch prog runtime tbl nfun W X paths kind cm ma pw ulens unw =>
        dsimp only at x86 sat fc site top'' here S ⊢
        subst x86
        exact KeptStep.slots_row (tblFacts_of S) fc here.frames here.extra next hc sat site top''
    exact sr0.trans sr1

/-! ## The stack relation after the call -/

/-- **The stack relation after a `BifAdd` / `BifSub`**, which neither collects nor touches the world. -/
theorem stack_arith {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}
    (S : ProgStat P abiReal row sigs) (x86 : P.arch = Arch.x86) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl)
    {t0 t t' : MachEv.State World} {q : Nat} (ht : t = movePc t0 q) (here : RunHere P dep t) (here' : RunHere P dep t')
    {cal : MachEv.Callee} (hcal : P.tbl.calleeAt P.prog t.func t.m.pc = some cal)
    (next : (P.tbl.row cal).resumes = .next) {op : I64Op} (sem : (P.tbl.row cal).sem = .arith op) {tr : Trace}
    (sat : MachEv.RowSat P.arch abiReal P.prog P.runtime P.tbl.signals (P.tbl.row cal) t tr t') {ks : List (Kont World)}
    {σs σ' : State World} (stack : StackR P abiReal R row ks σs t0) (pk : ProcKeep σs σ') :
    StackR P abiReal R row ks σ' t' := by
  obtain ⟨⟨run, npend⟩, sk, ahead, rc, nh⟩ := stack
  have cb := CallContract.rowSat_callBack sat next here.extra
  have ahead1 : Ahead P.runtime P.arch P.prog σs t := AheadStay.ahead_move ht ahead
  have np1 : t.proc.pendingExit = none := (congrArg (fun s => s.proc.pendingExit) ht).trans npend
  have fr : t'.frames = t0.frames := cb.frames.trans (congrArg (fun s => s.frames) ht)
  have fn' : t'.func = t0.func := cb.func.trans (congrArg (fun s => s.func) ht)
  refine ⟨⟨cb.running, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact S.keep _ _ _ _ sat (by rw [sem]; nofun) np1
  · refine CalleeRun.stackK_keep sk pk.stack fr fun a site ka => ?_
    have ka' : CalleeRun.Kept P.arch abiReal P.prog a t := by
      rw [ht]
      exact AheadStay.kept_move ka
    have fc := S.ret.fc
    rw [x86] at fc site ka' sat ⊢
    exact KeptStep.kept_row cs.run cs.probe (tblFacts_of S) (limFacts_of S) fc here.frames here.probe here'.probe
      here.heap.sep here.extra hcal next (by rw [sem]; rfl) sat site ka'
  · obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
    refine Ahead.row (signals := P.tbl.signals) (fun h => by rw [htbl] at h; exact h)
      (commutes := fun _ _ _ => False) (fun _ _ _ _ _ _ _ h _ => h.elim) ahead1 sat (by rw [sem]; rfl)
      (fun _ => here.extra) np1 fun w₁ hh => ?_
    rw [sem] at hh
    exact effect_of_quiet pk hh.2.1
  · rw [fn']
    exact rc
  · exact nh.keep pk.handlers pk.stack

/-! ## The main theorem -/

section Run
variable {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}

set_option maxHeartbeats 1000000 in
/-- **What a `BifAdd` / `BifSub` call did** (`StepFacts.arith`): decodes the two arguments from the machine row,
supplies `ArithReads`, and delivers `ArithOut.returned` or `ArithOut.raised`. -/
theorem out_arith (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat}
    (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g) (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf)
    (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl)
    (CF : PropCodeOf.CodeFacts P.arch P.prog g (P.W g).p0 (P.W g).mf)
    (regs : StubStays.RegsAre P.arch (P.W g).p0)
    (U : ∀ (g : Nat) (ops : List beamc_core.mach.MachOp) (n : Nat), P.prog.funcs[g]? = some ops → 0 < n → n ≤ ops.length + 3 → n ∈ P.ulens)
    (epo : EpochOpens R)
    (pwo : RetsOpen R) {f0 : Nat} (init : MachEv.Init P.arch abiReal P.prog f0 (R.T.st 0))
    (here : ∀ m, InLen R.T.len m → (R.T.st m).outcome = .running → RunHere P dep (R.T.st m))
    (callers : ∀ m pc cal, InLen R.T.len m → P.tbl.calleeAt P.prog (R.T.st m).func pc = some cal →
      ¬ CallChecks.Quiet cal → ∀ fr ∈ (R.T.st m).frames, ∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧
        RetSite P fr.func fr.retOp)
    {c k0 i : Nat} {k k' : Nat × Nat} {ev : List (semM P abiReal).Ev} (hop : R.T.hop R.B R.E k ev k')
    (trav : R.Trav g c k0 i k) {π : Nat → Nat} (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k) {eC : Nat → BitVec 64}
    {pin : EntryPin} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hl : i + 1 < p.shape.len) (hk : P.kind g p i = .rtcall)
    (arm : OnArm (P.X g) eC pin c π i p (R.T.st k.1)) {ks : List (Kont World)}
    (stack : StackR P abiReal R row ks σs (R.T.st k.1)) {ci : Usize} {y : WState}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (A : RtAt P g pin (R.T.st k.1) ci y cl) (hna : ¬ NotArith cl) (he : k.2 = R.E k.1)
    (ra : ∃ pi ar0 w0 t ch, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      t[i]? = some (y.2.2.1.step.val, ch)) :
    ∃ o va vb, ArithReads (P.X g) pin c (P.W g) (push π i (p.choice i)) i (R.T.st k.1) o va vb ∧
      ArithOut P abiReal R (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs k ev k'
        (movePc (R.T.st k.1) cl.pos.val) o va vb := by
  have F := S.fn g hg
  obtain ⟨eA, eP, -, -, -, eF⟩ := S.shared g hg
  have fk : (R.T.st k.1).func = g := A.pos.1.trans eF
  obtain ⟨sym, n0, hcop, hsym⟩ := sym_of_not_notArith hna
  let op : I64Op := match sym with | .BifAdd => .add | _ => .sub
  obtain ⟨hlt, hin', -, -⟩ := macro_at r hop he
  have br := r.branch S hg trav hop hI ⟨p, hp, hx⟩
  -- the row
  obtain ⟨coll, next, sem⟩ : (P.tbl.row (.rt sym)).collects = false ∧
      (P.tbl.row (.rt sym)).resumes = .next ∧ (P.tbl.row (.rt sym)).sem = .arith op := by
    obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
    rw [htbl]
    dsimp [op]
    rcases hsym with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  have hopP : P.prog.opAt g cl.pos.val = some (.CallRt sym n0) := by
    simp only [MachEv.Prog.opAt, F.table.code, Option.bind_eq_bind, Option.bind_some]
    exact cl.atOp.trans (congrArg some hcop)
  have hcal : P.tbl.calleeAt P.prog g cl.pos.val = some (.rt sym) := by
    simp [MachEv.AbiTable.calleeAt, hopP]
  obtain ⟨j, tr, hkj, hk', hinj, hsj, hcal', sat, hev⟩ := row_run S r hg hop he br A.pos A.call hcal
    (by rcases hsym with rfl | rfl <;> simp [CutWhole.ResolverCallee])
  have hk0 : k' = (k'.1, 0) := by rw [hk']
  have hereS : RunHere P dep (movePc (R.T.st k.1) cl.pos.val) := by
    have h := here j (hinj.le (Nat.le_succ j)) (by rw [hsj]; exact stack.1.1)
    rwa [hsj] at h
  have cb := CallContract.rowSat_callBack sat next hereS.extra
  have hereE : RunHere P dep (R.T.st k'.1) := here k'.1 hin' cb.running
  -- the machine's call
  obtain ⟨w₁, holds⟩ : ∃ w₁, MachEv.RowSem.holds P.arch abiReal P.prog P.runtime (.arith op)
      (movePc (R.T.st k.1) cl.pos.val) tr w₁ (R.T.st k'.1) := by
    have h := sat
    unfold MachEv.RowSat at h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, h, -⟩ := h
    rw [sem] at h
    exact ⟨w₁, h⟩
  obtain ⟨htr, -, va, vb, hva, hvb, hres⟩ := holds
  refine ⟨op, va, vb, ?_, ?_⟩
  · -- ArithReads
    intro pi ci' ar0 w0 tr' hRun hpc hsg y' psT lits ar st cur step opB imm args ht' hi'
    have hy' := BeamcProofs.RouteB.Checker.Walk.iter_running hi'
    have I' := F.table.inv ci' hsg
    have ne' := F.table.noErr ci' hsg
    obtain ⟨pi0, ar00, w00, t0, ch0, ra0, hn0⟩ := ra
    obtain ⟨y0, psT0, lits0, ht0, hy0, fY0, uY0⟩ :=
      BeamcProofs.RouteB.Checker.WalkPos.tgtAt_facts hRun.2.1 hRun.2.2.1 i (Nat.lt_of_succ_lt hRun.2.2.2.1)
    have ey0 := BeamcProofs.RouteB.Checker.RunProph.tgtAt_det ht' hy' ht0 hy0
    have fY0 : Facts y'.1 := ey0 ▸ fY0
    have uY0 : BeamcProofs.CertCheck.Walk.ValUniq y'.1 := ey0 ▸ uY0
    have hb' : BeamcProofs.CertCheck.CutWalk.InvBody (P.X g) eC pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs
        (R.T.st k.1) pi ci' ar0 w0 y' psT := hI pi ci' ar0 w0 tr' hRun.1 hRun.2.1 hRun.2.2.1
      (Nat.lt_of_succ_lt hRun.2.2.2.1) (fun j hj => (hRun.2.2.2.2 j (Nat.lt_succ_of_lt hj)).trans
        (by unfold push; rw [if_neg (Nat.ne_of_lt hj)])) y' psT lits ht' fY0 uY0 hy'
    obtain ⟨ch', hn'⟩ := (step_of_trace ht' hRun.2.2.1 hy').resolve_right (by
      obtain ⟨_, _, _, _, _, _, _, _, _, -, _, c1, _, -, -, hc1, -⟩ := id hb'
      have := I'.lt hc1
      have := I'.cap
      omega)
    obtain ⟨eci, est⟩ := BeamcProofs.RouteB.Checker.CallResume.same_step hRun ra0 hn' hn0
    have hc' : (P.W g).C ci' y'.2.2.1.step.val = some cl := by rw [eci, est]; exact A.call
    obtain ⟨-, a, ha⟩ := barrier_at hi'
    obtain ⟨-, opB0, immB0, xsB0, roB0, wsB0, hr0⟩ := BeamcProofs.RouteB.Checker.RetSiteOf.hands_barrier hc' ne'
      (.inl ⟨sym, n0, hcop, .inr (by rcases hsym with rfl | rfl <;> simp [BeamcProofs.RouteB.E2.RowSym])⟩)
    obtain ⟨bar, imm0, args0, roots0, ws, r1, r2, na, nb, nsp, ar1, ar2, ar3, hia, hopB, -, hkA,
      hr1, hreg1, hr2, hreg2, hcc, hsp, hargs, himm, hroots⟩ :=
      arith_step I' hc' hcop hsym hr0 ha
    obtain ⟨hopE, -, hres, nn⟩ := BeamcProofs.RouteB.Checker.GuardPreRun.iter_args hi' ha hkA
    have sameA : seen (P.X g) (P.W g) ci' (R.T.st k.1) y' = R.T.st k.1 := by
      unfold seen
      rw [if_neg]
      rintro ⟨c2, hc2, t2, lt⟩
      rw [hc'] at hc2
      cases hc2
      obtain ⟨-, -, -, b, hb0, h⟩ := BeamcProofs.CertCheck.SegprodTrace.tail_steps I' hc' (tailCall_of_tailRes t2)
      obtain ⟨a1, ha1, plain⟩ := BeamcProofs.RouteB.Checker.CallHomes.stop_plain hi'
      rw [ha1] at hb0
      cases hb0
      rcases h with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · omega
      · rw [h] at plain; exact plain.elim
      · rw [h] at plain; exact plain.elim
    refine ⟨by rwa [hopE], by rw [hopE, hopB]; rcases hsym with rfl | rfl <;> rfl, sameA, alloc.vec.Vec.deref args0,
      fun j => if j = 0 then P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 1
        else if j = 1 then P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 2
        else (R.T.st k.1).m.regs P.arch.spReg,
      hres, fun j hj => by simpa [BeamcCore.Opt.ssa_sym.sym.NONE, BeamcCore.CertCheck.ssa_sym.sym.NONE] using nn j hj,
      ?_, ?_⟩
    · intro Zn E ρ φ hc hctx hspE j hj
      have g1 := BeamcProofs.CertCheck.SegprodSound.reg_writes hreg1
      have g2 := BeamcProofs.CertCheck.SegprodSound.reg_writes hreg2
      have g3 := call_clobbers_grows hcc
      have g4 := BeamcProofs.CertCheck.SegprodSound.sp_node_at hsp
      have gA : BeamcProofs.CertCheck.AddSound.Grows cl.arA (P.W g).arF :=
        (BeamcProofs.RouteB.Checker.GuardPreRun.kind_of_step I' hc' ha hr0 (by
          have hp := (BeamcProofs.RouteB.Checker.RetSiteOf.hands_barrier hc' ne'
            (.inl ⟨sym, n0, hcop, .inr (by rcases hsym with rfl | rfl <;> simp [BeamcProofs.RouteB.E2.RowSym])⟩)).1
          rw [hp])).2.1
      have g4_arF : BeamcProofs.CertCheck.AddSound.Grows cl.arA (P.W g).arF := gA
      have g3_arF : BeamcProofs.CertCheck.AddSound.Grows ar3 (P.W g).arF :=
        BeamcProofs.CertCheck.LiveWalk.grows_trans g4.1 gA
      have g2_arF : BeamcProofs.CertCheck.AddSound.Grows ar2 (P.W g).arF :=
        BeamcProofs.CertCheck.LiveWalk.grows_trans g3 g3_arF
      have g1_arF : BeamcProofs.CertCheck.AddSound.Grows ar1 (P.W g).arF :=
        BeamcProofs.CertCheck.LiveWalk.grows_trans g2.1 g2_arF
      have preY : (P.W g).arF.nodes.val <+: y'.1.nodes.val := F.grow i pi ci' ar0 w0 y' psT lits hRun.2.1 ht'
      have g_y_ar : y'.1.nodes.val <+: ar.nodes.val :=
        (BeamcProofs.CertCheck.CallMove.stop_sstep R0 hi').1.1.1
      have pre : (P.W g).arF.nodes.val <+: ar.nodes.val := preY.trans g_y_ar
      have pre1 : ar1.nodes.val <+: ar.nodes.val := g1_arF.1.trans pre
      have pre2 : ar2.nodes.val <+: ar.nodes.val := g2_arF.1.trans pre
      have pre4 : cl.arA.nodes.val <+: ar.nodes.val := g4_arF.1.trans pre
      obtain ⟨y1, psT1, lits1, ht1, hy1, fY1, -⟩ :=
        BeamcProofs.RouteB.Checker.WalkPos.tgtAt_facts hRun.2.1 hRun.2.2.1 (i + 1) hRun.2.2.2.1
      have faAr : Facts ar := by
        obtain ⟨x0, ps0, h0, w, w'⟩ := BeamcProofs.CertCheck.RetWord.tgtAt_same hpc hsg ht' ht1
        rcases WalkRun.succ_inv h0 w' with
          ⟨z, hz, hit⟩ | ⟨z, arZ, stZ, curZ, evZ, qZ, hz, hit, ar2Z, st2Z, cur2Z, hteZ, hzy1⟩
        · obtain ⟨rfl, -⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 i _ _ _ _ w hz hy'
            (BeamcProofs.RouteB.Checker.Walk.iter_running hit)
          have e1 := BeamcProofs.CertCheck.RetWord.iter_det hit hi'
          have hfalse : y1.2.2.2.2 = false := by rw [← e1]
          rw [hfalse] at hy1
          exact (Bool.false_ne_true hy1).elim
        · obtain ⟨rfl, rfl⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 i _ _ _ _ w hz hy'
            (BeamcProofs.RouteB.Checker.Walk.iter_running hit)
          have e1 := BeamcProofs.CertCheck.RetWord.iter_det hit hi'
          have ear : arZ = ar := (congrArg Prod.fst e1).symm
          have est : stZ = st := (congrArg (fun x => x.2.1) e1).symm
          rw [ear, est] at hteZ
          have gEv := tgt_event_grow (barGrows CutStepGlue.gcGrows) hteZ
          have fy1' : Facts ar2Z := by
            have := congrArg (fun x => x.1) hzy1
            dsimp only at this
            rwa [this] at fY1
          exact BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2Z, st2Z)) gEv fy1'
      have wf : BeamcProofs.CertCheck.SegprodSound.WFC ar := faAr.1
      have noAr : ar.overflow = false := faAr.2.2.1
      have smAr : ar.nodes.val.length ≤ 4294967295 := faAr.2.2.2.1
      have ov1 : ar1.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g1_arF F.room
      have ov2 : ar2.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g2_arF F.room
      have ov4 : cl.arA.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g4_arF F.room
      have hri : cl.pB.ri.args.val.map (fun x : U8 => x.val) = P.arch.cArgs := F.args ci' _ cl hc'
      have harg_eq : ∀ idx (r : U8), cl.pB.ri.args.val[idx]? = some r →
          (R.T.st k.1).m.regs r.val = P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m idx := by
        intro idx r hr
        have h : P.arch.cArgs[idx]? = some r.val := by rw [← hri, List.getElem?_map, hr]; rfl
        unfold MachEv.Arch.arg
        rw [h]
        rfl
      have hpin : BeamcProofs.CertCheck.SegprodSound.PinInv cl.pB E (R.T.st k.1).m cl.sp := by
        obtain ⟨_, _, _, -, -, -, -, -, -, hpc'⟩ := id hb'
        obtain ⟨-, _, c1, d, -, -, hc1, pos, hctx0, hsp0, -, -⟩ := hpc'
        rw [hc'] at hc1; cases hc1
        have hd : cl.sp = d := by
          rcases pos with ⟨h, -⟩ | h | h
          · exact BeamcProofs.CertCheck.OpenTgt.absorb_offset h
          · exfalso
            have hdone := h.1.1
            rw [hr0] at hdone
            cases hdone
          · exact h.2.1.symm
        subst hd
        exact ⟨hctx0.symm ▸ hctx.symm, by rw [hspE]; exact hsp0⟩
      refine BeamcProofs.CertCheck.SameArgs.words_of (Reads.ofState (R.T.st k.1).m) hres nn hc
        (argWord := fun j => if j = 0 then P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 1
          else if j = 1 then P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 2
          else (R.T.st k.1).m.regs P.arch.spReg) ?_ j hj
      intro idx hidx
      rw [BeamcProofs.Ssa.deref_val, hargs] at hidx
      have hi3 : idx < 3 := by simpa using hidx
      match idx, hi3 with
      | 0, _ =>
        simp only [List.getElem_cons_zero, ↓reduceIte, BeamcProofs.Ssa.deref_val, hargs]
        rw [← harg_eq 1 r1 hr1]
        exact g1.2 ar wf pre1 ov1 smAr E ρ (R.T.st k.1).m hc.pv hpin
      | 1, _ =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, show (1 : Nat) ≠ 0 by omega, ↓reduceIte,
          BeamcProofs.Ssa.deref_val, hargs]
        rw [← harg_eq 2 r2 hr2]
        exact g2.2 ar wf pre2 ov2 smAr E ρ (R.T.st k.1).m hc.pv hpin
      | 2, _ =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, show (2 : Nat) ≠ 0 by omega,
          show (2 : Nat) ≠ 1 by omega, ↓reduceIte, BeamcProofs.Ssa.deref_val, hargs]
        obtain ⟨htree, heval⟩ := g4.2 ar wf pre4 ov4
        have hsp_eq : (R.T.st k.1).m.regs P.arch.spReg = E.spEntry + cl.sp.bv := by
          have := hpin.2
          rwa [((I'.lp _ _ hc').2.ri), F.ri.1] at this
        have hlt : nsp.val < (wArena ar).length := by
          cases htree with
          | spEntry h => exact (List.getElem?_eq_some_iff.mp h).1
          | imm h => exact (List.getElem?_eq_some_iff.mp h).1
          | add h _ _ _ => exact (List.getElem?_eq_some_iff.mp h).1
          | sub h _ _ _ => exact (List.getElem?_eq_some_iff.mp h).1
        have hne : nsp.val ≠ BeamcProofs.RouteB.Checker.MachInv.noneIdx := by
          unfold BeamcProofs.RouteB.Checker.MachInv.noneIdx
          simp only [wArena, List.length_map] at hlt
          omega
        have hw := BeamcProofs.CertCheck.SegprodSound.arith_writes (R := Reads.ofState (R.T.st k.1).m) hc.pv htree nsp rfl hne
        rw [heval E ρ hc.pv smAr, ← hsp_eq] at hw
        exact hw
    · rw [eA, eP]
      show List.Forall₂ (FullRepr (heapView P.arch P.prog (R.T.st k.1)))
        [P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 1, P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 2] [va, vb]
      exact .cons hva (.cons hvb .nil)
  · cases hval : arithRes op va vb with
    | ok v =>
      -- returned
      unfold arithRes at hval
      rw [hval] at hres
      have fE : (R.T.st k'.1).func = g := cb.func.trans fk
      have pE : (R.T.st k'.1).m.pc = cl.pos.val + 1 := cb.pc
      have nf : ¬ AtFail P (R.T.st k'.1) :=
        noFail_arith hsym fE pE F.table.code (cl.atOp.trans (congrArg some hcop)) hres
      have land : Landed R g k k' := landed_next r.B r.frames r.pc S.thunk F.table S.shared
        (BranchHopOf.cutLabels_of (S.facts g hg) F.entry) hg hop he br A hcal
        (by rcases hsym with rfl | rfl <;> simp [CutWhole.ResolverCallee]) next
        (fun j' h _ => not_bifRaised (h := heapView P.arch P.prog (R.T.st k'.1)) (v := v)
          (by rw [← h]; exact hres))
        (fun sp h => by rw [hcop] at h; cases h; rcases hsym with h' | h' <;> cases h') nf
      have hv' : LaneRepr (heapView (P.X g).arch (P.X g).prog (R.T.st k'.1)) .Term
          ((R.T.st k'.1).m.regs P.arch.retReg) v := by
        rw [eA, eP]; exact hres
      refine .returned land (homeCsr P.arch P.prog (R.T.st k'.1)) v ((R.T.st k'.1).m.regs P.arch.retReg)
        hval ?_ (by rw [hev, htr]; rfl) ?_ ?_
      · -- ArithRuns
        exact ⟨hv', fun pi ci' ar0 w0 tr' hRun hpc hsg y' psT lits ar st cur step opB imm args ps' ar2 st2 cur2
          ht' hb' hi' hte' fa2' => sorry⟩
      · intro σ' pk
        exact stack_arith S x86 cs rfl hereS hereE hcal' next sem sat stack pk
      · intro ent
        sorry
    | error e =>
      -- raised
      unfold arithRes at hval
      rw [hval] at hres
      obtain ⟨hsg, -⟩ := A.bar
      obtain ⟨-, opB0, immB0, xsB0, roB0, wsB0, hr0⟩ := BeamcProofs.RouteB.Checker.RetSiteOf.hands_barrier
        A.call (F.table.noErr ci hsg)
        (.inl ⟨sym, n0, hcop, .inr (by rcases hsym with rfl | rfl <;> simp [BeamcProofs.RouteB.E2.RowSym])⟩)
      have hrc : mach_verify.segprod.rt_row_call cl.pB (P.W g).mf (P.W g).sigs cl.arB cl.pos cl.sp sym =
          ok (.Ok (.Step (.Barrier opB0 immB0 xsB0 roB0) wsB0), cl.pA, cl.arA) := by
        have eqc := cl.eq
        rw [hr0, hcop] at eqc
        rcases hsym with rfl | rfl <;>
          exact (BeamcProofs.RouteB.E2.one_op_callRt_row (sym := _) (by simp [BeamcProofs.RouteB.E2.RowSym]) eqc).1
      obtain ⟨nt, rrow, hnt, hrow, -, -, -, -, hrun⟩ := BeamcProofs.RouteB.E2.rt_row_call_ok hrc
      obtain ⟨hresRow, -, -, -⟩ := arith_row hsym hnt hrow
      have har : mach_verify.segprod.arith_call cl.pB (P.W g).mf cl.arB cl.pos cl.sp rrow.barrier =
          ok (.Ok (.Step (.Barrier opB0 immB0 xsB0 roB0) wsB0), cl.arA) := by
        rcases hrun with ⟨_, _, _, _, _, ⟨h1, -⟩ | ⟨h1, -⟩⟩ | ⟨-, _, har⟩
        · rw [hresRow] at h1; cases h1
        · rw [hresRow] at h1; cases h1
        · exact har
      obtain ⟨q, l, hw, hprop, hfree⟩ := arith_call_window har
      have hri_eq : cl.pB.ri = (P.W g).p0.ri := ((F.table.inv ci hsg).lp _ _ A.call).2.ri
      rw [hri_eq] at hw hfree
      have hfree' : ∀ i, cl.pos.val < i → i < q.val → ∀ d : U8, ((∃ s', (P.W g).mf.ops.val[i]? = some (.MovRR d s')) ∨
          ∃ b o', (P.W g).mf.ops.val[i]? = some (.Load d b o')) → d.val ≠ P.arch.heapReg := by
        intro i h1 h2 d hd
        intro heq
        exact hfree i h1 h2 d hd (UScalar.eq_of_val_eq (heq.trans regs.heap.symm))
      have hprop' : mach_verify.segprod.prop_block (P.W g).p0 (P.W g).mf l = ok true := by
        rw [← BeamcProofs.RouteB.Checker.MacroPred.prop_block_congr ((F.table.inv ci hsg).lp _ _ A.call).2]
        exact hprop
      have hcode : P.prog.funcs[g]? = some (P.W g).mf.ops.val := F.table.code
      obtain ⟨pcs, hlen, hrcP, hpcs0, hnj, hcar⟩ := arith_code CF hw hprop' hfree'
      have hpos : 0 < pcs.length := by
        rcases pcs with _ | ⟨_, _⟩
        · simp at hpcs0
        · exact Nat.succ_pos _
      refine .raised e hval fun σ1 hlast => ?_
      refine ⟨⟨sym, n0, by show opOf P (movePc (R.T.st k.1) cl.pos.val) = _; simp [opOf, MachEv.Prog.opAt, F.table.code, movePc, fk]; exact cl.atOp.trans (congrArg some hcop), hsym⟩,
        ⟨.rt sym, by rw [show (movePc (R.T.st k.1) cl.pos.val).func = g from fk]; exact hcal,
          by rcases hsym with rfl | rfl <;> simp [CutWhole.ResolverCallee], next, ?_⟩,
        ⟨(P.W g).mf.ops.val, pcs, U g _ _ hcode hpos hlen, by rw [show (movePc (R.T.st k.1) cl.pos.val).func = g from fk]; exact hcode,
          by rw [show (movePc (R.T.st k.1) cl.pos.val).func = g from fk]; exact hrcP, hpcs0, hnj, hcar⟩,
        stack.1.2,
        callers k.1 cl.pos.val (.rt sym) (hin'.le (Nat.le_of_lt hlt))
          (by rw [fk]; exact hcal) (by rcases hsym with rfl | rfl <;> simp [CallChecks.Quiet]),
        by rw [show (movePc (R.T.st k.1) cl.pos.val).func = g from fk]; exact not_localCheck_of_arithWindow hw hprop'⟩
      · exact rowThrows_arith sem hva hvb hval (by
          show BeamcProofs.Top.resumeStep (FullSsa.step P.runtime P.code) σ1 = .done ([] ++ [.evExit e]) (.exited e)
          simp [BeamcProofs.Top.resumeStep, hlast])

end Run

end BeamcProofs.RouteB.Checker.RtOutArith
