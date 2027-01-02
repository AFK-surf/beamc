import BeamcProofs.CertCheck.ArithPair
import BeamcProofs.CertCheck.BarNcWalk
import BeamcProofs.CertCheck.CsrHomesOk
import BeamcProofs.CertCheck.MovedCrossOf
import BeamcProofs.RouteB.Checker.ApplyMfaPreRun
import BeamcProofs.RouteB.Checker.ArithCode
import BeamcProofs.RouteB.Checker.CmpOperandsRun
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
    r.result = .Arith ∧ r.collects = false ∧ r.suspends = false ∧ IsArith r.barrier ∧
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
    rcases hmem with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;>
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
    obtain ⟨hres, -, -, -, -, hfs⟩ := arith_row hs hnt ho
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

/-- A `CallRt` that is not `NotArith` and not `BifMul` is `CallRt BifAdd` or `CallRt BifSub`. -/
theorem sym_of_not_notArith {W : SegCalls} {cl : Call W.mf W.sigs W.atoms} (hna : ¬ NotArith cl)
    (nm : ∀ n, cl.op ≠ .CallRt .BifMul n) :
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
      exact ⟨fun e => ha (.inl e), fun e => ha (.inr e), fun e => nm n (e ▸ h)⟩
  | _ =>
    exfalso
    apply hna
    intro s' n' h'
    rw [h] at h'
    cases h'

theorem arith_call_frame {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Usize} {s : I64}
    {row : BeamcCore.Verify.mach_verify.linear.table.RtEntry}
    {o : mach_verify.segprod.Op} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : mach_verify.segprod.arith_call p mf ar pos s row = ok (.Ok o, ar')) :
    s.val ≠ 0 ∨ mf.frame_size = 0#u32 := by
  unfold mach_verify.segprod.arith_call at h
  try dsimp only at h
  by_cases hs0 : s = 0#i64
  · right
    rw [if_pos hs0] at h
    by_cases hfm : mf.frame_size != 0#u32
    · rw [if_pos hfm] at h; have e := Result.ok_injective h; simp at e
    · exact UScalar.eq_of_val_eq (by simpa using hfm)
  · left
    intro e
    exact hs0 (IScalar.eq_of_val_eq e)

/-- What `arith_call` checked of the window after the call: `restored_check` found `q` and `fails_out` accepted it. -/
theorem arith_call_window {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Usize} {s : I64}
    {row : BeamcCore.Verify.mach_verify.linear.table.RtEntry}
    {o : mach_verify.segprod.Op} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : mach_verify.segprod.arith_call p mf ar pos s row = ok (.Ok o, ar')) :
    ∃ (q : Usize) (l : U32), ArithWindow mf.ops.val p.ri.cret pos.val q.val l ∧
      mach_verify.segprod.prop_block p mf l = ok true ∧
      ∀ i, pos.val < i → i < q.val → ∀ d : U8, ((∃ s', mf.ops.val[i]? = some (.MovRR d s')) ∨
        ∃ b o', mf.ops.val[i]? = some (.Load d b o')) →
        d ≠ p.ri.heap ∧ d ≠ p.ri.sp ∧
          (d.val ∈ MachEv.Arch.x86.csrs → d.val ∈ MachEv.savedCsrs MachEv.Arch.x86.csrs mf.saved_csr_mask.val) := by
  unfold mach_verify.segprod.arith_call at h
  try dsimp only at h
  by_cases hs0 : s = 0#i64
  · rw [if_pos hs0] at h
    by_cases hfm : mf.frame_size != 0#u32
    · rw [if_pos hfm] at h; have e := Result.ok_injective h; simp at e
    · rw [if_neg hfm] at h
      obtain ⟨q, hq, h⟩ := (bind_eq_ok _ _ _).mp h
      have hne : q ≠ mach_verify.segprod.NOPOS := by
        intro e; subst e; simp at h
      simp only [hne, beq_iff_eq, ↓reduceIte] at h
      obtain ⟨b0, hb0, h⟩ := (bind_eq_ok _ _ _).mp h
      cases b0 with
      | false => simp at h
      | true =>
        obtain ⟨l, hw⟩ := restored_check_window hq hne
        rw [BeamcProofs.Ssa.deref_val] at hw
        have hjcc : mf.ops.val[q.val]? = some (.Jcc .Eq l) := by
          obtain ⟨_, _, _, _, _, _, _, _, hj⟩ := hw
          exact hj
        obtain ⟨hprop, hfree⟩ := fails_out_inv hb0 hjcc
        exact ⟨q, l, hw, hprop, hfree⟩
  · rw [if_neg hs0] at h
    obtain ⟨q, hq, h⟩ := (bind_eq_ok _ _ _).mp h
    have hne : q ≠ mach_verify.segprod.NOPOS := by
      intro e; subst e; simp at h
    simp only [hne, beq_iff_eq, ↓reduceIte] at h
    obtain ⟨b0, hb0, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b0 with
    | false => simp at h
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
      a.kind = .Barrier bar imm args roots ∧ a.writes = ws ∧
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
  obtain ⟨hres, hcol, hsus, hia, hopB, -⟩ := arith_row hs hnt hrow
  rcases hrun with ⟨_, _, _, _, ⟨h1, -⟩ | ⟨h1, -⟩⟩ | ⟨-, hp, har⟩
  · rw [hres] at h1; cases h1
  · rw [hres] at h1; cases h1
  obtain ⟨r1, r2, na, ar1, nb, ar2, ws, ar3, imm, args, roots, hr1, hreg1, hr2, hreg2, hcc, hbr,
    himm, rfl⟩ := BeamcProofs.RouteB.E2.arith_call_ok har
  obtain ⟨⟨hcol', hsus'⟩, ⟨nsp, hsp, hargs⟩, hroots⟩ : (r.collects = false ∧ r.suspends = false) ∧
      (∃ n, mach_verify.segprod.sp_node ar3 c.sp = ok (n, c.arA) ∧ args.val = [na, nb, n]) ∧ roots.val = [] := by
    rcases hbr with ⟨h1, -, -⟩ | ⟨hc, hs', hsp, hro⟩
    · rcases h1 with h1 | h1 <;> simp [hcol, hsus] at h1
    · exact ⟨⟨hc, hs'⟩, hsp, hro⟩
  obtain ⟨hk, -, hw⟩ := BeamcProofs.RouteB.Checker.GuardPreRun.kind_of_step I hc ha hr (by rw [hp])
  exact ⟨r.barrier, imm, args, roots, ws, r1, r2, na, nb, nsp, ar1, ar2, ar3, hia, by rcases hs with rfl | rfl <;> exact hopB, rfl, hk, hw.symm,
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
  obtain ⟨st1, hf, cs, rfl⟩ := hf
  have g1 : BeamcProofs.CertCheck.Walk.Grow (ar, st) (ar1, st) := ⟨l1.1, l1.2.1⟩
  have g2 := BeamcProofs.CertCheck.CutWalk.finishBarrier_grow gcG.2 hf
  have fa1 : Facts ar1 := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar1, st)) (b := (ar2, st1)) g2 fa2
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
        exact KeptStep.slots_row cs.run (tblFacts_of S rfl) fc here.frames here.extra hcal next hc sat site top''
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
    {σs σ' : State World} (stack : StackR P abiReal R row ks σs t0) (pk : ProcKeep σs σ')
    (nc : σs.frame.caught = none) :
    StackR P abiReal R row ks σ' t' := by
  obtain ⟨⟨run, npend⟩, sk, ahead, rc, nh, hd⟩ := stack
  have cb := CallContract.rowSat_callBack sat next here.extra
  have ahead1 : Ahead P.runtime P.arch P.prog σs t := AheadStay.ahead_move ht ahead
  have np1 : t.proc.pendingExit = none := (congrArg (fun s => s.proc.pendingExit) ht).trans npend
  have fr : t'.frames = t0.frames := cb.frames.trans (congrArg (fun s => s.frames) ht)
  have fn' : t'.func = t0.func := cb.func.trans (congrArg (fun s => s.func) ht)
  have nc' : σ'.frame.caught = none := by
    cases e : σ'.frame.caught with
    | none => rfl
    | some x => exact absurd (pk.caught x e) (by rw [nc]; nofun)
  refine ⟨⟨cb.running, ?_⟩, ?_, ?_, ?_, ?_, .of_none nc' (hd.clear.of_eq pk.stack)⟩
  · exact S.keep _ _ _ _ sat (by rw [sem]; nofun) np1
  · refine CalleeRun.stackK_keep sk pk.stack fr fun a site ka => ?_
    have ka' : CalleeRun.Kept P.arch abiReal P.prog a t := by
      rw [ht]
      exact AheadStay.kept_move ka
    have fc := S.ret.fc
    rw [x86] at fc site ka' sat ⊢
    exact KeptStep.kept_row cs.run cs.probe (tblFacts_of S x86) (limFacts_of S) fc here.frames here.probe here'.probe
      here.heap.sep here.extra hcal next (by rw [sem]; rfl) sat site ka'
  · obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
    refine Ahead.row (signals := P.tbl.signals) (fun h => by rw [htbl] at h; exact h)
      ahead1 sat (by rw [sem]; rfl) (fun _ => here.extra) np1 fun w₁ hh => ?_
    rw [sem] at hh
    exact effect_of_quiet pk hh.2.1
  · rw [fn']
    exact rc
  · exact nh.keep pk.handlers pk.stack

/-! ## Single result of an arithmetic barrier -/

private def nonNoneW (w : opt_verify.seg.Write) : Bool := w.val != BeamcCore.Opt.ssa_sym.sym.NONE

private theorem filter_push_none {ws ws' : alloc.vec.Vec opt_verify.seg.Write} {w : opt_verify.seg.Write}
    (hw : w.val = BeamcCore.Opt.ssa_sym.sym.NONE) (hp : alloc.vec.Vec.push ws w = ok ws') :
    ws'.val.filter nonNoneW = ws.val.filter nonNoneW := by
  rw [BeamcProofs.Ssa.push_ok _ _ _ hp, List.filter_append]
  simp [nonNoneW, hw]

private theorem usize_add1 {i j : Std.Usize} (h : i + 1#usize = ok j) : j.val = i.val + 1 := by
  have e := UScalar.add_equiv i 1#usize; rw [h] at e; simpa using e.2.1

private theorem filter_unless_none {ws ws' : alloc.vec.Vec opt_verify.seg.Write} {l : opt_verify.seg.Loc}
    {b : Bool} (e : (if b = true then ok ws else alloc.vec.Vec.push ws
      ({ loc := l, val := opt_verify.seg.NONE } : opt_verify.seg.Write)) = ok ws') :
    ws'.val.filter nonNoneW = ws.val.filter nonNoneW := by
  by_cases hb : b = true
  · rw [if_pos hb] at e; cases Result.ok_injective e; rfl
  · rw [if_neg hb] at e; exact filter_push_none (by simp [opt_verify.seg.NONE, BeamcCore.Opt.ssa_sym.sym.NONE]) e

private theorem filter_retLoop_le {rets : Slice U32} {ph : U32} {ws0 ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.call_clobbers_loop rets ws0 ph 0#usize = ok ws) :
    (ws.val.filter nonNoneW).length ≤ (ws0.val.filter nonNoneW).length + rets.val.length := by
  unfold mach_verify.segprod.call_clobbers_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : alloc.vec.Vec opt_verify.seg.Write × Usize) =>
      mach_verify.segprod.call_clobbers_loop.body rets ph y.1 y.2)
    (fun y => (y.1.val.filter nonNoneW).length ≤ (ws0.val.filter nonNoneW).length + y.2.val ∧
      y.2.val ≤ rets.val.length)
    (fun ws => (ws.val.filter nonNoneW).length ≤ (ws0.val.filter nonNoneW).length + rets.val.length)
    ?_ ?_ (ws0, 0#usize) ws ⟨by simp, Nat.zero_le _⟩ h
  · rintro ⟨v, i⟩ ⟨v', i'⟩ ⟨hle, hbd⟩ hb
    unfold mach_verify.segprod.call_clobbers_loop.body at hb
    by_cases hc : i < Slice.len rets
    · rw [if_pos hc] at hb
      obtain ⟨x, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨v1, hv1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨i3, hi3, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have hinc : i3.val = i.val + 1 := usize_add1 hi3
      have hlen_lt : i.val < rets.val.length := by simpa [Slice.len] using hc
      have hv1' : v1.val = v.val ++ [{ loc := opt_verify.seg.Loc.Reg x, val := ph }] :=
        BeamcProofs.Ssa.push_ok _ _ _ hv1
      dsimp only at hle hbd ⊢
      refine ⟨?_, by omega⟩
      rw [hv1', List.filter_append, List.length_append]
      have h1 : (List.filter nonNoneW [{ loc := opt_verify.seg.Loc.Reg x, val := ph }]).length ≤ 1 := by
        cases hn : nonNoneW { loc := opt_verify.seg.Loc.Reg x, val := ph } <;> simp [hn]
      omega
    · rw [if_neg hc] at hb; cases Result.ok_injective hb
  · rintro ⟨v, i⟩ b ⟨hle, hbd⟩ hb
    unfold mach_verify.segprod.call_clobbers_loop.body at hb
    by_cases hc : i < Slice.len rets
    · rw [if_pos hc] at hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
    · rw [if_neg hc] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      dsimp only at hle hbd ⊢
      have hge : rets.val.length ≤ i.val := by simpa [Slice.len] using hc
      omega

private theorem filter_poolLoop_eq {p : mach_verify.segprod.Prod} {keep : Slice U32}
    {ws : alloc.vec.Vec opt_verify.seg.Write}
    {y : alloc.vec.Vec U8 × U8 × U8 × U8 × U8 × U8 × U8 × alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.push_caller_saved_none_loop0 p ws keep 0#usize = ok y) :
    y.2.2.2.2.2.2.2.val.filter nonNoneW = ws.val.filter nonNoneW := by
  unfold mach_verify.segprod.push_caller_saved_none_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec opt_verify.seg.Write × Usize) =>
      mach_verify.segprod.push_caller_saved_none_loop0.body p keep x.1 x.2)
    (fun x => x.1.val.filter nonNoneW = ws.val.filter nonNoneW)
    (fun y => y.2.2.2.2.2.2.2.val.filter nonNoneW = ws.val.filter nonNoneW)
    ?_ ?_ (ws, 0#usize) y rfl h
  · rintro ⟨v, j⟩ y' hy hb
    unfold mach_verify.segprod.push_caller_saved_none_loop0.body at hb
    by_cases hc : j < alloc.vec.Vec.len p.ri.pool
    · rw [if_pos hc] at hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨b, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨ws1, hws1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq] at e
      subst e
      dsimp only at hy ⊢
      by_cases hbc : b = true
      · rw [if_pos hbc] at hws1; cases Result.ok_injective hws1; exact hy
      · rw [if_neg hbc] at hws1
        obtain ⟨_, -, hws1⟩ := (bind_eq_ok _ _ _).mp hws1
        rw [filter_unless_none hws1]; exact hy
    · rw [if_neg hc] at hb; cases Result.ok_injective hb
  · rintro ⟨v, j⟩ y' hy hb
    unfold mach_verify.segprod.push_caller_saved_none_loop0.body at hb
    by_cases hc : j < alloc.vec.Vec.len p.ri.pool
    · rw [if_pos hc] at hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
    · rw [if_neg hc] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e; exact hy

private theorem filter_fpLoop_eq {v : alloc.vec.Vec U8} {keep : Slice U32}
    {ws y : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.push_caller_saved_none_loop1 v ws keep 0#usize = ok y) :
    y.val.filter nonNoneW = ws.val.filter nonNoneW := by
  unfold mach_verify.segprod.push_caller_saved_none_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec opt_verify.seg.Write × Usize) =>
      mach_verify.segprod.push_caller_saved_none_loop1.body v keep x.1 x.2)
    (fun x => x.1.val.filter nonNoneW = ws.val.filter nonNoneW)
    (fun y => y.val.filter nonNoneW = ws.val.filter nonNoneW)
    ?_ ?_ (ws, 0#usize) y rfl h
  · rintro ⟨u, k⟩ ⟨u', k'⟩ hy hb
    unfold mach_verify.segprod.push_caller_saved_none_loop1.body at hb
    by_cases hc : k < alloc.vec.Vec.len v
    · rw [if_pos hc] at hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨ws1, hws1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [filter_unless_none hws1]; exact hy
    · rw [if_neg hc] at hb; cases Result.ok_injective hb
  · rintro ⟨u, k⟩ y' hy hb
    unfold mach_verify.segprod.push_caller_saved_none_loop1.body at hb
    by_cases hc : k < alloc.vec.Vec.len v
    · rw [if_pos hc] at hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
    · rw [if_neg hc] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e; exact hy

private theorem pushNone_filter {p : mach_verify.segprod.Prod}
    {ws ws' : alloc.vec.Vec opt_verify.seg.Write} {keep : Slice U32} {pk : Bool}
    (h : mach_verify.segprod.push_caller_saved_none p ws keep pk = ok ws') :
    ws'.val.filter nonNoneW = ws.val.filter nonNoneW := by
  unfold mach_verify.segprod.push_caller_saved_none at h
  obtain ⟨y, hy, h⟩ := (bind_eq_ok _ _ _).mp h
  have e0 := filter_poolLoop_eq hy
  obtain ⟨v, i, i1, i2, i3, i4, i5, wsA⟩ := y
  simp only [BeamcProofs.CertCheck.SegprodTrace.uncurry_eq] at h
  try dsimp only at h e0
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨wsB, hwsB, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨wsC, hwsC, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨wsD, hwsD, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨wsE, hwsE, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨wsF, hwsF, h⟩ := (bind_eq_ok _ _ _).mp h
  have eqF : wsF.val.filter nonNoneW = ws.val.filter nonNoneW := by
    rw [filter_unless_none hwsF, filter_unless_none hwsE, filter_fpLoop_eq hwsD,
      filter_unless_none hwsC, filter_unless_none hwsB, e0]
  by_cases hpk : pk = true
  · rw [if_pos hpk] at h
    cases Result.ok_injective h
    exact eqF
  · rw [if_neg hpk] at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨wsG, hwsG, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [filter_push_none (by simp [opt_verify.seg.NONE, BeamcCore.Opt.ssa_sym.sym.NONE]) h,
      filter_push_none (by simp [opt_verify.seg.NONE, BeamcCore.Opt.ssa_sym.sym.NONE]) hwsG, eqF]

theorem callClobbers_res_le {p : mach_verify.segprod.Prod} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {rets : Slice U32} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.call_clobbers p ar rets = ok (ws, ar')) :
    (ws.val.filter nonNoneW).length ≤ rets.val.length := by
  unfold mach_verify.segprod.call_clobbers at h
  obtain ⟨⟨ph, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨ws1, hws1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws2, hws2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨w, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws3, hws3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨e1, -⟩ := Prod.mk.inj (Result.ok_injective h)
  subst e1
  have ew : w = { loc := opt_verify.seg.Loc.Flags, val := opt_verify.seg.NONE } := (Result.ok_injective hw).symm
  rw [filter_push_none (by simp [ew, opt_verify.seg.NONE, BeamcCore.Opt.ssa_sym.sym.NONE]) hws3,
    pushNone_filter hws2]
  have := filter_retLoop_le hws1
  simpa using this

theorem result_count_eq {ws : Slice opt_verify.seg.Write} {n : Usize}
    (h : certcheck_mach.path_check.result_count ws = ok n) :
    n.val = (ws.val.filter nonNoneW).length := by
  unfold certcheck_mach.path_check.result_count certcheck_mach.path_check.result_count_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : Usize × Usize) => certcheck_mach.path_check.result_count_loop.body ws y.1 y.2)
    (fun y => y.1.val = ((ws.val.take y.2.val).filter nonNoneW).length ∧ y.2.val ≤ ws.val.length)
    (fun n => n.val = (ws.val.filter nonNoneW).length)
    ?_ ?_ (0#usize, 0#usize) n ⟨by simp, Nat.zero_le _⟩ h
  · rintro ⟨m, w⟩ ⟨m', w'⟩ ⟨hm, hbd⟩ hb
    unfold certcheck_mach.path_check.result_count_loop.body at hb
    by_cases hc : w < Slice.len ws
    · rw [if_pos hc] at hb
      obtain ⟨x, hx, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨m1, hm1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨w2, hw2, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨hlt, he⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hx
      have hw_inc : w2.val = w.val + 1 := usize_add1 hw2
      have htake : ws.val.take w2.val = ws.val.take w.val ++ [x] := by
        rw [hw_inc, List.take_add_one, List.getElem?_eq_getElem hlt, ← he]; rfl
      dsimp only at hlt he hm1 hw2 hw_inc htake hm hbd ⊢
      refine ⟨?_, by omega⟩
      rw [htake, List.filter_append, List.length_append]
      by_cases hn : x.val = ssa_sym.sym.NONE
      · have hf : nonNoneW x = false := by simp [nonNoneW, hn, ssa_sym.sym.NONE, BeamcCore.Opt.ssa_sym.sym.NONE]
        rw [if_neg (by simp [hn])] at hm1
        rw [← Result.ok_injective hm1]; simp [hf]; omega
      · have ht : nonNoneW x = true := by
          simp only [nonNoneW, bne_iff_ne, ne_eq]
          intro e; exact hn (by simpa [ssa_sym.sym.NONE, BeamcCore.Opt.ssa_sym.sym.NONE, U32.rMax] using e)
        have hif : (if (x.val != ssa_sym.sym.NONE) = true then m + 1#usize else ok m) = ok m1 := hm1
        rw [if_pos (by simp only [bne_iff_ne, ne_eq]; exact hn)] at hif
        have := usize_add1 hif
        simp [ht]; omega
    · rw [if_neg hc] at hb; cases Result.ok_injective hb
  · rintro ⟨m, w⟩ b ⟨hm, hbd⟩ hb
    unfold certcheck_mach.path_check.result_count_loop.body at hb
    by_cases hc : w < Slice.len ws
    · rw [if_pos hc] at hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
    · rw [if_neg hc] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      dsimp only at hm hbd ⊢
      have hge : ws.val.length ≤ w.val := by simpa [Slice.len] using hc
      rw [show w.val = ws.val.length by omega, List.take_length] at hm
      exact hm

private theorem loop1_len {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {nres : Usize}
    {vals res : alloc.vec.Vec U32}
    (h : certcheck_mach.path_check.tgt_event_loop1 ar nres (alloc.vec.Vec.new U32) vals 0#usize = ok (ar1, res)) :
    res.val.length = nres.val := by
  unfold certcheck_mach.path_check.tgt_event_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec U32 × Usize) =>
      certcheck_mach.path_check.tgt_event_loop1.body nres vals y.1 y.2.1 y.2.2)
    (fun y => y.2.1.val.length = y.2.2.val ∧ y.2.2.val ≤ nres.val)
    (fun p => p.2.val.length = nres.val)
    ?_ ?_ (ar, alloc.vec.Vec.new U32, 0#usize) (ar1, res) ⟨by simp, Nat.zero_le _⟩ h
  · rintro ⟨a0, r0, idx⟩ ⟨a1, r1, idx1⟩ ⟨hl, hbd⟩ hb
    unfold certcheck_mach.path_check.tgt_event_loop1.body at hb
    by_cases hc : idx < nres
    · rw [if_pos hc] at hb
      obtain ⟨⟨a2, r2⟩, hr2, hb⟩ := (bind_eq_ok _ _ _).mp hb
      dsimp only at hb
      obtain ⟨idx2, hidx2, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have hinc : idx2.val = idx.val + 1 := usize_add1 hidx2
      dsimp only at hl hbd ⊢
      have hlen : r2.val.length = r0.val.length + 1 := by
        split at hr2
        · obtain ⟨_, -, hr2⟩ := (bind_eq_ok _ _ _).mp hr2
          obtain ⟨r3, hr3, hr2⟩ := (bind_eq_ok _ _ _).mp hr2
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hr2)
          rw [BeamcProofs.Ssa.push_ok _ _ _ hr3, List.length_append, List.length_singleton]
        · obtain ⟨⟨_, _⟩, -, hr2⟩ := (bind_eq_ok _ _ _).mp hr2
          obtain ⟨r3, hr3, hr2⟩ := (bind_eq_ok _ _ _).mp hr2
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hr2)
          rw [BeamcProofs.Ssa.push_ok _ _ _ hr3, List.length_append, List.length_singleton]
      have hlt_idx : idx.val < nres.val := by simpa using hc
      exact ⟨by simp [hlen, hinc, hl], by omega⟩
    · rw [if_neg hc] at hb; cases Result.ok_injective hb
  · rintro ⟨a0, r0, idx⟩ p ⟨hl, hbd⟩ hb
    unfold certcheck_mach.path_check.tgt_event_loop1.body at hb
    by_cases hc : idx < nres
    · rw [if_pos hc] at hb
      obtain ⟨⟨_, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      dsimp only at hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
    · rw [if_neg hc] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      dsimp only at hl hbd ⊢
      have hge : nres.val ≤ idx.val := by simpa using hc
      omega

theorem tgt_event_bar_len {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {seg : opt_verify.seg.Segment}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {step op : U32} {imm : alloc.vec.Vec U64}
    {args : alloc.vec.Vec U32}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    ∃ (i : Usize) (ss : opt_verify.seg.SymStep) (nres : Usize) (res : alloc.vec.Vec U32),
      step.val = i.val ∧
      seg.steps.val[i.val]? = some ss ∧
      certcheck_mach.path_check.result_count (alloc.vec.Vec.deref ss.writes) = ok nres ∧
      res.val.length = nres.val ∧
      ps1.bars.val = ps.bars.val ++ [{ step, op, imm, args, results := res, epoch := st.epoch }] := by
  unfold certcheck_mach.path_check.tgt_event at h
  simp only at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ss, hss, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨nres, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨t0, h0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, v6, v7', v8', v9t, v10g, isLo, isHi, v11a, vmv, vps, vsd, vals⟩ := t0
  have k := BeamcProofs.CertCheck.WalkRecord.loop0_log h0
  simp only at k
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := k
  change (Std.bind _ _) = _ at h
  obtain ⟨⟨ar1, res⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  change (Std.bind _ _) = _ at h
  obtain ⟨prev, -, h⟩ := (bind_eq_ok _ _ _).mp h
  change (Std.bind _ _) = _ at h
  obtain ⟨terms, -, h⟩ := (bind_eq_ok _ _ _).mp h
  change (Std.bind _ _) = _ at h
  obtain ⟨⟨b, ar3, st1, cur1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨hb, h⟩ | ⟨-, h⟩
  · subst hb
    obtain ⟨st1', -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨L, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v13, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have hbars : ps1.bars.val = ps.bars.val ++ [{ step, op, imm, args, results := res, epoch := st.epoch }] := by
      change (ite _ _ _) = _ at h
      rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨v16, h16, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq, true_and] at e
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e
        exact BeamcProofs.Ssa.push_ok _ _ _ h16
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨v16, h16, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq, true_and] at e
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e
        exact BeamcProofs.Ssa.push_ok _ _ _ h16
    obtain ⟨hlt_s, he_s⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hss
    have hstep_i : step.val = i.val := by
      have := Result.ok_injective hi
      simpa using congrArg UScalar.val this
    exact ⟨i, ss, nres, res, hstep_i, by rw [List.getElem?_eq_getElem hlt_s, ← he_s], hn, loop1_len h1, hbars⟩
  · have := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).1).1
    simp [opt_verify.VALID, certcheck.CC_SYNC] at this

theorem arith_resTy {World : Type} {X : CutCtx World} {c : Nat} {pi ci : Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT ps' : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {step op : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
    (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows)
    (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (sf : BeamcProofs.CertCheck.BarStepOnce.SegFwd X.segs.val[ci.val])
    {tr : List (Nat × Nat)} (ct : PathTrace X pi ci tr)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (ia : BeamcProofs.CertCheck.ArithStep.IsAnyArith op)
    {entryCsr : Nat → BitVec 64} {pin : EntryPin} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : BeamcProofs.SsaSym.W.Openings} {σs : BeamcProofs.Spec.FullMachine.State World}
    {σt : BeamcProofs.Sim.MachEv.State World} {pw : BeamcProofs.CertCheck.PendPin.Rets}
    {Zn : BeamcProofs.CertCheck.Region.Zones}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {npin : Nat → Option (BitVec 64)} {rv : Std.U32 → BeamcProofs.Spec.FullVal → Prop}
    (coh : BeamcProofs.CertCheck.Walk.CohAtP (CutEnvV X entryCsr pin ma Zn npin y psT) Zn
      (BeamcProofs.SsaSym.W.Reads.ofState σt.m) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt)
      cm ma vn npin psT.lits (y.1, y.2.1))
    (zin : BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn)
    (mvi : MovedInv X pi ci ar0 w0 vn y.1 y.2.1.moved.val y.2.1.epoch npin
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) ma)
    (al : BeamcProofs.CertCheck.Walk.AliveIn y.1 psT y.2.1.epoch)
    (src : SrcPart X c σs pi ci ar0 w0 psT vn pw y.2.1.epoch.val rv)
    (fa : BeamcProofs.CertCheck.Walk.Facts ar) (fa2 : BeamcProofs.CertCheck.Walk.Facts ar2)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (BeamcProofs.RouteB.Checker.MachInv.wArena y.1)
      (BeamcProofs.RouteB.Checker.MachInv.wArena ar))
    (lk : X.LinkOk) (lf : X.LitFacts)
    (stat : ∀ Es : BeamcProofs.SsaSym.Env, BeamcProofs.SsaSym.EnvTyped X.f Es →
      Es.literal = X.link.literal → X.SrcNames Es → Statics X Es)
    (hreg : X.abi.heap_reg ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false)
    {xs : Slice U32}
    (hres : certcheck_mach.resolve_all y.1 y.2.1 xs = ok (args, ar, st))
    (nn : ∀ j (hj : j < args.val.length), args.val[j] ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE)
    {argWord : Nat → BitVec 64}
    (words : ∀ {Zn : BeamcProofs.CertCheck.Region.Zones} {E : BeamcProofs.SsaSym.W.WEnv}
      {ρ : Nat → BitVec 64} {φ : Nat → BeamcProofs.RouteB.Checker.MachInv.FlagState},
      BeamcProofs.CertCheck.Coh.Coh Zn (BeamcProofs.SsaSym.W.Reads.ofState σt.m) ar st E ρ φ →
      E.ctx = pin.ctx → E.spEntry = pin.sp →
      ∀ j (hj : j < args.val.length), ρ args.val[j].val = argWord j) :
    ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
      ar.nodes.val[r.val]? = some (.Val u) → X.f.val_types.val[u.val]? = some .Term := by
  intro bar hbar' r hr u hu
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨_, _, arS0, psS0, wS0, -, -, -, -, hs, -⟩ := src_walk_of_accepted hA
  obtain ⟨-, -, ⟨p1, p2⟩, hnb0, ⟨res, hbar⟩, -⟩ := barrier_epochs R gcG ht hy hs hpc hsg hi hte
  have hlt := (List.getElem?_eq_some_iff.mp hbar).1
  obtain ⟨-, res1, r1, r2, -⟩ :=
    tgt_bar_pend R gcG ht hs hpc hsg sf ct hi hte fa2.2.2.1 p2
  rw [r2] at hbar'
  have hbarEq := Option.some.inj hbar'
  have hresEq : res1 = res := by
    rw [hbar] at r1
    exact (congrArg (·.results) (Option.some.inj r1)).symm
  have hrRes : r ∈ res.val := by
    rw [← hresEq]; rw [← hbarEq] at hr; exact hr
  obtain ⟨hpx, x', b', sb, bu, fr, z, σ1, tr1, Es, h1, h2, h5, hn, -, -, -, -, -, -, -, -, -⟩ :=
    BeamcProofs.CertCheck.BifVals.pair_at R gcG hA ht hpc hsg hi hte coh zin mvi al src fa nnv lk lf stat hreg al8 hnc
      hres nn words hs
  obtain ⟨-, p3, logZ, curZ⟩ := src_sync_facts hA hs
    (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock X c) h1 h2) hnb0 (by omega)
  have hbz : z.2.1.bars.val[z.2.1.next_bar.val]? =
      some { step, op, imm, args, results := res, epoch := st.epoch } := by
    rw [show z.2.1.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbar
  have hopOf : ∀ {a2 a3 : BeamcCore.Opt.ssa_sym.sym.Arena} {q : certcheck_mach.path_check.P} {w1 w2 : U64}
      {rr : alloc.vec.Vec U32} {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId},
      certcheck_mach.path_check.pair_barrier a2 X.f X.cert.paths.val[pi.val] z.2.1 key w1 = ok (some rr, a3, q, w2) →
      op = key.1 := by
    intro a2 a3 q w1 w2 rr key hpb
    obtain ⟨bar0, hb1, hbop, -⟩ := BeamcProofs.CertCheck.CallVals.pair_barrier_op hpb
    rw [hbz] at hb1; cases hb1; exact hbop
  rcases h5 with ⟨z', hstep, hl, hq⟩ | ⟨hidx, arm, ts, a', q', w', hleft, hst, -⟩ | hrais
  rotate_left
  · exfalso
    have hsb : X.f.blocks.val[bu.val]? = some sb := by rw [h2.hbu]; exact h2.hsb
    rcases id hleft with ⟨m, fn, bargs, hterm⟩ | ⟨m, fn, bargs, hterm⟩ | ⟨fn, bargs, hterm⟩
    · obtain ⟨_, opb, _, _, _, hpb, -, -, hkind⟩ := BeamcProofs.SsaSym.Ext.src_term_bif hst hsb hterm
      have e := hopOf hpb; rw [e] at ia
      rcases hkind with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact BeamcProofs.CertCheck.ArithStep.key_notAnyArith.2.1 ia
      · exact BeamcProofs.CertCheck.ArithStep.key_notAnyArith.2.2.2.2.2.2.2 ia
    · obtain ⟨-, _, _, _, _, _, _, _, -, -, -, hpb, -⟩ :=
        BeamcProofs.SsaSym.Ext.src_term_apply hst (fun _ h => by cases h) hsb hterm
      have e := hopOf hpb; rw [e] at ia
      exact BeamcProofs.CertCheck.ArithStep.key_notAnyArith.2.2.2.2.2.2.2 ia
    · obtain ⟨-, _, _, _, _, _, _, _, -, -, -, hpb, -⟩ :=
        BeamcProofs.SsaSym.Ext.src_term_fun hst (fun _ h => by cases h) hsb hterm
      have e := hopOf hpb; rw [e] at ia
      exact absurd ia (by
        unfold BeamcProofs.CertCheck.ArithStep.IsAnyArith BeamcProofs.CertCheck.BarrierRow.IsArith
          BeamcCore.CertCheck.certcheck_mach.path_check.B_TAIL_FUN
          BeamcCore.CertCheck.mach_verify.segprod.B_ADD BeamcCore.CertCheck.mach_verify.segprod.B_SUB
          BeamcCore.CertCheck.mach_verify.segprod.B_MUL
        simp only
        decide)
  · exfalso
    rcases raised_call_exc hA hs (hpc := hpc) (hpx := hpx) h1 h2 hrais with
      ⟨d0, m0, fn0, xs0, t0, hins0⟩ | ⟨ds0, fn0, xs0, t0, hins0, -⟩ | ⟨ds0, pa0, t0, hins0⟩ <;>
    · obtain ⟨_, _, _, _, _, ins, _, _, _, _, _, -, -, hins, -, -, -, -, -, -, -, tk, -⟩ :=
        raisedAt_exc h2 hrais
      obtain rfl := Option.some.inj (hins0.symm.trans hins)
      obtain ⟨-, -, key, _, _, _, _, _, hkey, hpb, -⟩ | ⟨-, -, key, _, _, _, _, hkey, hpb, -⟩ := tk
      · have e := hopOf hpb; rw [e] at ia
        obtain ⟨_, _, _, _, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩ := BeamcProofs.CertCheck.ArithStep.key_arithRow_any hkey ia <;> cases h
      · have e := hopOf hpb; rw [e] at ia
        obtain ⟨_, _, _, _, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩ := BeamcProofs.CertCheck.ArithStep.key_arithRow_any hkey ia <;> cases h
  · have r' : BeamcProofs.CertCheck.CutWalk.RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z' :=
      ⟨h2.going, h2.blk, h2.hbu, h2.hsb, h2.harm, h2.rows.tail hstep, hl⟩
    have fF := endFacts_sync hA hs (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock X c) h1 r')
    have hleft := h2.left
    have hsb := h2.hsb
    have hbu := h2.hbu
    obtain ⟨arz, psz, wz, k, left⟩ := z
    simp only at hleft; subst hleft
    obtain ⟨-, -, takes, r0, a, ps1, w1, left1, st1', k1, -, hrow, hl1, -, hk1, rfl⟩ :=
      BeamcProofs.CertCheck.CutWalk.blk_cont hstep
    simp only at hl; subst hl
    obtain rfl := BeamcProofs.CertCheck.CutWalk.row_left_none hl1
    cases takes with
    | true => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
    | false =>
    simp only at hq fF hbz logZ p3
    obtain ⟨blk, ins, uses, argsv, a1, hbk, hins, huses, hsy, -, -, -, s3, a2, hsym, nov2, hresB⟩ :=
      BeamcProofs.SsaSym.Ext.src_row_barrier hrow (fun e => by rw [e] at hq; omega)
        (fun b2 hb2 hop => by
          rw [hbz] at hb2
          cases hb2
          dsimp only at hop
          rw [hop] at ia
          unfold BeamcProofs.CertCheck.ArithStep.IsAnyArith BeamcProofs.CertCheck.BarrierRow.IsArith
            mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB mach_verify.segprod.B_MUL
            certcheck_mach.path_check.B_CALL_APPLY at ia
          simp at ia)
    rcases hresB with ⟨hkind, key, psp, a3p, rr, w1p, psq, a3, hkey, hpb, -, hlen, hexc, hbind⟩ |
      ⟨-, key, _, _, _, _, handler, _, hpb, -, -, hisbo, -⟩
    swap
    · exfalso
      have ia' : BeamcProofs.CertCheck.ArithStep.IsAnyArith key.1 := (hopOf hpb) ▸ ia
      rcases ia' with (hadd | hsub) | hmul
      · rw [hadd] at hisbo
        unfold certcheck_mach.path_check.is_prim_branch_only certcheck_mach.path_check.B_PRIM
          mach_verify.segprod.B_ADD at hisbo
        simp at hisbo
      · rw [hsub] at hisbo
        unfold certcheck_mach.path_check.is_prim_branch_only certcheck_mach.path_check.B_PRIM
          mach_verify.segprod.B_SUB at hisbo
        simp at hisbo
      · rw [hmul] at hisbo
        unfold certcheck_mach.path_check.is_prim_branch_only certcheck_mach.path_check.B_PRIM
          mach_verify.segprod.B_MUL at hisbo
        simp at hisbo
    rw [hbu, hsb] at hbk; cases hbk
    have hop := hopOf hpb
    have ia' : BeamcProofs.CertCheck.ArithStep.IsAnyArith key.1 := hop ▸ ia
    have bd : (BeamcProofs.SsaSym.Ext.absArena a).length < BeamcProofs.SsaSym.NONE := by
      simp only [BeamcProofs.SsaSym.Ext.absArena, List.length_map, BeamcProofs.SsaSym.NONE]
      have := fF.2.1; omega
    have nova : a.overflow = false := fF.1.2.2.1
    obtain ⟨_, _, _, _, -, hk'⟩ := BeamcProofs.CertCheck.ArithStep.key_arithRow_any hkey ia'
    obtain rfl : a = a3 := hbind.arena
    have Fe : BeamcProofs.RouteB.Checker.ArenaFrame.Fr a3p a :=
      BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_next hexc
    have Fc : BeamcProofs.RouteB.Checker.ArenaFrame.Fr a2 a :=
      (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpb).trans Fe
    have bd2 : (BeamcProofs.SsaSym.Ext.absArena a2).length < BeamcProofs.SsaSym.NONE :=
      Nat.lt_of_le_of_lt (Fc.2 nova bd).length_le bd
    have Fz : BeamcProofs.RouteB.Checker.ArenaFrame.Fr arz a2 :=
      (BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy).trans
        (BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym)
    obtain ⟨d, l, rA, hie, hkv, t1, -, -⟩ :=
      BeamcProofs.CertCheck.ArithStep.arith_ins_any hsym nov2 bd2 hkind hkey ia'
    have preA : ar.nodes.val <+: a.nodes.val :=
      ((p1.trans p2).trans p3).trans (BeamcProofs.SsaSym.Ext.ext_prefix ((Fz.trans Fc).2 nova bd))
    obtain ⟨hd0, -, -, -⟩ := BeamcProofs.SsaSym.Ext.bar_row_dests hsym nov2 bd2 hkind hkey
    have hres1 : rr = res := by
      obtain ⟨bar0, hb1, e, -⟩ := pair_barrier_shape hpb
      rw [hbz] at hb1; cases hb1; exact e
    have one : BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins = [d] := by
      rw [hie]; cases BeamcProofs.CertCheck.ArithStep.arithOp key.1 <;> rfl
    have dst1 := hbind.leaf
    have hd0' : s3.defs.val.map (·.1) = [d] := hd0.trans one
    have l1 : 1 = rr.val.length := by
      have h := congrArg List.length hd0'
      rw [List.length_map] at h
      exact h.symm.trans hlen
    obtain ⟨x, ex⟩ := List.length_eq_one_iff.mp l1.symm
    rw [hres1] at ex
    rw [ex] at hrRes
    obtain rfl := List.mem_singleton.mp hrRes
    have h := BeamcProofs.RouteB.Checker.SrcFrame.node_exc_next hexc nova bd
      (dst1 0 d r (by rw [hd0']; rfl) (by rw [hres1, ex]; rfl))
    rw [BeamcProofs.CertCheck.AddSound.prefix_getElem? preA hu] at h
    cases h
    exact t1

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
    (U : ∀ (g : Nat) (ops : List beamc_core.mach.MachOp) (n : Nat), P.prog.funcs[g]? = some ops → 0 < n → n ≤ 4 * ops.length + 3 → n ∈ P.ulens)
    (epo : EpochOpens R)
    (pwo : RetsOpen R) {f0 : Nat} (init : MachEv.Init P.arch abiReal P.prog f0 (R.T.st 0))
    (here : ∀ m, InLen R.T.len m → (R.T.st m).outcome = .running → RunHere P dep (R.T.st m))
    (callers : ∀ m pc cal, InLen R.T.len m → P.tbl.calleeAt P.prog (R.T.st m).func pc = some cal →
      ¬ CallChecks.Quiet cal → ∀ fr ∈ (R.T.st m).frames, (∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧
        RetSite P fr.func fr.retOp) ∨ LocalCheck P fr.func (fr.retOp - 1))
    {c k0 i : Nat} {k k' : Nat × Nat} {ev : List (semM P abiReal).Ev} (hop : R.T.hop R.B R.E k ev k')
    (trav : R.Trav g c k0 i k) {π : Nat → Nat} (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k) {eC : Nat → BitVec 64}
    {pin : EntryPin} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hl : i + 1 < p.shape.len) (hk : P.kind g p i = .rtcall)
    (arm : OnArm (P.X g) eC pin c π i p (R.T.st k.1)) {ks : List (Kont World)}
    (stack : StackR P abiReal R row ks σs (R.T.st k.1))
    (ent : EntryCsr P abiReal eC ks (R.T.st k.1))
    (pend : Pend P R ks k.1)
    {ci : Usize} {y : WState}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (A : RtAt P g pin (R.T.st k.1) ci y cl) (hna : ¬ NotArith cl) (nm : ∀ n, cl.op ≠ .CallRt .BifMul n)
    (he : k.2 = R.E k.1)
    (ra : ∃ pi ar0 w0 t ch, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      t[i]? = some (y.2.2.1.step.val, ch)) :
    ∃ o va vb, ArithReads (P.X g) pin c (P.W g) (push π i (p.choice i)) i (R.T.st k.1) o va vb ∧
      ArithOut P abiReal R (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs k ev k'
        (movePc (R.T.st k.1) cl.pos.val) o va vb := by
  have F := S.fn g hg
  obtain ⟨eA, eP, -, -, -, eF⟩ := S.shared g hg
  have fk : (R.T.st k.1).func = g := A.pos.1.trans eF
  obtain ⟨sym, n0, hcop, hsym⟩ := sym_of_not_notArith hna nm
  let op : I64Op := match sym with | .BifAdd => .add | _ => .sub
  obtain ⟨hlt, hin', hB', nB'⟩ := macro_at r hop he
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
  have hAR : ArithReads (P.X g) pin c (P.W g) (push π i (p.choice i)) i (R.T.st k.1) op va vb := by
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
        (R.T.st k.1) pi ci' ar0 w0 y' psT := (hI pi ci' ar0 w0 tr' hRun.1 hRun.2.1 hRun.2.2.1
      (Nat.lt_of_succ_lt hRun.2.2.2.1) (fun j hj => (hRun.2.2.2.2 j (Nat.lt_succ_of_lt hj)).trans
        (by unfold push; rw [if_neg (Nat.ne_of_lt hj)])) y' psT lits ht' fY0 uY0 hy').1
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
    obtain ⟨bar, imm0, args0, roots0, ws, r1, r2, na, nb, nsp, ar1, ar2, ar3, hia, hopB, -, hkA, -,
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
    refine ⟨by rw [hopE]; exact .inl hia, by rw [hopE, hopB]; rcases hsym with rfl | rfl <;> rfl, sameA, alloc.vec.Vec.deref args0,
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
        obtain ⟨x0, ps0, q0, q, q', h0, w, w'⟩ :=
          BeamcProofs.CertCheck.RetWord.tgtAt_same hpc (by obtain ⟨_, hpx', _⟩ := ht'; exact hpx') hsg ht' ht1
        rcases WalkRun.succ_inv h0 w' with
          ⟨z, hz, hit⟩ | ⟨z, arZ, stZ, curZ, evZ, qZ, qZ', hz, hit, ar2Z, st2Z, st2Z', cur2Z, hteZ, hsmfZ, hzy1⟩
        · obtain ⟨rfl, -⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 i _ _ _ _ _ _ w hz hy'
            (BeamcProofs.RouteB.Checker.Walk.iter_running hit)
          have e1 := BeamcProofs.CertCheck.RetWord.iter_det hit hi'
          have hfalse : y1.2.2.2.2 = false := by rw [← e1]
          rw [hfalse] at hy1
          exact (Bool.false_ne_true hy1).elim
        · obtain ⟨rfl, rfl, -⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 i _ _ _ _ _ _ w hz hy'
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
  have hfs_zero_and_ent : (dep g cl.pos.val = false → P.prog.frameSize g = 0) ∧
      EntryCsr P abiReal eC ks (R.T.st k'.1) ∧
      EntryCsr P abiReal (homeCsr P.arch P.prog (R.T.st k'.1)) ks (R.T.st k'.1) := by
    have hsg0 : ci.val < (P.X g).segs.val.length := A.bar.1
    obtain ⟨-, opB0, immB0, xsB0, roB0, wsB0, hr0⟩ := BeamcProofs.RouteB.Checker.RetSiteOf.hands_barrier
      A.call (F.table.noErr ci hsg0)
      (.inl ⟨sym, n0, hcop, .inr (by rcases hsym with rfl | rfl <;> simp [BeamcProofs.RouteB.E2.RowSym])⟩)
    have hrc0 : mach_verify.segprod.rt_row_call cl.pB (P.W g).mf (P.W g).sigs cl.arB cl.pos cl.sp sym =
        ok (.Ok (.Step (.Barrier opB0 immB0 xsB0 roB0) wsB0), cl.pA, cl.arA) := by
      have eqc := cl.eq
      rw [hr0, hcop] at eqc
      rcases hsym with rfl | rfl <;>
        exact (BeamcProofs.RouteB.E2.one_op_callRt_row (sym := _) (by simp [BeamcProofs.RouteB.E2.RowSym]) eqc).1
    obtain ⟨nt0, rrow0, hnt0, hrow0, -, -, -, -, hrun0⟩ := BeamcProofs.RouteB.E2.rt_row_call_ok hrc0
    obtain ⟨hresRow0, -, -, -⟩ := arith_row hsym hnt0 hrow0
    have har0 : mach_verify.segprod.arith_call cl.pB (P.W g).mf cl.arB cl.pos cl.sp rrow0 =
        ok (.Ok (.Step (.Barrier opB0 immB0 xsB0 roB0) wsB0), cl.arA) := by
      rcases hrun0 with ⟨_, _, _, _, ⟨h1, -⟩ | ⟨h1, -⟩⟩ | ⟨-, _, har0⟩
      · rw [hresRow0] at h1; cases h1
      · rw [hresRow0] at h1; cases h1
      · exact har0
    have hfr : cl.sp.val ≠ 0 ∨ (P.W g).mf.frame_size = 0#u32 := arith_call_frame har0
    have hno0 : cl.sp.val = 0 → P.prog.saved Arch.x86 g = [] := by
      intro h0
      have hfm0 : P.prog.frameSize g = 0 := by
        rw [frame]
        rcases hfr with h | h
        · exact (h h0).elim
        · rw [h]; rfl
      simpa [x86] using S.ret.fc.noSave0 g hfm0
    have M0 := r.mem k.1 (hin'.le (Nat.le_of_lt hlt))
    have hsp_eq_m : (movePc (R.T.st k.1) cl.pos.val).m.regs Arch.x86.spReg =
        (R.T.st k.1).m.regs P.arch.spReg := by rw [x86]; rfl
    have hlo_s : (movePc (R.T.st k.1) cl.pos.val).stackLo = (R.T.st k.1).stackLo := rfl
    have htop_s : (movePc (R.T.st k.1) cl.pos.val).stackTop = (R.T.st k.1).stackTop := rfl
    have hfm_eq : (movePc (R.T.st k.1) cl.pos.val).func = g := fk
    have hsp_al8 : ((movePc (R.T.st k.1) cl.pos.val).m.regs Arch.x86.spReg).toNat % 8 = 0 := by
      have ha := hereS.frames.align (BeamcProofs.RouteB.Checker.RunFrames.entrySlot P.prog dep
        (movePc (R.T.st k.1) cl.pos.val))
        (by cases (movePc (R.T.st k.1) cl.pos.val).frames <;> exact List.mem_cons_self)
      unfold BeamcProofs.RouteB.Checker.RunFrames.entrySlot at ha
      have hfm := S.ret.fc.frame8 (movePc (R.T.st k.1) cl.pos.val).func
      by_cases hdep : dep (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc = true
      · rw [if_pos hdep] at ha; omega
      · rw [if_neg hdep, Nat.add_zero] at ha; omega
    have nw0 : ∀ m, (P.tbl.row (.rt sym)).writtenSlots m = [] := by
      obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
      rw [htbl]
      rcases hsym with rfl | rfl <;> exact fun _ => rfl
    obtain ⟨pi0, ar00, w00, t0, ch0, ra0, hn0⟩ := ra
    have hRun0 := ra0
    have hA0 := hRun0.2.1
    have ct0 := hRun0.2.2.1
    have hl0 := hRun0.2.2.2.1
    obtain ⟨y0, psT0, lits0, ht0, hy0, fY0, uY0⟩ :=
      BeamcProofs.RouteB.Checker.WalkPos.tgtAt_facts hA0 ct0 i (Nat.lt_of_succ_lt hl0)
    have hpc0' : pi0.val < (P.X g).cert.cut.paths.val.length := ct0.choose
    have hb0 : BeamcProofs.CertCheck.CutWalk.InvBody (P.X g) eC pin c (P.cm g k0) (P.ma g k0) (P.pw g k0)
        (P.W g) σs (R.T.st k.1) pi0 ci ar00 w00 y0 psT0 :=
      (hI pi0 ci ar00 w00 t0 hRun0.1 hA0 ct0 (Nat.lt_of_succ_lt hl0)
        (fun j hj => (hRun0.2.2.2.2 j (Nat.lt_succ_of_lt hj)).trans
          (by unfold push; rw [if_neg (Nat.ne_of_lt hj)]))
        y0 psT0 lits0 ht0 fY0 uY0 hy0).1
    obtain ⟨Zn0, vn0, npin0, coh0, -, -, -, -, -, hpc_y0⟩ := hb0
    have hI0 := F.table.inv ci hsg0
    obtain ⟨ch', hn'⟩ := (step_of_trace ht0 ct0 hy0).resolve_right (by
      obtain ⟨-, -, c1, _, -, -, hc1, -⟩ := hpc_y0
      have := hI0.lt hc1
      have := hI0.cap
      omega)
    obtain ⟨eci, est⟩ := BeamcProofs.RouteB.Checker.CallResume.same_step hRun0 ra0 hn' hn0
    have hc0 : (P.W g).C ci y0.2.2.1.step.val = some cl := by rw [eci, est]; exact A.call
    have htop_base : ((movePc (R.T.st k.1) cl.pos.val).m.regs Arch.x86.spReg).toNat +
        (if dep g cl.pos.val = true then P.prog.frameSize g else 0) + 8 ≤
        (movePc (R.T.st k.1) cl.pos.val).stackTop.toNat := by
      have ht := hereS.frames.chain.top
      unfold BeamcProofs.RouteB.Checker.RunFrames.entrySlot at ht
      rw [hfm_eq] at ht
      exact ht
    have hsp_lo0 : (movePc (R.T.st k.1) cl.pos.val).stackLo.toNat ≤
        ((movePc (R.T.st k.1) cl.pos.val).m.regs Arch.x86.spReg).toNat := by
      have hfl := hereS.probe.floor
      have hen0 := hereS.probe.entry
      unfold BeamcProofs.RouteB.Checker.RunFrames.entrySlot at hen0
      rw [hfm_eq, show (movePc (R.T.st k.1) cl.pos.val).m.pc = cl.pos.val from rfl] at hen0
      have hfit0 := cs.probe.fits g
      by_cases hdep : dep g cl.pos.val = true
      · rw [if_pos hdep] at hen0; omega
      · rw [if_neg hdep, Nat.add_zero] at hen0; omega
    have hfs_zero : dep g cl.pos.val = false → P.prog.frameSize g = 0 := by
      intro hdepF
      have hno_ae : ¬ BeamcProofs.RouteB.Checker.StoreRun.AfterExit P (movePc (R.T.st k.1) cl.pos.val) := by
        intro hae
        obtain ⟨op', hop', hkind⟩ := BeamcProofs.RouteB.Checker.StoreRun.afterExit_op hae
        rw [hfm_eq, show (movePc (R.T.st k.1) cl.pos.val).m.pc = cl.pos.val from rfl, hopP] at hop'
        cases hop'
        rcases hkind with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
      cases he_s : (movePc (R.T.st k.1) cl.pos.val).entered with
      | false =>
        obtain ⟨-, -, c1, d, -, -, hc1, pos, -, -, hen, -⟩ := hpc_y0
        rw [hc0] at hc1; cases hc1
        have hd : cl.sp = d := by
          rcases pos with ⟨h, -⟩ | h | h
          · exact BeamcProofs.CertCheck.OpenTgt.absorb_offset h
          · exfalso; have hdone := h.1.1; rw [hr0] at hdone; cases hdone
          · exact h.2.1.symm
        subst hd
        have hc0_sp : cl.sp.val = 0 := by
          rcases hen with h0 | ⟨-, h_ent⟩
          · exact h0
          · rw [he_s] at h_ent; cases h_ent
        rw [frame]
        rcases hfr with h | h
        · exact (h hc0_sp).elim
        · rw [h]; rfl
      | true =>
        have hdep' : dep (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc = true :=
          (hereS.up he_s).resolve_right hno_ae
        rw [hfm_eq, show (movePc (R.T.st k.1) cl.pos.val).m.pc = cl.pos.val from rfl] at hdep'
        rw [hdepF] at hdep'; cases hdep'
    have hkeep0 : ∀ r ∈ Arch.x86.csrs, homeCsr Arch.x86 P.prog (R.T.st k'.1) r =
        homeCsr Arch.x86 P.prog (movePc (R.T.st k.1) cl.pos.val) r := by
      intro r hr
      exact homeCsr_nc_any (by rwa [x86] at sat)
        coll next nw0 (x86 ▸ S.ret.fc)
        hsp_lo0
        (by
          rw [hfm_eq]
          cases hdep : dep g cl.pos.val with
          | true => rw [if_pos hdep] at htop_base; omega
          | false =>
            rw [if_neg (by simp [hdep]), Nat.add_zero] at htop_base
            rw [hfs_zero hdep]; omega)
        hsp_al8
        (by
          rw [hfm_eq]
          have hlt_top := (movePc (R.T.st k.1) cl.pos.val).stackTop.isLt
          cases hdep : dep g cl.pos.val with
          | true => rw [if_pos hdep] at htop_base; omega
          | false =>
            rw [if_neg (by simp [hdep]), Nat.add_zero] at htop_base
            rw [hfs_zero hdep]; omega)
        hr
    have homes0 : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (movePc (R.T.st k.1) cl.pos.val) r = eC r := by
      obtain ⟨y1, psT1, lits1, ht1, hy1, fY1, -⟩ :=
        BeamcProofs.RouteB.Checker.WalkPos.tgtAt_facts hA0 ct0 (i + 1) hl0
      obtain ⟨x0, ps0, q0, q, q', h0, w, w'⟩ :=
        BeamcProofs.CertCheck.RetWord.tgtAt_same hpc0' (by obtain ⟨_, hpx', _⟩ := ht0; exact hpx') hsg0 ht0 ht1
      rcases WalkRun.succ_inv h0 w' with
        ⟨z, hz, hit⟩ | ⟨z, arZ, stZ, curZ, evZ, qZ, qZ', hz, hit, ar2Z, st2Z, st2Z', cur2Z, hteZ, hsmfZ, hzy1⟩
      · obtain ⟨rfl, -⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 i _ _ _ _ _ _ w hz hy0
          (BeamcProofs.RouteB.Checker.Walk.iter_running hit)
        have hlt_s0 := hI0.lt hc0
        obtain ⟨a0, ha0⟩ : ∃ a0, (P.X g).segs.val[ci.val].steps.val[z.2.2.1.step.val]? = some a0 :=
          ⟨_, List.getElem?_eq_getElem hlt_s0⟩
        obtain ⟨bar0, _, _, _, _, _, _, _, _, _, _, _, _, hia0, -, -, hkA0, -⟩ :=
          arith_step hI0 hc0 hcop hsym hr0 ha0
        have hbat : BeamcProofs.CertCheck.CutShape.barrierAt (P.X g).segs.val[ci.val] z.2.2.1.step.val = true := by
          unfold BeamcProofs.CertCheck.CutShape.barrierAt
          simp only [ha0, hkA0]
          rcases hia0 with rfl | rfl
          · unfold mach_verify.segprod.B_ADD mach_verify.segprod.B_BIFCMP; decide
          · unfold mach_verify.segprod.B_SUB mach_verify.segprod.B_BIFCMP; decide
        have hstop := (BeamcProofs.CertCheck.CutWalk.iter_barrier_iff hit
          (fun e => by rw [hy1] at e; cases e)).mp hbat
        exact (Bool.false_ne_true (hstop.1.symm.trans hy1)).elim
      · obtain ⟨rfl, rfl, -⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 i _ _ _ _ _ _ w hz hy0
          (BeamcProofs.RouteB.Checker.Walk.iter_running hit)
        have hlt_s0 := hI0.lt hc0
        obtain ⟨a00, ha00⟩ : ∃ a00, (P.X g).segs.val[ci.val].steps.val[z.2.2.1.step.val]? = some a00 :=
          ⟨_, List.getElem?_eq_getElem hlt_s0⟩
        obtain ⟨bar00, _, _, _, _, _, _, _, _, _, _, _, _, hia00, -, -, hkA00, -⟩ :=
          arith_step hI0 hc0 hcop hsym hr0 ha00
        have hbat0 : BeamcProofs.CertCheck.CutShape.barrierAt (P.X g).segs.val[ci.val] z.2.2.1.step.val = true := by
          unfold BeamcProofs.CertCheck.CutShape.barrierAt
          simp only [ha00, hkA00]
          rcases hia00 with rfl | rfl
          · unfold mach_verify.segprod.B_ADD mach_verify.segprod.B_BIFCMP; decide
          · unfold mach_verify.segprod.B_SUB mach_verify.segprod.B_BIFCMP; decide
        have hnb : ∀ k, evZ ≠ .Bad k := fun k he => by
          have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hit
          obtain ⟨ar0, st0, cur0, ev0, run0⟩ := z
          simp only at hr
          subst hr
          have hit' : certcheck_mach.next_event_loop.body (P.X g).segs.val[ci.val]
              (P.X g).cert.cut.paths.val[pi0.val].g_arms.deref ar0 st0 cur0 ev0 true =
              ok (cont (arZ, stZ, curZ, .Bad k, false)) := by
            rw [he] at hit; exact hit
          have hk_ne := BeamcProofs.CertCheck.CutEndLabel.body_bad hit' rfl
          rw [he] at hteZ
          unfold certcheck_mach.path_check.tgt_event at hteZ
          exact hk_ne (congrArg (fun x => x.1.1) (Result.ok_injective hteZ))
        obtain ⟨-, stpZ, opZ, immZ, argsZ, hevZ⟩ :=
          (BeamcProofs.CertCheck.CutWalk.iter_barrier_iff hit (fun _ => hnb)).mp hbat0
        subst hevZ
        have fa20 : Facts ar2Z := by
          have := congrArg (fun x => x.1) hzy1
          dsimp only at this
          rwa [this] at fY1
        have nnv0 := (BeamcProofs.CertCheck.NoNewValue.event_noNew R0 hA0 ct0 hl0 ht0 hpc0' hsg0 hit hteZ).1
        have nnv20 := (BeamcProofs.CertCheck.NoNewValue.event_noNew R0 hA0 ct0 hl0 ht0 hpc0' hsg0 hit hteZ).2
        obtain ⟨estp0, a0, ha0⟩ := barrier_at hit
        obtain ⟨bar0, _, _, _, _, _, _, _, _, _, _, _, _, hia0, -, -, hkA0, -⟩ :=
          arith_step hI0 hc0 hcop hsym hr0 ha0
        have hnc0 : certcheck_mach.barrier_collects bar0 = ok false := by
          rw [BeamcProofs.CertCheck.BarrierRow.barrier_collects_eq]
          simp [hia0]
        have hfit : 8 * (P.prog.saved Arch.x86 g).length ≤ P.prog.frameSize g := by
          by_cases hsE : P.prog.saved Arch.x86 g = []
          · rw [hsE]; simp
          · rcases S.ret.fc.fits g with h0 | hle
            · have := S.ret.fc.noSave0 g h0; rw [x86] at this; exact (hsE this).elim
            · have h1 := hle.1; rw [x86] at h1; omega
        have hup : P.prog.saved Arch.x86 g ≠ [] →
            (movePc (R.T.st k.1) cl.pos.val).entered = true ∧
            pin.sp = (movePc (R.T.st k.1) cl.pos.val).m.regs Arch.x86.spReg +
              BitVec.ofNat 64 (P.prog.frameSize g) := by
          intro hne
          obtain ⟨-, -, c1, d, -, -, hc1, pos, -, hsp0, hen, -⟩ := hpc_y0
          rw [hc0] at hc1; cases hc1
          have hd : cl.sp = d := by
            rcases pos with ⟨h, -⟩ | h | h
            · exact BeamcProofs.CertCheck.OpenTgt.absorb_offset h
            · exfalso; have hdone := h.1.1; rw [hr0] at hdone; cases hdone
            · exact h.2.1.symm
          subst hd
          have hne0 : cl.sp.val ≠ 0 := fun h0 => hne (hno0 h0)
          rcases hen with h0 | ⟨hcf, h_ent⟩
          · exact (hne0 h0).elim
          · refine ⟨h_ent, ?_⟩
            have hno_ae : ¬ BeamcProofs.RouteB.Checker.StoreRun.AfterExit P (movePc (R.T.st k.1) cl.pos.val) := by
              intro hae
              obtain ⟨op', hop', hkind⟩ := BeamcProofs.RouteB.Checker.StoreRun.afterExit_op hae
              rw [hfm_eq, show (movePc (R.T.st k.1) cl.pos.val).m.pc = cl.pos.val from rfl, hopP] at hop'
              cases hop'
              rcases hkind with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
            have hdep := (hereS.up h_ent).resolve_right hno_ae
            have htop := hereS.frames.chain.top
            unfold BeamcProofs.RouteB.Checker.RunFrames.entrySlot at htop
            rw [hdep, if_pos rfl, hfm_eq, hsp_eq_m] at htop
            have hbar_sp : (R.T.st k.1).m.regs P.arch.spReg = pin.sp + cl.sp.bv := by
              rwa [((hI0.lp _ _ hc0).2.ri), F.ri.1] at hsp0
            have hzero : cl.sp.bv + BitVec.ofNat 64 (P.prog.frameSize g) = 0#64 := by
              rw [frame, ← BitVec.ofInt_natCast, ← BitVec.ofInt_toInt (x := cl.sp.bv)]
              change BitVec.ofInt 64 cl.sp.val + BitVec.ofInt 64 (P.W g).mf.frame_size.val = 0#64
              rw [hcf, ← BitVec.ofInt_add]
              simp
            rw [hsp_eq_m, hbar_sp, BitVec.add_assoc, hzero, BitVec.add_zero]
        have hnotTail : ¬ BeamcProofs.CertCheck.CutWalk.TailStep (P.W g) ci z := by
          rintro ⟨c1, hc1, ⟨hd, -⟩, -⟩
          rw [hc0] at hc1; cases hc1
          rw [hr0] at hd; cases hd
        have hseen_eq : seen (P.X g) (P.W g) ci (R.T.st k.1) z = R.T.st k.1 := by
          unfold seen; exact if_neg hnotTail
        have hraw := homes_ncbar R0 CutStepGlue.gcGrows ht0 hit (by rwa [estp0]) hkA0 hnc0 hteZ fa20 nnv0 nnv20
          coh0 (P := P.prog)
          (by rw [hseen_eq, fk]; simpa [x86] using F.slots)
          (by rw [hseen_eq, fk]; exact hfit)
          (by rw [hseen_eq, fk]; exact hup)
        intro r hr
        rw [x86] at hr ⊢
        have h := hraw r hr
        rw [hseen_eq] at h
        exact h
    let entHome := entry_arith S x86 cs rfl hereS hcal' next coll sat homes0 hkeep0 stack.2.1 ent
    refine ⟨hfs_zero, entryCsr_congr
      (eC := homeCsr P.arch P.prog (R.T.st k'.1))
      (eC' := eC)
      (fun r hr => (homes0 r hr).symm.trans (by
        have hr' : r ∈ Arch.x86.csrs := by rwa [← x86]
        have hk := hkeep0 r hr'
        rw [x86]
        exact hk.symm))
      S.ret.fc
      (HeapView.Le.refl _)
      (fun _ _ => BeamcProofs.RouteB.Checker.Callee.SameRoots.of_mem rfl)
      entHome, entHome⟩
  refine ⟨op, va, vb, hAR, ?_⟩
  cases hval : arithRes op va vb with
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
        (fun np => PlainLand.noHandler_boundary S r (WTrace.hop_in hop).2
          (by
            rcases id hop with ⟨h, -⟩ | ⟨-, -, -, hB, -⟩
            · exact absurd he (Nat.ne_of_lt h)
            · rwa [← r.B])
          np hg fE)
      have hv' : LaneRepr (heapView (P.X g).arch (P.X g).prog (R.T.st k'.1)) .Term
          ((R.T.st k'.1).m.regs P.arch.retReg) v := by
        rw [eA, eP]; exact hres
      refine .returned land eC v ((R.T.st k'.1).m.regs P.arch.retReg)
        hval ?_ (by rw [hev, htr]; rfl) ?_ ?_
      · -- ArithRuns
        refine ⟨hv', fun pi ci' ar0 w0 tr' hRun hpc hsg y' psT lits ar st cur step opB imm args ps' ar2 st2 cur2
          ht' hb' hi' hte' fa2' => ?_⟩
        have hA := hRun.2.1
        have ct := hRun.2.2.1
        have hlT := hRun.2.2.2.1
        have hy' := BeamcProofs.RouteB.Checker.Walk.iter_running hi'
        have I' := F.table.inv ci' hsg
        have ne' := F.table.noErr ci' hsg
        obtain ⟨pi0, ar00, w00, t0, ch0, ra0, hn0⟩ := ra
        obtain ⟨ch', hn'⟩ := (step_of_trace ht' ct hy').resolve_right (by
          obtain ⟨_, _, _, _, _, _, _, _, _, -, _, c1, _, -, -, hc1, -⟩ := id hb'
          have := I'.lt hc1
          have := I'.cap
          omega)
        obtain ⟨eci, est⟩ := BeamcProofs.RouteB.Checker.CallResume.same_step hRun ra0 hn' hn0
        have hc' : (P.W g).C ci' y'.2.2.1.step.val = some cl := by rw [eci, est]; exact A.call
        obtain ⟨estp, a, ha⟩ := barrier_at hi'
        have ha' : (P.X g).segs.val[ci'.val].steps.val[y'.2.2.1.step.val]? = some a := ha
        obtain ⟨-, opB0, immB0, xsB0, roB0, wsB0, hr0⟩ := BeamcProofs.RouteB.Checker.RetSiteOf.hands_barrier hc' ne'
          (.inl ⟨sym, n0, hcop, .inr (by rcases hsym with rfl | rfl <;> simp [BeamcProofs.RouteB.E2.RowSym])⟩)
        obtain ⟨bar, imm0, args0, roots0, ws, r1, r2, na, nb, nsp, ar1, ar2a, ar3, hia, hopB, -, hkA, hwsa,
          hr1, hreg1, hr2, hreg2, hcc, hsp, hargs, himm, hroots⟩ :=
          arith_step I' hc' hcop hsym hr0 ha'
        have hnc : certcheck_mach.barrier_collects bar = ok false := by
          rw [BeamcProofs.CertCheck.BarrierRow.barrier_collects_eq]
          simp [hia]
        have hspA : certcheck_mach.sp_args bar = ok 1#usize := by
          rcases hia with rfl | rfl <;>
            simp [certcheck_mach.sp_args, mach_verify.segprod.B_ADD, mach_verify.segprod.B_SUB]
        have hstp : (P.X g).segs.val[ci'.val].steps.val[step.val]? = some a := by rw [estp]; exact ha'
        have hT1 : TgtAt (P.X g) pi ci' ar0 w0 (i + 1) (restart ar2 st2 cur2) ps' lits := by
          obtain ⟨_, _, hpA, -, -, -, -⟩ := hA
          obtain ⟨_, _, arS0, psS0, wS0, -, -, -, -, hsS, -, -, -, -⟩ :=
            BeamcProofs.CertCheck.CutWalk.src_walk_of_path hpA
          obtain ⟨hpc_t, hpx_t, hsg_t, w1_t, ar3_t, st0_t, stM_t, env_t, rd_t, ar4_t, br_t, bf_t, trs_t, sp0_t,
            ar4s_t, st2s_t, ps0_t, al_t, smf0_t, q0_t, h1, h2, h3, h4, h5, h6, h7, h8, h9, w⟩ := ht'
          obtain ⟨_, _, _, w1', ar3', st', stM', env', rd', lits', ar4', br', bf', tr', sp', ar4s', st2s', ps0',
            ar5, st3, ps, cur, tend, mem, ar6, st4, heap, st5, heap0, st0', st6, room, al',
            hsr', hal', hpr', htr', hsm', hbf', hsp', hasp', ⟨smf', hsmf', hloop⟩, -, -, -, -, -, -⟩ := hsS
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := BeamcProofs.CertCheck.CutWalk.startRun_det hsr' h1
          obtain rfl := BeamcProofs.CertCheck.CutWalk.AliveRun.det h2 hal'
          rw [h3] at hpr'; simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hpr'; obtain ⟨rfl, rfl⟩ := hpr'
          rw [h4] at htr'; obtain rfl := Result.ok_injective htr'
          rw [h5] at hsm'; obtain rfl := Result.ok_injective hsm'
          rw [h6] at hbf'; obtain rfl := Result.ok_injective hbf'
          rw [h7] at hsp'; obtain rfl := Result.ok_injective hsp'
          rw [h8] at hasp'; have eap := Result.ok_injective hasp'; simp only [Prod.mk.injEq] at eap; obtain ⟨rfl, rfl, rfl⟩ := eap
          rw [h9] at hsmf'; obtain rfl := Result.ok_injective hsmf'
          obtain ⟨n2, stpE, eE, qE, -, hw2⟩ := BeamcProofs.CertCheck.CutWalk.path_loop1_walk hloop
          have r1 := BeamcProofs.CertCheck.WalkRecord.rtg_of_walkRun w
          have r2 := BeamcProofs.CertCheck.WalkRecord.rtg_of_walkRun hw2
          have hrun := BeamcProofs.CertCheck.WalkRecord.rtg_rest r1 r2 BeamcProofs.CertCheck.WalkRecord.end_stuck
          have hsmf : ∃ st3 q2,
              BeamcProofs.CertCheck.CutWalk.smfStep
                { f := (P.X g).f, pc := (P.X g).cert.cut.paths.val[pi.val]'hpc_t, px := (P.X g).cert.paths.val[pi.val]'hpx_t }
                ar2 ps' st2 (.Barrier step opB imm args) q0_t st3 q2 := by
            rcases Relation.ReflTransGen.cases_head hrun with heq | ⟨z, hs1, hs2⟩
            · have := congrArg (fun x => x.1.2.2.2.2) heq
              simp only [hy'] at this; cases this
            · cases hs1 with
              | iter hi1 =>
                have hzeq := BeamcProofs.CertCheck.RetWord.iter_det hi' hi1
                subst hzeq
                rcases Relation.ReflTransGen.cases_head hs2 with heq2 | ⟨z2, hs21, -⟩
                · have := congrArg (fun x => x.1.2.2.2.1) heq2
                  cases this
                · cases hs21 with
                  | iter hi2 =>
                    have := BeamcProofs.RouteB.Checker.Walk.iter_running hi2
                    cases this
                  | event hte1 hsmf1 =>
                    have heq := Result.ok_injective (hte'.symm.trans hte1)
                    simp only [Prod.mk.injEq] at heq
                    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := heq
                    exact ⟨_, _, hsmf1⟩
              | event _ _ => cases hy'
          obtain ⟨st3, q2, hsmf⟩ := hsmf
          have hst3 : st3 = st2 := (hsmf.nonbranch (fun _ _ _ h => by cases h)).1
          rw [hst3] at hsmf
          exact ⟨hpc_t, hpx_t, hsg_t, w1_t, ar3_t, st0_t, stM_t, env_t, rd_t, ar4_t, br_t, bf_t, trs_t, sp0_t,
            ar4s_t, st2s_t, ps0_t, al', smf0_t, q2, h1, h2, h3, h4, h5, h6, h7, h8, h9, .event (.iter w hi') hte' hsmf⟩
        have trav' : R.ATrav k0 (i + 1) (k'.1, 0) := by
          rw [← hk0]
          exact atrav_next S r hg hop trav ep hI hp hx hl arm he ⟨land.stub, land.func, land.prop, land.window, land.handler⟩ fk cb.frames
        obtain ⟨RR, HH, pw1, pw2, pw3⟩ := pwo trav' hA hT1 rfl
        have seenA : seen (P.X g) (P.W g) ci' (R.T.st k.1) y' = R.T.st k.1 := by
          unfold seen
          rw [if_neg]
          rintro ⟨c2, hc2, t2, lt⟩
          rw [hc'] at hc2; cases hc2
          obtain ⟨-, -, -, b, hb0, h⟩ := BeamcProofs.CertCheck.SegprodTrace.tail_steps I' hc' (tailCall_of_tailRes t2)
          obtain ⟨a1, ha1, plain⟩ := BeamcProofs.RouteB.Checker.CallHomes.stop_plain hi'
          rw [ha1] at hb0; cases hb0
          rcases h with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
          · omega
          · rw [h] at plain; exact plain.elim
          · rw [h] at plain; exact plain.elim
        obtain ⟨Zn0, vn0, npin0, coh0, zi0, ⟨-, -, -, -, mvi0⟩, -, ⟨pf0, al0⟩, src0, hpc0⟩ := hb'
        have hTgtPc : TgtPc (P.X g) (P.W g) pin ci' (R.T.st k'.1) (restart ar2 st2 cur2) := by
          obtain ⟨a', ha'0, hn'⟩ := BeamcProofs.CertCheck.OpenTgt.event_next hi' hte' (.inl ⟨step, opB, imm, args, rfl⟩)
          obtain rfl : a = a' := Option.some.inj (ha'.symm.trans ha'0)
          obtain ⟨a2, hstTo⟩ := BeamcProofs.RouteB.Checker.OpenTgtOf.stepTo_of hi' hte' (.inl ⟨step, opB, imm, args, rfl⟩)
            (by rw [hn']; exact BeamcProofs.RouteB.Checker.BarTgtRun.bar_lt hRun hsg ht' hy' ha' hkA I'.cap) hc'
          exact BeamcProofs.RouteB.Checker.OpenTgtOf.tgtPc_row (τ := BeamcProofs.RouteB.Checker.EmptyWire.trajOf R)
            r.frames r.pc S.thunk F.table S.shared (BranchHopOf.cutLabels_of (S.facts g hg) F.entry) hg hlt hin'
            hB' nB' br hsg hpc0
            hstTo (F.fwd ci' hsg)
            (by rw [(I'.lp _ _ hc').2.ri, eA]; exact F.ri.1)
            (by rw [(I'.lp _ _ hc').2.ri, eA]; exact F.ri.2)
            hr0 hcal (by rcases hsym with rfl | rfl <;> intro h <;> rcases h with ⟨_, _, h⟩ | h | h <;> cases h) next
        have seenV : seen (P.X g) (P.W g) ci' (R.T.st k'.1) (restart ar2 st2 cur2) = R.T.st k'.1 :=
          seen_back hsg I' ne' (F.fwd ci' hsg) hi' hte' hc'
            (.inl ⟨sym, n0, hcop, .inr (by rcases hsym with rfl | rfl <;> simp [BeamcProofs.RouteB.E2.RowSym])⟩)
            hTgtPc
        have uq2 := (BeamcProofs.RouteB.Checker.EmptyWire.facts_at hA ct hlT hT1 rfl).2
        have sia2 := (BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt R0 CutStepGlue.gcGrows hT1 (.inl rfl) fa2').1
        have hm := r.mem k.1 (hin'.le (Nat.le_of_lt hlt))
        have al8 := hm.al8
        have hnoctx : ∀ a, (R.T.st k.1).proc.youngLo.toNat ≤ a → a + 8 ≤ ((R.T.st k.1).m.regs P.arch.heapReg).toNat →
            ∀ y, a ≤ y → y < a + 8 → (R.T.st k.1).proc.ctxAddrs y = false := fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)
        have memOpen : (P.ma g k0 pi ar0 w0).Opens st2.epoch.val (R.T.st k'.1).m.mem
            (heapView (P.X g).arch (P.X g).prog (R.T.st k'.1)) := by
          obtain ⟨h1, h2, -⟩ := epo trav' hA ht' hT1 hy' rfl (by
            have h1 := BeamcProofs.CertCheck.SlotRun.event_barrier_epoch R0 hte'
            have h2 : st.epoch = y'.2.1.epoch := (stop_sstep R0 hi').1.2.2.2.2.1
            show y'.2.1.epoch.val < st2.epoch.val
            rw [← h2]; exact h1)
          exact ⟨h1, h2 (by
            show ps'.gc_epochs.val ≠ _
            rw [(BeamcProofs.CertCheck.WalkRecord.tgt_event_gcs hte').2.2.1 _ _ _ _ rfl]
            simp)⟩
        have M' := r.mem k'.1 hin'
        have faAr' : Facts ar := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2))
          (tgt_event_grow (barGrows CutStepGlue.gcGrows) hte') fa2'
        have nnv := (BeamcProofs.CertCheck.NoNewValue.event_noNew R0 hA ct hlT ht' hpc hsg hi' hte').1
        have ba0 := (stop_coh
          (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) hi'
          faAr' nnv coh0).1
        have onlyW : BeamcProofs.CertCheck.BarRetReg.OnlyRets [UScalar.cast .U32 cl.pB.ri.cret] a.writes.val := by
          rw [hwsa]
          exact BeamcProofs.CertCheck.BarRetReg.callClobbers_onlyRets hcc
        have heldW : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val,
            ∃ q, BeamcProofs.RouteB.Checker.MachInv.RegHolds st2 q r.val := fun bar hbar r hr =>
          BeamcProofs.CertCheck.RetWord.result_held hsg hpc ht' hi' hte' fa2' ba0
            (fun stp h => by rw [hstp] at h; cases h; exact onlyW.noMem) hbar hr
        refine ⟨⟨cb.ctxAddr, ?_, ?_, ?_⟩, ⟨RR, HH, pw1, pw2, pw3⟩, ?_⟩
        · -- TgtPc
          exact hTgtPc
        · -- MovedCross
          exact movedCross_ncbar CutStepGlue.gcGrows hA ct hlT ht' hpc hsg al0 hi' hte' fa2' hstp hkA hnc
            F.call.lk F.call.lf F.edge.heap F.edge.ret (by rw [eA]; exact al8) (by rw [eA]; exact hnoctx)
        · -- BarTgt
          intro Zn vn npin vo coh zi
          have hca_eq : (R.T.st k'.1).proc.ctxAddr = (R.T.st k.1).proc.ctxAddr := cb.ctxAddr
          have hlo_eq : (R.T.st k'.1).stackLo = (R.T.st k.1).stackLo := sat.2.2.2.1
          have htop_eq : (R.T.st k'.1).stackTop = (R.T.st k.1).stackTop := sat.2.2.1
          let Zn' : BeamcProofs.CertCheck.Region.Zones :=
            { stack := Zn.stack
              ctx := Zn.ctx
              heap := fun a w => Zn.heap a w ∨ (w = 8 ∧ ∃ x, (heapView P.arch P.prog (R.T.st k'.1)).stable a = some x)
              alloc := fun _ _ => False
              stack_ctx := Zn.stack_ctx
              stack_heap := fun a1 w1 a2 w2 hs hh => hh.elim (Zn.stack_heap _ _ _ _ hs) fun ⟨hw, x, hx⟩ => by
                subst hw
                have hz := BeamcProofs.CertCheck.ZonesIn.heapView_heapZ (abi := abiReal) (s := R.T.st k'.1) (top := ((R.T.st k'.1).m.regs P.arch.heapReg).toNat) (le_refl _) hx
                have hst := zi.stack_in hs
                simp only [BeamcProofs.CertCheck.ZonesOf.stackZ] at hst
                rw [← hlo_eq, ← htop_eq] at hst
                exact (BeamcProofs.CertCheck.ZonesOf.zonesOf P.arch abiReal P.prog (R.T.st k'.1) M'.sep M'.osep
                  ((R.T.st k'.1).m.regs P.arch.heapReg).toNat M'.sep.2.2.2.1 M'.sep.1).stack_heap _ _ _ _ hst hz
              ctx_heap := fun a1 w1 a2 w2 hc hh => hh.elim (Zn.ctx_heap _ _ _ _ hc) fun ⟨hw, x, hx⟩ => by
                subst hw
                have hz := BeamcProofs.CertCheck.ZonesIn.heapView_heapZ (abi := abiReal) (s := R.T.st k'.1) (top := ((R.T.st k'.1).m.regs P.arch.heapReg).toNat) (le_refl _) hx
                have hct := zi.ctx_in hc
                simp only [BeamcProofs.CertCheck.ZonesOf.ctxZ, BeamcProofs.CertCheck.ZonesOf.ctxA] at hct
                rw [← hca_eq, F.mabi] at hct
                exact (BeamcProofs.CertCheck.ZonesOf.zonesOf P.arch abiReal P.prog (R.T.st k'.1) M'.sep M'.osep
                  ((R.T.st k'.1).m.regs P.arch.heapReg).toNat M'.sep.2.2.2.1 M'.sep.1).ctx_heap _ _ _ _ hct hz
              stack_alloc := fun _ _ _ _ _ h => h.elim
              ctx_alloc := fun _ _ _ _ _ h => h.elim
              alloc_heap := fun _ _ _ _ h => h.elim }
          have zin' : BeamcProofs.CertCheck.ZonesIn.ZonesIn (P.X g).mabi (R.T.st k'.1) Zn' := by
            rw [F.mabi]
            refine ⟨?_, ?_, ⟨(R.T.st k'.1).proc.youngLo.toNat, le_rfl,
              M'.sep.2.2.2.1.trans M'.sep.1, fun _ _ h => h.elim⟩,
              fun _ _ h => h.elim⟩
            · show Zn.stack = _
              rw [zi.stack]; funext a w
              simp only [BeamcProofs.CertCheck.ZonesOf.stackZ, hlo_eq, htop_eq]
            · show Zn.ctx = _
              rw [zi.ctx, F.mabi]; funext a w
              simp only [BeamcProofs.CertCheck.ZonesOf.ctxZ, BeamcProofs.CertCheck.ZonesOf.ctxA, hca_eq]
          have cast8_32 : ∀ x : U8, (UScalar.cast .U32 x).val = x.val := fun x => by
            rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (Nat.lt_trans x.bv.isLt (by decide))
          have hcret_val : (UScalar.cast .U32 cl.pB.ri.cret).val = P.arch.retReg := by
            rw [cast8_32, (I'.lp _ _ hc').2.ri]; exact S.prod.cret g
          have onlyR : BeamcProofs.CertCheck.BarRetReg.OnlyRets [UScalar.cast .U32 cl.pB.ri.cret] a.writes.val := by
            rw [hwsa]
            exact BeamcProofs.CertCheck.BarRetReg.callClobbers_onlyRets hcc
          have hM : NcMach (P.X g) (R.T.st k.1) (R.T.st k'.1)
              (Reads.ofState (seen (P.X g) (P.W g) ci' (R.T.st k.1) y').m)
              (Reads.ofState (seen (P.X g) (P.W g) ci' (R.T.st k'.1) (restart ar2 st2 cur2)).m)
              (CutEnvV (P.X g) eC pin (P.ma g k0 pi ar0 w0) Zn npin y' psT)
              a (alloc.vec.Vec.deref args0) ar st Zn Zn' := by
            rw [seenA, seenV]
            refine ⟨zin', rfl, rfl, fun _ _ h => .inl h,
              (fun a w h => by
                obtain ⟨hw, h1, h2, ht⟩ := zi.cursor a w h
                have hlim : (R.T.st k.1).proc.youngLo.toNat ≤ a ∧ a < (MachEv.ctxWord abiReal (R.T.st k.1) .heapLimit).toNat := by
                  rw [F.mabi] at h2
                  exact ⟨h1, by omega⟩
                have hf := (r.mem k.1 (hin'.le (Nat.le_of_lt hlt))).sep.2.2.2.2.2 a hlim.1 hlim.2
                have htr := ht a (Nat.le_refl _) (by omega)
                rw [hf] at htr
                cases htr),
              fun ad x hx => .inr ⟨rfl, x, by rwa [eA, eP] at hx⟩,
              ?_, ?_, ?_⟩
            · rw [eA, eP]
              exact sat.viewLe_of_nc coll fun _ => hereS.extra
            · -- regs kept
              intro r hnw ⟨x, hrx⟩
              obtain ⟨target, hri, hroles⟩ := B.roles
              have hL := BeamcProofs.CertCheck.RegsIn.LeavesIn.of_prefix
                (tgt_event_grow (barGrows CutStepGlue.gcGrows) hte').1
                (BeamcProofs.RouteB.Checker.EmptyWire.leaves_at hA ct hlT hT1 rfl)
              have sin : BeamcProofs.CertCheck.RegsIn.SIn (BeamcProofs.CertCheck.BarNcKeepRun.InRoles (P.X g).abi) st := by
                obtain ⟨_, _, _, w1, ar3', st0, stM, env, rd, ar4, br', bf, trs, sp0, ar4s, st2s, ps0, _, _, _,
                  hsr, _, _, _, hsm, _, _, hasp, _, w⟩ := id ht'
                exact BeamcProofs.CertCheck.RegsIn.regsIn_run _ R0 (w.iter hi') (.inr fun _ h => by cases h)
                  (B.writes ci' hsg) hL (by
                    have hfM := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
                    obtain ⟨-, -, ⟨_, _, _, hst2s⟩, -⟩ := apply_src_projs_fields hasp
                    have hr : st2s.regs = st0.regs := by rw [hst2s]; exact congrArg (·.regs) hfM
                    have hh : st2s.heap_reg = st0.heap_reg := by rw [hst2s]; exact congrArg (·.heap_reg) hfM
                    have hs0 := B.start hsr
                    refine ⟨fun r' y' ⟨e, he, h1, h2⟩ => hs0.1 r' y' ⟨e, by rw [← hr]; exact he, h1, h2⟩,
                      by rw [hh]; exact hs0.2⟩)
              refine BeamcProofs.CertCheck.BarNcKeep.keepW_callClobbers (p := cl.pB) hri
                (by rw [(I'.lp _ _ hc').2.ri]; exact B.regs) hroles (BeamcProofs.Ssa.deref_val _)
                (fun r' y' h => sin.1 r' y' h) hcc (fun w hw => ⟨w, hw, rfl⟩) ?_ r.val x hrx
                (fun j hj r' hl heq => hnw (a.writes.val[j]'(by rw [hwsa]; exact hj)) (List.getElem_mem _)
                  (by rw [show a.writes.val[j]'(by rw [hwsa]; exact hj) = ws.val[j] from by subst hwsa; rfl,
                    hl, UScalar.eq_of_val_eq heq]))
              intro q hq
              rcases hq with hcsr | hspq | hctxq
              · have hch := cb.heap
                simp only [coll, Bool.false_eq_true, ↓reduceIte] at hch
                exact hch.1 q.val (by rw [x86]; rcases hcsr with h | h | h <;> rw [h] <;> decide)
              · rw [hspq, cast8_32, (I'.lp _ _ hc').2.ri, F.ri.1]
                exact cb.sp
              · rw [hctxq, cast8_32, (I'.lp _ _ hc').2.ri, F.ri.2]
                exact cb.ctx
            · -- frame words
              refine ⟨(R.T.st k.1).m.regs P.arch.spReg, ?_, ?_⟩
              · intro E hPE sk j hspW hsk hj0 hj8 hstZ hno
                have hst := zi.stack_in hstZ
                simp only [BeamcProofs.CertCheck.ZonesOf.stackZ] at hst
                obtain ⟨-, -, c1, d, -, -, hc1, pos, -, hsp0, hen, -⟩ := hpc0
                rw [hc'] at hc1; cases hc1
                have hd : cl.sp = d := by
                  rcases pos with ⟨h, -⟩ | h | h
                  · exact BeamcProofs.CertCheck.OpenTgt.absorb_offset h
                  · exfalso; have hdone := h.1.1; rw [hr0] at hdone; cases hdone
                  · exact h.2.1.symm
                subst hd
                have hbar_sp : (R.T.st k.1).m.regs P.arch.spReg = pin.sp + cl.sp.bv := by
                  rwa [((I'.lp _ _ hc').2.ri), F.ri.1] at hsp0
                have hE_sp : E.spEntry = pin.sp := hPE.1.1.2.1
                have hsk_bv : sk.bv = cl.sp.bv := by
                  have h := hspW.symm.trans hbar_sp
                  rw [hE_sp] at h
                  have h' := congrArg (fun x => x - pin.sp) h
                  simpa using h'
                have hsk_val : sk.val = cl.sp.val := congrArg BitVec.toInt hsk_bv
                have hsp_al8 : ((R.T.st k.1).m.regs P.arch.spReg).toNat % 8 = 0 := by
                  have ha := hereS.frames.align (BeamcProofs.RouteB.Checker.RunFrames.entrySlot P.prog dep (movePc (R.T.st k.1) cl.pos.val))
                    (by cases (movePc (R.T.st k.1) cl.pos.val).frames <;> exact List.mem_cons_self)
                  unfold BeamcProofs.RouteB.Checker.RunFrames.entrySlot at ha
                  have hm : (movePc (R.T.st k.1) cl.pos.val).m.regs Arch.x86.spReg = (R.T.st k.1).m.regs P.arch.spReg := by
                    rw [x86]; rfl
                  have hfm := S.ret.fc.frame8 (movePc (R.T.st k.1) cl.pos.val).func
                  rw [hm] at ha
                  rw [x86] at ha ⊢
                  by_cases hdep : dep (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc = true
                  · rw [if_pos hdep] at ha; omega
                  · rw [if_neg hdep, Nat.add_zero] at ha; omega
                have hpair : ((R.T.st k.1).m.regs P.arch.spReg).toNat ≤ (E.spEntry + j.bv).toNat ∧
                    (E.spEntry + j.bv).toNat % 8 = 0 := by
                  rcases hen with hc0 | ⟨hcf, h_ent⟩
                  · have hsk0 : sk.val = 0 := hsk_val.trans hc0
                    have hj_eq : j.val = 0 := le_antisymm hj0 (hsk0 ▸ hsk)
                    have hj_bv : j.bv = sk.bv := by
                      apply BitVec.eq_of_toInt_eq
                      show j.val = sk.val
                      rw [hj_eq, hsk0]
                    rw [hj_bv, ← hspW]
                    exact ⟨le_rfl, hsp_al8⟩
                  · have hno_ae : ¬ BeamcProofs.RouteB.Checker.StoreRun.AfterExit P (movePc (R.T.st k.1) cl.pos.val) := by
                      intro hae
                      obtain ⟨op', hop', hkind⟩ := BeamcProofs.RouteB.Checker.StoreRun.afterExit_op hae
                      have he : (movePc (R.T.st k.1) cl.pos.val).func = g := fk
                      have hp : (movePc (R.T.st k.1) cl.pos.val).m.pc = cl.pos.val := rfl
                      rw [he, hp, hopP] at hop'
                      cases hop'
                      rcases hkind with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
                    have hdep : dep (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc = true :=
                      (hereS.up h_ent).resolve_right hno_ae
                    have htop_es := hereS.frames.chain.top
                    unfold BeamcProofs.RouteB.Checker.RunFrames.entrySlot at htop_es
                    rw [hdep, if_pos rfl] at htop_es
                    have heq_f : (movePc (R.T.st k.1) cl.pos.val).func = g := fk
                    have hsp_eq_m : (movePc (R.T.st k.1) cl.pos.val).m.regs Arch.x86.spReg =
                        (R.T.st k.1).m.regs P.arch.spReg := by rw [x86]; rfl
                    rw [heq_f, hsp_eq_m, frame] at htop_es
                    have hlt_top := (movePc (R.T.st k.1) cl.pos.val).stackTop.isLt
                    have hdiff_nn : 0 ≤ j.val - sk.val := by omega
                    have hdiff_le : (j.val - sk.val).toNat ≤ (P.W g).mf.frame_size.val := by omega
                    have hbv_eq : E.spEntry + j.bv = (R.T.st k.1).m.regs P.arch.spReg + BitVec.ofNat 64 (j.val - sk.val).toNat := by
                      rw [hspW, BitVec.add_assoc]
                      congr 1
                      have hsub : BitVec.ofNat 64 (j.val - sk.val).toNat = j.bv - sk.bv := by
                        rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg hdiff_nn, Int.sub_eq_add_neg,
                          BitVec.ofInt_add, BitVec.ofInt_neg, ← BitVec.sub_eq_add_neg]
                        change BitVec.ofInt 64 j.bv.toInt - BitVec.ofInt 64 sk.bv.toInt = j.bv - sk.bv
                        rw [BitVec.ofInt_toInt, BitVec.ofInt_toInt]
                      rw [hsub]; simp
                    have hfm_g : (P.W g).mf.frame_size.val % 8 = 0 := by rw [← frame]; exact S.ret.fc.frame8 g
                    have hsk_f : sk.val = -(P.W g).mf.frame_size.val := hsk_val.trans hcf
                    have hlt_s : (R.T.st k.1).stackTop.toNat < 2 ^ 64 := (R.T.st k.1).stackTop.isLt
                    have htop_s : ((R.T.st k.1).m.regs P.arch.spReg).toNat + (P.W g).mf.frame_size.val + 8 ≤
                        (R.T.st k.1).stackTop.toNat := htop_es
                    rw [hbv_eq, BitVec.toNat_add, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                    exact ⟨by omega, by omega⟩
                rcases cb.stack (E.spEntry + j.bv).toNat ⟨hpair.1, hst.2.2⟩ hpair.2 with
                  ⟨_, _, hm, -⟩ | h | ⟨hcol, -⟩
                · rw [show (P.tbl.row (.rt sym)).writtenSlots = fun _ => [] by
                    obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
                    rw [htbl]; rcases hsym with rfl | rfl <;> rfl] at hm
                  cases hm
                · simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, movePc, Reads.ofState] using
                    (by exact h : (R.T.st k'.1).m.mem.read64 (BitVec.ofNat 64 (E.spEntry + j.bv).toNat) =
                      (R.T.st k.1).m.mem.read64 (BitVec.ofNat 64 (E.spEntry + j.bv).toNat))
                · rw [coll] at hcol; cases hcol
              · intro A0 E ρ φ hpre hfa hcoh hPE i1 sb sk hi1 hbo hspN
                have harg2 : (alloc.vec.Vec.deref args0).val[2]? = some nsp := by
                  rw [BeamcProofs.Ssa.deref_val, hargs]; rfl
                obtain rfl : i1 = nsp := Option.some.inj (hi1.symm.trans harg2)
                have hsp_node := BeamcProofs.CertCheck.SegprodSound.sp_node_at hsp
                have gA : BeamcProofs.CertCheck.AddSound.Grows cl.arA (P.W g).arF :=
                  (BeamcProofs.RouteB.Checker.GuardPreRun.kind_of_step I' hc' ha' hr0 (by
                    have hp := (BeamcProofs.RouteB.Checker.RetSiteOf.hands_barrier hc' ne'
                      (.inl ⟨sym, n0, hcop, .inr (by rcases hsym with rfl | rfl <;> simp [BeamcProofs.RouteB.E2.RowSym])⟩)).1
                    rw [hp])).2.1
                have preF : (P.W g).arF.nodes.val <+: y'.1.nodes.val := F.grow i pi ci' ar0 w0 y' psT lits hA ht'
                have gy : y'.1.nodes.val <+: ar.nodes.val := (BeamcProofs.CertCheck.CallMove.stop_sstep R0 hi').1.1.1
                have pre3 : cl.arA.nodes.val <+: A0.nodes.val := ((gA.1.trans preF).trans gy).trans hpre
                have hno3 : cl.arA.overflow = false :=
                  BeamcProofs.CertCheck.SegprodSound.ovf_of_grows gA F.room
                have hns : ρ i1.val = E.spEntry + cl.sp.bv :=
                  (hsp_node.2 A0 hfa.1 pre3 hno3).2 E ρ hcoh.pv hfa.2.2.2.1
                have hvalA := BeamcProofs.CertCheck.MemLeaf.addrVal_of_pathVal (List.prefix_refl _) hcoh.pv
                have hbo_eq : ρ i1.val = ρ sb.val + sk.bv :=
                  BeamcProofs.CertCheck.MemReadSem.base_off_sound hvalA hbo
                have hsb_eq : ρ sb.val = E.spEntry :=
                  hcoh.pv.spEntry sb.val (BeamcProofs.CertCheck.SegprodSound.w_spEntry hspN)
                have hbar_sp : (R.T.st k.1).m.regs P.arch.spReg = pin.sp + cl.sp.bv := by
                  obtain ⟨-, -, c1, d, -, -, hc1, pos, -, hsp0, -, -⟩ := hpc0
                  rw [hc'] at hc1; cases hc1
                  have hd : cl.sp = d := by
                    rcases pos with ⟨h, -⟩ | h | h
                    · exact BeamcProofs.CertCheck.OpenTgt.absorb_offset h
                    · exfalso; have hdone := h.1.1; rw [hr0] at hdone; cases hdone
                    · exact h.2.1.symm
                  subst hd
                  rwa [((I'.lp _ _ hc').2.ri), F.ri.1] at hsp0
                have hE_sp : E.spEntry = pin.sp := hPE.1.1.2.1
                rw [hbar_sp, ← hE_sp, ← hns, hbo_eq, hsb_eq]
          have hresTy : ∀ bar0, ps'.bars.val[psT.bars.val.length]? = some bar0 → ∀ r' ∈ bar0.results.val, ∀ u,
              ar.nodes.val[r'.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term := by
            obtain ⟨isA, _, _, argsR, argWord, hresR, nnR, wordsR, -⟩ :=
              hAR pi ci' ar0 w0 tr' hRun hpc hsg y' psT lits ar st cur step opB imm args ht' hi'
            have srcP := srcPart_of_stop R0 ht' hpc hsg hi'
              (.inr (.inr ⟨_, _, _, _, rfl⟩)) src0
            rw [seenA] at coh0
            exact arith_resTy R0 CutStepGlue.gcGrows hA ht' hpc hsg (F.fwd ci' hsg) ct hi' hte'
              (by obtain ⟨e, -⟩ := BeamcProofs.RouteB.Checker.GuardPreRun.iter_args hi' ha' hkA; rw [e]; exact .inl hia) coh0 zi0 mvi0.1 al0 srcP faAr' fa2' nnv
              F.call.lk F.call.lf F.call.stat F.edge.heap (by rw [eA]; exact al8) (by rw [eA]; exact hnoctx) hresR
              (fun j hj => by simpa [BeamcCore.Opt.ssa_sym.sym.NONE, BeamcCore.CertCheck.ssa_sym.sym.NONE] using nnR j hj)
              wordsR
          obtain ⟨fz, mv, hcoh', hfz, hmv⟩ := coh_barrier_nc CutStepGlue.gcGrows hA ct hlT ht' hpc hsg hi' hte' fa2' uq2 sia2 hstp hkA hnc hspA
            (G.chk ci' hsg) (by rw [eP]; exact M'.omem)
            (by rw [eA, eP]; intro x w h; exact BeamcProofs.CertCheck.CutFrame.heapView_literal M'.sep M'.osep h)
            memOpen (by
              rw [(BeamcProofs.CertCheck.WalkRecord.tgt_event_gcs hte').2.2.1 _ _ _ _ rfl]
              exact List.mem_append_right _ (List.mem_singleton_self _))
            (by dsimp only; rw [seenV]; rfl) pw3 pw2 onlyR
            (fun q hq => .inl ⟨v, by
              have eq := List.mem_singleton.mp hq
              dsimp only
              rw [seenV, eA, eP, eq, hcret_val]
              exact hres⟩)
            hresTy
            (BeamcProofs.CertCheck.NoFresh.noFresh_of_accepted_notMap R0 CutStepGlue.gcGrows ct hA ht' hpc hsg
              (F.fwd ci' hsg) hi' hte' fa2' fun ⟨hop1, _⟩ => by
                have hnc' := hnc
                rw [← (BeamcProofs.CertCheck.CutEndLabel.barrierEv_op hi' hstp hkA).symm, hop1] at hnc'
                unfold certcheck_mach.barrier_collects certcheck_mach.barrier_rt_row at hnc'
                have h1 : certcheck_mach.path_check.B_PRIM ≠ mach_verify.segprod.B_BIFCMP := by
                  unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_BIFCMP; decide
                have h2 : certcheck_mach.path_check.B_PRIM ≠ mach_verify.segprod.B_ADD := by
                  unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_ADD; decide
                have h3 : certcheck_mach.path_check.B_PRIM ≠ mach_verify.segprod.B_SUB := by
                  unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_SUB; decide
                have h4 : certcheck_mach.path_check.B_PRIM ≠ mach_verify.segprod.B_MUL := by
                  unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_MUL; decide
                have h5 : certcheck_mach.path_check.B_PRIM ≠ mach_verify.segprod.B_BS_START := by
                  unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_BS_START; decide
                have h6 : certcheck_mach.path_check.B_PRIM ≠ mach_verify.segprod.B_BS_MATCH := by
                  unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_BS_MATCH; decide
                simp [h1, h2, h3, h4, h5, h6] at hnc')
            coh0.1 pf0 al0 (by rwa [pw1] at vo) coh hM
          have hfk : BeamcProofs.CertCheck.FactDefs.FactsKept st st2 := by
            obtain ⟨vals, ar1, res, terms, bp⟩ := BeamcProofs.CertCheck.EventBarrier.barParts_of hte'
            obtain ⟨st1', hfin, cs', hcs'⟩ := bp.2.2.2.1
            obtain ⟨stp', ws, c0, arA, stA, stN, v0, st3, hs, hg, hst2, -, wi, ⟨v1, -, hst2_eq⟩, -⟩ :=
              BeamcProofs.CertCheck.FinishBarrier.finish_barrier_spec hfin
                (fun _ _ _ _ _ _ hg => BeamcProofs.CertCheck.BarrierSorted.barrierGc_sorted R0 hg coh.1.1)
            obtain rfl : a = stp' := Option.some.inj (hstp.symm.trans hs)
            obtain ⟨-, -, estA⟩ := BeamcProofs.CertCheck.BarResPin.barrierGc_nc hg
              fun op1 imm1 args1 roots1 k1 => by rw [hkA] at k1; cases k1; exact hnc
            obtain ⟨Tnk, hTnk⟩ := hst2
            obtain ⟨ie, ve, -, -, estN⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hTnk.2
            obtain ⟨-, est3, -⟩ := wi
            have ht : st2.tags = st.tags := by
              rw [hcs']; dsimp only
              rw [hst2_eq]; dsimp only
              rw [est3]; dsimp only
              rw [estN]; dsimp only
              exact congrArg certcheck_mach.MState.tags estA
            have hz : st2.sizes = st.sizes := by
              rw [hcs']; dsimp only
              rw [hst2_eq]; dsimp only
              rw [est3]; dsimp only
              rw [estN]; dsimp only
              exact congrArg certcheck_mach.MState.sizes estA
            exact .of_eq ⟨ht, hz⟩
          exact ⟨Zn', fz, mv, .inr ⟨hcoh', hfz, hmv, hfk, fun m m' hm hm' => by
            have hvl : (heapView (P.X g).arch (P.X g).prog (R.T.st k.1)).Le
                (heapView (P.X g).arch (P.X g).prog (R.T.st k'.1)) := by
              rw [eA, eP]; exact sat.viewLe_of_nc coll fun _ => hereS.extra
            have hm'_eq : m' = (R.T.st k'.1).m.mem := Option.some.inj (hm'.symm.trans memOpen.1)
            refine ⟨hvl, BeamcProofs.CertCheck.MovedWords.le_trim
              (BeamcProofs.CertCheck.MovedWords.trim_le.trans hvl)
              fun a' x' hx' => ?_⟩
            have hst := hvl.1 a' x' (BeamcProofs.CertCheck.MovedWords.trim_le.1 a' x' hx')
            rw [hm'_eq]; rw [eA, eP] at hst
            unfold heapView at hst; dsimp only at hst
            split at hst
            · cases hst
            · split at hst
              · exact hst
              · exact M'.omem a' x' hst⟩, zin'⟩
        · -- ret value held
          intro bar hbar r' hr'
          have hcret_val : (UScalar.cast .U32 cl.pB.ri.cret).val = P.arch.retReg := by
            have hc8 : (UScalar.cast .U32 cl.pB.ri.cret).val = cl.pB.ri.cret.val := by
              rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (Nat.lt_trans cl.pB.ri.cret.bv.isLt (by decide))
            rw [hc8, (I'.lp _ _ hc').2.ri]; exact S.prod.cret g
          refine ⟨heldW bar hbar r' hr', fun q hq => ?_⟩
          have hbars : bar.results.val = [r'] := by
            obtain ⟨i0, ss, nres, res, hi0, hss, hrc, hres_len, hb_eq⟩ := tgt_event_bar_len hte'
            rw [hb_eq] at hbar
            rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hbar
            obtain rfl : { step := step, op := opB, imm := imm, args := args, results := res, epoch := st.epoch } = bar :=
              Option.some.inj hbar
            have hiss : ss = a := by
              rw [← hi0] at hss
              exact Option.some.inj (hss.symm.trans hstp)
            subst hiss
            have hle1 : nres.val ≤ 1 := by
              rw [result_count_eq hrc, BeamcProofs.Ssa.deref_val, hwsa]
              have := callClobbers_res_le hcc
              simpa using this
            have hbar_len : res.val.length ≤ 1 := by omega
            rcases hbr : res.val with _ | ⟨x, _ | ⟨y, ys⟩⟩
            · rw [hbr] at hr'; cases hr'
            · rw [hbr] at hr'; rw [List.mem_singleton.mp hr']
            · rw [hbr] at hbar_len; simp at hbar_len
          exact BeamcProofs.CertCheck.CallRet.call_held R0 CutStepGlue.gcGrows ct ht' hpc hsg (F.fwd ci' hsg) hi' hte'
            fa2' ba0 (pendFree_stop R0 hi' coh0.1 pf0)
            (cret := UScalar.cast .U32 cl.pB.ri.cret)
            (fun stp h => by rw [hstp] at h; cases h; exact onlyW)
            (by rw [seenV, hcret_val]; rfl) hbar
            (BeamcProofs.CertCheck.NoFresh.noFresh_of_accepted_notMap R0 CutStepGlue.gcGrows ct hA ht' hpc hsg
              (F.fwd ci' hsg) hi' hte' fa2' fun ⟨hop1, _⟩ => by
                have hnc' := hnc
                rw [← (BeamcProofs.CertCheck.CutEndLabel.barrierEv_op hi' hstp hkA).symm, hop1] at hnc'
                unfold certcheck_mach.barrier_collects certcheck_mach.barrier_rt_row at hnc'
                have h1 : certcheck_mach.path_check.B_PRIM ≠ mach_verify.segprod.B_BIFCMP := by
                  unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_BIFCMP; decide
                have h2 : certcheck_mach.path_check.B_PRIM ≠ mach_verify.segprod.B_ADD := by
                  unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_ADD; decide
                have h3 : certcheck_mach.path_check.B_PRIM ≠ mach_verify.segprod.B_SUB := by
                  unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_SUB; decide
                have h4 : certcheck_mach.path_check.B_PRIM ≠ mach_verify.segprod.B_MUL := by
                  unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_MUL; decide
                have h5 : certcheck_mach.path_check.B_PRIM ≠ mach_verify.segprod.B_BS_START := by
                  unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_BS_START; decide
                have h6 : certcheck_mach.path_check.B_PRIM ≠ mach_verify.segprod.B_BS_MATCH := by
                  unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_BS_MATCH; decide
                simp [h1, h2, h3, h4, h5, h6] at hnc')
            r' hbars q hq
      · intro nc σ' pk
        exact stack_arith S x86 cs rfl hereS hereE hcal' next sem sat stack pk nc
      · intro _
        exact hfs_zero_and_ent.2.1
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
      obtain ⟨hresRow, -, -, -, -, -⟩ := arith_row hsym hnt hrow
      have har : mach_verify.segprod.arith_call cl.pB (P.W g).mf cl.arB cl.pos cl.sp rrow =
          ok (.Ok (.Step (.Barrier opB0 immB0 xsB0 roB0) wsB0), cl.arA) := by
        rcases hrun with ⟨_, _, _, _, ⟨h1, -⟩ | ⟨h1, -⟩⟩ | ⟨-, _, har⟩
        · rw [hresRow] at h1; cases h1
        · rw [hresRow] at h1; cases h1
        · exact har
      obtain ⟨q, l, hw, hprop, hfree⟩ := arith_call_window har
      have hri_eq : cl.pB.ri = (P.W g).p0.ri := ((F.table.inv ci hsg).lp _ _ A.call).2.ri
      rw [hri_eq] at hw hfree
      have hfree' : ∀ i, cl.pos.val < i → i < q.val → ∀ d : U8, ((∃ s', (P.W g).mf.ops.val[i]? = some (.MovRR d s')) ∨
          ∃ b o', (P.W g).mf.ops.val[i]? = some (.Load d b o')) →
          d.val ≠ P.arch.heapReg ∧ d.val ≠ P.arch.spReg ∧ (d.val ∈ P.arch.csrs → d.val ∈ P.prog.saved P.arch g) := by
        intro i h1 h2 d hd
        have ⟨hh, hsp, hc⟩ := hfree i h1 h2 d hd
        refine ⟨fun heq => hh (UScalar.eq_of_val_eq (heq.trans regs.heap.symm)),
          fun heq => hsp (UScalar.eq_of_val_eq (heq.trans regs.sp.symm)), fun hr => ?_⟩
        rw [x86] at hr ⊢
        show d.val ∈ MachEv.savedCsrs Arch.x86.csrs (P.prog.savedCsrMask g)
        rw [hmf.mask]
        exact hc hr
      have hprop' : mach_verify.segprod.prop_block (P.W g).p0 (P.W g).mf l = ok true := by
        rw [← BeamcProofs.RouteB.Checker.MacroPred.prop_block_congr ((F.table.inv ci hsg).lp _ _ A.call).2]
        exact hprop
      have hcode : P.prog.funcs[g]? = some (P.W g).mf.ops.val := F.table.code
      obtain ⟨pcs, hlen, hrcP, hpcs0, hnj, hcar⟩ := arith_code CF hw hprop' hfree'
      have hpos : 0 < pcs.length := by
        rcases pcs with _ | ⟨_, _⟩
        · simp at hpcs0
        · exact Nat.succ_pos _
      refine .raised e hval (fun σ1 hlast => ?_) (fun σ1 hlast pk nh1 nc safe1 => ?_)
      · refine ⟨⟨sym, n0, by show opOf P (movePc (R.T.st k.1) cl.pos.val) = _; simp [opOf, MachEv.Prog.opAt, F.table.code, movePc, fk]; exact cl.atOp.trans (congrArg some hcop),
            hsym.imp_right .inl⟩,
          ⟨.rt sym, by rw [show (movePc (R.T.st k.1) cl.pos.val).func = g from fk]; exact hcal,
            by rcases hsym with rfl | rfl <;> simp [CutWhole.ResolverCallee], next, ?_⟩,
          ⟨(P.W g).mf.ops.val, pcs, U g _ _ hcode hpos hlen, by rw [show (movePc (R.T.st k.1) cl.pos.val).func = g from fk]; exact hcode,
            by rw [show (movePc (R.T.st k.1) cl.pos.val).func = g from fk]; exact hrcP, hpcs0, hnj, hcar⟩,
          stack.1.2,
          fun fr hfr => callers k.1 cl.pos.val (.rt sym) (hin'.le (Nat.le_of_lt hlt))
            (by rw [fk]; exact hcal) (by rcases hsym with rfl | rfl <;> simp [CallChecks.Quiet]) fr hfr,
          by rw [show (movePc (R.T.st k.1) cl.pos.val).func = g from fk]; exact not_localCheck_of_arithWindow hw hprop'⟩
        exact rowThrows_arith sem hva hvb hval ⟨σ1, hlast⟩
      · have hup : dep (R.T.st k'.1).func (R.T.st k'.1).m.pc = true ∨
            P.prog.frameSize (R.T.st k'.1).func = 0 := by
          have fE : (R.T.st k'.1).func = g := cb.func.trans fk
          have pE : (R.T.st k'.1).m.pc = cl.pos.val + 1 := cb.pc
          rw [fE, pE]
          cases hd : dep g cl.pos.val with
          | true => exact .inl ((cs.run.depth.next _ _ _ hopP (by unfold BeamcProofs.Top.DepthKeeping; simp)).trans hd)
          | false => exact .inr (hfs_zero_and_ent.1 hd)
        have htn : e.stacktrace = .nil := by
          unfold BeamcProofs.Spec.arithClass at hval
          split at hval
          · split at hval <;> cases hval; rfl
          · cases hval
          · cases hval; rfl
        exact RtOutRun.unwStacked_here S x86 cs hereE hup hlast htn safe1
          (stack_arith S x86 cs rfl hereS hereE hcal' next sem sat stack pk nc)
          hfs_zero_and_ent.2.2
          (Pending.pend_hop S.ret.nr r.B hop (Nat.le_of_eq (congrArg List.length cb.frames).symm) pend)

end Run

/-! ## `GUARD-PRE` at `CallRt BifAdd` / `BifSub` -/

section Pre

open BeamcProofs.RouteB.Checker.CmpOperandsRun (current_rt)
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.FollowRun
open BeamcProofs.RouteB.Checker.FollowStub
open BeamcProofs.RouteB.Checker.HeapMovesRun (here_followed)
open BeamcProofs.RouteB.Checker.MacroWindow (window_state)
open BeamcProofs.RouteB.Checker.RunPos (noCall_of_prop)
open BeamcProofs.RouteB.Checker.WalkPos (running_of_step)
open BeamcProofs.Top (Traj)

/-- **GUARD-PRE at `CallRt BifAdd` / `BifSub`** (`GuardPreRun.RtPre`): at every runtime add/sub of a followed run the
row's domain holds — both operands are terms. Used by `RtOps.rtPre_of`. -/
theorem rtPre_arith {P : WProg World} {s0 : MachEv.State World} {σ0 : State World} {row : MachEv.AbiRow}
    {sigs : Sigs} {cert : MachRel.Cert} (b : Boot P abiReal cert s0 σ0) (S : ProgStat P abiReal row sigs)
    (x86 : P.arch = Arch.x86) {sym : beamc_core.mach.RtSym} (hsym : sym = .BifAdd ∨ sym = .BifSub)
    {τ : Traj (edgeW P abiReal) s0} {n : Nat} (hin : InLen τ.len n)
    (run : (τ.st n).outcome = .running) (so : SoFar σ0 τ) (H : FollowedTo σ0 τ n)
    (hc : P.tbl.calleeAt P.prog (τ.st n).func (τ.st n).m.pc = some (.rt sym)) :
    (P.tbl.row (.rt sym)).sem.pre Arch.x86 abiReal P.prog (τ.st n) := by
  have hsem : ∃ op, (P.tbl.row (.rt sym)).sem = .arith op := by
    obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
    rw [htbl]
    rcases hsym with rfl | rfl
    · exact ⟨.add, rfl⟩
    · exact ⟨.sub, rfl⟩
  obtain ⟨opA, hopA⟩ := hsem
  rw [hopA]
  obtain ⟨k0, hop⟩ : ∃ k, P.prog.opAt (τ.st n).func (τ.st n).m.pc = some (.CallRt sym k) := by
    have h := hc
    unfold MachEv.AbiTable.calleeAt at h
    split at h
    · rename_i sym' k e
      cases h
      exact ⟨k, e⟩
    · cases h
    · rename_i f x e
      cases ht : P.tbl.thunkOf f.val with
      | none => rw [ht] at h; cases h
      | some t => rw [ht] at h; cases h
    · cases h
  have runs : ∀ j, j ≤ n → (τ.st j).outcome = .running := by
    intro j hj
    rcases Nat.lt_or_ge j n with h | h
    · exact running_of_step (τ := τ) (hin.le h)
    · obtain rfl : j = n := by omega
      exact run
  have nS : ¬ InStub P τ.st n := fun h => by
    obtain ⟨op, ho, hs⟩ := so.stub n hin h
    have ho' : P.prog.opAt (τ.st n).func (τ.st n).m.pc = some op := ho
    rw [hop] at ho'
    cases ho'
    rcases hsym with rfl | rfl <;> rcases hs.2.2.2.2.2 _ _ rfl with h | h <;> cases h
  have nW : ¬ InWindow P τ.st n := fun h => by
    rw [(window_state S.prod hin h).2] at hc
    cases hc
  have nH : ¬ InHandler P τ.st n := fun ⟨j, h1, h2, hres, z⟩ => by
    rw [(MacroWindow.handler_state S.prod hin h1 (by omega : n < j + 9) hres z).2.1] at hc
    cases hc
  rcases here_followed b S hin (Nat.le_refl n) runs H nS nW nH with ⟨g, body⟩ | hp
  swap
  · rw [noCall_of_prop hp] at hc
    cases hc
  have F := S.fn g body.1
  have Fa := S.facts g body.1
  have hm := memHere_run b n hin (so.mem n hin)
  have al8 : ((τ.st n).m.regs P.arch.heapReg).toNat % 8 = 0 := hm.al8
  have hnc : ∀ a, (τ.st n).proc.youngLo.toNat ≤ a → a + 8 ≤ ((τ.st n).m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → (τ.st n).proc.ctxAddrs y = false := fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)
  obtain ⟨eA, eP, -, -, -, eF⟩ := S.shared g body.1
  obtain ⟨-, eC, pin, c0, cm, ma, pw, σs, pi, ci, ar0, w0, y, psT, lits, tr, i, hb, hA, ct, -, ht, hr, -⟩ := body
  obtain ⟨_, _, _, -, -, ⟨hctx, -⟩, -, -, -, tp⟩ := id hb
  obtain ⟨hs, cl, I, hc', hcop, -, -, hseen, rc, rs⟩ :=
    current_rt (sym := sym) (k := k0) tp (by rw [Fa.prog]; exact hop)
  have hlt := I.lt hc'
  have cap := I.cap
  have ha := List.getElem?_eq_getElem hlt
  have hne := F.table.noErr ci hs
  obtain ⟨-, opB0, immB0, xsB0, roB0, wsB0, hr0⟩ := BeamcProofs.RouteB.Checker.RetSiteOf.hands_barrier hc' hne
    (.inl ⟨sym, k0, hcop, .inr (by rcases hsym with rfl | rfl <;> simp [BeamcProofs.RouteB.E2.RowSym])⟩)
  obtain ⟨bar, imm0, args0, roots0, ws, r1, r2, na, nb, nsp, ar1, ar2, ar3, hia, hopB, -, hkA, -,
    hr1, hreg1, hr2, hreg2, hcc, hsp, hargs, himm, hroots⟩ :=
    arith_step I hc' hcop hsym hr0 ha
  have hnb : bar ≠ mach_verify.segprod.B_BIFCMP := by
    rcases hia with rfl | rfl <;>
      simp [mach_verify.segprod.B_ADD, mach_verify.segprod.B_SUB, mach_verify.segprod.B_BIFCMP]
  obtain ⟨hpc, ar, ar2', st, st2', cur, cur2', step, opB, imm, args, ps', hi, hte, fa, nnv, pre⟩ :=
    BeamcProofs.RouteB.Checker.GuardPreRun.barrier_next (Reads.ofState (τ.st n).m) hA ct ht hr hs (by omega) ha hkA hnb
  obtain ⟨hopE, -, hres, nn⟩ := BeamcProofs.RouteB.Checker.GuardPreRun.iter_args hi ha hkA
  have ia : IsArith opB := by rwa [hopE]
  obtain ⟨_, _, arS0, psS0, wS0, -, -, -, -, hs0, -⟩ := src_walk_of_accepted hA
  have g1 := BeamcProofs.CertCheck.SegprodSound.reg_writes hreg1
  have g2 := BeamcProofs.CertCheck.SegprodSound.reg_writes hreg2
  have g3 := call_clobbers_grows hcc
  have g4 := BeamcProofs.CertCheck.SegprodSound.sp_node_at hsp
  have gA : BeamcProofs.CertCheck.AddSound.Grows cl.arA (P.W g).arF :=
    (BeamcProofs.RouteB.Checker.GuardPreRun.kind_of_step I hc' ha hr0 (by
      have hp := (BeamcProofs.RouteB.Checker.RetSiteOf.hands_barrier hc' hne
        (.inl ⟨sym, k0, hcop, .inr (by rcases hsym with rfl | rfl <;> simp [BeamcProofs.RouteB.E2.RowSym])⟩)).1
      rw [hp])).2.1
  have g3_arF : BeamcProofs.CertCheck.AddSound.Grows ar3 (P.W g).arF :=
    BeamcProofs.CertCheck.LiveWalk.grows_trans g4.1 gA
  have g2_arF : BeamcProofs.CertCheck.AddSound.Grows ar2 (P.W g).arF :=
    BeamcProofs.CertCheck.LiveWalk.grows_trans g3 g3_arF
  have g1_arF : BeamcProofs.CertCheck.AddSound.Grows ar1 (P.W g).arF :=
    BeamcProofs.CertCheck.LiveWalk.grows_trans g2.1 g2_arF
  have preY : (P.W g).arF.nodes.val <+: y.1.nodes.val := F.grow i pi ci ar0 w0 y psT lits hA ht
  have preF : (P.W g).arF.nodes.val <+: ar.nodes.val := preY.trans pre
  have pre1 : ar1.nodes.val <+: ar.nodes.val := g1_arF.1.trans preF
  have pre2 : ar2.nodes.val <+: ar.nodes.val := g2_arF.1.trans preF
  have pre4 : cl.arA.nodes.val <+: ar.nodes.val := gA.1.trans preF
  have wf : BeamcProofs.CertCheck.SegprodSound.WFC ar := fa.1
  have noAr : ar.overflow = false := fa.2.2.1
  have smAr : ar.nodes.val.length ≤ 4294967295 := fa.2.2.2.1
  have ov1 : ar1.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g1_arF F.room
  have ov2 : ar2.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g2_arF F.room
  have ov4 : cl.arA.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gA F.room
  have hri : cl.pB.ri.args.val.map (fun x : U8 => x.val) = P.arch.cArgs := F.args ci _ cl hc'
  have harg_eq : ∀ idx (r : U8), cl.pB.ri.args.val[idx]? = some r →
      (τ.st n).m.regs r.val = P.arch.arg (τ.st n).m idx := by
    intro idx r hr'
    have h : P.arch.cArgs[idx]? = some r.val := by rw [← hri, List.getElem?_map, hr']; rfl
    unfold MachEv.Arch.arg
    rw [h]
  have words : ∀ {Zn : BeamcProofs.CertCheck.Region.Zones} {E : BeamcProofs.SsaSym.W.WEnv}
      {ρ : Nat → BitVec 64} {φ : Nat → BeamcProofs.RouteB.Checker.MachInv.FlagState},
      BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState (τ.st n).m) ar st E ρ φ →
      E.ctx = pin.ctx → E.spEntry = pin.sp →
      ∀ j (hj : j < args.val.length), ρ args.val[j].val =
        (if j = 0 then P.arch.arg (τ.st n).m 1 else if j = 1 then P.arch.arg (τ.st n).m 2
          else (τ.st n).m.regs P.arch.spReg) := by
    intro Zn E ρ φ hcE hctxE hspE j hj
    have hpin : BeamcProofs.CertCheck.SegprodSound.PinInv cl.pB E (τ.st n).m cl.sp := by
      obtain ⟨_, _, _, -, -, -, -, -, -, hpc'⟩ := id hb
      obtain ⟨-, _, c1, d, -, -, hc1, pos, hctx0, hsp0, -, -⟩ := hpc'
      rw [hc'] at hc1; cases hc1
      have hd : cl.sp = d := by
        rcases pos with ⟨h, -⟩ | h | h
        · exact BeamcProofs.CertCheck.OpenTgt.absorb_offset h
        · exfalso; have hdone := h.1.1; rw [hr0] at hdone; cases hdone
        · exact h.2.1.symm
      subst hd
      exact ⟨hctx0.symm ▸ hctxE.symm, by rw [hspE]; exact hsp0⟩
    refine BeamcProofs.CertCheck.SameArgs.words_of (Reads.ofState (τ.st n).m) hres nn hcE
      (argWord := fun j => if j = 0 then P.arch.arg (τ.st n).m 1
        else if j = 1 then P.arch.arg (τ.st n).m 2 else (τ.st n).m.regs P.arch.spReg) ?_ j hj
    intro idx hidx
    rw [BeamcProofs.Ssa.deref_val, hargs] at hidx
    have hi3 : idx < 3 := by simpa using hidx
    match idx, hi3 with
    | 0, _ =>
      simp only [List.getElem_cons_zero, ↓reduceIte, BeamcProofs.Ssa.deref_val, hargs]
      rw [← harg_eq 1 r1 hr1]
      exact g1.2 ar wf pre1 ov1 smAr E ρ (τ.st n).m hcE.pv hpin
    | 1, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, show (1 : Nat) ≠ 0 by omega, ↓reduceIte,
        BeamcProofs.Ssa.deref_val, hargs]
      rw [← harg_eq 2 r2 hr2]
      exact g2.2 ar wf pre2 ov2 smAr E ρ (τ.st n).m hcE.pv hpin
    | 2, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, show (2 : Nat) ≠ 0 by omega,
        show (2 : Nat) ≠ 1 by omega, ↓reduceIte, BeamcProofs.Ssa.deref_val, hargs]
      obtain ⟨htree, heval⟩ := g4.2 ar wf pre4 ov4
      have hsp_eq : (τ.st n).m.regs P.arch.spReg = E.spEntry + cl.sp.bv := by
        have := hpin.2
        rwa [((I.lp _ _ hc').2.ri), F.ri.1] at this
      have hlt' : nsp.val < (wArena ar).length := by
        cases htree with
        | spEntry h => exact (List.getElem?_eq_some_iff.mp h).1
        | imm h => exact (List.getElem?_eq_some_iff.mp h).1
        | add h _ _ _ => exact (List.getElem?_eq_some_iff.mp h).1
        | sub h _ _ _ => exact (List.getElem?_eq_some_iff.mp h).1
      have hne' : nsp.val ≠ BeamcProofs.RouteB.Checker.MachInv.noneIdx := by
        unfold BeamcProofs.RouteB.Checker.MachInv.noneIdx
        simp only [wArena, List.length_map] at hlt'
        omega
      have hw := BeamcProofs.CertCheck.SegprodSound.arith_writes (R := Reads.ofState (τ.st n).m) hcE.pv htree nsp rfl hne'
      rw [heval E ρ hcE.pv smAr, ← hsp_eq] at hw
      exact hw
  obtain ⟨Zn, vn, npin, coh, zin, ⟨-, -, -, -, mvi, -⟩, -, ⟨-, al⟩, src, -⟩ := hb
  replace src := srcPart_of_stop (Reads.ofState (τ.st n).m) ht hpc hs hi
    (.inr (.inr ⟨_, _, _, _, rfl⟩)) src
  rw [hseen] at coh
  -- pair with the source's `Add` / `Sub` row and read the two operands' `FullRepr`
  obtain ⟨hpx, x', b', sb, bu, fr, z, σ1, tr1, Es, h1, h2, h5, hn, st1, er1, pk, at1, ⟨envT, hlit, hnames⟩,
    -, -, -, fin, -⟩ :=
    BeamcProofs.CertCheck.BifVals.pair_at (Reads.ofState (τ.st n).m) CutStepGlue.gcGrows hA ht hpc hs hi hte
      coh zin mvi al src fa nnv F.call.lk F.call.lf F.call.stat F.edge.heap (by rw [eA]; exact al8) (by rw [eA]; exact hnc)
      hres nn words hs0
  have S1 := F.call.stat Es envT hlit hnames
  have ns := BeamcProofs.SsaSym.Ext.safeFrom_now at1.safe
  obtain ⟨-, -, ⟨p1, p2⟩, hnb0, ⟨res, hbar⟩, -⟩ :=
    barrier_epochs (Reads.ofState (τ.st n).m) CutStepGlue.gcGrows ht hr hs0 hpc hs hi hte
  have hltb := (List.getElem?_eq_some_iff.mp hbar).1
  obtain ⟨-, p3, logZ, curZ⟩ := src_sync_facts hA hs0
    (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock (P.X g) c0) h1 h2) hnb0 (by omega)
  have hbz : z.2.1.bars.val[z.2.1.next_bar.val]? =
      some { step, op := opB, imm, args, results := res, epoch := st.epoch } := by
    rw [show z.2.1.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbar
  have hopOf : ∀ {a2 a3 : BeamcCore.Opt.ssa_sym.sym.Arena} {q : certcheck_mach.path_check.P} {w1 w2 : U64}
      {rr : alloc.vec.Vec U32} {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId},
      certcheck_mach.path_check.pair_barrier a2 (P.X g).f (P.X g).cert.paths.val[pi.val] z.2.1 key w1 =
        ok (some rr, a3, q, w2) → opB = key.1 := by
    intro a2 a3 q w1 w2 rr key hpb
    obtain ⟨bar0, hb1, hbop, -⟩ := BeamcProofs.CertCheck.CallVals.pair_barrier_op hpb
    rw [hbz] at hb1; cases hb1; exact hbop
  rcases h5 with ⟨z', hstep, hl, hq⟩ | ⟨hidx, arm, ts, a', q', w', hleft, hst, -⟩ | hrais
  rotate_left
  · exfalso
    have hsb : (P.X g).f.blocks.val[bu.val]? = some sb := by rw [h2.hbu]; exact h2.hsb
    rcases id hleft with ⟨m, fn, bargs, hterm⟩ | ⟨m, fn, bargs, hterm⟩ | ⟨fn, bargs, hterm⟩
    · obtain ⟨_, opb, _, _, _, hpb, -, -, hkind⟩ := BeamcProofs.SsaSym.Ext.src_term_bif hst hsb hterm
      have h := hopOf hpb; dsimp only at h
      rcases hkind with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact BeamcProofs.CertCheck.ArithStep.key_notArith.2.1 (h ▸ ia)
      · exact BeamcProofs.CertCheck.ArithStep.key_notArith.2.2.2.2.2.2.2 (h ▸ ia)
    · obtain ⟨-, _, _, _, _, _, _, _, -, -, -, hpb, -⟩ :=
        BeamcProofs.SsaSym.Ext.src_term_apply hst (fun _ h => by cases h) hsb hterm
      have h := hopOf hpb; dsimp only at h
      exact BeamcProofs.CertCheck.ArithStep.key_notArith.2.2.2.2.2.2.2 (h ▸ ia)
    · obtain ⟨-, _, _, _, _, _, _, _, -, -, -, hpb, -⟩ :=
        BeamcProofs.SsaSym.Ext.src_term_fun hst (fun _ h => by cases h) hsb hterm
      have h := hopOf hpb; dsimp only at h
      exact absurd (h ▸ ia) (by
        unfold BeamcProofs.CertCheck.BarrierRow.IsArith BeamcCore.CertCheck.certcheck_mach.path_check.B_TAIL_FUN
          BeamcCore.CertCheck.mach_verify.segprod.B_ADD BeamcCore.CertCheck.mach_verify.segprod.B_SUB
        decide)
  · exfalso
    rcases raised_call_exc hA hs0 (hpc := hpc) (hpx := hpx) h1 h2 hrais with
      ⟨d0, m0, fn0, xs0, t0, hins0⟩ | ⟨ds0, fn0, xs0, t0, hins0, -⟩ | ⟨ds0, pa0, t0, hins0⟩ <;>
    · obtain ⟨_, _, _, _, _, ins, _, _, _, _, _, -, -, hins, -, -, -, -, -, -, -, tk, -⟩ := raisedAt_exc h2 hrais
      obtain rfl := Option.some.inj (hins0.symm.trans hins)
      rcases tk with ⟨-, -, key, _, _, _, _, _, hkey, hpb, -⟩ | ⟨-, -, key, _, _, _, _, hkey, hpb, -⟩
      · obtain ⟨_, _, _, _, -, ⟨h, -⟩ | ⟨h, -⟩⟩ := BeamcProofs.CertCheck.ArithStep.key_arithRow hkey ((hopOf hpb) ▸ ia) <;> cases h
      · obtain ⟨_, _, _, _, -, ⟨h, -⟩ | ⟨h, -⟩⟩ := BeamcProofs.CertCheck.ArithStep.key_arithRow hkey ((hopOf hpb) ▸ ia) <;> cases h
  · have r' : RowAt (P.X g).f (P.X g).cert.paths.val[pi.val] (P.X g).cert.cut.paths.val[pi.val] x' b' sb bu fr z' :=
      ⟨h2.going, h2.blk, h2.hbu, h2.hsb, h2.harm, h2.rows.tail hstep, hl⟩
    have fF := endFacts_sync hA hs0 (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock (P.X g) c0) h1 r')
    have hleft := h2.left; have hsb := h2.hsb; have hbu := h2.hbu
    obtain ⟨arz, psz, wz, k, left⟩ := z
    simp only at hleft; subst hleft
    obtain ⟨-, -, takes, r, a, ps1, w1, left1, st1', k1, -, hrow, hl1, -, hk1, rfl⟩ :=
      BeamcProofs.CertCheck.CutWalk.blk_cont hstep
    simp only at hl; subst hl
    obtain rfl := BeamcProofs.CertCheck.CutWalk.row_left_none hl1
    cases takes with
    | true => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
    | false =>
    simp only at hq fF at1 fin hopOf
    obtain ⟨blk, ins, uses, argsv, a1, hbk, hins, huses, hsy, -, -, -, s3, a2, hsym, nov2, hresB⟩ :=
      BeamcProofs.SsaSym.Ext.src_row_barrier hrow (fun e => by rw [e] at hq; omega)
        (fun b2 hb2 hop => by
          rw [hbz] at hb2
          cases hb2
          dsimp only at hop
          rw [hop] at ia
          unfold BeamcProofs.CertCheck.BarrierRow.IsArith
            mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB
            certcheck_mach.path_check.B_CALL_APPLY at ia
          simp at ia)
    rcases hresB with ⟨hkind, key, psp, a3p, rr, w1p, psq, a3, hkey, hpb, -, hlen, hexc, hbind⟩ |
      ⟨-, key, _, _, _, _, handler, _, hpb, -, -, hisbo, -⟩
    swap
    · exfalso
      have ia' : IsArith key.1 := (hopOf hpb) ▸ ia
      rcases ia' with hadd | hsub
      · rw [hadd] at hisbo
        unfold certcheck_mach.path_check.is_prim_branch_only certcheck_mach.path_check.B_PRIM
          mach_verify.segprod.B_ADD at hisbo
        simp at hisbo
      · rw [hsub] at hisbo
        unfold certcheck_mach.path_check.is_prim_branch_only certcheck_mach.path_check.B_PRIM
          mach_verify.segprod.B_SUB at hisbo
        simp at hisbo
    rw [hbu, hsb] at hbk; cases hbk
    have ia' : IsArith key.1 := (hopOf hpb) ▸ ia
    have bd : (BeamcProofs.SsaSym.Ext.absArena a).length < BeamcProofs.SsaSym.NONE := by
      simp only [BeamcProofs.SsaSym.Ext.absArena, List.length_map, BeamcProofs.SsaSym.NONE]
      have := fF.2.1; omega
    have nova : a.overflow = false := fF.1.2.2.1
    obtain ⟨_, _, _, _, -, hk'⟩ := BeamcProofs.CertCheck.ArithStep.key_arithRow hkey ia'
    obtain rfl : a = a3 := hbind.arena
    have Fe : BeamcProofs.RouteB.Checker.ArenaFrame.Fr a3p a :=
      BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_next hexc
    have Fc : BeamcProofs.RouteB.Checker.ArenaFrame.Fr a2 a :=
      (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpb).trans Fe
    have bd2 : (BeamcProofs.SsaSym.Ext.absArena a2).length < BeamcProofs.SsaSym.NONE :=
      Nat.lt_of_le_of_lt (Fc.2 nova bd).length_le bd
    have Fz : BeamcProofs.RouteB.Checker.ArenaFrame.Fr arz a2 :=
      (BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy).trans
        (BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym)
    obtain ⟨d, l, rA, hie, hkv, t1, t2, t3⟩ :=
      BeamcProofs.CertCheck.ArithStep.arith_ins hsym nov2 bd2 hkind hkey ia'
    rw [← (hopOf hpb)] at hie; subst hie
    have rows := S1.rows b' (List.getElem?_eq_some_iff.mp hsb).1
    have dom := BeamcProofs.SsaSym.Ext.row_scoped S1.pscope at1.reach hsb hins huses
    have syo : BeamcProofs.SsaSym.Ext.symOperands (BeamcProofs.CertCheck.ArithStep.arithIns (arithOp opB) d l rA) =
        [l, rA] := by cases arithOp opB <;> rfl
    have code := BeamcProofs.CertCheck.ArithStep.step_arithRow rows hsb at1.md at1.pc hins t1
    obtain ⟨vs, reads⟩ := BeamcProofs.CertCheck.ArithStep.arith_reads code ns
    have ty : BeamcProofs.SsaSym.AllTy (P.X g).f key.2.2.val .Term := by
      intro u hu; rw [hkv] at hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact t2
      · exact t3
    have reads2 : (key.2.2.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry)).mapM
        (BeamcProofs.Spec.FullSsa.Operand.read σ1.frame.regs) = some vs := by
      rw [hkv]; exact reads
    have args2 := BeamcProofs.CertCheck.BifVals.argsRepr_of_words
      (by have := (BeamcProofs.CertCheck.SameArgs.reads_at reads2).1; omega)
      (fun u hu => S1.raw.row sb (List.mem_of_getElem? hsb) _ (List.mem_of_getElem? hins)
        (fun _ _ _ h => by cases ho : arithOp opB <;> rw [ho] at h <;> cases h) u (by rw [syo, ← hkv]; exact hu))
      (fin hpb Fe fF Fz (fun u hu => dom u (by rw [syo, ← hkv]; exact hu)) ty reads2)
    rw [hkv] at args2
    rw [eA, eP, x86] at args2
    unfold ArgsRepr at args2
    have hlist : List.map (fun j => if j = 0 then Arch.x86.arg (τ.st n).m 1
        else if j = 1 then Arch.x86.arg (τ.st n).m 2 else (τ.st n).m.regs Arch.x86.spReg)
        (List.range [l, rA].length) = [Arch.x86.arg (τ.st n).m 1, Arch.x86.arg (τ.st n).m 2] := by
      show List.map _ [0, 1] = _
      simp
    rw [hlist] at args2
    obtain ⟨va, rest, h1r, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp args2
    obtain ⟨vb, rest2, h2r, -, rfl⟩ := List.forall₂_cons_left_iff.mp hrest
    exact ⟨va, vb, h1r, h2r⟩

end Pre

end BeamcProofs.RouteB.Checker.RtOutArith
