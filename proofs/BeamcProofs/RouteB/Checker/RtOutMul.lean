import BeamcProofs.CertCheck.ArithMove
import BeamcProofs.CertCheck.ArithStep
import BeamcProofs.RouteB.Checker.ArithCode
import BeamcProofs.RouteB.Checker.CmpOperandsRun
import BeamcProofs.RouteB.Checker.RtOutArith
import BeamcProofs.RouteB.Checker.RtOutResolver
import BeamcProofs.RouteB.Checker.RtOutRun

/-!
# What a `BifMul` call did, on the run (`StepFacts.out` and `GUARD-PRE` at `BifMul`; LV)

At a `.rtcall` step whose call is `CallRt BifMul`, the machine calls the trapping multiplication thunk
(`beamrt_bif_mul`, `collects = true`, `suspends = true`, `result = .Arith`, `barrier = B_MUL`) on its second and third
C arguments. Unlike `BifAdd` / `BifSub` (non-collecting, `IsArith`), `BifMul` may collect and yield, so its barrier
keeps `call_roots` and goes through `BifVals.bar_pair` and `BarTgtRun.barTgt_back` just like `MakeFun` and `Send`.

- `mul_step`: the producer's step at `CallRt BifMul` (`Barrier B_MUL [] [a, b] ro`).
- `mul_pair`: both sides at the call, decoding the two operands from the machine row.
- `rtPre_mul`: `GUARD-PRE` at `CallRt BifMul` (`RowSem.pre (.arith .mul)`).
- `out_mul`: `StepFacts.out` at `CallRt BifMul` (`RtOut.returned` or `RtOut.send` via `ArithSite`).
-/

namespace BeamcProofs.RouteB.Checker.RtOutMul

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CallMove (ArithArgs ArithReads ArithRuns)
open BeamcProofs.CertCheck.ArithStep
open BeamcProofs.CertCheck.BarrierRow (MulRow collects_mul rt_row_bifMul)
open BeamcProofs.CertCheck.BifVals (pair_at)
open BeamcProofs.RouteB.Checker.EmptyMoved (step_of_trace)
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.GcTgtWalk (step_tree_roots)
open BeamcProofs.CertCheck.RetWord (pwOf)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.CertCheck.WorldAhead (Ahead argsRepr_functional)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand slot blockPc)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.BarTgtRun (BarStep RetsOpen barTgt_back barrier_at)
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CallClause (BarHere)
open BeamcProofs.RouteB.Checker.CallHomes (bar_at homes_bar)
open BeamcProofs.RouteB.Checker.CallResume (NotArith seen_back)
open BeamcProofs.RouteB.Checker.Callee (homeCsr)
open BeamcProofs.RouteB.Checker.CmpOperandsRun (current_rt)
open BeamcProofs.RouteB.Checker.CutCompose (low)
open BeamcProofs.RouteB.Checker.CutUnwind
open BeamcProofs.RouteB.Checker.CutUnwindEntry (NoHandlers RowThrows rowThrows_arith unwind_noHandler)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.FollowRun
open BeamcProofs.RouteB.Checker.FollowStub
open BeamcProofs.RouteB.Checker.GcBifRun (BifStat)
open BeamcProofs.RouteB.Checker.GcRun (EpochOpens entry_inline row_run)
open BeamcProofs.RouteB.Checker.GuardPreRun (barrier_next iter_args kind_of_step)
open BeamcProofs.RouteB.Checker.HeapMovesRun (AtBody MoveStat here_followed)
open BeamcProofs.RouteB.Checker.MachInv (RegHolds)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow (window_state)
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.RetSiteOf (CallOp hands_barrier)
open BeamcProofs.RouteB.Checker.RtcallArm (Answered)
open BeamcProofs.RouteB.Checker.RtcallClause
open BeamcProofs.RouteB.Checker.RtOutArith (arith_call_frame arith_call_window arith_resTy not_localCheck_of_arithWindow stack_arith)
open BeamcProofs.RouteB.Checker.RtOutRun (bar_here held_core not_atTail runs_core)
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.RunPos (noCall_of_prop)
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.StayRunsOf (atrav_next macro_at)
open BeamcProofs.RouteB.Checker.StoreRun (RunHere limFacts_of tblFacts_of)
open BeamcProofs.RouteB.Checker.Walk (WState)
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts running_of_step)
open BeamcProofs.RouteB.Checker.WalkStateAt (iter_grow good_of_event)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.RouteB.Cut.Word (sil_det)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Sim.F0.CertBridge (MfIn)
open BeamcProofs.Sim.MachEv (Arch ArgsRepr heapView)
open BeamcProofs.Ssa (bind_eq_ok deref_val)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.Ext (ResVia Quiet AtBarrier ProcKeep RowsAt safeFrom_now symOperands)
open BeamcProofs.SsaSym.W (Reads WEnv)
open BeamcProofs.Top (Traj InLen stepEnds)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-! ## The row and producer step -/

/-- `BifMul` in `RT_ENTRIES`: `result = .Arith`, collecting, suspending, `barrier = B_MUL`,
and `fail_sentinel = some TERM_THE_NON_VALUE`. -/
theorem mul_row {nt : BeamcCore.Mach.abi_names.native_thunk.NativeThunk}
    (hnt : abi_names.native_thunk.NativeThunk.from_rt .BifMul = ok nt)
    {r : BeamcCore.Verify.mach_verify.linear.table.RtEntry}
    (hrow : mach_verify.linear.table.rt_row nt = ok (some r)) :
    r.result = .Arith ∧ r.collects = true ∧ r.suspends = true ∧ r.barrier = mach_verify.segprod.B_MUL ∧
      r.fail_sentinel = some abi.TERM_THE_NON_VALUE := by
  have hnt' : nt = .BifMul := by
    unfold abi_names.native_thunk.NativeThunk.from_rt at hnt
    simpa using (Result.ok_injective hnt).symm
  obtain ⟨a, ha, hmem, hkey⟩ := BeamcProofs.RouteB.E2.rt_row_sound hrow
  unfold mach_verify.linear.table.RT_ENTRIES at ha
  simp [BeamcProofs.RouteB.E2.ctx_exc, BeamcProofs.RouteB.E2.ctx_stack_limit, BeamcProofs.RouteB.E2.ctx_saved_sp,
    lift] at ha
  subst ha
  subst hnt'
  simp [Std.Array.make] at hmem
  rcases hmem with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;>
    simp_all [mach_verify.segprod.B_MUL, mach_verify.linear.table.BAR_MUL]

/-- For `BifMul`, `call_exc_value` accepts only `TERM_THE_NON_VALUE`. -/
theorem mul_exc_value {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {q : Usize} {n0 : U32} {k : U64}
    (hat : mf.ops.val[q.val]? = some (.CallRt .BifMul n0))
    (h : mach_verify.segprod.call_exc_value p mf q k = ok true) : k = abi.TERM_THE_NON_VALUE := by
  unfold mach_verify.segprod.call_exc_value at h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, e⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hmo
  rw [List.getElem?_eq_getElem hlt, ← e] at hat
  cases hat
  dsimp only at h
  have h : mach_verify.segprod.rt_exc_value p mf q .BifMul k = ok true := h
  unfold mach_verify.segprod.rt_exc_value at h
  obtain ⟨nt, hnt, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none => simp at h
  | some r =>
    obtain ⟨hres, -, -, -, hfs⟩ := mul_row hnt ho
    simp only [hfs, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq, read_discriminant] at h
    exact (by simpa [hres] using h : abi.TERM_THE_NON_VALUE = k).symm

/-- **Back from a `BifMul` that returned a value, the machine is at no check that fails.** -/
theorem noFail_mul {P : WProg World} {g q0 : Nat} {s : MachEv.State World}
    {n0 : U32} {v : FullVal} (hf : s.func = g) (hp : s.m.pc = q0 + 1)
    (hcode : P.prog.funcs[g]? = some (P.W g).mf.ops.val)
    (hat : (P.W g).mf.ops.val[q0]? = some (.CallRt .BifMul n0))
    (hv : FullRepr (heapView P.arch P.prog s) (s.m.regs P.arch.retReg) v) : ¬ AtFail P s := by
  subst hf
  rintro ⟨-, q, l, im, K | ⟨-, -, htr⟩, hpc, ho, hreg⟩
  · obtain ⟨im', k, hcmp, ⟨i1, h1, h2⟩, exc⟩ := K.cmp
    have hq : q.val = q0 := by omega
    have hat' : (P.W s.func).mf.ops.val[q.val]? = some (.CallRt .BifMul n0) := by rwa [hq]
    have hk := mul_exc_value hat' (exc (P.W s.func).p0 rfl fun r n h => by rw [hat'] at h; cases h)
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
  · unfold mach_verify.segprod.resolver_tramp_at at htr
    obtain ⟨i6, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    dsimp only at htr
    by_cases hge6 : i6 ≥ (P.W s.func).mf.ops.len
    · rw [ite_eq_left hge6] at htr; cases Result.ok_injective htr
    rw [ite_eq_right hge6] at htr
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨mo, hmo, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    have hmo_eq : mo = .CallRt .BifMul n0 := by
      have hat' : (P.W s.func).mf.ops.val[q.val]? = some (.CallRt .BifMul n0) := by rw [show q.val = q0 by omega]; exact hat
      simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq, hat'] at hmo
      exact (Result.ok_injective hmo).symm
    subst hmo_eq
    obtain ⟨packed, hpk, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    have hpk' : packed = false := (Result.ok_injective hpk).symm
    subst hpk'
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨mo2, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    cases mo2 <;> try (dsimp only at htr; cases Result.ok_injective htr)
    rename_i c _
    cases c <;> try (dsimp only at htr; cases Result.ok_injective htr)
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨mo4, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    cases mo4 <;> try (dsimp only at htr; cases Result.ok_injective htr)
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    rw [ite_eq_right Bool.false_ne_true] at htr
    cases Result.ok_injective htr

section Producer
variable {W : SegCalls} {ci : Usize} {steps : List SymStep} {j : Nat} {c : Call W.mf W.sigs W.atoms} {a : SymStep}

/-- The producer's step at `CallRt BifMul`: a single collecting `Barrier B_MUL [] [a, b] ro` step
from `arith_call`. -/
theorem mul_step (I : Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci)) (ne : NoErr (W.C ci))
    (hc : W.C ci j = some c) {n0 : U32} (hop : c.op = .CallRt .BifMul n0) (ha : steps[j]? = some a) :
    ∃ (r1 r2 : U8) (na nb : U32) (xs : alloc.vec.Vec U32) (ro : alloc.vec.Vec opt_verify.seg.Loc)
      (ar1 ar2 ar3 : BeamcCore.Opt.ssa_sym.sym.Arena) (row : BeamcCore.Verify.mach_verify.linear.table.RtEntry)
      (o : mach_verify.segprod.Op),
      c.r = .Ok o ∧
      mach_verify.segprod.arith_call c.pB W.mf c.arB c.pos c.sp row = ok (.Ok o, c.arA) ∧
      c.pB.ri.args.val[1]? = some r1 ∧ c.pB.ri.args.val[2]? = some r2 ∧
      mach_verify.segprod.reg c.pB c.arB r1 c.sp = ok (na, ar1) ∧
      mach_verify.segprod.reg c.pB ar1 r2 c.sp = ok (nb, ar2) ∧ xs.val = [na, nb] ∧ Grows ar2 W.arF ∧
      a.kind = .Barrier mach_verify.segprod.B_MUL (alloc.vec.Vec.new U64) xs ro ∧
      mach_verify.segprod.call_clobbers c.pB ar2
        (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 c.pB.ri.cret])) = ok (a.writes, ar3) ∧
      mach_verify.segprod.call_roots c.pB W.mf ar3 c.pos c.sp = ok (ro, c.arA) ∧ Grows c.arA W.arF := by
  obtain ⟨hp, op, imm, xs, roots, ws, hr⟩ := hands_barrier hc ne (.inl ⟨.BifMul, n0, hop, .inr trivial⟩)
  have e := c.eq
  rw [hr, hop] at e
  have hrc : mach_verify.segprod.rt_row_call c.pB W.mf W.sigs c.arB c.pos c.sp .BifMul =
      ok (.Ok (.Step (.Barrier op imm xs roots) ws), c.pA, c.arA) :=
    (BeamcProofs.RouteB.E2.one_op_callRt_row (sym := .BifMul) (by simp [BeamcProofs.RouteB.E2.RowSym]) e).1
  obtain ⟨nt, r, hnt, hrow, -, -, -, -, hrun⟩ := BeamcProofs.RouteB.E2.rt_row_call_ok hrc
  obtain ⟨hres, hcol, hsus, hbar, -⟩ := mul_row hnt hrow
  rcases hrun with ⟨_, _, _, _, ⟨h1, -⟩ | ⟨h1, -⟩⟩ | ⟨-, hp', har⟩
  · rw [hres] at h1; cases h1
  · rw [hres] at h1; cases h1
  obtain ⟨r1, r2, na, ar1, nb, ar2, ws', ar3, imm', xs', ro', hr1, hreg1, hr2, hreg2, hcc, hbr, himm, hro⟩ :=
    BeamcProofs.RouteB.E2.arith_call_ok har
  simp only [mach_verify.segprod.Op.Step.injEq, opt_verify.seg.StepKind.Barrier.injEq] at hro
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := hro
  have ⟨hcr, hxs⟩ : mach_verify.segprod.call_roots c.pB W.mf ar3 c.pos c.sp = ok (roots, c.arA) ∧
      xs.val = [na, nb] := by
    rcases hbr with ⟨-, hxs, hcr⟩ | ⟨hc', -, -, -⟩
    · exact ⟨hcr, hxs⟩
    · simp [hcol] at hc'
  obtain ⟨hk, g, hw⟩ := kind_of_step I hc ha hr (by rw [hp])
  rw [hbar] at hk
  have himm0 : imm = alloc.vec.Vec.new U64 := by
    apply alloc.vec.Vec.ext
    simpa [alloc.vec.Vec.new] using himm
  subst himm0
  exact ⟨r1, r2, na, nb, xs, roots, ar1, ar2, ar3, r, _, hr, har, hr1, hr2, hreg1, hreg2, hxs,
    ((call_clobbers_grows hcc).trans (call_roots_grows hcr)).trans g, hk, by rw [← hw]; exact hcc, hcr, g⟩

/-- **`words` at a `BifMul`**: the barrier's argument nodes hold the second and third C arguments. -/
theorem mul_words {arch : Arch} {p : mach_verify.segprod.Prod} {s : I64} {r1 r2 : U8} {na nb : U32}
    {xs : alloc.vec.Vec U32} {arB ar1 ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} (h1 : p.ri.args.val[1]? = some r1)
    (h2 : p.ri.args.val[2]? = some r2) (reg1 : mach_verify.segprod.reg p arB r1 s = ok (na, ar1))
    (reg2 : mach_verify.segprod.reg p ar1 r2 s = ok (nb, ar2)) (hxs : xs.val = [na, nb])
    (hri : p.ri.args.val.map (fun x : U8 => x.val) = arch.cArgs)
    {Zn : BeamcProofs.CertCheck.Region.Zones} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {args : alloc.vec.Vec U32}
    (h : certcheck_mach.resolve_all ar st (alloc.vec.Vec.deref xs) = ok (args, ar', st'))
    (ne : ∀ j (hj : j < args.val.length), args.val[j] ≠ ssa_sym.sym.NONE)
    (wf : BeamcProofs.CertCheck.SegprodSound.WFC ar') (pre : ar2.nodes.val <+: ar'.nodes.val)
    (no : ar2.overflow = false) (sm : ar'.nodes.val.length ≤ 4294967295) {E : WEnv} {ρ : Nat → BitVec 64}
    {φ : Nat → BeamcProofs.RouteB.Checker.MachInv.FlagState} {m : BeamcProofs.Sim.MState}
    (hc : BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState m) ar' st' E ρ φ)
    (pin : BeamcProofs.CertCheck.SegprodSound.PinInv p E m s) :
    ∀ j (hj : j < args.val.length), ρ args.val[j].val = arch.arg m (1 + j) := by
  obtain ⟨g1, w1⟩ := BeamcProofs.CertCheck.SegprodSound.reg_writes reg1
  obtain ⟨g2, w2⟩ := BeamcProofs.CertCheck.SegprodSound.reg_writes reg2
  have arg : ∀ {i : Nat} {ra : U8}, p.ri.args.val[i]? = some ra → arch.arg m i = m.regs ra.val := by
    intro i ra hra
    have hr : arch.cArgs[i]? = some ra.val := by rw [← hri, List.getElem?_map, hra]; rfl
    unfold BeamcProofs.Sim.MachEv.Arch.arg
    rw [hr]
  refine BeamcProofs.CertCheck.SameArgs.words_of (Reads.ofState m) h ne hc (argWord := fun j => arch.arg m (1 + j))
    fun j hj => ?_
  have hd : (alloc.vec.Vec.deref xs).val = [na, nb] := (deref_val xs).trans hxs
  show BeamcProofs.RouteB.Checker.MachStepEffect.Writes _ _ _ _ (arch.arg m (1 + j))
  have hj2 : j < 2 := by rw [hd] at hj; exact hj
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · simp only [hd, List.getElem_cons_zero]
    rw [arg h1]
    exact w1 ar' wf (g2.1.trans pre) (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g2 no) sm E ρ m hc.pv pin
  · simp only [hd, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [arg h2]
    exact w2 ar' wf pre no sm E ρ m hc.pv pin

end Producer

/-! ## Helper lemmas for `B_MUL` -/

private theorem bMul_ne_arith : ¬ BeamcProofs.CertCheck.BarrierRow.IsArith mach_verify.segprod.B_MUL := by
  unfold BeamcProofs.CertCheck.BarrierRow.IsArith mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB
    mach_verify.segprod.B_MUL
  decide

private theorem bMul_ne_bifCmp : mach_verify.segprod.B_MUL ≠ mach_verify.segprod.B_BIFCMP := by
  unfold mach_verify.segprod.B_MUL mach_verify.segprod.B_BIFCMP
  decide

private theorem bMul_ne_callBif : mach_verify.segprod.B_MUL ≠ certcheck_mach.path_check.B_CALL_BIF := by
  unfold mach_verify.segprod.B_MUL certcheck_mach.path_check.B_CALL_BIF
  decide

private theorem bMul_ne_tailApply : mach_verify.segprod.B_MUL ≠ certcheck_mach.path_check.B_TAIL_APPLY := by
  unfold mach_verify.segprod.B_MUL certcheck_mach.path_check.B_TAIL_APPLY
  decide

private theorem arithOp_mul : arithOp mach_verify.segprod.B_MUL = .mul := by
  unfold arithOp mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB mach_verify.segprod.B_MUL
  rfl

/-! ## The walk at the call -/

section Here
variable {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {sigs : Sigs} {g c k0 i : Nat} {π : Nat → Nat}
  {p : CPath} {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World} {σt : MachEv.State World} {pi ci : Usize}
  {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {t : List (Nat × Nat)} {y : WState}
  {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
  {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op : U32} {imm : alloc.vec.Vec U64}
  {args : alloc.vec.Vec U32} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}

/-- **The `BarStep` and producer `arith_call` witness at a `BifMul`**, without invoking `bar_pair`. -/
theorem mul_bar_step (S : ProgStat P mabi row sigs) (hg : g < P.nfun) (G : MoveStat P g)
    (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl)
    {n0 : U32} (hop : cl.op = .CallRt .BifMul n0) :
    ∃ (a : SymStep) (xs : alloc.vec.Vec U32) (ro : alloc.vec.Vec opt_verify.seg.Loc)
      (mrow : BeamcCore.Verify.mach_verify.linear.table.RtEntry) (o0 : mach_verify.segprod.Op),
      ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a ∧
      cl.r = .Ok o0 ∧
      mach_verify.segprod.arith_call cl.pB (P.W g).mf cl.arB cl.pos cl.sp mrow = ok (.Ok o0, cl.arA) ∧
      BarStep P g ci y.2.2.1.step.val cl a mach_verify.segprod.B_MUL (alloc.vec.Vec.new U64) xs ro := by
  have F := S.fn g hg
  have hs := H.hs
  have I := F.table.inv ci hs
  have ne := F.table.noErr ci hs
  obtain ⟨-, a, ha⟩ := barrier_at H.iter
  obtain ⟨r1, r2, na, nb, xs, ro, ar1, arM, arc, mrow, o0, hr0, har, -, -, -, -, -, -, hk, hcc, hcr, gA⟩ :=
    mul_step I ne H.call hop ha
  have noNone : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ ro.val := by
    have h := BeamcProofs.CertCheck.SegprodGcInline.roots_ok_noNone
      (step_tree_roots (BeamcProofs.CertCheck.SegCheckSound.check_segment_steps (G.chk ci hs) _ a ha).2 hk)
    rwa [deref_val] at h
  refine ⟨a, xs, ro, mrow, o0, ha, hr0, har,
    ⟨hk, collects_mul,
      .inl (by unfold mach_verify.segprod.B_MUL certcheck_mach.path_check.B_PRIM; decide),
      ⟨cl.pB, _, arM, arc, cl.arA, rfl, hcc, hcr, gA⟩, noNone,
      UScalar.cast .U32 cl.pB.ri.cret, ?_,
      BeamcProofs.CertCheck.BarRetReg.callClobbers_onlyRets hcc⟩⟩
  refine (UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)).trans ?_
  rw [(I.lp _ _ H.call).2.ri]
  exact S.prod.cret g

end Here

/-! ## `GUARD-PRE` at `CallRt BifMul` -/

section Pre
variable {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {sigs : Sigs} {g : Nat} {s : MachEv.State World}

/-- **At a `CallRt BifMul` C arguments 1 and 2 represent values**, where the walk's invariant holds. -/
theorem mul_vals (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
    (h : AtBody P g s) (al8 : (s.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, s.proc.youngLo.toNat ≤ a → a + 8 ≤ (s.m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → s.proc.ctxAddrs y = false) {k0 : U32}
    (hop : P.prog.opAt s.func s.m.pc = some (.CallRt .BifMul k0)) :
    ∃ va vb, FullRepr (heapView P.arch P.prog s) (P.arch.arg s.m 1) va ∧
      FullRepr (heapView P.arch P.prog s) (P.arch.arg s.m 2) vb := by
  have F := S.fn g hg
  have Fa := S.facts g hg
  obtain ⟨eA, eP, -, -, -, eF⟩ := S.shared g hg
  obtain ⟨-, eC, pin, c0, cm, ma, pw, σs, pi, ci, ar0, w0, y, psT, lits, tr, i, hb, hA, ct, -, ht, hr, -⟩ := h
  obtain ⟨_, _, _, -, -, ⟨hctx, -⟩, -, -, -, tp⟩ := id hb
  obtain ⟨hs, c, I, hc, hcop, -, -, hseen, rc, rs⟩ :=
    current_rt (sym := .BifMul) (k := k0) tp (by rw [Fa.prog]; exact hop)
  have hlt := I.lt hc
  have cap := I.cap
  have ha := List.getElem?_eq_getElem hlt
  obtain ⟨r1, r2, na, nb, xs, ro, ar1, arM, arc, _, _, _, _, h1, h2, reg1, reg2, hxs, gr, hk, -⟩ :=
    mul_step I (F.table.noErr ci hs) hc hcop ha
  have hri := F.args ci _ c hc
  obtain ⟨hpc, ar, ar2, st, st2, cur, cur2, step, opB, imm, args, ps', hi, hte, fa, nnv, pre⟩ :=
    barrier_next R0 hA ct ht hr hs (by omega) ha hk bMul_ne_bifCmp
  obtain ⟨hopE, -, hres, nn⟩ := iter_args hi ha hk
  have ia : IsAnyArith opB := by rw [hopE]; exact .inr rfl
  have grown := (F.grow i pi ci ar0 w0 y psT lits hA ht).trans pre
  have hsg : ci.val < (P.X g).segs.val.length := hs
  have words : ∀ {Zn : BeamcProofs.CertCheck.Region.Zones} {E : WEnv} {ρ : Nat → BitVec 64}
      {φ : Nat → BeamcProofs.RouteB.Checker.MachInv.FlagState},
      BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState s.m) ar st E ρ φ →
      E.ctx = pin.ctx → E.spEntry = pin.sp →
      ∀ j (hj : j < args.val.length), ρ args.val[j].val = P.arch.arg s.m (1 + j) :=
    fun coh e1 e2 => mul_words h1 h2 reg1 reg2 hxs hri hres nn fa.1 (gr.1.trans grown)
      (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gr F.room) fa.2.2.2.1 coh
      ⟨rc.trans e1.symm, by rw [rs, e2]⟩
  obtain ⟨Zn0, vn0, npin0, coh0, zi0, ⟨-, -, -, -, mvi0⟩, -, ⟨-, al0⟩, src0, -⟩ := hb
  have srcP := BeamcProofs.CertCheck.CutWalk.srcPart_of_stop R0 ht hpc hsg hi (.inr (.inr ⟨_, _, _, _, rfl⟩)) src0
  obtain ⟨_, _, arS0, psS0, wS0, -, -, -, -, hsS, -⟩ :=
    BeamcProofs.CertCheck.CutWalk.src_walk_of_accepted hA
  rw [hseen] at coh0
  obtain ⟨hpx, x', b', sb, bu, fr, z, σ1, tr1, Es, h1s, h2s, h5, hn, st1, er1, pk, at1, ⟨envT, hlit, hnames⟩,
    ⟨link, vin⟩, hnd, pend, fin⟩ :=
    pair_at R0 CutStepGlue.gcGrows hA ht hpc hsg hi hte coh0 zi0 mvi0.1 al0 srcP fa nnv
      F.call.lk F.call.lf F.call.stat F.edge.heap (by rw [eA]; exact al8) (by rw [eA]; exact hnc) hres nn words hsS
  have S1 := F.call.stat Es envT hlit hnames
  have ns := safeFrom_now at1.safe
  obtain ⟨-, -, ⟨p1, p2⟩, hnb0, ⟨res, hbar⟩, -⟩ :=
    barrier_epochs R0 CutStepGlue.gcGrows ht
      (BeamcProofs.RouteB.Checker.Walk.iter_running hi) hsS hpc hsg hi hte
  have hltB := (List.getElem?_eq_some_iff.mp hbar).1
  obtain ⟨-, p3, logZ, curZ⟩ := BeamcProofs.CertCheck.CutWalk.src_sync_facts hA hsS
    (BeamcProofs.CertCheck.CutWalk.srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock (P.X g) c0) h1s h2s)
    hnb0 (by omega)
  have hbz : z.2.1.bars.val[z.2.1.next_bar.val]? =
      some { step, op := opB, imm, args, results := res, epoch := st.epoch } := by
    rw [show z.2.1.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbar
  have hopOf : ∀ {a2 a3 : BeamcCore.Opt.ssa_sym.sym.Arena} {q : certcheck_mach.path_check.P} {w1 w2 : U64}
      {rr : alloc.vec.Vec U32} {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId},
      certcheck_mach.path_check.pair_barrier a2 (P.X g).f ((P.X g).cert.paths.val[pi.val]) z.2.1 key w1 =
        ok (some rr, a3, q, w2) → opB = key.1 := by
    intro a2 a3 q w1 w2 rr key hpb
    obtain ⟨bar0, hb1, hbop, -⟩ := BeamcProofs.CertCheck.CallVals.pair_barrier_op hpb
    rw [hbz] at hb1; cases hb1; exact hbop
  rcases h5 with ⟨z', hstep, hl, hq⟩ | ⟨hidx, arm, ts, a', q', w', hleft, hst, -⟩ | hrais
  rotate_left
  · exfalso
    have hsb : (P.X g).f.blocks.val[bu.val]? = some sb := by rw [h2s.hbu]; exact h2s.hsb
    rcases id hleft with ⟨m, fn, bargs, hterm⟩ | ⟨m, fn, bargs, hterm⟩ | ⟨fn, bargs, hterm⟩
    · obtain ⟨_, opb, _, _, _, hpb, -, -, hkind⟩ := BeamcProofs.SsaSym.Ext.src_term_bif hst hsb hterm
      have e := hopOf hpb; rw [e] at ia
      rcases hkind with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact key_notAnyArith.2.1 ia
      · exact key_notAnyArith.2.2.2.2.2.2.2 ia
    · obtain ⟨-, _, _, _, _, _, _, _, -, -, -, hpb, -⟩ :=
        BeamcProofs.SsaSym.Ext.src_term_apply hst (fun _ h => by cases h) hsb hterm
      have e := hopOf hpb; rw [e] at ia; exact key_notAnyArith.2.2.2.2.2.2.2 ia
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
    rcases BeamcProofs.CertCheck.CutWalk.raised_call_exc hA hsS (hpc := hpc) (hpx := hpx) h1s h2s hrais with
      ⟨d0, m0, fn0, xs0, t0, hins0⟩ | ⟨ds0, fn0, xs0, t0, hins0, -⟩ | ⟨ds0, pa0, t0, hins0⟩ <;>
    · obtain ⟨_, _, _, _, _, ins, _, _, _, _, _, hins, -, -, -, -, htk, -⟩ :=
        BeamcProofs.CertCheck.CutWalk.raisedAt_exc h2s hrais
      obtain rfl := Option.some.inj (hins0.symm.trans hins)
      rcases htk with ⟨-, _, _, -, -, tk⟩ | ⟨_, _, _, _, _, b2, _, hb2, hop2, -, -, -⟩
      · obtain ⟨-, -, key, _, _, _, _, _, hkey, hpb, -⟩ | ⟨-, _, key, _, _, _, _, hkey, hpb, -⟩ := tk
        · have e := hopOf hpb; rw [e] at ia
          obtain ⟨_, _, _, _, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩ := key_arithRow_any hkey ia <;> cases h
        · have e := hopOf hpb; rw [e] at ia
          obtain ⟨_, _, _, _, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩ := key_arithRow_any hkey ia <;> cases h
      · rw [hbz] at hb2
        cases Option.some.inj hb2
        dsimp only at hop2
        rw [hop2] at ia
        exact BeamcProofs.CertCheck.ArithStep.key_notAnyArith.2.2.1 ia
  · have r' : BeamcProofs.CertCheck.CutWalk.RowAt (P.X g).f ((P.X g).cert.paths.val[pi.val])
        ((P.X g).cert.cut.paths.val[pi.val]) x' b' sb bu fr z' :=
      ⟨h2s.going, h2s.blk, h2s.hbu, h2s.hsb, h2s.harm, h2s.rows.tail hstep, hl⟩
    have fF := BeamcProofs.CertCheck.CutWalk.endFacts_sync hA hsS
      (BeamcProofs.CertCheck.CutWalk.srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock (P.X g) c0) h1s r')
    have hleft := h2s.left
    have hsb := h2s.hsb
    have hbu := h2s.hbu
    obtain ⟨arz, psz, wz, k, left⟩ := z
    simp only at hleft; subst hleft
    obtain ⟨-, -, takes, r0, a, ps1, w1, left1, st1', k1, -, hrow, hl1, -, hk1, rfl⟩ :=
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
          unfold IsAnyArith BeamcProofs.CertCheck.BarrierRow.IsArith
            mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB mach_verify.segprod.B_MUL
            certcheck_mach.path_check.B_CALL_APPLY at ia
          simp at ia)
    rcases hresB with ⟨hkind, key, psp, a3p, rr, w1p, psq, a3, hkey, hpb, -, hlen, hexc, hbind⟩ |
      ⟨-, key, _, _, _, _, handler, _, hpb, -, -, hisbo, -⟩
    swap
    · exfalso
      have ia' : IsAnyArith key.1 := (hopOf hpb) ▸ ia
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
    have ia' : IsAnyArith key.1 := (hopOf hpb) ▸ ia
    have bd : (BeamcProofs.SsaSym.Ext.absArena a).length < BeamcProofs.SsaSym.NONE := by
      simp only [BeamcProofs.SsaSym.Ext.absArena, List.length_map, BeamcProofs.SsaSym.NONE]
      have := fF.2.1; omega
    have nova : a.overflow = false := fF.1.2.2.1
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
    obtain ⟨d, l, rA, hie, hkv, t1, t2, t3⟩ := arith_ins_any hsym nov2 bd2 hkind hkey ia'
    rw [← (hopOf hpb)] at hie; subst hie
    have rows := S1.rows b' (List.getElem?_eq_some_iff.mp hsb).1
    have dom := BeamcProofs.SsaSym.Ext.row_scoped S1.pscope at1.reach hsb hins huses
    have syo : symOperands (arithIns (arithOp opB) d l rA) = [l, rA] := by cases arithOp opB <;> rfl
    have code := step_arithRow rows hsb at1.md at1.pc hins t1
    obtain ⟨vs, reads⟩ := arith_reads code ns
    have ty : BeamcProofs.SsaSym.AllTy (P.X g).f key.2.2.val .Term := by
      intro u hu; rw [hkv] at hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact t2
      · exact t3
    have reads2 : (key.2.2.val.map (operand (P.X g).entry)).mapM (FullSsa.Operand.read σ1.frame.regs) = some vs := by
      rw [hkv]; exact reads
    have args2 := BeamcProofs.CertCheck.BifVals.argsRepr_of_words
      (by have := (BeamcProofs.CertCheck.SameArgs.reads_at reads2).1; omega)
      (fun u hu => S1.raw.row sb (List.mem_of_getElem? hsb) _ (List.mem_of_getElem? hins)
        (fun _ _ _ h => by cases ho : arithOp opB <;> rw [ho] at h <;> cases h) u (by rw [syo, ← hkv]; exact hu))
      (fin hpb Fe fF Fz (fun u hu => dom u (by rw [syo, ← hkv]; exact hu)) ty reads2)
    rw [hkv] at args2
    rw [eA, eP] at args2
    have hlist : List.map (fun j => P.arch.arg s.m (1 + j)) (List.range [l, rA].length) =
        [P.arch.arg s.m 1, P.arch.arg s.m 2] := by
      show List.map _ [0, 1] = _
      simp
    rw [hlist] at args2
    obtain ⟨va, rest, h1r, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp args2
    obtain ⟨vb, rest2, h2r, -, rfl⟩ := List.forall₂_cons_left_iff.mp hrest
    exact ⟨va, vb, h1r, h2r⟩

/-- **GUARD-PRE at `CallRt BifMul`**: where a followed run calls it, `RowSem.pre (.arith .mul)` holds. -/
theorem rtPre_mul {P : WProg World} {s0 : MachEv.State World} {σ0 : State World} {row : MachEv.AbiRow} {sigs : Sigs}
    {cert : MachRel.Cert} (R0 : Reads) (b : Boot P abiReal cert s0 σ0) (S : ProgStat P abiReal row sigs)
    (x86 : P.arch = Arch.x86) {τ : Traj (edgeW P abiReal) s0} {n : Nat} (hin : InLen τ.len n)
    (run : (τ.st n).outcome = .running) (so : SoFar σ0 τ) (H : FollowedTo σ0 τ n)
    (hc : P.tbl.calleeAt P.prog (τ.st n).func (τ.st n).m.pc = some (.rt .BifMul)) :
    MachEv.RowSem.pre P.arch abiReal P.prog (P.tbl.row (.rt .BifMul)).sem (τ.st n) := by
  obtain ⟨k, hop⟩ : ∃ k, P.prog.opAt (τ.st n).func (τ.st n).m.pc = some (.CallRt .BifMul k) := by
    have h := hc
    unfold MachEv.AbiTable.calleeAt at h
    split at h
    · rename_i sym' k e; cases h; exact ⟨k, e⟩
    · cases h
    · rename_i f x e
      cases ht : P.tbl.thunkOf f.val with
      | none => rw [ht] at h; cases h
      | some t => rw [ht] at h; cases h
    · cases h
  have runs : ∀ j, j ≤ n → (τ.st j).outcome = .running := fun j hj => by
    rcases Nat.lt_or_ge j n with h | h
    · exact running_of_step (τ := τ) (hin.le h)
    · rw [show j = n by omega]; exact run
  have nS : ¬ InStub P τ.st n := fun h => by
    obtain ⟨op, ho, hs⟩ := so.stub n hin h
    have ho' : P.prog.opAt (τ.st n).func (τ.st n).m.pc = some op := ho
    rw [hop] at ho'
    cases ho'
    exact absurd (hs.2.2.2.2.2 _ _ rfl) (by simp)
  have nW : ¬ InWindow P τ.st n := fun h => by
    rw [(window_state S.prod hin h).2] at hc
    cases hc
  rcases here_followed b S hin (Nat.le_refl n) runs H nS nW with ⟨g, body⟩ | hp
  swap
  · rw [noCall_of_prop hp] at hc
    cases hc
  have sem : (P.tbl.row (.rt .BifMul)).sem = .arith .mul := by
    obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
    rw [htbl]
    rfl
  rw [sem]
  exact mul_vals R0 S body.1 body (memHere_run b n hin (so.mem n hin)).al8
    (fun a h1 h2 y hy1 hy2 =>
      let hm := memHere_run b n hin (so.mem n hin)
      hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) hop

end Pre

/-! ## The call -/

section Run
variable {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}

/-- **What a `BifMul` call did** (`StepFacts.arith` at `BifMul`): decodes the two arguments from the machine row,
supplies `ArithReads`, and delivers `ArithOut.returned` or `ArithOut.raised`. -/
theorem out_arith_mul (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat}
    (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g) (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf)
    (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl)
    (CF : PropCodeOf.CodeFacts P.arch P.prog g (P.W g).p0 (P.W g).mf)
    (regs : StubStays.RegsAre P.arch (P.W g).p0)
    (U : ∀ (g : Nat) (ops : List beamc_core.mach.MachOp) (n : Nat), P.prog.funcs[g]? = some ops → 0 < n → n ≤ 4 * ops.length + 3 → n ∈ P.ulens)
    (epo : EpochOpens R) (pwo : RetsOpen R)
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
    (A : RtAt P g pin (R.T.st k.1) ci y cl) {n0 : U32} (hcop : cl.op = .CallRt .BifMul n0) (he : k.2 = R.E k.1)
    (ra : ∃ pi ar0 w0 t ch, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      t[i]? = some (y.2.2.1.step.val, ch)) :
    ∃ o va vb, ArithReads (P.X g) pin c (P.W g) (push π i (p.choice i)) i (R.T.st k.1) o va vb ∧
      ArithOut P abiReal R (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs k ev k'
        (movePc (R.T.st k.1) cl.pos.val) o va vb := by
  have F := S.fn g hg
  obtain ⟨eA, eP, -, -, -, eF⟩ := S.shared g hg
  have fk : (R.T.st k.1).func = g := A.pos.1.trans eF
  obtain ⟨hlt, hin', hB', nB'⟩ := macro_at r hop he
  have hin : InLen R.T.len k.1 := hin'.le (Nat.le_of_lt hlt)
  have al8 := (r.mem k.1 hin).al8
  have br := r.branch S hg trav hop hI ⟨p, hp, hx⟩
  have ops : CallOp cl.op := .inl ⟨.BifMul, n0, hcop, .inr trivial⟩
  -- the row
  obtain ⟨coll, next, sem⟩ : (P.tbl.row (.rt .BifMul)).collects = true ∧
      (P.tbl.row (.rt .BifMul)).resumes = .next ∧ (P.tbl.row (.rt .BifMul)).sem = .arith .mul := by
    obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
    rw [htbl]
    exact ⟨rfl, rfl, rfl⟩
  have hopP : P.prog.opAt g cl.pos.val = some (.CallRt .BifMul n0) := by
    simp only [MachEv.Prog.opAt, F.table.code, Option.bind_eq_bind, Option.bind_some]
    exact cl.atOp.trans (congrArg some hcop)
  have hcal : P.tbl.calleeAt P.prog g cl.pos.val = some (.rt .BifMul) := by
    simp [MachEv.AbiTable.calleeAt, hopP]
  obtain ⟨j, tr, hkj, hk', hinj, hsj, hcal', sat, hev⟩ := row_run S r hg hop he br A.pos A.call hcal
    (by rintro (h | h | h) <;> cases h)
  have hk0 : k' = (k'.1, 0) := by rw [hk']
  have hereS : RunHere P dep (movePc (R.T.st k.1) cl.pos.val) := by
    have h := here j (hinj.le (Nat.le_succ j)) (by rw [hsj]; exact stack.1.1)
    rwa [hsj] at h
  have cb := CallContract.rowSat_callBack sat next hereS.extra
  have hereE : RunHere P dep (R.T.st k'.1) := here k'.1 hin' cb.running
  -- the machine's call
  obtain ⟨w₁, holds⟩ : ∃ w₁, MachEv.RowSem.holds P.arch abiReal P.prog P.runtime (.arith .mul)
      (movePc (R.T.st k.1) cl.pos.val) tr w₁ (R.T.st k'.1) := by
    have h := sat
    unfold MachEv.RowSat at h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, h, -⟩ := h
    rw [sem] at h
    exact ⟨w₁, h⟩
  obtain ⟨htr, -, va, vb, hva, hvb, hres⟩ := holds
  have hAR : ArithReads (P.X g) pin c (P.W g) (push π i (p.choice i)) i (R.T.st k.1) .mul va vb := by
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
    obtain ⟨r1, r2, na, nb, xs, ro, ar1, ar2, ar3, mrow, o0, hr0, har, h1, h2, reg1, reg2, hxs, gr, hkA, -, -, -⟩ :=
      mul_step I' ne' hc' hcop ha
    obtain ⟨hopE, -, hres', nn⟩ := iter_args hi' ha hkA
    have hseen : seen (P.X g) (P.W g) ci' (R.T.st k.1) y' = R.T.st k.1 := by
      unfold seen
      rw [if_neg]
      rintro ⟨c2, hc2, t2, lt⟩
      rw [hc'] at hc2; cases hc2
      obtain ⟨-, -, -, b, hb0, h⟩ := BeamcProofs.CertCheck.SegprodTrace.tail_steps I' hc'
        (BeamcProofs.CertCheck.CutWalk.tailCall_of_tailRes t2)
      obtain ⟨a1, ha1, plain⟩ := BeamcProofs.RouteB.Checker.CallHomes.stop_plain hi'
      rw [ha1] at hb0; cases hb0
      rcases h with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · omega
      · rw [h] at plain; exact plain.elim
      · rw [h] at plain; exact plain.elim
    have hlen : args.val.length = 2 := by
      have h := (BeamcProofs.CertCheck.SameArgs.resolveAll_good R0 hres').1
      rw [deref_val, hxs] at h
      exact h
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
    have preY : (P.W g).arF.nodes.val <+: y'.1.nodes.val := F.grow i pi ci' ar0 w0 y' psT lits hRun.2.1 ht'
    have pre : (P.W g).arF.nodes.val <+: ar.nodes.val := preY.trans (BeamcProofs.CertCheck.CallMove.stop_sstep R0 hi').1.1.1
    refine ⟨.inr (hopE.symm ▸ rfl), by rw [hopE]; exact arithOp_mul, hseen, alloc.vec.Vec.deref xs,
      fun j => P.arch.arg (R.T.st k.1).m (1 + j), hres',
      fun j hj => by simpa [BeamcCore.Opt.ssa_sym.sym.NONE, BeamcCore.CertCheck.ssa_sym.sym.NONE] using nn j hj,
      ?_, ?_⟩
    · intro Zn E ρ φ coh e1 e2 j hj
      have hpin : BeamcProofs.CertCheck.SegprodSound.PinInv cl.pB E (R.T.st k.1).m cl.sp := by
        obtain ⟨_, _, _, -, -, ⟨hctx, -⟩, -, -, -, hpc'⟩ := id hb'
        obtain ⟨-, _, c1, d, -, -, hc1, pos, hctx0, hsp0, -, -⟩ := hpc'
        rw [hc'] at hc1; cases hc1
        have hd : cl.sp = d := by
          rcases pos with ⟨h, -⟩ | h | h
          · exact BeamcProofs.CertCheck.OpenTgt.absorb_offset h
          · exfalso
            have hdone := h.1.1; rw [hr0] at hdone
            cases hdone
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hro⟩ := BeamcProofs.RouteB.E2.arith_call_ok har
            cases hro
          · exact h.2.1.symm
        subst hd
        exact ⟨hctx0.symm ▸ e1.symm, by rw [e2]; exact hsp0⟩
      exact mul_words h1 h2 reg1 reg2 hxs (F.args ci' _ cl hc') hres' nn faAr.1 (gr.1.trans pre)
        (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gr F.room) faAr.2.2.2.1 coh hpin j hj
    · show ArgsRepr (heapView (P.X g).arch (P.X g).prog (R.T.st k.1))
        (List.map (fun j => P.arch.arg (R.T.st k.1).m (1 + j)) (List.range 2)) [va, vb]
      rw [eA, eP]
      simp only [List.range_succ, List.range_zero, List.nil_append, ArgsRepr]
      exact List.Forall₂.cons hva (List.Forall₂.cons hvb List.Forall₂.nil)
  refine ⟨.mul, va, vb, hAR, ?_⟩
  cases hval : arithRes .mul va vb with
  | ok v =>
    have hval' : arithClass (mixedArithmetic I64Op.mul.floatOp I64Op.mul.eval va vb) = .ok v := hval
    rw [hval'] at hres
    have fE : (R.T.st k'.1).func = g := cb.func.trans fk
    have pE : (R.T.st k'.1).m.pc = cl.pos.val + 1 := cb.pc
    have nf : ¬ AtFail P (R.T.st k'.1) := noFail_mul fE pE F.table.code (cl.atOp.trans (congrArg some hcop)) hres
    have land : Landed R g k k' := landed_next r.B r.frames r.pc S.thunk F.table S.shared
      (BranchHopOf.cutLabels_of (S.facts g hg) F.entry) hg hop he br A hcal
      (by rintro (h | h | h) <;> cases h) next
      (fun j' h _ => not_bifRaised (h := heapView P.arch P.prog (R.T.st k'.1)) (v := v) (by rw [← h]; exact hres))
      (fun sp h => by rw [hcop] at h; cases h) nf
    have hv' : LaneRepr (heapView (P.X g).arch (P.X g).prog (R.T.st k'.1)) .Term
        ((R.T.st k'.1).m.regs P.arch.retReg) v := by
      rw [eA, eP]; exact hres
    have named : n0 ≠ opt_verify.seg.NONE := by
      rcases (cs.run.rowRoots g cl.pos.val _ hcal (.inl coll)).1 with ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨s', n', h, hn⟩
      · cases h.symm.trans hopP
      · cases h.symm.trans hopP
      · cases Option.some.inj (h.symm.trans hopP)
        exact fun e => hn (by rw [e]; exact BeamcProofs.CertCheck.SegprodSound.seg_none_val)
    have trav' : R.ATrav k0 (i + 1) (k'.1, 0) := by
      rw [← hk0]
      exact atrav_next S r hg hop trav ep hI hp hx hl arm he ⟨land.stub, land.func, land.prop, land.window⟩ fk cb.frames
    -- the homes
    obtain ⟨pi0, ci0, ar00, w00, t0, y0, psT0, ps0, lits0, arA, arB, stA, stB, curA, curB, step0, op0, imm0, args0, H0⟩ :=
      bar_here S hg hp hx hl hk hI A ra
    obtain ⟨a0, xs0, ro0, _, _, ha0, _, _, BS0⟩ := mul_bar_step S hg G H0 hcop
    have homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st k.1) r = eC r := by
      obtain ⟨_, _, _, _, _, -, -, hcr, -⟩ := BS0.clob
      have fr := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr BS0.noNone
        fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
      rw [x86] at fr
      exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H0 ha0 BS0.kind BS0.col fr
    refine .returned land (homeCsr P.arch P.prog (R.T.st k'.1)) v ((R.T.st k'.1).m.regs P.arch.retReg)
      hval ?_ (by rw [hev, htr]; rfl) ?_ ?_
    · refine ⟨hv', fun pi ci' ar0 w0 tr' hRun hpc hsg y' psT lits ar st cur step opB imm args ps' ar2 st2 cur2
        ht' hb' hi' hte' fa2' => ?_⟩
      have hy' := BeamcProofs.RouteB.Checker.Walk.iter_running hi'
      have I' := F.table.inv ci' hsg
      have ne' := F.table.noErr ci' hsg
      obtain ⟨pi0', ar00', w00', t0', ch0', ra0', hn0'⟩ := ra
      obtain ⟨ch', hn'⟩ := (step_of_trace ht' hRun.2.2.1 hy').resolve_right (by
        obtain ⟨_, _, _, _, _, _, _, _, _, -, _, c1, _, -, -, hc1, -⟩ := id hb'
        have := I'.lt hc1
        have := I'.cap
        omega)
      obtain ⟨eci, est⟩ := BeamcProofs.RouteB.Checker.CallResume.same_step hRun ra0' hn' hn0'
      have hc' : (P.W g).C ci' y'.2.2.1.step.val = some cl := by rw [eci, est]; exact A.call
      have H' : BarHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci' ar0 w0 tr' y' psT ps' lits ar ar2 st st2
          cur cur2 step opB imm args cl :=
        ⟨hRun,
          ⟨hRun.1, hRun.2.1, hRun.2.2.1, Nat.lt_of_succ_lt hRun.2.2.2.1,
            fun j hj => (hRun.2.2.2.2 j (Nat.lt_succ_of_lt hj)).trans
              (by unfold push; rw [if_neg (Nat.ne_of_lt hj)])⟩,
          hpc, hsg, ht', hb', hi', hte',
          BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2))
            (tgt_event_grow (barGrows CutStepGlue.gcGrows) hte') fa2',
          (BeamcProofs.CertCheck.NoNewValue.event_noNew R0 hRun.2.1 hRun.2.2.1 hRun.2.2.2.1 ht' hpc hsg hi' hte').1,
          fa2',
          (BeamcProofs.CertCheck.NoNewValue.event_noNew R0 hRun.2.1 hRun.2.2.1 hRun.2.2.2.1 ht' hpc hsg hi' hte').2,
          ⟨ch', hn'⟩, hc'⟩
      obtain ⟨a, xs, ro, _, _, ha, _, _, BS⟩ := mul_bar_step S hg G H' hcop
      have resTy : ∀ bar0, ps'.bars.val[psT.bars.val.length]? = some bar0 → ∀ r' ∈ bar0.results.val, ∀ u,
          ar.nodes.val[r'.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term := by
        obtain ⟨isA, _, seenA', xsR, argWord, hresR, nnR, wordsR, -⟩ :=
          hAR pi ci' ar0 w0 tr' hRun hpc hsg y' psT lits ar st cur step opB imm args ht' hi'
        obtain ⟨Zn0, vn0, npin0, coh0, zi0, ⟨-, -, -, -, mvi0⟩, -, ⟨pf0, al0⟩, src0, -⟩ := hb'
        have srcP := BeamcProofs.CertCheck.CutWalk.srcPart_of_stop R0 ht' hpc hsg hi'
          (.inr (.inr ⟨_, _, _, _, rfl⟩)) src0
        rw [seenA'] at coh0
        exact arith_resTy R0 CutStepGlue.gcGrows hRun.2.1 ht' hpc hsg (F.fwd ci' hsg) hRun.2.2.1 hi' hte'
          isA coh0 zi0 mvi0.1 al0 srcP H'.facts fa2' H'.noNew
          F.call.lk F.call.lf F.call.stat F.edge.heap (by rw [eA]; exact al8)
          (fun a h1 h2 y hy1 hy2 => by
            rw [eA] at h2
            exact (r.mem k.1 hin).sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) (r.mem k.1 hin).sep.1)) hresR
          (fun j hj => by simpa [BeamcCore.Opt.ssa_sym.sym.NONE, BeamcCore.CertCheck.ssa_sym.sym.NONE] using nnR j hj)
          wordsR
      have T := barTgt_back R0 CutStepGlue.gcGrows S r x86 hg G B hmf frame epo pwo H' ops (.inr ⟨_, hcop⟩) named ha BS
        (Nat.le_of_lt hlt) hin' trav' cb (cb.rootsMove coll) (.inl ⟨_, hres⟩) resTy
        (by
          rintro ⟨h, -⟩
          obtain ⟨hopE, -, -, -⟩ := iter_args hi' ha BS.kind
          rw [hopE] at h
          unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_MUL at h
          simp at h)
        (BeamcProofs.RouteB.Checker.BarTgtRun.barStackOk_rt S cs hereS fk hopP)
      refine ⟨T.1, T.2.1, fun bar hbar r' hr' => ?_⟩
      have heldW : ∃ q, BeamcProofs.RouteB.Checker.MachInv.RegHolds st2 q r'.val := by
        obtain ⟨est, -⟩ := barrier_at hi'
        have hstp : (P.X g).segs.val[ci'.val].steps.val[step.val]? = some a := by rw [est]; exact ha
        obtain ⟨_, _, onlyR⟩ := BS.onlyRets
        obtain ⟨_, _, _, coh0, -⟩ := id hb'
        have ba0 := (BeamcProofs.CertCheck.CutWalk.stop_coh
          (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) hi' H'.facts H'.noNew coh0).1
        exact BeamcProofs.CertCheck.RetWord.result_held hsg hpc ht' hi' hte' fa2' ba0
          (fun stp h => by rw [← Option.some.inj (hstp.symm.trans h)]; exact onlyR.noMem) hbar hr'
      have hbar_len : bar.results.val = [r'] := by
        obtain ⟨est, -⟩ := barrier_at hi'
        have hstp : (P.X g).segs.val[ci'.val].steps.val[step.val]? = some a := by rw [est]; exact ha
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcc, -, -⟩ :=
          mul_step I' ne' hc' hcop ha
        obtain ⟨i0, ss, nres, res, hi0, hss, hrc, hres_len, hb_eq⟩ :=
          BeamcProofs.RouteB.Checker.RtOutArith.tgt_event_bar_len hte'
        rw [hb_eq] at hbar
        rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hbar
        obtain rfl : { step := step, op := opB, imm := imm, args := args, results := res, epoch := st.epoch } = bar :=
          Option.some.inj hbar
        have hiss : ss = a := by
          rw [← hi0] at hss
          exact Option.some.inj (hss.symm.trans hstp)
        subst hiss
        have hle1 : nres.val ≤ 1 := by
          rw [BeamcProofs.RouteB.Checker.RtOutArith.result_count_eq hrc, BeamcProofs.Ssa.deref_val]
          have := BeamcProofs.RouteB.Checker.RtOutArith.callClobbers_res_le hcc
          simpa using this
        have hlen : res.val.length ≤ 1 := by omega
        rcases hbr : res.val with _ | ⟨x, _ | ⟨y, ys⟩⟩
        · rw [hbr] at hr'; cases hr'
        · rw [hbr] at hr'; rw [List.mem_singleton.mp hr']
        · rw [hbr] at hlen; simp at hlen
      rw [seen_back H'.hs I' ne' (F.fwd ci' hsg) hi' hte' hc' ops T.1.pc]
      have hret : (Reads.ofState (R.T.st k'.1).m).reg P.arch.retReg = (R.T.st k'.1).m.regs P.arch.retReg := rfl
      exact ⟨heldW, held_core R0 S hg H' ha BS hret hbar
        (by
          rintro ⟨h, -⟩
          obtain ⟨hopE, -, -, -⟩ := iter_args hi' ha BS.kind
          rw [hopE] at h
          unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_MUL at h
          simp at h)
        r' hbar_len⟩
    · intro nc σ' pk
      exact stack_arith S x86 cs rfl hereS hereE hcal' next sem sat stack pk nc
    · intro ent'
      exact entry_inline S x86 cs (t0 := R.T.st k.1) rfl hereS hcal' next sat homes
        (fun h => by rw [coll] at h; cases h) stack.2.1 ent'
  | error e =>
    have hval' : arithClass (mixedArithmetic I64Op.mul.floatOp I64Op.mul.eval va vb) = .error e := hval
    rw [hval'] at hres
    obtain ⟨hnv, hexc⟩ := hres
    obtain ⟨pi0, ci0, ar00, w00, t0, y0, psT0, ps0, lits0, arA, arB, stA, stB, curA, curB, step0, op0, imm0, args0, H0⟩ :=
      bar_here S hg hp hx hl hk hI A ra
    obtain ⟨a0, xs0, ro0, mrow, o0, ha0, hcr0, har, BS0⟩ := mul_bar_step S hg G H0 hcop
    obtain ⟨q, l', hw, hprop, hfree⟩ := arith_call_window har
    have hri_eq : cl.pB.ri = (P.W g).p0.ri := ((F.table.inv ci0 H0.hs).lp _ _ H0.call).2.ri
    rw [hri_eq] at hw hfree
    have freeH : ∀ i', cl.pos.val < i' → i' < q.val → ∀ d : U8,
        ((∃ s', (P.W g).mf.ops.val[i']? = some (.MovRR d s')) ∨
          ∃ b o', (P.W g).mf.ops.val[i']? = some (.Load d b o')) →
        d.val ≠ P.arch.heapReg ∧ d.val ≠ P.arch.spReg ∧ (d.val ∈ P.arch.csrs → d.val ∈ P.prog.saved P.arch g) := by
      intro i' h1 h2 d hd
      have ⟨hh, hsp, hc⟩ := hfree i' h1 h2 d hd
      refine ⟨fun heq => hh (UScalar.eq_of_val_eq (heq.trans regs.heap.symm)),
        fun heq => hsp (UScalar.eq_of_val_eq (heq.trans regs.sp.symm)), fun hr => ?_⟩
      rw [x86] at hr ⊢
      show d.val ∈ MachEv.savedCsrs Arch.x86.csrs (P.prog.savedCsrMask g)
      rw [hmf.mask]
      exact hc hr
    have hprop' : mach_verify.segprod.prop_block (P.W g).p0 (P.W g).mf l' = ok true := by
      rw [← BeamcProofs.RouteB.Checker.MacroPred.prop_block_congr ((F.table.inv ci0 H0.hs).lp _ _ H0.call).2]
      exact hprop
    obtain ⟨pcs, hlen, hrcP, hpcs0, hnj, hcar⟩ := ArithCode.arith_code CF hw hprop' freeH
    have hpos : 0 < pcs.length := by
      rcases pcs with _ | ⟨_, _⟩
      · simp at hpcs0
      · exact Nat.succ_pos _
    have homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st k.1) r = eC r := by
      obtain ⟨_, _, _, _, _, -, -, hcr, -⟩ := BS0.clob
      have fr := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr BS0.noNone
        fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
      rw [x86] at fr
      exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H0 ha0 BS0.kind BS0.col fr
    refine .raised e hval (fun σ1 hlast => ?_) (fun σ1 hlast pk nh1 nc safe1 => ?_)
    · refine ⟨⟨.BifMul, n0, by show opOf P (movePc (R.T.st k.1) cl.pos.val) = _; simp [opOf, MachEv.Prog.opAt, F.table.code, fk]; exact cl.atOp.trans (congrArg some hcop),
          .inr (.inr (.inl rfl))⟩,
        ⟨.rt .BifMul, by rw [show (movePc (R.T.st k.1) cl.pos.val).func = g from fk]; exact hcal,
          by simp [CutWhole.ResolverCallee], next, ?_⟩,
        ⟨(P.W g).mf.ops.val, pcs, U g _ _ F.table.code hpos hlen,
          by rw [show (movePc (R.T.st k.1) cl.pos.val).func = g from fk]; exact F.table.code,
          by rw [show (movePc (R.T.st k.1) cl.pos.val).func = g from fk]; exact hrcP, hpcs0, hnj, hcar⟩,
        stack.1.2,
        callers k.1 cl.pos.val (.rt .BifMul) hin (by rw [fk]; exact hcal) (fun h => h),
        by rw [show (movePc (R.T.st k.1) cl.pos.val).func = g from fk]; exact not_localCheck_of_arithWindow hw hprop'⟩
      exact rowThrows_arith sem hva hvb hval ⟨σ1, hlast⟩
    · have hup : dep (R.T.st k'.1).func (R.T.st k'.1).m.pc = true ∨
          P.prog.frameSize (R.T.st k'.1).func = 0 := by
        have fE : (R.T.st k'.1).func = g := cb.func.trans fk
        have pE : (R.T.st k'.1).m.pc = cl.pos.val + 1 := cb.pc
        rw [fE, pE]
        cases hd : dep g cl.pos.val with
        | true => exact .inl ((cs.run.depth.next _ _ _ hopP (by unfold BeamcProofs.Top.DepthKeeping; simp)).trans hd)
        | false =>
          right
          have hfr := arith_call_frame har
          rcases hfr with hne | hfz
          · exfalso
            obtain ⟨_, _, _, -, -, -, -, -, -, hpc0⟩ := H0.body
            obtain ⟨-, _, c1, d, -, -, hc1, pos, -, hsp0, hen, -⟩ := hpc0
            rw [H0.call] at hc1; cases hc1
            have hd_eq : cl.sp = d := by
              rcases pos with ⟨h, -⟩ | h | h
              · exact BeamcProofs.CertCheck.OpenTgt.absorb_offset h
              · exfalso
                have hdone := h.1.1; rw [hcr0] at hdone
                cases hdone
                obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hro⟩ :=
                  BeamcProofs.RouteB.E2.arith_call_ok har
                cases hro
              · exact h.2.1.symm
            rcases hen with h0 | ⟨_, h_ent⟩
            · exact hne (hd_eq ▸ h0)
            · have hno_ae : ¬ BeamcProofs.RouteB.Checker.StoreRun.AfterExit P (movePc (R.T.st k.1) cl.pos.val) := by
                intro hae
                obtain ⟨op', hop', hkind⟩ := BeamcProofs.RouteB.Checker.StoreRun.afterExit_op hae
                rw [show (movePc (R.T.st k.1) cl.pos.val).func = g from fk,
                  show (movePc (R.T.st k.1) cl.pos.val).m.pc = cl.pos.val from rfl, hopP] at hop'
                cases hop'
                rcases hkind with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
              have hdep' := (hereS.up h_ent).resolve_right hno_ae
              rw [show (movePc (R.T.st k.1) cl.pos.val).func = g from fk,
                show (movePc (R.T.st k.1) cl.pos.val).m.pc = cl.pos.val from rfl] at hdep'
              rw [hdep'] at hd; cases hd
          · rw [frame, hfz]; rfl
      have htn : e.stacktrace = .nil := by
        unfold BeamcProofs.CertCheck.ArithStep.arithRes BeamcProofs.Spec.arithClass at hval
        split at hval
        · split at hval <;> cases hval; rfl
        · cases hval
        · cases hval; rfl
      exact RtOutRun.unwStacked_here S x86 cs hereE hup hlast htn safe1
        (stack_arith S x86 cs rfl hereS hereE hcal' next sem sat stack pk nc)
        (entry_inline S x86 cs (t0 := R.T.st k.1) rfl hereS hcal' next sat homes
          (fun h => by rw [coll] at h; cases h) stack.2.1 ent)
        (Pending.pend_hop S.ret.nr r.B hop (Nat.le_of_eq (congrArg List.length cb.frames).symm) pend)

end Run

end BeamcProofs.RouteB.Checker.RtOutMul
