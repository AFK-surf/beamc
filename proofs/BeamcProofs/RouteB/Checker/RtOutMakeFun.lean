import BeamcProofs.RouteB.Checker.RtOutRun
import BeamcProofs.RouteB.Checker.RtOutResolver
import BeamcProofs.RouteB.E2.CallRun
import BeamcProofs.RouteB.E2.T14MakeFun
import BeamcProofs.RouteB.E2.T14MakeFunCall

/-!
# What a `MakeFun` call did, on the run (`StepFacts.out` at `MakeFun`; WHOLE-STEP, MAKEFUN-CALL-RUN; LV)

At a `.rtcall` step whose call is `CallRt MakeFun` the machine's row builds a closure over the first x registers, and
the source, some signal fetches behind, builds the same one at its `MakeFun` row (`makeFun_pair`: the paired barrier's
function and argument words).

`out_makeFun` is `RtcallClause.RtOut` there, always `returned`: the row has no failure value (`noFail_makeFun`), and
leaves the world alone. It is `RtOutRun.out_direct` with the producer's `Fresh` arm (`makeFun_step`), the pair at an SSA
row (`BifVals.bar_pair`) and the return of a call that names a safepoint (`BarTgtRun.barTgt_back`).

Named premise: `MakeFunOk`, what the image says of each accepted call: the source's row for the barrier's function
builds the closure the machine's row returns. `Top.CutMakeFun.makeFunOk_wprog` proves it at a certified run's program.

The consumer is `StepsOwed.steps_owed`.
-/

namespace BeamcProofs.RouteB.Checker.RtOutMakeFun

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BifVals (bar_pair key_makeFun key_ne_makeFun)
open BeamcProofs.CertCheck.CallMove
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.GcTgtWalk (step_tree_roots)
open BeamcProofs.CertCheck.RetWord (pwOf)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.WorldAhead (Ahead argsRepr_functional effect_of_quiet)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand slot blockPc)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.BarTgtRun (BarStep RetsOpen barHere_of_run barTgt_back barrier_at)
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CallClause (BarHere)
open BeamcProofs.RouteB.Checker.CallHomes (bar_at homes_bar)
open BeamcProofs.RouteB.Checker.CallResume (facts_next seen_back)
open BeamcProofs.RouteB.Checker.Callee (AtCall homeCsr)
open BeamcProofs.RouteB.Checker.CalleeRun (SiteOk)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.GcBifRun (BifStat)
open BeamcProofs.RouteB.Checker.GcRun (EpochOpens entry_inline row_run)
open BeamcProofs.RouteB.Checker.GuardPreRun (iter_args kind_of_step)
open BeamcProofs.RouteB.Checker.HeapMovesRun (MoveStat)
open BeamcProofs.RouteB.Checker.MachInv (RegHolds)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.ResolverTgt (index_of)
open BeamcProofs.RouteB.Checker.RetSiteOf (CallOp hands_barrier)
open BeamcProofs.RouteB.Checker.RtcallArm (Answered)
open BeamcProofs.RouteB.Checker.RtcallClause
open BeamcProofs.RouteB.Checker.RtOutRun (bar_here cast64_inj held_core not_atTail runs_core)
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.StayRunsOf (atrav_next macro_at)
open BeamcProofs.RouteB.Checker.StoreRun (RunHere limFacts_of tblFacts_of)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.WalkStateAt (iter_grow good_of_event)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.RouteB.Cut.Word (sil_det)
open BeamcProofs.RouteB.E2 (LineRun Straight)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Sim.F0.CertBridge (MfIn)
open BeamcProofs.Sim.MachEv (Arch ArgsRepr heapView xWord)
open BeamcProofs.Ssa (bind_eq_ok deref_val)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.Ext (ResVia Quiet AtBarrier ProcKeep RowsAt step_at safeFrom_next safeFrom_now)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-! ## The producer's step -/

section Producer
variable {W : SegCalls} {ci : Usize} {steps : List SymStep} {j : Nat} {c : Call W.mf W.sigs W.atoms} {a : SymStep}

/-- **The step of a `CallRt MakeFun`**: its barrier on the first x registers, the locations it writes and its roots. -/
theorem makeFun_step (I : Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci)) (ne : NoErr (W.C ci))
    (hc : W.C ci j = some c) {n0 : U32} (hop : c.op = .CallRt .MakeFun n0) (ha : steps[j]? = some a) :
    ∃ n imm xs roots ws ar1 ar2,
      c.r = .Ok (.Step (.Barrier mach_verify.linear.table.BAR_MAKE_FUN imm xs roots) ws) ∧
      mach_verify.segprod.xreg_words c.arB n = ok (.Ok xs, ar1) ∧ Grows ar1 W.arF ∧
      a.kind = .Barrier mach_verify.linear.table.BAR_MAKE_FUN imm xs roots ∧
      mach_verify.segprod.call_clobbers c.pB ar1
        (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 c.pB.ri.cret])) = ok (a.writes, ar2) ∧
      mach_verify.segprod.call_roots c.pB W.mf ar2 c.pos c.sp = ok (roots, c.arA) ∧ Grows c.arA W.arF := by
  obtain ⟨hp, op, imm, xs, roots, ws, hr⟩ := hands_barrier hc ne (.inl ⟨.MakeFun, n0, hop, .inr trivial⟩)
  have e := c.eq
  rw [hr, hop] at e
  obtain ⟨nt, r, hnt, hrow, -, -, -, -, hrun⟩ :=
    BeamcProofs.RouteB.E2.rt_row_call_ok
      (BeamcProofs.RouteB.E2.one_op_callRt_row (sym := .MakeFun) trivial e).1
  have hnt' : nt = .MakeFun := by
    unfold abi_names.native_thunk.NativeThunk.from_rt at hnt
    exact (Result.ok_injective hnt).symm
  subst hnt'
  obtain ⟨hres, -, hbar, -⟩ := BeamcProofs.RouteB.E2.rt_row_makeFun_row hrow
  obtain ⟨an, n, -, -, hcase⟩ := hrun.resolve_right fun h => by rw [hres] at h; cases h.1
  rcases hcase with ⟨-, -, -, _, f, -, -, -, xs', ar1, hx, ws', ar2, roots', imm', hcc, hcr, -, ho⟩ | ⟨hprim, -⟩
  swap
  · rw [hres] at hprim
    cases hprim
  simp only [mach_verify.segprod.Op.Step.injEq, opt_verify.seg.StepKind.Barrier.injEq] at ho
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := ho
  rw [hbar] at hr
  obtain ⟨hk, g, hw⟩ := kind_of_step I hc ha hr (by rw [hp])
  exact ⟨_, imm, xs, roots, ws, ar1, ar2, hr, hx, ((call_clobbers_grows hcc).trans (call_roots_grows hcr)).trans g, hk,
    by rw [← hw]; exact hcc, hcr, g⟩

/-- `MakeFun`'s row of `RT_ENTRIES` has no failure value. -/
theorem makeFun_row {r : BeamcCore.Verify.mach_verify.linear.table.RtEntry}
    (h : mach_verify.linear.table.rt_row .MakeFun = ok (some r)) : r.result = .Fresh ∧ r.fail_sentinel = none := by
  obtain ⟨a, ha, hmem, hkey⟩ := BeamcProofs.RouteB.E2.rt_row_sound h
  unfold mach_verify.linear.table.RT_ENTRIES at ha
  simp [BeamcProofs.RouteB.E2.ctx_exc, BeamcProofs.RouteB.E2.ctx_stack_limit, BeamcProofs.RouteB.E2.ctx_saved_sp,
    lift] at ha
  subst ha
  simp [Std.Array.make] at hmem
  rcases hmem with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;>
    simp_all

/-- So the producer takes no check after it. -/
theorem makeFun_noExc {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {q : Usize} {n0 : U32}
    (hat : mf.ops.val[q.val]? = some (.CallRt .MakeFun n0)) {k : U64} :
    mach_verify.segprod.call_exc_value p mf q k ≠ ok true := by
  intro h
  unfold mach_verify.segprod.call_exc_value at h
  rw [index_of hat] at h
  simp only [bind_ok] at h
  have h : mach_verify.segprod.rt_exc_value p mf q .MakeFun k = ok true := h
  unfold mach_verify.segprod.rt_exc_value at h
  obtain ⟨nt, hnt, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  have hnt' : nt = .MakeFun := by
    unfold abi_names.native_thunk.NativeThunk.from_rt at hnt
    exact (Result.ok_injective hnt).symm
  subst hnt'
  cases o with
  | none => simp at h
  | some r =>
    obtain ⟨e1, e2⟩ := makeFun_row ho
    simp [e1, e2, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq, read_discriminant] at h

/-- **Back from a `MakeFun` the machine is at no check that fails.** -/
theorem noFail_makeFun {P : WProg World} {g q0 : Nat} {s : MachEv.State World} (hf : s.func = g) (hp : s.m.pc = q0 + 1)
    {n0 : U32} (o3 : (P.W g).mf.ops.val[q0]? = some (.CallRt .MakeFun n0)) : ¬ AtFail P s := by
  subst hf
  rintro ⟨-, q, l, im, K | ⟨-, -, htr⟩, hpc, -, -⟩
  · obtain ⟨im', k, -, -, exc⟩ := K.cmp
    have o3 : (P.W s.func).mf.ops.val[q.val]? = some (.CallRt .MakeFun n0) := by
      rw [show q.val = q0 by omega]
      exact o3
    exact makeFun_noExc o3 (exc (P.W s.func).p0 rfl fun r n h => by rw [o3] at h; cases h)
  · unfold mach_verify.segprod.resolver_tramp_at at htr
    obtain ⟨i6, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    dsimp only at htr
    by_cases hge6 : i6 ≥ (P.W s.func).mf.ops.len
    · rw [ite_eq_left hge6] at htr; cases Result.ok_injective htr
    rw [ite_eq_right hge6] at htr
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨mo, hmo, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    have hmo_eq : mo = .CallRt .MakeFun n0 := by
      have hat : (P.W s.func).mf.ops.val[q.val]? = some (.CallRt .MakeFun n0) := by rw [show q.val = q0 by omega]; exact o3
      simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq, hat] at hmo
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

end Producer

/-! ## The premise -/

/-- **What the image says of one accepted `MakeFun` call** `cl` of function `g`, with its barrier `o`: it makes a closure
of the source's function `f` over the first `n` x registers. The source's `MakeFun` of `f` over `n` captures is the
primitive that builds `target`, and on every straight run of the function's own code into the call the machine's row
returns `target` over what those registers represent. -/
structure MakeFunSite (P : WProg World) (mabi : MachEv.Abi) (g : Nat) (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms)
    (o : mach_verify.segprod.Op) (f n : U32) (target : FunRef) : Prop where
  bar : ∃ words ar1 ws roots imm, mach_verify.segprod.xreg_words cl.arB n = ok (.Ok words, ar1) ∧
    imm.val = [UScalar.cast .U64 f] ∧
    o = .Step (.Barrier mach_verify.linear.table.BAR_MAKE_FUN imm words roots) ws
  src : ∀ (d : BeamcCore.Opt.ssa.ValId) (free : alloc.vec.Vec BeamcCore.Opt.ssa.ValId), free.val.length = n.val →
    BeamcProofs.Opt.Extracted.CoreToFullSsa.instr (P.X g).f (P.X g).base (P.X g).entry (.MakeFun d f free) (P.X g).link =
      some (.prim ⟨.makeFun target, free.val.map (operand (P.X g).entry), [slot (P.X g).entry d], none⟩)
  mach : ∃ j : Nat, j < cl.pos.val ∧ Straight (P.W g).mf.ops.val j cl.pos.val ∧
    ∀ (ms : Nat → MState) (s s' : MachEv.State World) (tr : Trace) (w₁ : World),
      LineRun (P.W g).mf.ops.val ms j cl.pos.val → s.m = ms cl.pos.val → s.m.env = P.prog.consts g →
      MachEv.RowSem.holds P.arch mabi P.prog P.runtime .makeFun s tr w₁ s' →
      tr = [] ∧ w₁ = s.proc.world ∧ ∃ caps,
        ArgsRepr (heapView P.arch P.prog s) ((List.range n.val).map fun i => xWord mabi s i) caps ∧
        FullRepr (heapView P.arch P.prog s') (s'.m.regs P.arch.retReg) (.fn target caps)

/-- **The image's closures are the source's** (named premise, of the program): `MakeFunSite` at every `MakeFun` call the
producer accepted. Proved by `Top.CutMakeFun.makeFunOk_wprog`. -/
def MakeFunOk (P : WProg World) (mabi : MachEv.Abi) : Prop :=
  ∀ g, g < P.nfun → ∀ ci m (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms), (P.W g).C ci m = some cl →
    ∀ n0 o, cl.op = .CallRt .MakeFun n0 → cl.r = .Ok o → ∃ f n target, MakeFunSite P mabi g cl o f n target

/-- `MakeFunOk` of a program with no `MakeFun` call. -/
theorem makeFunOk_of_none {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {sigs : Sigs}
    (S : ProgStat P mabi row sigs) (no : ∀ g pc sp, P.prog.opAt g pc ≠ some (.CallRt .MakeFun sp)) :
    MakeFunOk P mabi := by
  intro g hg _ _ cl _ n0 _ hop _
  refine absurd ?_ (no g cl.pos.val n0)
  simp only [MachEv.Prog.opAt, (S.fn g hg).table.code, Option.bind_eq_bind, Option.bind_some]
  exact cl.atOp.trans (congrArg some hop)

/-! ## The source's row -/

section Source
variable {X : CutCtx World} {b k : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {σ : State World}
  {dst : BeamcCore.Opt.ssa.ValId} {f : U32} {free : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {target : FunRef}

/-- The source's code at a `MakeFun` row. -/
theorem step_makeFun (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b) (hb : X.f.blocks.val[b]? = some sb)
    (md : σ.currentModule = X.m) (pc : σ.frame.point.pc = blockPc X.f X.base b + k)
    (hk : sb.instrs.val[k]? = some (.MakeFun dst f free))
    (nc : BeamcProofs.SsaSym.Ext.NoCaughtEdge X.f X.base (.MakeFun dst f free)) {B : FullSsa.PrimBlock}
    (hi : BeamcProofs.Opt.Extracted.CoreToFullSsa.instr X.f X.base X.entry (.MakeFun dst f free) X.link =
      some (.prim B)) : FullSsa.step X.runtime X.code σ = FullSsa.execPrim X.runtime σ B := by
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := rows
  obtain rfl : sb = blk := Option.some.inj (hb.symm.trans hb')
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k _ hk
  have e : rw' = .prim B :=
    Option.some.inj ((BeamcProofs.SsaSym.Ext.instr_of_instrExt nc rfl rfl lowered).symm.trans hi)
  rw [step_at (by rw [md, pc]; exact hcode k rw' hrw), e]
  rfl

/-- **A `MakeFun` row lands** at the next row with the closure in its destination, silently. -/
theorem makeFun_lands
    (hs : FullSsa.step X.runtime X.code σ = FullSsa.execPrim X.runtime σ
      ⟨.makeFun target, free.val.map (operand X.entry), [slot X.entry dst], none⟩)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ) {vs : List FullVal}
    (reads : (free.val.map (operand X.entry)).mapM (FullSsa.Operand.read σ.frame.regs) = some vs) :
    ∃ σ', FullSsa.step X.runtime X.code σ = .next [] σ' ∧
      SrcRet X.runtime X.code X.entry (.MakeFun dst f free) σ σ' ∧ ProcKeep σ σ' ∧
      σ'.frame.regs (slot X.entry dst) = some (.fn target vs) ∧ σ'.stack = σ.stack ∧
      σ'.frame.handlers = σ.frame.handlers := by
  have hs' : FullSsa.step X.runtime X.code σ =
      .next [] (σ.advance.withRegs (σ.frame.regs.write (slot X.entry dst) (.fn target vs))) := by
    rw [hs]
    simp only [FullSsa.execPrim, reads]
    rfl
  refine ⟨_, hs', ⟨rfl, rfl, fun h => ?_, fun d hd => ?_, safeFrom_next safe (BeamcProofs.Top.resumeStep_next hs'),
    (by intros; simp), (by intros; simp)⟩, ⟨rfl, rfl, rfl, rfl, id, fun _ => id⟩, ?_, rfl, rfl⟩
  · simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] at h
  · obtain rfl : dst = d := by simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using hd
    exact ⟨_, rfl⟩
  · simp [State.withRegs, RegFile.write]

end Source

/-! ## The walk at the call -/

section Here
variable {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {sigs : Sigs} {g c k0 i : Nat} {π : Nat → Nat}
  {p : CPath} {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World} {σt : MachEv.State World} {pi ci : Usize}
  {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {t : List (Nat × Nat)} {y : WState}
  {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
  {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op : U32} {imm : alloc.vec.Vec U64}
  {args : alloc.vec.Vec U32} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}

/-- **Both sides at a `MakeFun` call** (SAME-REQUEST): the barrier's step, the source at its `MakeFun` of the barrier's
function, that its result is a term, and that the first x registers represent the captures it reads. -/
theorem makeFun_pair (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun) (G : MoveStat P g)
    (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl)
    {n0 : U32} (hop : cl.op = .CallRt .MakeFun n0) {o : mach_verify.segprod.Op} (hr : cl.r = .Ok o) {f n : U32}
    {target : FunRef} (M : MakeFunSite P mabi g cl o f n target) (al8 : (σt.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false) :
    ∃ (a : SymStep) (imm0 : alloc.vec.Vec U64) (xs : alloc.vec.Vec U32) (ro : alloc.vec.Vec opt_verify.seg.Loc)
      (σ1 : State World) (tr1 : Trace) (b k : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (dst : BeamcCore.Opt.ssa.ValId)
      (free : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (vs : List FullVal),
      ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a ∧
      BarStep P g ci y.2.2.1.step.val cl a mach_verify.linear.table.BAR_MAKE_FUN imm0 xs ro ∧
      ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1 ∧
      AtBarrier (P.X g).f (P.X g).base σ1 ∧ σ1.currentModule = (P.X g).m ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1 ∧
      (P.X g).f.blocks.val[b]? = some sb ∧ sb.instrs.val[k]? = some (.MakeFun dst f free) ∧
      σ1.frame.point.pc = blockPc (P.X g).f (P.X g).base b + k ∧ (P.X g).f.val_types.val[dst.val]? = some .Term ∧
      FullSsa.step (P.X g).runtime (P.X g).code σ1 = FullSsa.execPrim (P.X g).runtime σ1
        ⟨.makeFun target, free.val.map (operand (P.X g).entry), [slot (P.X g).entry dst], none⟩ ∧
      (free.val.map (operand (P.X g).entry)).mapM (FullSsa.Operand.read σ1.frame.regs) = some vs ∧
      (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
        ar.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term) ∧
      ArgsRepr (heapView P.arch P.prog σt) ((List.range n.val).map fun j => xWord mabi σt j) vs := by
  have F := S.fn g hg
  have hs := H.hs
  have I := F.table.inv ci hs
  have ne := F.table.noErr ci hs
  obtain ⟨eA, eP, -⟩ := S.shared g hg
  obtain ⟨-, a, ha⟩ := barrier_at H.iter
  obtain ⟨-, seenA, -⟩ := bar_at H
  obtain ⟨n', imm0, xs, ro, ws, ar1, arc, hr0, hxw, gr, hk, hcc, hcr, gA⟩ := makeFun_step I ne H.call hop ha
  -- the premise's barrier is the step's
  obtain ⟨xs', ar1', ws', ro', imm', hxw', himm, ho⟩ := M.bar
  rw [hr0] at hr
  have ho := (core.result.Result.Ok.inj hr).trans ho
  simp only [mach_verify.segprod.Op.Step.injEq, opt_verify.seg.StepKind.Barrier.injEq] at ho
  obtain ⟨⟨-, rfl, rfl, rfl⟩, rfl⟩ := ho
  have hxl := (BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hxw').1
  obtain ⟨hopE, hii, hres, nn⟩ := iter_args H.iter ha hk
  have hlen : args.val.length = n.val := by
    have h := (BeamcProofs.CertCheck.SameArgs.resolveAll_good R0 hres).1
    rw [deref_val] at h
    exact h.trans hxl
  have pre := (F.grow i pi ci ar0 w0 y psT lits H.path.2.1 H.tgt).trans (iter_grow H.iter (good_of_event H.event)).1
  have hctx : pin.ctx = σt.proc.ctxAddr := by
    obtain ⟨_, _, _, -, -, ⟨h, -⟩, -⟩ := id H.body
    exact h
  have six : mach_verify.linear.table.BAR_MAKE_FUN = 6#u32 := by
    unfold mach_verify.linear.table.BAR_MAKE_FUN
    rfl
  obtain ⟨σ1, tr1, run, -, -, md, stop, safe, arms⟩ :=
    bar_pair R0 CutStepGlue.gcGrows H.path.2.1 H.tgt H.hpc hs H.iter H.event
      (by
        rw [hopE.trans six]
        unfold BeamcProofs.CertCheck.BarrierRow.IsArith mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB
        decide)
      (by
        rw [hopE.trans six]
        unfold mach_verify.segprod.B_MUL
        decide)
      (by
        rw [hopE.trans six]
        unfold mach_verify.segprod.B_CALL_DIRECT
        decide)
      (by
        rintro ⟨ho, -⟩
        rw [hopE.trans six] at ho
        unfold certcheck_mach.path_check.B_PRIM at ho
        exact absurd ho (by decide))
      (fun e => absurd (e.symm.trans (hopE.trans six)) (by unfold certcheck_mach.path_check.B_TAIL_APPLY; decide)) H.body seenA H.facts H.noNew
      F.call.lk F.call.lf F.call.stat F.call.small F.edge.wf F.edge.heap (by rw [eA]; exact al8) (by rw [eA]; exact hnc) hres nn
      (argWord := fun j => xWord mabi σt j)
      (fun coh e1 _ => BeamcProofs.CertCheck.SameArgs.resolver_words S.call.xr S.call.hoff hxw hres nn H.facts.1
        (gr.1.trans pre) (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gr F.room) H.facts.2.2.2.1 coh (e1.trans hctx))
  rcases arms with ⟨b, k, sb, ins, key, r, hbop, hbimm, klen, -, resTy, -, fin⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
  rotate_left
  · exact absurd (e.symm.trans (hopE.trans six)) key_ne_makeFun.2.1
  · exact absurd (e.symm.trans (hopE.trans six)) (by unfold certcheck_mach.path_check.B_TAIL_APPLY; decide)
  · exact absurd (e.symm.trans (hopE.trans six)) (by unfold certcheck_mach.path_check.B_TAIL_FUN; decide)
  · exact absurd (e.symm.trans (hopE.trans six)) (by unfold certcheck_mach.path_check.B_CALL_APPLY; decide)
  obtain ⟨dst, id0, free, rfl, hkimm, hkus⟩ := key_makeFun r.hkey (hbop.symm.trans hopE)
  have e := hkimm.symm.trans (hbimm.symm.trans (hii.trans himm))
  simp only [List.cons.injEq, and_true] at e
  obtain rfl : id0 = f := cast64_inj e
  subst hkus
  have ty : (P.X g).f.val_types.val[dst.val]? = some .Term ∧
      BeamcProofs.SsaSym.AllTy (P.X g).f key.2.2.val .Term := (F.edge.wf.2 b sb r.hb).1 _ (List.mem_of_getElem? r.hk)
  have hstep := step_makeFun r.code r.hb md r.pc r.hk rfl (M.src dst key.2.2 (klen.symm.trans hlen))
  obtain ⟨vs, reads⟩ : ∃ vs, (key.2.2.val.map (operand (P.X g).entry)).mapM
      (FullSsa.Operand.read σ1.frame.regs) = some vs := by
    cases h : (key.2.2.val.map (operand (P.X g).entry)).mapM (FullSsa.Operand.read σ1.frame.regs) with
    | some vs => exact ⟨vs, rfl⟩
    | none =>
      refine absurd ?_ (safeFrom_now safe)
      rw [hstep]
      simp only [FullSsa.execPrim, h]
  have repr := fin.1 vs (by intros; simp) (fun _ h => h) ty.2 reads
  rw [hlen, eA, eP] at repr
  have noNone : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ ro.val := by
    have h := BeamcProofs.CertCheck.SegprodGcInline.roots_ok_noNone
      (step_tree_roots (BeamcProofs.CertCheck.SegCheckSound.check_segment_steps (G.chk ci hs) _ a ha).2 hk)
    rwa [deref_val] at h
  refine ⟨a, imm0, xs, ro, σ1, tr1, b, k, sb, dst, key.2.2, vs, ha,
    ⟨hk, BeamcProofs.CertCheck.BarrierRow.collects_makeFun,
      .inl (by unfold mach_verify.linear.table.BAR_MAKE_FUN certcheck_mach.path_check.B_PRIM; decide),
      ⟨cl.pB, _, ar1, arc, cl.arA, rfl, hcc, hcr, gA⟩, noNone,
      UScalar.cast .U32 cl.pB.ri.cret, ?_,
      BeamcProofs.CertCheck.BarRetReg.callClobbers_onlyRets hcc⟩, run, stop, md, safe, r.hb, r.hk, r.pc, ty.1, hstep, reads,
    resTy (by intro _ _ _ h; cases h) (T := .Term) (fun d hd => by
      obtain rfl : d = dst := List.mem_singleton.mp hd
      exact ty.1) (F.fwd ci hs) _ H.path.2.2.1 H.facts2.2.2.1, repr⟩
  refine (UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)).trans ?_
  rw [(I.lp _ _ H.call).2.ri]
  exact S.prod.cret g

/-- **Both sides after the call** (`RtOut.returned`): the source from its `MakeFun` row `σ1` to `σ'`, the machine back at
`σb` with the closure in the return register. `tgt`: the target's half at every accepted run of the step. -/
theorem runs_makeFun (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs σt)
    (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl)
    (nar : BeamcProofs.RouteB.Checker.CallResume.NotArith cl)
    (nfa : BeamcProofs.RouteB.Checker.CallResume.NotFunArity cl)
    {σ1 σ' : State World} {tr1 : Trace}
    (run : ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1)
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) {b k : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
    (hb : (P.X g).f.blocks.val[b]? = some sb) {dst : BeamcCore.Opt.ssa.ValId} {f : U32}
    {free : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} (hins : sb.instrs.val[k]? = some (.MakeFun dst f free))
    (pcs : σ1.frame.point.pc = blockPc (P.X g).f (P.X g).base b + k)
    (ty : (P.X g).f.val_types.val[dst.val]? = some .Term)
    (hs1 : FullSsa.step (P.X g).runtime (P.X g).code σ1 = .next [] σ')
    (land : SrcRet (P.X g).runtime (P.X g).code (P.X g).entry (.MakeFun dst f free) σ1 σ') {v : FullVal}
    (val : σ'.frame.regs (slot (P.X g).entry dst) = some v) {eC' : Nat → BitVec 64}
    {Stack : List (Kont World) → State World → MachEv.State World → Prop} {ks : List (Kont World)}
    {σb : MachEv.State World} {ev : Trace} {ret : BitVec 64}
    (hv : LaneRepr (heapView (P.X g).arch (P.X g).prog σb) .Term ret v) (hev : ev = []) (after : Stack ks σ' σb)
    (tgt : ∀ pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
      (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
        cl),
      (CallTgt (P.X g) eC eC' pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs σt σb pi ci ar0 w0
        ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2 st2 cur2 ∧
      (∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
        HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog σb ∧
        RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci σb (restart ar2 st2 cur2)).m) ∧
      (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r, bar.results.val = [r] →
        ∃ q, RegHolds st2 q r.val)) ∧
      ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r, bar.results.val = [r] → ∀ q,
        RegHolds st2 q r.val →
          (Reads.ofState (seen (P.X g) (P.W g) ci σb (restart ar2 st2 cur2)).m).reg q = ret) :
    CallRuns (P.X g) eC eC' pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) (push π i (p.choice i)) i σs σt σb
      (Answered P mabi (P.X g) Stack ks σb ev) := by
  have hQ : Answered P mabi (P.X g) Stack ks σb ev σ1 σ' :=
    Or.inl ⟨not_atTail hb hins pcs, ⟨[], hs1, congrArg eraseInternalEvents hev.symm⟩, after⟩
  exact runs_core (Q := Answered P mabi (P.X g) Stack ks σb ev) R0 S hg hI H nar nfa run stop hQ
    (fun R' st2 res held one => .inl ⟨.inl (callBack_row hb pcs hins rfl ty held land ⟨v, val, hv⟩), one⟩) tgt

end Here

/-! ## The stack relation after the call -/

/-- **At a `MakeFun` row the frame holds no exception.** -/
theorem free_makeFun {X : CutCtx World} {σ : State World} {b k : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {dst : BeamcCore.Opt.ssa.ValId} {f : U32} {free : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (rows : ∀ b, b < X.f.blocks.val.length → RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (hk : sb.instrs.val[k]? = some (.MakeFun dst f free))
    (md : σ.currentModule = X.m) (pc : σ.frame.point.pc = blockPc X.f X.base b + k)
    (pos : BeamcProofs.CertCheck.CaughtPos.CaughtPos X.code σ) : σ.frame.caught = none := by
  obtain ⟨row, r, h1, h2⟩ :=
    BeamcProofs.CertCheck.CaughtPos.row_at (rows b (List.getElem?_eq_some_iff.mp hb).1) hb hk
  have at_ : (X.code.blocks σ.currentModule)[σ.frame.point.pc]? = some row := by rw [md, pc]; exact h1
  have h3 := BeamcProofs.SsaSym.Ext.instr_of_instrExt (ins := .MakeFun dst f free) rfl rfl rfl h2
  simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.instr, Option.bind_eq_bind] at h3
  obtain ⟨⟨callee, q⟩, -, h3⟩ := Option.bind_eq_some_iff.mp h3
  dsimp only at h3
  obtain ⟨fe, -, h3⟩ := Option.bind_eq_some_iff.mp h3
  split at h3
  swap
  · cases h3
  obtain ⟨F, args, reps, fail, hr⟩ : ∃ F args reps fail, row = FullSsa.Block.prim ⟨Prim.makeFun F, args, reps, fail⟩ :=
    ⟨_, _, _, _, (Option.some.inj h3).symm⟩
  subst hr
  refine pos.none_at_row at_ ?_ ?_ ?_
  · intro h
    cases h
  · intro _ _ h
    cases h
  · intro _ h
    cases h

/-- **The stack relation after a `MakeFun`** or a primitive, which leave the world alone: the source from `σs` silently at its row and
past it, at `σ'`. `t`: the machine at the call's op. -/
theorem stack_makeFun {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}
    (S : ProgStat P abiReal row sigs) (x86 : P.arch = Arch.x86) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl)
    {t0 t t' : MachEv.State World} {q : Nat} (ht : t = movePc t0 q) (here : RunHere P dep t) (here' : RunHere P dep t')
    {cal : MachEv.Callee} (hcal : P.tbl.calleeAt P.prog t.func t.m.pc = some cal)
    (next : (P.tbl.row cal).resumes = .next)
    (sem : (P.tbl.row cal).sem = .makeFun ∨ (P.tbl.row cal).sem = .prim) {tr : Trace}
    (sat : MachEv.RowSat P.arch abiReal P.prog P.runtime P.tbl.signals (P.tbl.row cal) t tr t') {ks : List (Kont World)}
    {σs σ' : State World} (stack : StackR P abiReal R row ks σs t0) (pk : ProcKeep σs σ')
    (free : σ'.frame.caught = none) :
    StackR P abiReal R row ks σ' t' := by
  obtain ⟨⟨run, npend⟩, sk, ahead, rc, nh, hd⟩ := stack
  have cb := CallContract.rowSat_callBack sat next here.extra
  have ahead1 : Ahead P.runtime P.arch P.prog σs t := AheadStay.ahead_move ht ahead
  have np1 : t.proc.pendingExit = none := (congrArg (fun s => s.proc.pendingExit) ht).trans npend
  have fr : t'.frames = t0.frames := cb.frames.trans (congrArg (fun s => s.frames) ht)
  have fn' : t'.func = t0.func := cb.func.trans (congrArg (fun s => s.func) ht)
  refine ⟨⟨cb.running, ?_⟩, ?_, ?_, ?_, ?_, .of_none free (hd.clear.of_eq pk.stack)⟩
  · exact S.keep _ _ _ _ sat (by rcases sem with h | h <;> rw [h] <;> nofun) np1
  · refine CalleeRun.stackK_keep sk pk.stack fr fun a site ka => ?_
    have ka' : CalleeRun.Kept P.arch abiReal P.prog a t := by
      rw [ht]
      exact AheadStay.kept_move ka
    have fc := S.ret.fc
    rw [x86] at fc site ka' sat ⊢
    exact KeptStep.kept_row cs.run cs.probe (tblFacts_of S x86) (limFacts_of S) fc here.frames here.probe here'.probe
      here.heap.sep here.extra hcal next (by rcases sem with h | h <;> rw [h] <;> rfl) sat site
        ka'
  · obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
    refine Ahead.row (signals := P.tbl.signals) (fun h => by rw [htbl] at h; exact h) ahead1 sat
      (by rcases sem with h | h <;> rw [h] <;> rfl)
      (fun _ => here.extra) np1 fun w₁ hh => ?_
    rcases sem with h | h <;> rw [h] at hh <;> exact effect_of_quiet pk hh.2.1
  · rw [fn']
    exact rc
  · exact nh.keep pk.handlers pk.stack

/-! ## The call -/

section Run
variable {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}

set_option maxHeartbeats 1000000 in
/-- **What a `MakeFun` call did** (`StepFacts.out` there): it returned, the source past its row with the same closure. -/
theorem out_makeFun (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat}
    (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g) (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf)
    (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl) (epo : EpochOpens R)
    (pwo : RetsOpen R) (MF : MakeFunOk P abiReal) {f0 : Nat} (init : MachEv.Init P.arch abiReal P.prog f0 (R.T.st 0))
    (here : ∀ m, InLen R.T.len m → (R.T.st m).outcome = .running → RunHere P dep (R.T.st m))
    {c k0 i : Nat} {k k' : Nat × Nat} {ev : List (semM P abiReal).Ev} (hop : R.T.hop R.B R.E k ev k')
    (trav : R.Trav g c k0 i k) {π : Nat → Nat} (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k) {eC : Nat → BitVec 64}
    {pin : EntryPin} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hl : i + 1 < p.shape.len) (hk : P.kind g p i = .rtcall)
    (arm : OnArm (P.X g) eC pin c π i p (R.T.st k.1)) {ks : List (Kont World)}
    (stack : StackR P abiReal R row ks σs (R.T.st k.1)) {ci : Usize} {y : WState}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {σ1 : State World} {tr1 : Trace}
    (A : RtAt P g pin (R.T.st k.1) ci y cl) (he : k.2 = R.E k.1)
    (ra : ∃ pi ar0 w0 t ch, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      t[i]? = some (y.2.2.1.step.val, ch))
    (run : ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1)
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) (pk : ProcKeep σs σ1) {n0 : U32} (hcop : cl.op = .CallRt .MakeFun n0) :
    RtOut P abiReal R (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
      (movePc (R.T.st k.1) cl.pos.val) := by
  have F := S.fn g hg
  obtain ⟨eA, eP, -, -, e5, eF⟩ := S.shared g hg
  have fk : (R.T.st k.1).func = g := A.pos.1.trans eF
  obtain ⟨hlt, hin', -, -⟩ := macro_at r hop he
  have hm := r.mem k.1 (hin'.le (Nat.le_of_lt hlt))
  have al8 := hm.al8
  have hnc : ∀ a, (R.T.st k.1).proc.youngLo.toNat ≤ a → a + 8 ≤ ((R.T.st k.1).m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → (R.T.st k.1).proc.ctxAddrs y = false := fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)
  have br := r.branch S hg trav hop hI ⟨p, hp, hx⟩
  have ops : CallOp cl.op := .inl ⟨.MakeFun, n0, hcop, .inr trivial⟩
  -- the row
  obtain ⟨coll, next, sem⟩ : (P.tbl.row (.rt .MakeFun)).collects = true ∧
      (P.tbl.row (.rt .MakeFun)).resumes = .next ∧ (P.tbl.row (.rt .MakeFun)).sem = .makeFun := by
    obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
    rw [htbl]
    exact ⟨rfl, rfl, rfl⟩
  have hopP : P.prog.opAt g cl.pos.val = some (.CallRt .MakeFun n0) := by
    simp only [MachEv.Prog.opAt, F.table.code, Option.bind_eq_bind, Option.bind_some]
    exact cl.atOp.trans (congrArg some hcop)
  have hcal : P.tbl.calleeAt P.prog g cl.pos.val = some (.rt .MakeFun) := by
    simp [MachEv.AbiTable.calleeAt, hopP]
  obtain ⟨j, tr, hkj, hk', hinj, hsj, hcal', sat, hev⟩ := row_run S r hg hop he br A.pos A.call hcal
    (by rintro (h | h | h) <;> cases h)
  have hk0 : k' = (k'.1, 0) := by rw [hk']
  have hereS : RunHere P dep (movePc (R.T.st k.1) cl.pos.val) := by
    have h := here j (hinj.le (Nat.le_succ j)) (by rw [hsj]; exact stack.1.1)
    rwa [hsj] at h
  have cb := CallContract.rowSat_callBack sat next hereS.extra
  have hereE : RunHere P dep (R.T.st k'.1) := here k'.1 hin' cb.running
  -- both sides at the call
  obtain ⟨pi0, ci0, ar00, w00, t0, y0, psT0, ps0, lits0, arA, arB, stA, stB, curA, curB, step0, op0, imm0, args0, H⟩ :=
    bar_here S hg hp hx hl hk hI A ra
  obtain ⟨-, _, _, _, _, _, hr⟩ := hands_barrier H.call (F.table.noErr ci0 H.hs) ops
  obtain ⟨f, n, target, M⟩ := MF g hg ci0 _ cl H.call n0 _ hcop hr
  obtain ⟨a, immB, xs, ro, σ1', tr1', b, kb, sb, dst, free, vs, ha, BS, run', stop', md, safe, hb, hins, pcs, ty, hstep,
    reads, -, same⟩ := makeFun_pair R0 S hg G H hcop hr M al8 hnc
  obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
  rw [eσ] at md safe pcs hstep reads
  have same : ArgsRepr (heapView P.arch P.prog (movePc (R.T.st k.1) cl.pos.val))
      ((List.range n.val).map fun j => xWord abiReal (movePc (R.T.st k.1) cl.pos.val) j) vs := same
  -- the machine's call
  obtain ⟨w₁, holds⟩ : ∃ w₁, MachEv.RowSem.holds P.arch abiReal P.prog P.runtime .makeFun
      (movePc (R.T.st k.1) cl.pos.val) tr w₁ (R.T.st k'.1) := by
    have h := sat
    unfold MachEv.RowSat at h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, h, -⟩ := h
    rw [sem] at h
    exact ⟨w₁, h⟩
  obtain ⟨htr, hv⟩ : tr = [] ∧ FullRepr (heapView P.arch P.prog (R.T.st k'.1)) ((R.T.st k'.1).m.regs P.arch.retReg)
      (.fn target vs) := by
    obtain ⟨j0, hj0, str, main⟩ := M.mach
    obtain ⟨ms, lr, hm, henv⟩ := BeamcProofs.RouteB.E2.lineRun_of_init (σ := R.T.st) (ev := R.T.ev) (K := j)
      (fun q hq => R.T.step q (hinj.le (by omega))) init (by rw [hsj]; exact stack.1.1) (by rw [hsj]; exact fk)
      (S.facts g hg).code (congrArg (fun s => s.m.pc) hsj) hj0.le str
      (fun l h => by
        rw [cl.atOp, hcop] at h
        cases h)
      (cs.run.noPoll_at_of (op := cl.op) (by simp [MachEv.Prog.opAt, (S.facts g hg).code, cl.atOp]) (by rw [hcop]; simp))
    rw [hsj] at hm henv
    obtain ⟨h1, -, caps, h2, h3⟩ := main ms _ _ tr w₁ lr hm henv holds
    rw [argsRepr_functional h2 same] at h3
    exact ⟨h1, h3⟩
  have fE : (R.T.st k'.1).func = g := cb.func.trans fk
  have pE : (R.T.st k'.1).m.pc = cl.pos.val + 1 := cb.pc
  -- where it lands
  have nf : ¬ AtFail P (R.T.st k'.1) := noFail_makeFun fE pE (cl.atOp.trans (congrArg some hcop))
  have land : Landed R g k k' := landed_next r.B r.frames r.pc S.thunk F.table S.shared
    (cutLabels_of (S.facts g hg) F.entry) hg hop he br A hcal (by rintro (h | h | h) <;> cases h) next
    (fun j' h _ => not_bifRaised (h := heapView P.arch P.prog (R.T.st k'.1)) (v := .fn target vs)
      (by rw [← h]; exact hv))
    (fun sp h => by rw [hcop] at h; cases h) nf
  have trav' : R.ATrav k0 (i + 1) (k'.1, 0) := by
    rw [← hk0]
    exact atrav_next S r hg hop trav ep hI hp hx hl arm he ⟨land.stub, land.func, land.prop, land.window⟩ fk cb.frames
  have named : n0 ≠ opt_verify.seg.NONE := by
    rcases (cs.run.rowRoots g cl.pos.val _ hcal (.inl coll)).1 with ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨s', n', h, hn⟩
    · cases h.symm.trans hopP
    · cases h.symm.trans hopP
    · cases Option.some.inj (h.symm.trans hopP)
      exact fun e => hn (by rw [e]; exact BeamcProofs.CertCheck.SegprodSound.seg_none_val)
  -- the target's half, at every accepted run
  have tgt : ∀ pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
      (H : BarHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op
        imm args cl),
      (CallTgt (P.X g) eC (homeCsr P.arch P.prog (R.T.st k'.1)) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs
        (R.T.st k.1) (R.T.st k'.1) pi ci ar0 w0 ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2 st2
        cur2 ∧
      (∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
        HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k'.1) ∧
        RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m) ∧
      (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r, bar.results.val = [r] →
        ∃ q, RegHolds st2 q r.val)) ∧
      ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r, bar.results.val = [r] → ∀ q,
        RegHolds st2 q r.val →
          (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m).reg q =
            (R.T.st k'.1).m.regs P.arch.retReg := by
    intro pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args H
    obtain ⟨a, immB, xs, ro, _, _, _, _, _, _, _, _, ha, BS, -, -, -, -, -, -, -, -, -, -, resTy, -⟩ :=
      makeFun_pair R0 S hg G H hcop hr M al8 hnc
    have notMap : ¬ (op = certcheck_mach.path_check.B_PRIM ∧ imm.val[0]? = some 11#u64) := by
      intro ⟨hopB, _⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hkind, _⟩ :=
        makeFun_step (F.table.inv ci H.hs) (F.table.noErr ci H.hs) H.call hcop ha
      obtain ⟨est, -⟩ := barrier_at H.iter
      have ha' : ((P.X g).segs.val[ci.val]'H.hs).steps.val[step.val]? = some a := by
        rw [show step.val = y.2.2.1.step.val from congrArg (·.val) est]
        exact ha
      have eop := BeamcProofs.CertCheck.CutEndLabel.barrierEv_op H.iter ha' hkind
      rw [← eop] at hopB
      exact absurd hopB (by unfold mach_verify.linear.table.BAR_MAKE_FUN certcheck_mach.path_check.B_PRIM; decide)
    have T := barTgt_back R0 CutStepGlue.gcGrows S r x86 hg G B hmf frame epo pwo H ops (.inr ⟨_, hcop⟩) named ha BS
      (Nat.le_of_lt hlt) hin' trav' cb (cb.rootsMove coll) (.inl ⟨_, hv⟩) resTy notMap
      (BeamcProofs.RouteB.Checker.BarTgtRun.barStackOk_rt S cs hereS fk hopP)
    refine ⟨T, fun bar hbar => ?_⟩
    rw [seen_back H.hs (F.table.inv ci H.hs) (F.table.noErr ci H.hs) (F.fwd ci H.hs) H.iter H.event H.call ops T.1.pc]
    exact held_core R0 S hg H ha BS rfl hbar notMap
  -- the homes
  have homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st k.1) r = eC r := by
    obtain ⟨_, _, _, _, _, -, -, hcr, -⟩ := BS.clob
    have fr := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr BS.noNone
      fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
    rw [x86] at fr
    exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H ha BS.kind BS.col fr
  -- the source's half
  obtain ⟨σ', hs1, land1, pk1, val, -, -⟩ := makeFun_lands (dst := dst) (f := f) hstep safe reads
  have free1 : σ1.frame.caught = none := free_makeFun F.edge.rows hb hins md pcs (by
    rw [e5]
    exact pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk)
  have freeE : σ'.frame.caught = none := by
    cases h : σ'.frame.caught with
    | none => rfl
    | some x => exact absurd (free1.symm.trans (pk1.caught x h)) (by simp)
  refine .returned land (homeCsr P.arch P.prog (R.T.st k'.1)) ?_ fun ent =>
    entry_inline S x86 cs (t0 := R.T.st k.1) rfl hereS hcal' next sat homes
      (fun h => by rw [coll] at h; cases h) stack.2.1 ent
  exact runs_makeFun R0 S hg hI H (fun s n h => by rw [hcop] at h; cases h; exact ⟨nofun, nofun, nofun⟩) (BeamcProofs.RouteB.Checker.CallResume.notFunArity_of_ne_prim hcop nofun) run stop hb hins pcs ty hs1 land1 val (by rw [eA, eP]; exact hv) (hev.trans htr)
    (stack_makeFun S x86 cs rfl hereS hereE hcal' next (.inl sem) sat stack (pk.trans pk1) freeE) tgt

end Run

end BeamcProofs.RouteB.Checker.RtOutMakeFun
