import BeamcProofs.RouteB.Checker.CheckFollows
import BeamcProofs.RouteB.Checker.GuardPreRun
import BeamcProofs.RouteB.Checker.ResolverTgt
import BeamcProofs.RouteB.Checker.RetSiteOf
import BeamcProofs.RouteB.E2.CallRun
import BeamcProofs.RouteB.E2.T14MakeFun
import BeamcProofs.SsaSym.Extracted

/-!
# The producer's step at a primitive's call (`CallRt Prim`)

`prim_step`: a primitive the producer took is an admitted row (`GetException`, `ReRaise`), its operands are the first `n`
x registers, its results the first `nr`, and right after the call its answer is checked against `0`
(`RetSiteOf.CheckAt`), so what follows a failure is the propagation block. The check is the producer's own
(`exc_folds`): CALL-PROP-CHECK is not needed for it.
-/

namespace BeamcProofs.RouteB.Checker.PrimStep

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.CheckFollows (excFolds_inv)
open BeamcProofs.RouteB.Checker.GuardPreRun (kind_of_step)
open BeamcProofs.RouteB.Checker.MacroPred (prop_block_congr)
open BeamcProofs.RouteB.Checker.ResolverTgt (index_of)
open BeamcProofs.RouteB.Checker.RetSiteOf (CheckAt hands_barrier)
open BeamcProofs.Ssa (bind_eq_ok)

/-- **`Prim`'s row** of `RT_ENTRIES`: the descriptor says which primitive, two arguments before the count. -/
theorem prim_row_facts {r : BeamcCore.Verify.mach_verify.linear.table.RtEntry}
    (h : mach_verify.linear.table.rt_row .Prim = ok (some r)) : r.result = .PrimDispatch ∧ r.args = 2#u8 := by
  obtain ⟨a, ha, hmem, hkey⟩ := BeamcProofs.RouteB.E2.rt_row_sound h
  unfold mach_verify.linear.table.RT_ENTRIES at ha
  simp [BeamcProofs.RouteB.E2.ctx_exc, BeamcProofs.RouteB.E2.ctx_stack_limit, BeamcProofs.RouteB.E2.ctx_saved_sp,
    lift] at ha
  subst ha
  simp [Std.Array.make] at hmem
  rcases hmem with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;>
    simp_all

/-- **What a primitive with x-register results signals an exception by** is `0`. -/
theorem excValue_prim {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {q : Usize}
    {n0 : U32} (hat : mf.ops.val[q.val]? = some (.CallRt .Prim n0))
    {r : BeamcCore.Verify.mach_verify.linear.table.RtEntry} (row : mach_verify.linear.table.rt_row .Prim = ok (some r))
    {r1 : U8} (h1 : p.ri.args.val[1]? = some r1) {code : U32} {key : alloc.vec.Vec U64}
    (desc : mach_verify.segprod.prim_desc_before mf q r1 = ok (some (code, key)))
    {prow : mach_verify.linear.table.AdmittedPrim} (hp : mach_verify.linear.table.prim_row code = ok (some prow))
    {nr : U32} (hr : prow.result = .XRegs nr) : mach_verify.segprod.call_exc_value p mf q 0#u64 = ok true := by
  unfold mach_verify.segprod.call_exc_value
  rw [index_of hat]
  simp only [bind_ok]
  show mach_verify.segprod.rt_exc_value p mf q .Prim 0#u64 = ok true
  unfold mach_verify.segprod.rt_exc_value
  have e0 : abi_names.native_thunk.NativeThunk.from_rt .Prim = ok .Prim := by
    unfold abi_names.native_thunk.NativeThunk.from_rt
    rfl
  rw [e0]
  simp only [bind_ok, row, (prim_row_facts row).1]
  unfold mach_verify.segprod.prim_exc_value
  have i1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 1#usize = ok r1 :=
    index_of (by simpa using h1)
  rw [i1]
  simp only [bind_ok, desc, hp]
  unfold mach_verify.linear.table.prim_fail_sentinel
  rw [hr]
  simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq, read_discriminant]

section Producer
variable {W : SegCalls} {ci : Usize} {steps : List SymStep} {j : Nat} {c : Call W.mf W.sigs W.atoms} {a : SymStep}

/-- **The producer's step `a` at the primitive's call `c`**: the row `prow` of the opcode `code` that the descriptor before
the call names, `n` operands and `nr` results in the x registers. -/
structure PrimStep (W : SegCalls) (c : Call W.mf W.sigs W.atoms) (a : SymStep) (code nr n : U32)
    (key : alloc.vec.Vec U64) (xs : alloc.vec.Vec U32) (roots : alloc.vec.Vec opt_verify.seg.Loc) : Prop where
  desc : ∃ r1, W.p0.ri.args.val[1]? = some r1 ∧
    mach_verify.segprod.prim_desc_before W.mf c.pos r1 = ok (some (code, key))
  count : ∃ r2 k, W.p0.ri.args.val[2]? = some r2 ∧ mach_verify.segprod.count_before W.mf c.pos r2 = ok (some k) ∧
    k.val ≤ 65535 ∧ n = UScalar.cast .U32 k
  row : (code = 18#u32 ∧ nr = 3#u32) ∨ (code = 22#u32 ∧ nr = 0#u32)
  check : ∃ l imm, CheckAt W.p0 W.mf c.pos l ∧ W.mf.ops.val[c.pos.val + 1]? = some (.CmpRI W.p0.ri.cret imm) ∧
    ∃ i1, lift (IScalar.cast .I64 imm) = ok i1 ∧ lift (IScalar.hcast .U64 i1) = ok 0#u64
  ans : ∃ ws, c.r = .Ok (.Step (.Barrier 7#u32 key xs roots) ws)
  kind : a.kind = .Barrier 7#u32 key xs roots
  words : ∃ ar1, mach_verify.segprod.xreg_words c.arB n = ok (.Ok xs, ar1) ∧ Grows ar1 W.arF
  writes : ∃ ar1 ws0 ar2 ar3, Grows c.arB ar1 ∧ mach_verify.segprod.call_clobbers c.pB ar1
      (Array.to_slice (Std.Array.empty Std.U32)) = ok (ws0, ar2) ∧
    mach_verify.segprod.xreg_results ar2 ws0 nr = ok (a.writes, ar3) ∧
    mach_verify.segprod.call_roots c.pB W.mf ar3 c.pos c.sp = ok (roots, c.arA) ∧ Grows c.arA W.arF

theorem prim_step (I : Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci)) (ne : NoErr (W.C ci))
    (hc : W.C ci j = some c) {n0 : U32} (hop : c.op = .CallRt .Prim n0) (ha : steps[j]? = some a) :
    ∃ code nr n key xs roots, PrimStep W c a code nr n key xs roots := by
  obtain ⟨hp, op, imm, xs, roots, ws, hr⟩ := hands_barrier hc ne (.inl ⟨.Prim, n0, hop, .inr trivial⟩)
  have e := c.eq
  rw [hr, hop] at e
  obtain ⟨nt, r, hnt, hrow, -, -, -, -, hrun⟩ :=
    BeamcProofs.RouteB.E2.rt_row_call_ok
      (BeamcProofs.RouteB.E2.one_op_callRt_row (sym := .Prim) trivial e).1
  have hnt' : nt = .Prim := by
    unfold abi_names.native_thunk.NativeThunk.from_rt at hnt
    exact (Result.ok_injective hnt).symm
  subst hnt'
  obtain ⟨hres, h2⟩ := prim_row_facts hrow
  obtain ⟨r2, k, hr2, hcount, hk, hcase⟩ := hrun.resolve_right fun h => by rw [hres] at h; cases h.1
  rcases hcase with ⟨hfresh, -⟩ | ⟨-, -, r1, code, key, prow, hr1, hdesc, hprow, hq⟩
  · rw [hres] at hfresh
    cases hfresh
  have R := (I.lp _ _ hc).2
  obtain ⟨-, bar, cases_⟩ := BeamcProofs.SsaSym.Ext.prim_row_ok hprow prow rfl
  obtain ⟨nr, hnr, hcode⟩ : ∃ nr, prow.result = .XRegs nr ∧
      ((code = 18#u32 ∧ nr = 3#u32) ∨ (code = 22#u32 ∧ nr = 0#u32)) := by
    rcases cases_ with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨_, h', .inl ⟨h, rfl⟩⟩
    · exact ⟨_, h', .inr ⟨h, rfl⟩⟩
  obtain ⟨-, fold, xs', ar1, hx, ws0, ar2, ws', ar3, roots', hcc, hxr, hcr, ho⟩ :=
    BeamcProofs.RouteB.E2.prim_query_call_ok hnr hq
  rw [bar] at ho
  simp only [mach_verify.segprod.Op.Step.injEq, opt_verify.seg.StepKind.Barrier.injEq] at ho
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := ho
  obtain ⟨hkd, g, hw⟩ := kind_of_step I hc ha hr (by rw [hp])
  have hat : W.mf.ops.val[c.pos.val]? = some (.CallRt .Prim n0) := c.atOp.trans (congrArg some hop)
  rw [R.ri] at hr1 hr2
  rw [h2] at hr2
  obtain ⟨l, imm, o1, him, o2, hpb⟩ := excFolds_inv fold
  rw [R.ri] at o1
  rw [prop_block_congr R] at hpb
  refine ⟨code, nr, _, imm, xs, roots, ⟨r1, hr1, hdesc⟩, ⟨r2, k, by simpa using hr2, hcount, hk, rfl⟩, hcode,
    ⟨l, _, ⟨hpb, o2, ⟨_, 0#u64, o1, him, fun p hri _ => ?_⟩⟩, o1, him⟩, ⟨ws, hr⟩, hkd,
    ⟨ar1, hx, ((call_clobbers_grows hcc).trans ((xreg_results_grows_x hxr).trans (call_roots_grows hcr))).trans g⟩,
    ⟨ar1, ws0, ar2, ar3, xreg_words_grows hx, hcc, by rw [← hw]; exact hxr, hcr, g⟩⟩
  exact excValue_prim hat hrow (by rw [hri]; exact hr1) hdesc hprow hnr

end Producer

end BeamcProofs.RouteB.Checker.PrimStep
