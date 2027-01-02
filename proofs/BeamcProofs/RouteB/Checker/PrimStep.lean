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
  rcases hmem with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;>
    simp_all

/-- **What a primitive with x-register results signals an exception by** is `0` (for `XRegsTail`, when `branch_only` is
not set). -/
theorem excValue_prim {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {q : Usize}
    {n0 : U32} (hat : mf.ops.val[q.val]? = some (.CallRt .Prim n0))
    {r : BeamcCore.Verify.mach_verify.linear.table.RtEntry} (row : mach_verify.linear.table.rt_row .Prim = ok (some r))
    {r1 : U8} (h1 : p.ri.args.val[1]? = some r1) {code : U32} {key : alloc.vec.Vec U64}
    (desc : mach_verify.segprod.prim_desc_before mf q r1 = ok (some (code, key)))
    {prow : mach_verify.linear.table.AdmittedPrim} (hp : mach_verify.linear.table.prim_row code = ok (some prow))
    (hr : (∃ nr, prow.result = .XRegs nr) ∨
      (prow.result = .XRegsTail ∧
        ∃ r2 raw, p.ri.args.val[2]? = some r2 ∧
          mach_verify.segprod.count_before mf q r2 = ok (some raw) ∧
          raw &&& 4294967296#u64 = 0#u64)) :
    mach_verify.segprod.call_exc_value p mf q 0#u64 = ok true := by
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
  simp only [bind_ok, desc]
  rcases hr with ⟨nr, hr⟩ | ⟨hr, r2, raw, h2, hcb, hand⟩
  · simp [hp, hr, mach_verify.linear.table.prim_fail_sentinel,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq, read_discriminant]
  · have i2 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 2#usize = ok r2 :=
      index_of (by simpa using h2)
    have hpbo : abi_names.PRIM_BRANCH_ONLY = ok 4294967296#u64 := by
      unfold abi_names.PRIM_BRANCH_ONLY
      show UScalar.shiftLeft_IScalar 1#u64 32#i32 = ok 4294967296#u64
      unfold UScalar.shiftLeft_IScalar UScalar.shiftLeft
      have h0 : 0 ≤ (32#i32 : I32).val := by decide
      have h1 : (32#i32 : I32).toNat < UScalarTy.U64.numBits := by decide
      simp only [h0, h1, ite_true]
      rfl
    have hs : mach_verify.linear.table.prim_fail_sentinel { prow with result := .XRegsTail } = ok (some 0#u64) := by
      unfold mach_verify.linear.table.prim_fail_sentinel; rfl
    simp [hp, hr, i2, hcb, hpbo, hand, hs, lift,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq, read_discriminant]
    exact congrArg UScalar.val hand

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
  row : (code = 10#u32 ∧ nr = 1#u32) ∨ (code = 18#u32 ∧ nr = 3#u32) ∨ (code = 22#u32 ∧ nr = 0#u32) ∨
        (code = 24#u32 ∧ nr = 1#u32) ∨ (code = 25#u32 ∧ nr = 1#u32) ∨ (code = 27#u32 ∧ nr = 1#u32)
  check : ∃ l imm, CheckAt W.p0 W.mf c.pos l ∧ W.mf.ops.val[c.pos.val + 1]? = some (.CmpRI W.p0.ri.cret imm) ∧
    ∃ i1, lift (IScalar.cast .I64 imm) = ok i1 ∧ lift (IScalar.hcast .U64 i1) = ok 0#u64
  ans : ∃ ws, c.r = .Ok (.Step (.Barrier 7#u32 key xs roots) ws)
  kind : a.kind = .Barrier 7#u32 key xs roots
  words : ∃ ar1, mach_verify.segprod.xreg_words c.arB n = ok (.Ok xs, ar1) ∧ Grows ar1 W.arF
  writes : ∃ ar1 ws0 ar2 ar3, Grows c.arB ar1 ∧ mach_verify.segprod.call_clobbers c.pB ar1
      (Array.to_slice (Std.Array.empty Std.U32)) = ok (ws0, ar2) ∧
    mach_verify.segprod.xreg_results ar2 ws0 nr = ok (a.writes, ar3) ∧
    mach_verify.segprod.call_roots c.pB W.mf ar3 c.pos c.sp = ok (roots, c.arA) ∧ Grows c.arA W.arF
  branchOnly : code = 11#u32 →
    ∃ r2 k, W.p0.ri.args.val[2]? = some r2 ∧ mach_verify.segprod.count_before W.mf c.pos r2 = ok (some k) ∧
      (((k.val / 2 ^ 32) % 2 = 1 ∧ ∃ ar1 ws0 ar2 ar3, Grows c.arB ar1 ∧
          mach_verify.segprod.call_clobbers c.pB ar1
            (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 W.p0.ri.cret])) = ok (ws0, ar2) ∧
          ∃ nr, n - 1#u32 = ok nr ∧ mach_verify.segprod.xreg_results ar2 ws0 nr = ok (a.writes, ar3) ∧
          mach_verify.segprod.call_roots c.pB W.mf ar3 c.pos c.sp = ok (roots, c.arA) ∧ Grows c.arA W.arF) ∨
       ((k.val / 2 ^ 32) % 2 = 0 ∧ ∃ ar1 ws0 ar2 ar3, Grows c.arB ar1 ∧
          mach_verify.segprod.call_clobbers c.pB ar1
            (Array.to_slice (Std.Array.empty Std.U32)) = ok (ws0, ar2) ∧
          (∃ l imm, CheckAt W.p0 W.mf c.pos l ∧ W.mf.ops.val[c.pos.val + 1]? = some (.CmpRI W.p0.ri.cret imm) ∧
            ∃ i1, lift (IScalar.cast .I64 imm) = ok i1 ∧ lift (IScalar.hcast .U64 i1) = ok 0#u64) ∧
          ∃ nr, n - 1#u32 = ok nr ∧ mach_verify.segprod.xreg_results ar2 ws0 nr = ok (a.writes, ar3) ∧
          mach_verify.segprod.call_roots c.pB W.mf ar3 c.pos c.sp = ok (roots, c.arA) ∧ Grows c.arA W.arF))

/-- `xreg_words` rejects counts above `CTX_X_REG_COUNT`. -/
theorem xreg_words_ok_le {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {n : U32} {xs : alloc.vec.Vec U32}
    (h : mach_verify.segprod.xreg_words ar n = ok (.Ok xs, ar1)) :
    n.val ≤ abi.CTX_X_REG_COUNT.val := by
  unfold mach_verify.segprod.xreg_words at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have ei : i.val = n.val := by
    have h' : UScalar.cast .Usize n = i := by
      first | exact Result.ok_injective hi | (simp only [lift] at hi; exact Result.ok_injective hi)
    rw [← h']
    exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  split at h
  · have e := Result.ok_injective h; simp at e
  · rename_i hle
    have : i.val ≤ abi.CTX_X_REG_COUNT.val := by
      first | exact Nat.le_of_not_lt hle | (simp only [not_lt] at hle; exact hle)
    omega

/-- **The producer's step `a` at a map primitive's call `c`** (`HasMapFields`=8, `MapGetElements`=11,
`MapPutAssoc`=12, `MapPutExact`=13). -/
structure MapPrimStep (W : SegCalls) (c : Call W.mf W.sigs W.atoms) (a : SymStep) (code n : U32)
    (key : alloc.vec.Vec U64) (xs : alloc.vec.Vec U32) (roots : alloc.vec.Vec opt_verify.seg.Loc) : Prop where
  desc : ∃ r1, W.p0.ri.args.val[1]? = some r1 ∧
    mach_verify.segprod.prim_desc_before W.mf c.pos r1 = ok (some (code, key))
  count : ∃ r2 k, W.p0.ri.args.val[2]? = some r2 ∧ mach_verify.segprod.count_before W.mf c.pos r2 = ok (some k) ∧
    (if code = 11#u32 then k.val % 2 ^ 32 = n.val ∧ 2 ≤ n.val ∧ n.val ≤ 65535
     else k.val ≤ 65535 ∧ n = UScalar.cast .U32 k)
  row : code = 8#u32 ∨ code = 11#u32 ∨ code = 12#u32 ∨ code = 13#u32
  ans : ∃ ws, c.r = .Ok (.Step (.Barrier 7#u32 key xs roots) ws)
  kind : a.kind = .Barrier 7#u32 key xs roots
  words : ∃ ar1, mach_verify.segprod.xreg_words c.arB n = ok (.Ok xs, ar1) ∧ Grows ar1 W.arF
  writes : ∃ ar1 ws0 ar2 ar3, Grows c.arB ar1 ∧
    (if code = 8#u32 then
       mach_verify.segprod.call_clobbers c.pB ar1
         (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 W.p0.ri.cret])) = ok (ws0, ar2) ∧
       ws0 = a.writes ∧ ar3 = ar2
     else if code = 11#u32 then
       (mach_verify.segprod.call_clobbers c.pB ar1
         (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 W.p0.ri.cret])) = ok (ws0, ar2) ∨
        (mach_verify.segprod.call_clobbers c.pB ar1
          (Array.to_slice (Std.Array.empty Std.U32)) = ok (ws0, ar2) ∧
         ∃ l imm, CheckAt W.p0 W.mf c.pos l ∧ W.mf.ops.val[c.pos.val + 1]? = some (.CmpRI W.p0.ri.cret imm) ∧
           ∃ i1, lift (IScalar.cast .I64 imm) = ok i1 ∧ lift (IScalar.hcast .U64 i1) = ok 0#u64)) ∧
       ∃ nr, n - 1#u32 = ok nr ∧ mach_verify.segprod.xreg_results ar2 ws0 nr = ok (a.writes, ar3)
     else
       mach_verify.segprod.call_clobbers c.pB ar1
         (Array.to_slice (Std.Array.empty Std.U32)) = ok (ws0, ar2) ∧
       mach_verify.segprod.xreg_results ar2 ws0 1#u32 = ok (a.writes, ar3) ∧
       ∃ l imm, CheckAt W.p0 W.mf c.pos l ∧ W.mf.ops.val[c.pos.val + 1]? = some (.CmpRI W.p0.ri.cret imm) ∧
         ∃ i1, lift (IScalar.cast .I64 imm) = ok i1 ∧ lift (IScalar.hcast .U64 i1) = ok 0#u64) ∧
    mach_verify.segprod.call_roots c.pB W.mf ar3 c.pos c.sp = ok (roots, c.arA) ∧ Grows c.arA W.arF
  branchOnly : code = 11#u32 →
    ∃ r2 k, W.p0.ri.args.val[2]? = some r2 ∧ mach_verify.segprod.count_before W.mf c.pos r2 = ok (some k) ∧
      (((k.val / 2 ^ 32) % 2 = 1 ∧ ∃ ar1 ws0 ar2 ar3, Grows c.arB ar1 ∧
          mach_verify.segprod.call_clobbers c.pB ar1
            (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 W.p0.ri.cret])) = ok (ws0, ar2) ∧
          ∃ nr, n - 1#u32 = ok nr ∧ mach_verify.segprod.xreg_results ar2 ws0 nr = ok (a.writes, ar3) ∧
          mach_verify.segprod.call_roots c.pB W.mf ar3 c.pos c.sp = ok (roots, c.arA) ∧ Grows c.arA W.arF) ∨
       ((k.val / 2 ^ 32) % 2 = 0 ∧ ∃ ar1 ws0 ar2 ar3, Grows c.arB ar1 ∧
          mach_verify.segprod.call_clobbers c.pB ar1
            (Array.to_slice (Std.Array.empty Std.U32)) = ok (ws0, ar2) ∧
          (∃ l imm, CheckAt W.p0 W.mf c.pos l ∧ W.mf.ops.val[c.pos.val + 1]? = some (.CmpRI W.p0.ri.cret imm) ∧
            ∃ i1, lift (IScalar.cast .I64 imm) = ok i1 ∧ lift (IScalar.hcast .U64 i1) = ok 0#u64) ∧
          ∃ nr, n - 1#u32 = ok nr ∧ mach_verify.segprod.xreg_results ar2 ws0 nr = ok (a.writes, ar3) ∧
          mach_verify.segprod.call_roots c.pB W.mf ar3 c.pos c.sp = ok (roots, c.arA) ∧ Grows c.arA W.arF))

theorem prim_step (I : Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci)) (ne : NoErr (W.C ci))
    (hc : W.C ci j = some c) {n0 : U32} (hop : c.op = .CallRt .Prim n0) (ha : steps[j]? = some a)
    (nf : ∀ r1 key, c.pB.ri.args.val[1]? = some r1 →
      mach_verify.segprod.prim_desc_before W.mf c.pos r1 = ok (some (2#u32, key)) → False)
    (nn : ∀ r1 key, c.pB.ri.args.val[1]? = some r1 →
      mach_verify.segprod.prim_desc_before W.mf c.pos r1 = ok (some (49#u32, key)) → False) :
    (∃ code nr n key xs roots, PrimStep W c a code nr n key xs roots) ∨
    (∃ code n key xs roots, MapPrimStep W c a code n key xs roots) := by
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
  obtain ⟨r2, k, hr2, hcount, hcase⟩ := hrun.resolve_right fun h => by rw [hres] at h; cases h.1
  rcases hcase with ⟨hfresh, -⟩ | ⟨-, -, r1, code, key, prow, i3, i4, i5, n_masked, hr1, hdesc, hprow, hi3, hi4, hi5, hnm, hnm_le, hq⟩
  · rw [hres] at hfresh
    cases hfresh
  have R := (I.lp _ _ hc).2
  obtain ⟨-, bar, cases_⟩ := BeamcProofs.SsaSym.Ext.prim_row_ok hprow prow rfl
  have hi3_eq : i3 = 4294967296#u64 := by
    have hs : (1#u64 <<< (32#i32 : Std.I32)) = ok 4294967296#u64 := by
      rw [BeamcProofs.ushl_lit _ 32 _ (by decide) (by decide)]; rfl
    unfold abi_names.PRIM_BRANCH_ONLY at hi3
    exact Result.ok_injective (hi3.symm.trans hs)
  have hmask_of_false (hbo : (i4 != 0#u64) = false) : n_masked = k := by
    have h0 : k &&& i3 = 0#u64 := by rw [← hi4]; simpa using hbo
    rw [hnm, hi5, hi3_eq]
    rw [hi3_eq] at h0
    apply UScalar.eq_of_val_eq
    have h0v : (k.bv &&& (4294967296#64 : BitVec 64)) = 0#64 := congrArg UScalar.bv h0
    change (k.bv &&& ~~~(4294967296#64 : BitVec 64)).toNat = k.bv.toNat
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro jb
    have h0j := congrArg (fun x => x.getLsbD jb) h0v
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero] at h0j ⊢
    by_cases hb : (4294967296#64 : BitVec 64).getLsbD jb = true
    · simp only [hb, Bool.and_true] at h0j
      simp [hb, h0j]
    · simp [Bool.eq_false_iff.mpr hb]
      exact fun hj _ => hj
  have hn_cast_val : (UScalar.cast .U32 n_masked).val = n_masked.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    exact lt_of_le_of_lt hnm_le (by decide)
  rcases cases_ with ⟨hc2, hqp, hbo_row⟩ | ⟨hc8, hqp, hbo_row⟩ | ⟨hc10, hnr, hbo_row⟩ |
    ⟨hc11, htp, hbo_row⟩ | ⟨hc12, hnr, hbo_row⟩ | ⟨hc13, hnr, hbo_row⟩ |
    ⟨hc18, hnr, hbo_row⟩ | ⟨hc22, hnr, hbo_row⟩ | ⟨hc24, hnr, hbo_row⟩ |
    ⟨hc25, hnr, hbo_row⟩ | ⟨hc26, _, _⟩ | ⟨hc27, hnr, hbo_row⟩ | ⟨hc49, hqp, hbo_row⟩
  · -- `Query`: `IsFunctionArity` (2) is ruled out by `nf`
    subst hc2
    exact (nf r1 key hr1 hdesc).elim
  · -- `Query`: `HasMapFields` (8)
    obtain ⟨-, hbo, -, -, args', ar1, hx, ws', ar2, roots', hcc, hcr, ho⟩ :=
      BeamcProofs.RouteB.E2.prim_query_call_query_ok hqp hq
    have hnm_k := hmask_of_false hbo
    rw [hnm_k] at hnm_le hx
    rw [bar] at ho
    simp only [mach_verify.segprod.Op.Step.injEq, opt_verify.seg.StepKind.Barrier.injEq] at ho
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := ho
    obtain ⟨hkd, g, hw⟩ := kind_of_step I hc ha hr (by rw [hp])
    rw [R.ri] at hr1 hr2 hcc
    rw [h2] at hr2
    exact .inr ⟨code, _, _, xs, roots, ⟨r1, hr1, hdesc⟩,
      ⟨r2, k, by simpa using hr2, hcount, by rw [hc8]; simp [hnm_le]⟩, .inl hc8, ⟨ws, hr⟩, hkd,
      ⟨ar1, hx, ((call_clobbers_grows hcc).trans (call_roots_grows hcr)).trans g⟩,
      ⟨ar1, a.writes, ar2, ar2, xreg_words_grows hx, by rw [hc8]; simp only [↓reduceIte]; exact ⟨by rw [← hw]; exact hcc, trivial, trivial⟩, hcr, g⟩,
      fun h => by rw [hc8] at h; cases h⟩
  · -- `UpdateRecord` (10)
    obtain ⟨-, hbo_imp, fold, xs', ar1, hx, ws0, ar2, ws', ar3, roots', hcc, hxr, hcr, ho⟩ :=
      BeamcProofs.RouteB.E2.prim_query_call_ok hnr hq
    have hbo : (i4 != 0#u64) = false := by
      cases hb : (i4 != 0#u64) with | false => rfl | true => have := hbo_imp hb; rw [hbo_row] at this; cases this
    rw [hbo] at fold hcc; simp only [Bool.false_eq_true, if_false] at hcc
    have hnm_k := hmask_of_false hbo
    rw [hnm_k] at hnm_le hx
    rw [bar] at ho
    simp only [mach_verify.segprod.Op.Step.injEq, opt_verify.seg.StepKind.Barrier.injEq] at ho
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := ho
    obtain ⟨hkd, g, hw⟩ := kind_of_step I hc ha hr (by rw [hp])
    have hat : W.mf.ops.val[c.pos.val]? = some (.CallRt .Prim n0) := c.atOp.trans (congrArg some hop)
    rw [R.ri] at hr1 hr2
    rw [h2] at hr2
    obtain ⟨l, imm, o1, him, o2, hpb⟩ := excFolds_inv (fold rfl)
    rw [R.ri] at o1
    rw [prop_block_congr R] at hpb
    exact .inl ⟨code, 1#u32, _, _, xs, roots, ⟨r1, hr1, hdesc⟩, ⟨r2, k, by simpa using hr2, hcount, hnm_le, rfl⟩,
      .inl ⟨hc10, rfl⟩,
      ⟨l, _, ⟨hpb, o2, ⟨_, 0#u64, o1, him, fun p hri _ =>
        excValue_prim hat hrow (by rw [hri]; exact hr1) hdesc hprow (.inl ⟨1#u32, hnr⟩)⟩⟩, o1, him⟩,
      ⟨ws, hr⟩, hkd,
      ⟨ar1, hx, ((call_clobbers_grows hcc).trans ((xreg_results_grows_x hxr).trans (call_roots_grows hcr))).trans g⟩,
      ⟨ar1, ws0, ar2, ar3, xreg_words_grows hx, hcc, by rw [← hw]; exact hxr, hcr, g⟩,
      fun h => absurd (h.symm.trans hc10) (by decide)⟩
  · -- `XRegsTail`: `MapGetElements` (11)
    have hbit_eq : (k.val / 2 ^ 32) % 2 = if (i4 != 0#u64) then 1 else 0 := by
      have hi4v : i4.bv = k.bv &&& (4294967296#64 : BitVec 64) := by rw [hi4, hi3_eq]; rfl
      have hmask : (4294967296#64 : BitVec 64).toNat = 2 ^ 32 := by decide
      have hv : i4.val = k.val &&& 2 ^ 32 := by
        show i4.bv.toNat = k.bv.toNat &&& 2 ^ 32
        rw [hi4v, BitVec.toNat_and, hmask]
      have hand_eq : k.val &&& 2 ^ 32 = (k.val / 2 ^ 32) % 2 * 2 ^ 32 := by
        rw [Nat.and_two_pow]
        have : Nat.testBit k.val 32 = decide ((k.val / 2 ^ 32) % 2 = 1) := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
        rw [this]
        have hm : (k.val / 2 ^ 32) % 2 = 0 ∨ (k.val / 2 ^ 32) % 2 = 1 := by omega
        rcases hm with h0 | h1
        · rw [h0]; norm_num
        · rw [h1]; norm_num
      rw [hand_eq] at hv
      have hm : (k.val / 2 ^ 32) % 2 = 0 ∨ (k.val / 2 ^ 32) % 2 = 1 := by omega
      rcases hm with h0 | h1
      · have hzero : i4 = 0#u64 := UScalar.eq_of_val_eq (by rw [hv, h0]; simp)
        rw [h0, hzero]; decide
      · have hne : i4 ≠ 0#u64 := fun he => by
          have := congrArg UScalar.val he
          rw [hv, h1] at this; simp at this
        rw [h1, if_pos (by simp [hne])]
    have hmod_eq : k.val % 2 ^ 32 = n_masked.val := by
      have hbt : ∀ j, j < 32 → n_masked.val.testBit j = k.val.testBit j := by
        intro j hj
        have hbv := congrArg (fun x : BitVec 64 => x.getLsbD j) (show n_masked.bv = k.bv &&& ~~~(4294967296#64 : BitVec 64) by rw [hnm, hi5, hi3_eq]; rfl)
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not] at hbv
        have h32 : (4294967296#64 : BitVec 64).getLsbD j = false := by
          change (2 ^ 32 : Nat).testBit j = false
          rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
        rw [h32] at hbv
        simp only [Bool.not_false, Bool.and_true, show decide (j < 64) = true from decide_eq_true (by omega)] at hbv
        exact hbv
      have hhi : ∀ j, 32 ≤ j → (k.val % 2 ^ 32).testBit j = false := by
        intro j hj; rw [Nat.testBit_mod_two_pow]; simp [show ¬(j < 32) by omega]
      have hhi_nm : ∀ j, 32 ≤ j → n_masked.val.testBit j = false := by
        intro j hj
        exact Nat.testBit_lt_two_pow (lt_of_le_of_lt hnm_le (by
          have : 65535 < 2 ^ 32 := by decide
          have : 2 ^ 32 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
          omega))
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases hj : j < 32
      · rw [Nat.testBit_mod_two_pow]; simp only [hj, decide_true, Bool.true_and]; exact (hbt j hj).symm
      · rw [hhi j (by omega), hhi_nm j (by omega)]
    obtain ⟨-, hnge, -, hfold, nr, hnrsub, args', ar1, hx, ws0, ar2, ws', ar3, roots', hcc, hxr, hcr, ho⟩ :=
      BeamcProofs.RouteB.E2.prim_query_call_tail_ok htp hq
    rw [bar] at ho
    simp only [mach_verify.segprod.Op.Step.injEq, opt_verify.seg.StepKind.Barrier.injEq] at ho
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := ho
    obtain ⟨hkd, g, hw⟩ := kind_of_step I hc ha hr (by rw [hp])
    rw [R.ri] at hr1 hr2
    rw [h2] at hr2
    cases hbo : (i4 != 0#u64) with
    | true =>
      rw [hbo] at hcc hbit_eq
      simp only [if_true] at hcc hbit_eq
      rw [R.ri] at hcc
      exact .inr ⟨code, _, _, xs, roots, ⟨r1, hr1, hdesc⟩,
        ⟨r2, k, by simpa using hr2, hcount, by rw [hc11]; simp only [↓reduceIte]; exact ⟨by rw [hn_cast_val, hmod_eq], hnge, by omega⟩⟩,
        .inr (.inl hc11), ⟨ws, hr⟩, hkd,
        ⟨ar1, hx, ((call_clobbers_grows hcc).trans ((xreg_results_grows_x hxr).trans (call_roots_grows hcr))).trans g⟩,
        ⟨ar1, ws0, ar2, ar3, xreg_words_grows hx, by
          rw [hc11]; simp only [show (11#u32 = 8#u32) = False by decide, ↓reduceIte]
          exact ⟨.inl hcc, nr, hnrsub, by rw [← hw]; exact hxr⟩, hcr, g⟩,
        fun _ => ⟨r2, k, by simpa using hr2, hcount,
          .inl ⟨hbit_eq, ar1, ws0, ar2, ar3, xreg_words_grows hx, hcc, nr, hnrsub, by rw [← hw]; exact hxr, hcr, g⟩⟩⟩
    | false =>
      rw [hbo] at hcc hbit_eq
      simp only [Bool.false_eq_true, if_false] at hcc hbit_eq
      have hat : W.mf.ops.val[c.pos.val]? = some (.CallRt .Prim n0) := c.atOp.trans (congrArg some hop)
      obtain ⟨l, imm, o1, him, o2, hpb⟩ := excFolds_inv (hfold hbo)
      rw [R.ri] at o1
      rw [prop_block_congr R] at hpb
      have hand0 : k &&& 4294967296#u64 = 0#u64 := by
        have : i4 = 0#u64 := by simpa using hbo
        rw [← hi3_eq, ← hi4, this]
      exact .inr ⟨code, _, _, xs, roots, ⟨r1, hr1, hdesc⟩,
        ⟨r2, k, by simpa using hr2, hcount, by rw [hc11]; simp only [↓reduceIte]; exact ⟨by rw [hn_cast_val, hmod_eq], hnge, by omega⟩⟩,
        .inr (.inl hc11), ⟨ws, hr⟩, hkd,
        ⟨ar1, hx, ((call_clobbers_grows hcc).trans ((xreg_results_grows_x hxr).trans (call_roots_grows hcr))).trans g⟩,
        ⟨ar1, ws0, ar2, ar3, xreg_words_grows hx, by
          rw [hc11]; simp only [show (11#u32 = 8#u32) = False by decide, ↓reduceIte]
          refine ⟨.inr ⟨hcc, l, _,
            ⟨hpb, o2, ⟨_, 0#u64, o1, him, fun p hri _ =>
              excValue_prim hat hrow (by rw [hri]; exact hr1) hdesc hprow
                (.inr ⟨htp, r2, k, by rw [hri]; simpa using hr2, hcount, hand0⟩)⟩⟩, o1, him⟩,
            nr, hnrsub, by rw [← hw]; exact hxr⟩, hcr, g⟩,
        fun _ => ⟨r2, k, by simpa using hr2, hcount,
          .inr ⟨hbit_eq, ar1, ws0, ar2, ar3, xreg_words_grows hx, hcc,
            ⟨l, _, ⟨hpb, o2, ⟨_, 0#u64, o1, him, fun p hri _ =>
              excValue_prim hat hrow (by rw [hri]; exact hr1) hdesc hprow
                (.inr ⟨htp, r2, k, by rw [hri]; simpa using hr2, hcount, hand0⟩)⟩⟩, o1, him⟩,
            nr, hnrsub, by rw [← hw]; exact hxr, hcr, g⟩⟩⟩
  · -- `MapPutAssoc` (12)
    obtain ⟨-, hbo_imp, fold, args', ar1, hx, ws0, ar2, ws', ar3, roots', hcc, hxr, hcr, ho⟩ :=
      BeamcProofs.RouteB.E2.prim_query_call_ok hnr hq
    have hbo : (i4 != 0#u64) = false := by
      cases hb : (i4 != 0#u64) with | false => rfl | true => have := hbo_imp hb; rw [hbo_row] at this; cases this
    rw [hbo] at fold hcc; simp only [Bool.false_eq_true, if_false] at hcc
    have hnm_k := hmask_of_false hbo
    rw [hnm_k] at hnm_le hx
    rw [bar] at ho
    simp only [mach_verify.segprod.Op.Step.injEq, opt_verify.seg.StepKind.Barrier.injEq] at ho
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := ho
    obtain ⟨hkd, g, hw⟩ := kind_of_step I hc ha hr (by rw [hp])
    have hat : W.mf.ops.val[c.pos.val]? = some (.CallRt .Prim n0) := c.atOp.trans (congrArg some hop)
    rw [R.ri] at hr1 hr2
    rw [h2] at hr2
    obtain ⟨l, imm, o1, him, o2, hpb⟩ := excFolds_inv (fold rfl)
    rw [R.ri] at o1
    rw [prop_block_congr R] at hpb
    exact .inr ⟨code, _, _, xs, roots, ⟨r1, hr1, hdesc⟩,
      ⟨r2, k, by simpa using hr2, hcount, by rw [hc12]; simp [hnm_le]⟩,
      .inr (.inr (.inl hc12)), ⟨ws, hr⟩, hkd,
      ⟨ar1, hx, ((call_clobbers_grows hcc).trans ((xreg_results_grows_x hxr).trans (call_roots_grows hcr))).trans g⟩,
      ⟨ar1, ws0, ar2, ar3, xreg_words_grows hx, by
        rw [hc12]; simp only [show (12#u32 = 8#u32) = False by decide, show (12#u32 = 11#u32) = False by decide,
          ↓reduceIte]
        refine ⟨hcc, by rw [← hw]; exact hxr, l, _,
          ⟨hpb, o2, ⟨_, 0#u64, o1, him, fun p hri _ =>
            excValue_prim hat hrow (by rw [hri]; exact hr1) hdesc hprow (.inl ⟨1#u32, hnr⟩)⟩⟩, o1, him⟩,
        hcr, g⟩,
      fun h => absurd (h.symm.trans hc12) (by decide)⟩
  · -- `MapPutExact` (13)
    obtain ⟨-, hbo_imp, fold, args', ar1, hx, ws0, ar2, ws', ar3, roots', hcc, hxr, hcr, ho⟩ :=
      BeamcProofs.RouteB.E2.prim_query_call_ok hnr hq
    have hbo : (i4 != 0#u64) = false := by
      cases hb : (i4 != 0#u64) with | false => rfl | true => have := hbo_imp hb; rw [hbo_row] at this; cases this
    rw [hbo] at fold hcc; simp only [Bool.false_eq_true, if_false] at hcc
    have hnm_k := hmask_of_false hbo
    rw [hnm_k] at hnm_le hx
    rw [bar] at ho
    simp only [mach_verify.segprod.Op.Step.injEq, opt_verify.seg.StepKind.Barrier.injEq] at ho
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := ho
    obtain ⟨hkd, g, hw⟩ := kind_of_step I hc ha hr (by rw [hp])
    have hat : W.mf.ops.val[c.pos.val]? = some (.CallRt .Prim n0) := c.atOp.trans (congrArg some hop)
    rw [R.ri] at hr1 hr2
    rw [h2] at hr2
    obtain ⟨l, imm, o1, him, o2, hpb⟩ := excFolds_inv (fold rfl)
    rw [R.ri] at o1
    rw [prop_block_congr R] at hpb
    exact .inr ⟨code, _, _, xs, roots, ⟨r1, hr1, hdesc⟩,
      ⟨r2, k, by simpa using hr2, hcount, by rw [hc13]; simp [hnm_le]⟩,
      .inr (.inr (.inr hc13)), ⟨ws, hr⟩, hkd,
      ⟨ar1, hx, ((call_clobbers_grows hcc).trans ((xreg_results_grows_x hxr).trans (call_roots_grows hcr))).trans g⟩,
      ⟨ar1, ws0, ar2, ar3, xreg_words_grows hx, by
        rw [hc13]; simp only [show (13#u32 = 8#u32) = False by decide, show (13#u32 = 11#u32) = False by decide,
          ↓reduceIte]
        refine ⟨hcc, by rw [← hw]; exact hxr, l, _,
          ⟨hpb, o2, ⟨_, 0#u64, o1, him, fun p hri _ =>
            excValue_prim hat hrow (by rw [hri]; exact hr1) hdesc hprow (.inl ⟨1#u32, hnr⟩)⟩⟩, o1, him⟩,
        hcr, g⟩,
      fun h => absurd (h.symm.trans hc13) (by decide)⟩
  · -- `GetException` (18)
    obtain ⟨-, hbo_imp, fold, xs', ar1, hx, ws0, ar2, ws', ar3, roots', hcc, hxr, hcr, ho⟩ :=
      BeamcProofs.RouteB.E2.prim_query_call_ok hnr hq
    have hbo : (i4 != 0#u64) = false := by
      cases hb : (i4 != 0#u64) with | false => rfl | true => have := hbo_imp hb; rw [hbo_row] at this; cases this
    rw [hbo] at fold hcc; simp only [Bool.false_eq_true, if_false] at hcc
    have hnm_k := hmask_of_false hbo
    rw [hnm_k] at hnm_le hx
    rw [bar] at ho
    simp only [mach_verify.segprod.Op.Step.injEq, opt_verify.seg.StepKind.Barrier.injEq] at ho
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := ho
    obtain ⟨hkd, g, hw⟩ := kind_of_step I hc ha hr (by rw [hp])
    have hat : W.mf.ops.val[c.pos.val]? = some (.CallRt .Prim n0) := c.atOp.trans (congrArg some hop)
    rw [R.ri] at hr1 hr2
    rw [h2] at hr2
    obtain ⟨l, imm, o1, him, o2, hpb⟩ := excFolds_inv (fold rfl)
    rw [R.ri] at o1
    rw [prop_block_congr R] at hpb
    exact .inl ⟨code, 3#u32, _, _, xs, roots, ⟨r1, hr1, hdesc⟩, ⟨r2, k, by simpa using hr2, hcount, hnm_le, rfl⟩,
      .inr (.inl ⟨hc18, rfl⟩),
      ⟨l, _, ⟨hpb, o2, ⟨_, 0#u64, o1, him, fun p hri _ =>
        excValue_prim hat hrow (by rw [hri]; exact hr1) hdesc hprow (.inl ⟨3#u32, hnr⟩)⟩⟩, o1, him⟩,
      ⟨ws, hr⟩, hkd,
      ⟨ar1, hx, ((call_clobbers_grows hcc).trans ((xreg_results_grows_x hxr).trans (call_roots_grows hcr))).trans g⟩,
      ⟨ar1, ws0, ar2, ar3, xreg_words_grows hx, hcc, by rw [← hw]; exact hxr, hcr, g⟩,
      fun h => absurd (h.symm.trans hc18) (by decide)⟩
  · -- `ReRaise` (22)
    obtain ⟨-, hbo_imp, fold, xs', ar1, hx, ws0, ar2, ws', ar3, roots', hcc, hxr, hcr, ho⟩ :=
      BeamcProofs.RouteB.E2.prim_query_call_ok hnr hq
    have hbo : (i4 != 0#u64) = false := by
      cases hb : (i4 != 0#u64) with | false => rfl | true => have := hbo_imp hb; rw [hbo_row] at this; cases this
    rw [hbo] at fold hcc; simp only [Bool.false_eq_true, if_false] at hcc
    have hnm_k := hmask_of_false hbo
    rw [hnm_k] at hnm_le hx
    rw [bar] at ho
    simp only [mach_verify.segprod.Op.Step.injEq, opt_verify.seg.StepKind.Barrier.injEq] at ho
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := ho
    obtain ⟨hkd, g, hw⟩ := kind_of_step I hc ha hr (by rw [hp])
    have hat : W.mf.ops.val[c.pos.val]? = some (.CallRt .Prim n0) := c.atOp.trans (congrArg some hop)
    rw [R.ri] at hr1 hr2
    rw [h2] at hr2
    obtain ⟨l, imm, o1, him, o2, hpb⟩ := excFolds_inv (fold rfl)
    rw [R.ri] at o1
    rw [prop_block_congr R] at hpb
    exact .inl ⟨code, 0#u32, _, _, xs, roots, ⟨r1, hr1, hdesc⟩, ⟨r2, k, by simpa using hr2, hcount, hnm_le, rfl⟩,
      .inr (.inr (.inl ⟨hc22, rfl⟩)),
      ⟨l, _, ⟨hpb, o2, ⟨_, 0#u64, o1, him, fun p hri _ =>
        excValue_prim hat hrow (by rw [hri]; exact hr1) hdesc hprow (.inl ⟨0#u32, hnr⟩)⟩⟩, o1, him⟩,
      ⟨ws, hr⟩, hkd,
      ⟨ar1, hx, ((call_clobbers_grows hcc).trans ((xreg_results_grows_x hxr).trans (call_roots_grows hcr))).trans g⟩,
      ⟨ar1, ws0, ar2, ar3, xreg_words_grows hx, hcc, by rw [← hw]; exact hxr, hcr, g⟩,
      fun h => absurd (h.symm.trans hc22) (by decide)⟩
  · -- `FloatFromTerm` (24)
    obtain ⟨-, hbo_imp, fold, xs', ar1, hx, ws0, ar2, ws', ar3, roots', hcc, hxr, hcr, ho⟩ :=
      BeamcProofs.RouteB.E2.prim_query_call_ok hnr hq
    have hbo : (i4 != 0#u64) = false := by
      cases hb : (i4 != 0#u64) with | false => rfl | true => have := hbo_imp hb; rw [hbo_row] at this; cases this
    rw [hbo] at fold hcc; simp only [Bool.false_eq_true, if_false] at hcc
    have hnm_k := hmask_of_false hbo
    rw [hnm_k] at hnm_le hx
    rw [bar] at ho
    simp only [mach_verify.segprod.Op.Step.injEq, opt_verify.seg.StepKind.Barrier.injEq] at ho
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := ho
    obtain ⟨hkd, g, hw⟩ := kind_of_step I hc ha hr (by rw [hp])
    have hat : W.mf.ops.val[c.pos.val]? = some (.CallRt .Prim n0) := c.atOp.trans (congrArg some hop)
    rw [R.ri] at hr1 hr2
    rw [h2] at hr2
    obtain ⟨l, imm, o1, him, o2, hpb⟩ := excFolds_inv (fold rfl)
    rw [R.ri] at o1
    rw [prop_block_congr R] at hpb
    exact .inl ⟨code, 1#u32, _, _, xs, roots, ⟨r1, hr1, hdesc⟩, ⟨r2, k, by simpa using hr2, hcount, hnm_le, rfl⟩,
      .inr (.inr (.inr (.inl ⟨hc24, rfl⟩))),
      ⟨l, _, ⟨hpb, o2, ⟨_, 0#u64, o1, him, fun p hri _ =>
        excValue_prim hat hrow (by rw [hri]; exact hr1) hdesc hprow (.inl ⟨1#u32, hnr⟩)⟩⟩, o1, him⟩,
      ⟨ws, hr⟩, hkd,
      ⟨ar1, hx, ((call_clobbers_grows hcc).trans ((xreg_results_grows_x hxr).trans (call_roots_grows hcr))).trans g⟩,
      ⟨ar1, ws0, ar2, ar3, xreg_words_grows hx, hcc, by rw [← hw]; exact hxr, hcr, g⟩,
      fun h => absurd (h.symm.trans hc24) (by decide)⟩
  · -- `FloatUnbox` (25)
    obtain ⟨-, hbo_imp, fold, xs', ar1, hx, ws0, ar2, ws', ar3, roots', hcc, hxr, hcr, ho⟩ :=
      BeamcProofs.RouteB.E2.prim_query_call_ok hnr hq
    have hbo : (i4 != 0#u64) = false := by
      cases hb : (i4 != 0#u64) with | false => rfl | true => have := hbo_imp hb; rw [hbo_row] at this; cases this
    rw [hbo] at fold hcc; simp only [Bool.false_eq_true, if_false] at hcc
    have hnm_k := hmask_of_false hbo
    rw [hnm_k] at hnm_le hx
    rw [bar] at ho
    simp only [mach_verify.segprod.Op.Step.injEq, opt_verify.seg.StepKind.Barrier.injEq] at ho
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := ho
    obtain ⟨hkd, g, hw⟩ := kind_of_step I hc ha hr (by rw [hp])
    have hat : W.mf.ops.val[c.pos.val]? = some (.CallRt .Prim n0) := c.atOp.trans (congrArg some hop)
    rw [R.ri] at hr1 hr2
    rw [h2] at hr2
    obtain ⟨l, imm, o1, him, o2, hpb⟩ := excFolds_inv (fold rfl)
    rw [R.ri] at o1
    rw [prop_block_congr R] at hpb
    exact .inl ⟨code, 1#u32, _, _, xs, roots, ⟨r1, hr1, hdesc⟩, ⟨r2, k, by simpa using hr2, hcount, hnm_le, rfl⟩,
      .inr (.inr (.inr (.inr (.inl ⟨hc25, rfl⟩)))),
      ⟨l, _, ⟨hpb, o2, ⟨_, 0#u64, o1, him, fun p hri _ =>
        excValue_prim hat hrow (by rw [hri]; exact hr1) hdesc hprow (.inl ⟨1#u32, hnr⟩)⟩⟩, o1, him⟩,
      ⟨ws, hr⟩, hkd,
      ⟨ar1, hx, ((call_clobbers_grows hcc).trans ((xreg_results_grows_x hxr).trans (call_roots_grows hcr))).trans g⟩,
      ⟨ar1, ws0, ar2, ar3, xreg_words_grows hx, hcc, by rw [← hw]; exact hxr, hcr, g⟩,
      fun h => absurd (h.symm.trans hc25) (by decide)⟩
  · -- `FloatBox` (26): not in `ADMITTED_PRIMS`
    subst hc26
    exfalso
    have hp := hprow
    have step_i (i j : Std.Usize) (hij : i.val + 1 = j.val) : (i + 1#usize) = ok j := by
      have sp := UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac)
      obtain ⟨z, hz, hzv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp sp
      have eq : z = j := UScalar.eq_of_val_eq (by rw [hzv]; exact hij)
      rwa [eq] at hz
    have h0 := step_i 0#usize 1#usize rfl
    have h1 := step_i 1#usize 2#usize rfl
    have h2 := step_i 2#usize 3#usize rfl
    have h3 := step_i 3#usize 4#usize rfl
    have h4 := step_i 4#usize 5#usize rfl
    have h5 := step_i 5#usize 6#usize rfl
    have h6 := step_i 6#usize 7#usize rfl
    have h7 := step_i 7#usize 8#usize rfl
    have h8 := step_i 8#usize 9#usize rfl
    have h9 := step_i 9#usize 10#usize rfl
    have h10 := step_i 10#usize 11#usize rfl
    have h11 := step_i 11#usize 12#usize rfl
    have prim_row_26 :
        mach_verify.linear.table.prim_row 26#u32 = ok none := by
      unfold mach_verify.linear.table.prim_row mach_verify.linear.table.prim_row_loop
      repeat (rw [loop.eq_1]; simp [mach_verify.linear.table.prim_row_loop.body,
        mach_verify.linear.table.admitted_prim_at, mach_verify.linear.table.ADMITTED_PRIMS,
        mach_verify.linear.table.BAR_PRIM, Array.index_usize, Array.make,
        lift, bind_ok, global_simps, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11])
    rw [prim_row_26] at hp; cases Result.ok_injective hp
  · -- `FloatArith` (27)
    obtain ⟨-, hbo_imp, fold, xs', ar1, hx, ws0, ar2, ws', ar3, roots', hcc, hxr, hcr, ho⟩ :=
      BeamcProofs.RouteB.E2.prim_query_call_ok hnr hq
    have hbo : (i4 != 0#u64) = false := by
      cases hb : (i4 != 0#u64) with | false => rfl | true => have := hbo_imp hb; rw [hbo_row] at this; cases this
    rw [hbo] at fold hcc; simp only [Bool.false_eq_true, if_false] at hcc
    have hnm_k := hmask_of_false hbo
    rw [hnm_k] at hnm_le hx
    rw [bar] at ho
    simp only [mach_verify.segprod.Op.Step.injEq, opt_verify.seg.StepKind.Barrier.injEq] at ho
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := ho
    obtain ⟨hkd, g, hw⟩ := kind_of_step I hc ha hr (by rw [hp])
    have hat : W.mf.ops.val[c.pos.val]? = some (.CallRt .Prim n0) := c.atOp.trans (congrArg some hop)
    rw [R.ri] at hr1 hr2
    rw [h2] at hr2
    obtain ⟨l, imm, o1, him, o2, hpb⟩ := excFolds_inv (fold rfl)
    rw [R.ri] at o1
    rw [prop_block_congr R] at hpb
    exact .inl ⟨code, 1#u32, _, _, xs, roots, ⟨r1, hr1, hdesc⟩, ⟨r2, k, by simpa using hr2, hcount, hnm_le, rfl⟩,
      .inr (.inr (.inr (.inr (.inr ⟨hc27, rfl⟩)))),
      ⟨l, _, ⟨hpb, o2, ⟨_, 0#u64, o1, him, fun p hri _ =>
        excValue_prim hat hrow (by rw [hri]; exact hr1) hdesc hprow (.inl ⟨1#u32, hnr⟩)⟩⟩, o1, him⟩,
      ⟨ws, hr⟩, hkd,
      ⟨ar1, hx, ((call_clobbers_grows hcc).trans ((xreg_results_grows_x hxr).trans (call_roots_grows hcr))).trans g⟩,
      ⟨ar1, ws0, ar2, ar3, xreg_words_grows hx, hcc, by rw [← hw]; exact hxr, hcr, g⟩,
      fun h => absurd (h.symm.trans hc27) (by decide)⟩
  · -- `Query`: `NifStart` (49) is ruled out by `nn`
    subst hc49
    exact (nn r1 key hr1 hdesc).elim

/-- **The producer's step `a` at an `IsFunctionArity` primitive's call (`code = 2`, `PrimResult::Query`)**. -/
structure PrimQueryStep (W : SegCalls) (c : Call W.mf W.sigs W.atoms) (a : SymStep) (n : U32)
    (key : alloc.vec.Vec U64) (xs : alloc.vec.Vec U32) (roots : alloc.vec.Vec opt_verify.seg.Loc) : Prop where
  desc : ∃ r1, W.p0.ri.args.val[1]? = some r1 ∧
    mach_verify.segprod.prim_desc_before W.mf c.pos r1 = ok (some (2#u32, key))
  count : ∃ r2 k, W.p0.ri.args.val[2]? = some r2 ∧ mach_verify.segprod.count_before W.mf c.pos r2 = ok (some k) ∧
    k.val ≤ 65535 ∧ n = UScalar.cast .U32 k
  two : n = 2#u32
  ans : ∃ ws, c.r = .Ok (.Step (.Barrier 7#u32 key xs roots) ws)
  kind : a.kind = .Barrier 7#u32 key xs roots
  words : ∃ ar1, mach_verify.segprod.xreg_words c.arB n = ok (.Ok xs, ar1) ∧ Grows ar1 W.arF
  writes : ∃ ar1 ar2, Grows c.arB ar1 ∧ mach_verify.segprod.call_clobbers c.pB ar1
      (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 c.pB.ri.cret])) = ok (a.writes, ar2) ∧
    mach_verify.segprod.call_roots c.pB W.mf ar2 c.pos c.sp = ok (roots, c.arA) ∧ Grows c.arA W.arF

theorem prim_query_step (I : Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci)) (ne : NoErr (W.C ci))
    (hc : W.C ci j = some c) {n0 : U32} (hop : c.op = .CallRt .Prim n0) (ha : steps[j]? = some a)
    {r1 : U8} {key : alloc.vec.Vec U64} (hr1 : c.pB.ri.args.val[1]? = some r1)
    (hdesc : mach_verify.segprod.prim_desc_before W.mf c.pos r1 = ok (some (2#u32, key))) :
    ∃ n xs roots, PrimQueryStep W c a n key xs roots := by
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
  obtain ⟨r2, k, hr2, hcount, hcase⟩ := hrun.resolve_right fun h => by rw [hres] at h; cases h.1
  rcases hcase with ⟨hfresh, -⟩ | ⟨-, -, r1', code', key', prow, i3, i4, i5, nm, hr1', hdesc', hprow, hi3, rfl, rfl, rfl, hk, hq⟩
  · rw [hres] at hfresh; cases hfresh
  rw [hr1] at hr1'
  cases Option.some.inj hr1'
  rw [hdesc] at hdesc'
  have ep := Result.ok_injective hdesc'
  cases ep
  obtain ⟨hpc', bar, cases_⟩ := BeamcProofs.SsaSym.Ext.prim_row_ok hprow prow rfl
  have ⟨hqres, hcode2⟩ : prow.result = .Query ∧ prow.code = 2#u32 := by
    rcases cases_ with ⟨hc2, hqres, -⟩ | ⟨hc8, -⟩ | ⟨hc10, -⟩ | ⟨hc11, -⟩ | ⟨hc12, -⟩ | ⟨hc13, -⟩ | ⟨hc18, -⟩ | ⟨hc22, -⟩ | ⟨hc24, -⟩ | ⟨hc25, -⟩ | ⟨hc26, -⟩ | ⟨hc27, -⟩ | ⟨hc49, -⟩
    · exact ⟨hqres, hpc'.trans hc2⟩
    · exact absurd hc8 (by decide)
    · exact absurd hc10 (by decide)
    · exact absurd hc11 (by decide)
    · exact absurd hc12 (by decide)
    · exact absurd hc13 (by decide)
    · exact absurd hc18 (by decide)
    · exact absurd hc22 (by decide)
    · exact absurd hc24 (by decide)
    · exact absurd hc25 (by decide)
    · exact absurd hc26 (by decide)
    · exact absurd hc27 (by decide)
    · exact absurd hc49 (by decide)
  obtain ⟨-, hbo, hn2, -, xs', ar1, hx, ws', ar2, roots', hcc, hcr, ho⟩ :=
    BeamcProofs.RouteB.E2.prim_query_call_query_ok hqres hq
  have hn2 := hn2 hcode2
  have hmask : k &&& ~~~i3 = k := by
    have hbo' : (k &&& i3 != 0#u64) = false := hbo
    have h0 : k &&& i3 = 0#u64 := by simpa using hbo'
    have hs : (1#u64 <<< (32#i32 : Std.I32)) = ok 4294967296#u64 := by
      rw [BeamcProofs.ushl_lit _ 32 _ (by decide) (by decide)]; rfl
    have hi : i3 = 4294967296#u64 := by
      unfold abi_names.PRIM_BRANCH_ONLY at hi3
      exact Result.ok_injective (hi3.symm.trans hs)
    subst hi
    apply UScalar.eq_of_val_eq
    have h0v : (k.bv &&& (4294967296#64 : BitVec 64)) = 0#64 := congrArg UScalar.bv h0
    change (k.bv &&& ~~~(4294967296#64 : BitVec 64)).toNat = k.bv.toNat
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro jj
    have h0j := congrArg (fun x => x.getLsbD jj) h0v
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero] at h0j ⊢
    by_cases hb : (4294967296#64 : BitVec 64).getLsbD jj = true
    · simp only [hb, Bool.and_true] at h0j; simp [hb, h0j]
    · simp [Bool.eq_false_iff.mpr hb]; exact fun hj _ => hj
  rw [hmask] at hk hx hn2
  rw [bar] at ho
  simp only [mach_verify.segprod.Op.Step.injEq, opt_verify.seg.StepKind.Barrier.injEq] at ho
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := ho
  obtain ⟨hkd, g, hw⟩ := kind_of_step I hc ha hr (by rw [hp])
  have R := (I.lp _ _ hc).2
  rw [R.ri] at hr1 hr2
  rw [h2] at hr2
  refine ⟨_, _, _, ⟨r1, hr1, hdesc⟩, ⟨r2, k, by simpa using hr2, hcount, hk, rfl⟩, hn2, ⟨ws, hr⟩, hkd,
    ⟨ar1, hx, ((call_clobbers_grows hcc).trans (call_roots_grows hcr)).trans g⟩,
    ⟨ar1, ar2, xreg_words_grows hx, by rw [← hw]; exact hcc, hcr, g⟩⟩

/-- **The producer's step `a` at a `NifStart` primitive's call (`code = 49`, `PrimResult::Query`)**. -/
structure PrimNifQueryStep (W : SegCalls) (c : Call W.mf W.sigs W.atoms) (a : SymStep) (n : U32)
    (key : alloc.vec.Vec U64) (xs : alloc.vec.Vec U32) (roots : alloc.vec.Vec opt_verify.seg.Loc) : Prop where
  desc : ∃ r1, W.p0.ri.args.val[1]? = some r1 ∧
    mach_verify.segprod.prim_desc_before W.mf c.pos r1 = ok (some (49#u32, key))
  count : ∃ r2 k, W.p0.ri.args.val[2]? = some r2 ∧ mach_verify.segprod.count_before W.mf c.pos r2 = ok (some k) ∧
    k.val ≤ 65535 ∧ n = UScalar.cast .U32 k
  three : n = 3#u32
  ans : ∃ ws, c.r = .Ok (.Step (.Barrier 7#u32 key xs roots) ws)
  kind : a.kind = .Barrier 7#u32 key xs roots
  words : ∃ ar1, mach_verify.segprod.xreg_words c.arB n = ok (.Ok xs, ar1) ∧ Grows ar1 W.arF
  writes : ∃ ar1 ar2, Grows c.arB ar1 ∧ mach_verify.segprod.call_clobbers c.pB ar1
      (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 c.pB.ri.cret])) = ok (a.writes, ar2) ∧
    mach_verify.segprod.call_roots c.pB W.mf ar2 c.pos c.sp = ok (roots, c.arA) ∧ Grows c.arA W.arF

theorem prim_nif_query_step (I : Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci)) (ne : NoErr (W.C ci))
    (hc : W.C ci j = some c) {n0 : U32} (hop : c.op = .CallRt .Prim n0) (ha : steps[j]? = some a)
    {r1 : U8} {key : alloc.vec.Vec U64} (hr1 : c.pB.ri.args.val[1]? = some r1)
    (hdesc : mach_verify.segprod.prim_desc_before W.mf c.pos r1 = ok (some (49#u32, key))) :
    ∃ n xs roots, PrimNifQueryStep W c a n key xs roots := by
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
  obtain ⟨r2, k, hr2, hcount, hcase⟩ := hrun.resolve_right fun h => by rw [hres] at h; cases h.1
  rcases hcase with ⟨hfresh, -⟩ | ⟨-, -, r1', code', key', prow, i3, i4, i5, nm, hr1', hdesc', hprow, hi3, rfl, rfl, rfl, hk, hq⟩
  · rw [hres] at hfresh; cases hfresh
  rw [hr1] at hr1'
  cases Option.some.inj hr1'
  rw [hdesc] at hdesc'
  have ep := Result.ok_injective hdesc'
  cases ep
  obtain ⟨hcode_eq, bar, cases_⟩ := BeamcProofs.SsaSym.Ext.prim_row_ok hprow prow rfl
  have ⟨hqres, hcode49⟩ : prow.result = .Query ∧ prow.code = 49#u32 := by
    rcases cases_ with ⟨hc2, -⟩ | ⟨hc8, -⟩ | ⟨hc10, -⟩ | ⟨hc11, -⟩ | ⟨hc12, -⟩ | ⟨hc13, -⟩ | ⟨hc18, -⟩ | ⟨hc22, -⟩ | ⟨hc24, -⟩ | ⟨hc25, -⟩ | ⟨hc26, -⟩ | ⟨hc27, -⟩ | ⟨hc49, hqres, -⟩
    · exact absurd hc2 (by decide)
    · exact absurd hc8 (by decide)
    · exact absurd hc10 (by decide)
    · exact absurd hc11 (by decide)
    · exact absurd hc12 (by decide)
    · exact absurd hc13 (by decide)
    · exact absurd hc18 (by decide)
    · exact absurd hc22 (by decide)
    · exact absurd hc24 (by decide)
    · exact absurd hc25 (by decide)
    · exact absurd hc26 (by decide)
    · exact absurd hc27 (by decide)
    · exact ⟨hqres, hcode_eq.trans hc49⟩
  obtain ⟨-, hbo, -, hn3, xs', ar1, hx, ws', ar2, roots', hcc, hcr, ho⟩ :=
    BeamcProofs.RouteB.E2.prim_query_call_query_ok hqres hq
  have hn3 := hn3 hcode49
  have hmask : k &&& ~~~i3 = k := by
    have hbo' : (k &&& i3 != 0#u64) = false := hbo
    have h0 : k &&& i3 = 0#u64 := by simpa using hbo'
    have hs : (1#u64 <<< (32#i32 : Std.I32)) = ok 4294967296#u64 := by
      rw [BeamcProofs.ushl_lit _ 32 _ (by decide) (by decide)]; rfl
    have hi : i3 = 4294967296#u64 := by
      unfold abi_names.PRIM_BRANCH_ONLY at hi3
      exact Result.ok_injective (hi3.symm.trans hs)
    subst hi
    apply UScalar.eq_of_val_eq
    have h0v : (k.bv &&& (4294967296#64 : BitVec 64)) = 0#64 := congrArg UScalar.bv h0
    change (k.bv &&& ~~~(4294967296#64 : BitVec 64)).toNat = k.bv.toNat
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro jj
    have h0j := congrArg (fun x => x.getLsbD jj) h0v
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero] at h0j ⊢
    by_cases hb : (4294967296#64 : BitVec 64).getLsbD jj = true
    · simp only [hb, Bool.and_true] at h0j; simp [hb, h0j]
    · simp [Bool.eq_false_iff.mpr hb]; exact fun hj _ => hj
  rw [hmask] at hk hx hn3
  rw [bar] at ho
  simp only [mach_verify.segprod.Op.Step.injEq, opt_verify.seg.StepKind.Barrier.injEq] at ho
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := ho
  obtain ⟨hkd, g, hw⟩ := kind_of_step I hc ha hr (by rw [hp])
  have R := (I.lp _ _ hc).2
  rw [R.ri] at hr1 hr2
  rw [h2] at hr2
  refine ⟨_, _, _, ⟨r1, hr1, hdesc⟩, ⟨r2, k, by simpa using hr2, hcount, hk, rfl⟩, hn3, ⟨ws, hr⟩, hkd,
    ⟨ar1, hx, ((call_clobbers_grows hcc).trans (call_roots_grows hcr)).trans g⟩,
    ⟨ar1, ar2, xreg_words_grows hx, by rw [← hw]; exact hcc, hcr, g⟩⟩

end Producer

/-! ## The source's row of the barrier -/

section Key
open BeamcProofs.CertCheck.SubstMemo (vec_push_ok)

/-- The other barriers' codes are not a primitive's. -/
theorem key_ne_prim : certcheck_mach.path_check.B_CALL_DIRECT ≠ 7#u32 ∧
    certcheck_mach.path_check.B_CALL_BIF ≠ 7#u32 ∧
    certcheck_mach.path_check.B_CALL_APPLY ≠ 7#u32 ∧
    certcheck_mach.path_check.B_SEND ≠ 7#u32 ∧
    certcheck_mach.path_check.B_CALL_FUN ≠ 7#u32 ∧
    certcheck_mach.path_check.B_MAKE_FUN ≠ 7#u32 ∧
    certcheck_mach.path_check.B_ADD ≠ 7#u32 ∧
    certcheck_mach.path_check.B_SUB ≠ 7#u32 := by
  unfold certcheck_mach.path_check.B_CALL_DIRECT certcheck_mach.path_check.B_CALL_BIF
    certcheck_mach.path_check.B_CALL_APPLY certcheck_mach.path_check.B_SEND certcheck_mach.path_check.B_CALL_FUN
    certcheck_mach.path_check.B_MAKE_FUN certcheck_mach.path_check.B_ADD certcheck_mach.path_check.B_SUB
  decide

/-- **A primitive's key starts with its code.** -/
theorem prim_key_head {op : BeamcCore.Opt.ssa.PrimOp} {code : U32} {key : alloc.vec.Vec U64}
    (h : encode.prim_key op = ok (code, key)) : key.val[0]? = some (UScalar.cast .U64 code) := by
  unfold encode.prim_key at h
  obtain ⟨⟨c, payload⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨k0, hk0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨k1, hk1, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Prod.mk.inj (Result.ok_injective h)
  rw [← e.1, ← e.2, Result.ok_injective hi]
  unfold encode.prim_key_loop at hk1
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x : alloc.vec.Vec U64 × Usize => x.1.val[0]? = some i)
    (fun y : alloc.vec.Vec U64 => y.val[0]? = some i) ?_ ?_ (k0, 0#usize) k1 ?_ hk1
  · rintro ⟨k, q⟩ x' inv step
    dsimp only at inv step
    unfold encode.prim_key_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k', hk', step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := ControlFlow.cont.inj (Result.ok_injective step)
      subst e
      show k'.val[0]? = some i
      rw [vec_push_ok hk', List.getElem?_append_left (List.getElem?_eq_some_iff.mp inv).1]
      exact inv
    · cases Result.ok_injective step
  · rintro ⟨k, q⟩ y inv step
    dsimp only at inv step
    unfold encode.prim_key_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · have e := ControlFlow.done.inj (Result.ok_injective step)
      subst e
      exact inv
  · show k0.val[0]? = some i
    rw [vec_push_ok hk0]
    simp

set_option maxHeartbeats 1000000 in
/-- **The row whose key is a primitive's** is one of the seven admitted primitives with its row's
result count; the key is `encode.prim_key`'s and the operands are the row's. -/
theorem key_prim {ins : BeamcCore.Opt.ssa.SsaInstr}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.barrier_key ins = ok (some key)) (hop : key.1 = 7#u32) :
    ∃ ds op args fl code, ins = .Prim ds op args fl ∧ key.2.2 = args ∧ encode.prim_key op = ok (code, key.2.1) ∧
      (fl = none ∨ (op = .MapGetElements ∧ ∃ h, fl = some h)) ∧
      ((op = .IsFunctionArity ∧ ds.val.length = 1) ∨
        (op = .HasMapFields ∧ ds.val.length = 1) ∨
        ((∃ sz idxs ip, op = .UpdateRecord sz idxs ip) ∧ ds.val.length = 1) ∨
        (op = .MapGetElements ∧ 2 ≤ args.val.length ∧ ds.val.length = args.val.length - 1) ∨
        (op = .MapPutAssoc ∧ ds.val.length = 1) ∨
        (op = .MapPutExact ∧ ds.val.length = 1) ∨
        (op = .GetException ∧ ds.val.length = 3) ∨
        (op = .ReRaise ∧ ds.val.length = 0) ∨
        (op = .FloatFromTerm ∧ ds.val.length = 1) ∨
        (op = .FloatUnbox ∧ ds.val.length = 1) ∨
        (op = .FloatBox ∧ ds.val.length = 1) ∨
        ((∃ fop, fop ≠ .Sqrt ∧ op = .FloatArith fop) ∧ ds.val.length = 1) ∨
        (op = .NifStart ∧ ds.val.length = 1)) := by
  unfold certcheck_mach.path_check.barrier_key at h
  cases ins
  case Prim ds op args fl =>
    dsimp only at h
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    swap
    · exact absurd (Result.ok_injective h) (by simp)
    rename_i hbt
    rw [hbt] at hb
    have hfl : fl = none ∨ (op = .MapGetElements ∧ ∃ e, fl = some e) := by
      cases fl with
      | none => exact .inl rfl
      | some e =>
        cases op with
        | MapGetElements => exact .inr ⟨rfl, e, rfl⟩
        | _ =>
          cases (BeamcProofs.SsaSym.Ext.prim_defs_ok_spec hb).1 (by simp [core.option.Option.is_some])
    obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
    cases o1 with
    | none => exact absurd (Result.ok_injective h) (by simp)
    | some imm =>
      obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
      rw [BeamcProofs.SsaSym.Ext.clone_valid] at hv
      obtain rfl := Result.ok_injective hv
      have e := Option.some.inj (Result.ok_injective h)
      subst e
      unfold certcheck_mach.path_check.prim_query_key at ho1
      obtain ⟨⟨code, k⟩, hk, ho1⟩ := (bind_eq_ok _ _ _).mp ho1
      try dsimp only at ho1
      obtain ⟨r, -, ho1⟩ := (bind_eq_ok _ _ _).mp ho1
      cases r with
      | none => exact absurd (Result.ok_injective ho1) (by simp)
      | some _ =>
        obtain rfl : k = imm := Option.some.inj (Result.ok_injective ho1)
        have d := BeamcProofs.SsaSym.Ext.prim_defs_ok_spec hb
        simp only [BeamcProofs.Ssa.deref_val] at d
        exact ⟨ds, op, _, fl, code, rfl, rfl, hk, hfl, d.2⟩
  all_goals exfalso
  all_goals try exact absurd (Result.ok_injective h) (by simp)
  all_goals
    iterate 6 (try (rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h))
    have e := Option.some.inj (Result.ok_injective h)
    subst e
    first
      | exact absurd hop key_ne_prim.1
      | exact absurd hop key_ne_prim.2.1
      | exact absurd hop key_ne_prim.2.2.1
      | exact absurd hop key_ne_prim.2.2.2.1
      | exact absurd hop key_ne_prim.2.2.2.2.1
      | exact absurd hop key_ne_prim.2.2.2.2.2.1
      | exact absurd hop key_ne_prim.2.2.2.2.2.2.1
      | exact absurd hop key_ne_prim.2.2.2.2.2.2.2
      | exact absurd hop (by simp [certcheck_mach.path_check.B_MUL])

end Key

end BeamcProofs.RouteB.Checker.PrimStep
