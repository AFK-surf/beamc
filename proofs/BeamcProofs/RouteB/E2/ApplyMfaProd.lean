import BeamcProofs.RouteB.E2.Apply
import BeamcProofs.RouteB.E2.LookBack

/-!
# E2-APPLYMFA-RESTATE, the producer half: what the resolver's barrier says

T8's non-tail packed-MFA resolver (`segprod` T8, `CallFunc ApplyMfaPacked` not followed by a
`TailMfa`): a `Barrier` step out of `one_op` is

* `B_CALL_BIF [m, f]` on the `xreg_words` of the first `n` x registers;
* `(m, f, n)` the decoding (`MfaDecode`) of the constant `k` that `const_before` found for
  `ri.args[1]`, so (`const_before_sound`, LOOKBACK-WRITERS) a `MovRI args[1] k` at some `j < pos`
  with no op in between that `may_write args[1]`: by `machStep_keeps`, `args[1]` holds `k` at the
  resolver on every straight-line run from `j`;
* the call shape `resolver; CmpRI cret, 0; Jcc Eq; CallInd cret` (`resolver_call_at`), not a
  `TailMfa` (`tail_mfa_at`), and an admitted builtin target (`f0_builtin` of the atoms `m`, `f`
  and arity `n`): the model's builtin branch of `RowSem.applyMfa`;
* its writes are `call_clobbers` with the one return register `ri.rets[0]`.

With `ApplyMfaRun.lean` (the machine half: the resolver row is the call's only event, and
`CmpRI` / untaken `Jcc` / `callXret` land at the op after the `CallInd` emitting nothing), the
four ops are the barrier's one call.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.E2

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)

variable {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
  {sigs : Slice (Std.U32 × Std.U32)} {atoms : Slice String} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
  {pos : Std.Usize} {sp : Std.I64} {start : Std.Usize} {on_path : alloc.vec.Vec Std.U32}
  {first prev : Std.U32} {sub : alloc.vec.Vec mach_verify.segprod.Task}
  {p' : mach_verify.segprod.Prod}
  {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {sp' : Std.I64} {on' : alloc.vec.Vec Std.U32}
  {first' prev' : Std.U32} {sub' : alloc.vec.Vec mach_verify.segprod.Task}

theorem from_residual_not_ok {α E F : Type} {inst : core.convert.From F E}
    {residual : core.result.Result Never E} {x : α}
    (run : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α inst
      residual = ok (.Ok x)) : False := by
  obtain ⟨e, he⟩ := residual_err run
  cases he

theorem lift_eq {α} {x y : α} (h : lift x = ok y) : x = y := by
  first | exact Result.ok_injective h | (simp only [lift] at h; exact Result.ok_injective h)

set_option hygiene false in
/-- A `from_residual` result is an `Err`, never the step `h` claims. -/
local macro "res_close" : tactic => `(tactic| (
  obtain ⟨_, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  rw [e.1] at hr
  exact from_residual_not_ok hr))

set_option hygiene false in
/-- The common end of a `TailMfa` arm: the return of `cret`, `Done` (or a residual `Err`). -/
local macro "arm_tail" : tactic => `(tactic| (
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨_, hcf3, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf3 with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · try dsimp only at h
    obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    have e := Result.ok_injective h
    simp at e
  · try dsimp only at h
    res_close))

-- The heartbeats: the excluded `TailMfa` branch has one arm per `MachOp` after the barrier, each
-- closed by the same case split.
set_option maxHeartbeats 3000000 in
/-- **T8, the non-tail packed-MFA resolver's barrier.** -/
theorem one_op_applyMfaPacked_barrier {func k0 op : Std.U32} {imm : alloc.vec.Vec Std.U64}
    {args : alloc.vec.Vec Std.U32} {roots : alloc.vec.Vec opt_verify.seg.Loc} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (hf : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok func)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallFunc func k0) pos sp start on_path
      first prev sub = ok (.Ok (.Step (.Barrier op imm args roots) ws), p', ar', sp', on', first',
        prev', sub')) :
    ∃ a1 k m f n, p.ri.args.val[1]? = some a1 ∧
      mach_verify.segprod.const_before mf pos a1 = ok (some k) ∧
      (∃ j, j < pos.val ∧ mf.ops.val[j]? = some (.MovRI a1 k) ∧ NoWriter mf a1 (j + 1) pos.val) ∧
      MfaDecode k m f n ∧
      p' = { p with resolved := some (m, f, n), resolver_pos := pos } ∧ sp' = sp ∧
      mach_verify.segprod.tail_mfa_at p' mf pos = ok false ∧
      mach_verify.segprod.resolver_call_at p' mf pos = ok true ∧
      (∃ sm sf dm df,
        Slice.index_usize atoms (UScalar.cast .Usize m) = ok sm ∧
        Slice.index_usize atoms (UScalar.cast .Usize f) = ok sf ∧
        alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sm = ok dm ∧
        alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sf = ok df ∧
        mach_verify.linear.table.f0_builtin dm df (UScalar.cast .Usize n) = ok true) ∧
      (∃ ar1 r0 ar2 rs, mach_verify.segprod.xreg_words ar n = ok (.Ok args, ar1) ∧ p.ri.rets.val[0]? = some r0 ∧
        rs.val = [UScalar.cast .U32 r0] ∧ mach_verify.segprod.call_clobbers p' ar1 rs = ok (ws, ar2)) ∧
      op = mach_verify.segprod.B_CALL_BIF ∧
      imm.val = [UScalar.cast .U64 m, UScalar.cast .U64 f] := by
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  obtain ⟨t1, ht1, h⟩ := (bind_eq_ok _ _ _).mp h
  have v1 := u32_max_sub (by unfold mach_verify.segprod.THUNK_CALL_BIF_DIRECT at ht1; exact ht1)
  have v0 := u32_max_sub (by unfold mach_verify.segprod.THUNK_APPLY_MFA_PACKED at hf; exact hf)
  split at h
  · rename_i e
    exfalso
    have := congrArg UScalar.val e
    try simp at v1 v0
    scalar_tac
  obtain ⟨t2, ht2, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hf] at ht2
  cases Result.ok_injective ht2
  split at h
  swap
  · rename_i hne
    exact absurd rfl hne
  obtain ⟨a1, ha1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ok1, hk, h⟩ := (bind_eq_ok _ _ _).mp h
  cases ok1 with
  | none =>
    have e := Result.ok_injective h
    simp at e
  | some k =>
  try dsimp only at h
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨m, hm, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨f, hfm, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i6, hi6, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i7, hi7, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  have dec : MfaDecode k m f n := by
    refine ⟨i4, i6, hi4, hi6, ?_, ?_, ?_⟩
    · rw [lift_eq hi3]; exact (lift_eq hm).symm
    · rw [lift_eq hi5]; exact (lift_eq hfm).symm
    · rw [lift_eq hi7]; exact (lift_eq hn).symm
  split at h
  · -- `TailMfa`: its only `Ok` is `Done`, never a step.
    exfalso
    clear dec hb hk ha1
    obtain ⟨⟨r, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
    rcases branch_cases hcf with ⟨val, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
    swap
    · try dsimp only at h
      res_close
    try dsimp only at h
    obtain ⟨i8, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨r0, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨s, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ws1, ar2⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨roots1, ar3⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨i9, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i10, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨r1, p1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
    rcases branch_cases hcf1 with ⟨val1, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
    swap
    · try dsimp only at h
      res_close
    try dsimp only at h
    obtain ⟨⟨p2, first1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨i11, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨mo, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases mo <;> try dsimp only at h
    case FrameExit frame =>
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      obtain ⟨_, hcf2, h⟩ := (bind_eq_ok _ _ _).mp h
      rcases branch_cases hcf2 with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · try dsimp only at h
        obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
        try dsimp only at h
        arm_tail
      · try dsimp only at h
        res_close
    all_goals arm_tail
  rename_i hnt
  have hb' : b = false := by simpa using hnt
  subst hb'
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · have e := Result.ok_injective h
    simp at e
  rename_i hb1t
  obtain ⟨i8, hi8, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  split at h
  · have e := Result.ok_injective h
    simp at e
  obtain ⟨i10, hi10, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  split at h
  · have e := Result.ok_injective h
    simp at e
  obtain ⟨i12, hi12, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨sm, hsm, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨dm, hdm, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i13, hi13, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨sf, hsf, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨df, hdf, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i14, hi14, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · have e := Result.ok_injective h
    simp at e
  rename_i hb2t
  obtain ⟨⟨r, ar1⟩, hx, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨val, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  swap
  · try dsimp only at h
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := residual_err hr1
    have e := Result.ok_injective h
    simp at e
  try dsimp only at h
  obtain ⟨i15, hi15, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r0, hr0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨s4, hs4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ws1, ar2⟩, hws, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨⟨roots1, ar3⟩, hroots, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨i16, hi16, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i17, hi17, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq,
    opt_verify.seg.StepKind.Barrier.injEq, and_assoc] at e
  obtain ⟨eop, eimm, eargs, -, ews, ep, -, esp, -⟩ := e
  subst eargs ews ep esp
  have e12 := lift_eq hi12
  have e13 := lift_eq hi13
  have e14 := lift_eq hi14
  have e16 := lift_eq hi16
  have e17 := lift_eq hi17
  have er := lift_eq hr0
  have es := lift_eq hs4
  subst e12 e13 e14 e16 e17
  refine ⟨a1, k, m, f, n, vidx_some ha1, hk, const_before_sound hk, dec, rfl, rfl, hb,
    (by rw [hb1t] at hb1; exact hb1), ⟨sm, sf, dm, df, hsm, hsf, hdm, hdf, (by rw [hb2t] at hb2; exact hb2)⟩,
    ⟨ar1, i15, ar2, s4, hx, vidx_some hi15, (by rw [← es, ← er]; rfl), hws⟩, eop.symm, ?_⟩
  rw [← eimm]
  exact two_val hv

end BeamcProofs.RouteB.E2
