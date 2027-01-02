import BeamcProofs.RouteB.E2.Apply
import BeamcProofs.RouteB.E2.Barrier
import BeamcProofs.RouteB.E2.LookBack
import BeamcProofs.CertCheck.GcOpening
import BeamcProofs.CertCheck.TailSteps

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
open BeamcProofs.CertCheck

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

/-- An admitted target is a row of `f0_builtin` at the names of its atoms. -/
theorem admitted_builtin_ok {m f n : Std.U32}
    (h : mach_verify.segprod.admitted_builtin atoms m f n = ok true) :
    ∃ sm sf dm df,
      Slice.index_usize atoms (UScalar.cast .Usize m) = ok sm ∧
      Slice.index_usize atoms (UScalar.cast .Usize f) = ok sf ∧
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sm = ok dm ∧
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sf = ok df ∧
      mach_verify.linear.table.f0_builtin dm df (UScalar.cast .Usize n) = ok true := by
  unfold mach_verify.segprod.admitted_builtin at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  split at h
  · exact absurd (Result.ok_injective h) (by simp)
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  split at h
  · exact absurd (Result.ok_injective h) (by simp)
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨sm, hsm, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨dm, hdm, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨sf, hsf, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨df, hdf, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i6, hi6, h⟩ := (bind_eq_ok _ _ _).mp h
  have e4 := lift_eq hi4
  have e5 := lift_eq hi5
  have e6 := lift_eq hi6
  subst e4 e5 e6
  exact ⟨sm, sf, dm, df, hsm, hsf, hdm, hdf, h⟩

/-- The op at `pos` leaves the function's own frame, at the offset `FrameEnter` set. -/
theorem own_frame_exit_ok {i : Std.Usize}
    (h : mach_verify.segprod.own_frame_exit mf i sp = ok true) :
    mf.ops.val[i.val]? = some (.FrameExit mf.frame_size) ∧ sp.val = -(mf.frame_size.val : Int) := by
  unfold mach_verify.segprod.own_frame_exit at h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  cases mo <;> try exact absurd (Result.ok_injective h) (by simp)
  rename_i fr
  try dsimp only at h
  split at h
  swap
  · exact absurd (Result.ok_injective h) (by simp)
  rename_i hfr
  subst hfr
  obtain ⟨j, hj, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨j1, hj1, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := lift_eq hj
  subst e
  have hv : (UScalar.hcast .I64 mf.frame_size).val = (mf.frame_size.val : Int) :=
    BeamcProofs.CertCheck.GcOpening.hcast_val mf.frame_size (by scalar_tac)
  obtain ⟨z, hz, hzv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (IScalar.neg_step (UScalar.hcast .I64 mf.frame_size) (by rw [hv]; scalar_tac))
  have ez : z = j1 := Result.ok_injective (hz.symm.trans hj1)
  subst ez
  have hs : sp = z := by simpa using Result.ok_injective h
  exact ⟨vidx_some hmo, by rw [hs, hzv, hv]⟩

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

/-- **`packed_export_call`** returns either an error or a `B_CALL_APPLY` barrier with `imm = [1]` iff
`resolver_tramp_at`, leaving `p` unchanged and clobbering only `rets[0]`. -/
theorem packed_export_call_step {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize} {s : Std.I64} {atoms : Slice String}
    {m f n op : Std.U32} {imm : alloc.vec.Vec Std.U64} {args : alloc.vec.Vec Std.U32}
    {roots : alloc.vec.Vec opt_verify.seg.Loc} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.packed_export_call p mf ar pos s atoms m f n =
      ok (.Ok (.Step (.Barrier op imm args roots) ws), p', ar')) :
    p' = p ∧ op = mach_verify.segprod.B_CALL_APPLY ∧
      (∃ tramp : Bool, mach_verify.segprod.resolver_tramp_at p mf pos = ok tramp ∧
        imm.val = if tramp then [1#u64] else []) ∧
      m.val < atoms.val.length ∧ f.val < atoms.val.length ∧
      ∃ r0 ar1 rs ar2, p.ri.rets.val[0]? = some r0 ∧ rs.val = [UScalar.cast .U32 r0] ∧
        mach_verify.segprod.call_clobbers p ar1 rs = ok (ws, ar2) := by
  unfold mach_verify.segprod.packed_export_call at h
  obtain ⟨im, him, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hm : im ≥ atoms.len
  · rw [if_pos hm] at h; have e := Result.ok_injective h; simp at e
  rw [if_neg hm] at h
  obtain ⟨ifun, hifun, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hf : ifun ≥ atoms.len
  · rw [if_pos hf] at h; have e := Result.ok_injective h; simp at e
  rw [if_neg hf] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ba, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases ha : ba = true
  · rw [if_pos ha] at h; have e := Result.ok_injective h; simp at e
  rw [if_neg ha] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o_arg, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases harg : core.option.Option.is_some o_arg = true
  · rw [if_pos harg] at h; have e := Result.ok_injective h; simp at e
  rw [if_neg harg] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hb : b = true
  swap
  · rw [if_neg hb] at h; have e := Result.ok_injective h; simp at e
  rw [if_pos hb] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨val, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  swap
  · obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := residual_err hr1
    have e := Result.ok_injective h; simp at e
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i11, hi11, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r0, hr0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨s1, hs1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ws1, ar4⟩, hws, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨roots1, ar5⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b3, hb3, h⟩ := (bind_eq_ok _ _ _).mp h
  have htr : ∃ tramp : Bool, mach_verify.segprod.resolver_tramp_at p mf pos = ok tramp ∧
      imm.val = (if tramp then [1#u64] else []) ∧ op = mach_verify.segprod.B_CALL_APPLY ∧
      ws = ws1 ∧ p' = p := by
    cases b3 with
    | true =>
      rw [if_pos rfl] at h
      obtain ⟨imm1, himm1, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq,
        opt_verify.seg.StepKind.Barrier.injEq, and_assoc] at e
      obtain ⟨eop, eimm, -, -, ews, ep, -⟩ := e
      have himm1_v : imm1.val = [1#u64] := by
        unfold mach_verify.segprod.one at himm1
        simpa [alloc.vec.Vec.new] using BeamcProofs.CertCheck.SubstMemo.vec_push_ok himm1
      exact ⟨true, hb3, by rw [← eimm, himm1_v]; rfl, eop.symm, ews.symm, ep.symm⟩
    | false =>
      rw [if_neg (by decide)] at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq,
        opt_verify.seg.StepKind.Barrier.injEq, and_assoc] at e
      obtain ⟨eop, eimm, -, -, ews, ep, -⟩ := e
      exact ⟨false, hb3, by rw [← eimm]; rfl, eop.symm, ews.symm, ep.symm⟩
  obtain ⟨tramp, htramp, himm_eq, eop, ews, ep⟩ := htr
  subst ews ep
  have er := lift_eq hr0
  have es := lift_eq hs1
  have em := lift_eq him
  have ef := lift_eq hifun
  refine ⟨rfl, eop, ⟨tramp, htramp, himm_eq⟩, ?_, ?_, i11, ar1, s1, ar4, vidx_some hi11,
    by rw [← es, ← er]; rfl, hws⟩
  · have : im.val < atoms.val.length := by
      simp only [ge_iff_le, not_le] at hm
      exact hm
    rw [← em] at this; simpa using this
  · have : ifun.val < atoms.val.length := by
      simp only [ge_iff_le, not_le] at hf
      exact hf
    rw [← ef] at this; simpa using this

/-- **`packed_export_call`** never returns `Done`. -/
theorem packed_export_call_not_done {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize} {s : Std.I64} {atoms : Slice String}
    {m f n : Std.U32}
    (h : mach_verify.segprod.packed_export_call p mf ar pos s atoms m f n =
      ok (.Ok .Done, p', ar')) : False := by
  unfold mach_verify.segprod.packed_export_call at h
  obtain ⟨im, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hm : im ≥ atoms.len
  · rw [if_pos hm] at h; have e := Result.ok_injective h; simp at e
  rw [if_neg hm] at h
  obtain ⟨ifun, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hf : ifun ≥ atoms.len
  · rw [if_pos hf] at h; have e := Result.ok_injective h; simp at e
  rw [if_neg hf] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ba, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases ha : ba = true
  · rw [if_pos ha] at h; have e := Result.ok_injective h; simp at e
  rw [if_neg ha] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o_arg, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases harg : core.option.Option.is_some o_arg = true
  · rw [if_pos harg] at h; have e := Result.ok_injective h; simp at e
  rw [if_neg harg] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hb : b = true
  swap
  · rw [if_neg hb] at h; have e := Result.ok_injective h; simp at e
  rw [if_pos hb] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨val, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  swap
  · obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := residual_err hr1
    have e := Result.ok_injective h; simp at e
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b3, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hb3 : b3 = true
  · rw [if_pos hb3] at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp at e
  · rw [if_neg hb3] at h
    have e := Result.ok_injective h; simp at e

set_option hygiene false in
/-- Close a `B_CALL_BIF` or `B_TAIL_APPLY` tail-resolver arm that ends in `Done` or residual `Err` (never `Step`). -/
local macro "packed_tail_not_step" : tactic => `(tactic| (
  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨_, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  swap
  · try dsimp only at h
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := residual_err hr1
    have e := Result.ok_injective h; simp at e
  try dsimp only at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨_, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf1 with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  swap
  · try dsimp only at h
    obtain ⟨r2, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := residual_err hr2
    have e := Result.ok_injective h; simp at e
  try dsimp only at h
  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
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
        have e := Result.ok_injective h; simp at e
      · try dsimp only at h
        obtain ⟨r4, hr4, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨c', rfl⟩ := residual_err hr4
        have e := Result.ok_injective h; simp at e
    · try dsimp only at h
      obtain ⟨r3, hr3, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨c', rfl⟩ := residual_err hr3
      have e := Result.ok_injective h; simp at e
  all_goals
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
      have e := Result.ok_injective h; simp at e
    · try dsimp only at h
      obtain ⟨r3, hr3, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨c', rfl⟩ := residual_err hr3
      have e := Result.ok_injective h; simp at e))

set_option hygiene false in
/-- Unpack a successful `B_CALL_BIF` or `B_TAIL_APPLY` tail-resolver arm ending in `Done`. -/
local macro "packed_tail_done" hbar:term : tactic => `(tactic| (
  obtain ⟨⟨r, ar3⟩, hx, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨args, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  swap
  · exfalso
    try dsimp only at h
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := residual_err hr1
    have e := Result.ok_injective h; simp at e
  try dsimp only at h
  obtain ⟨i10, hi10, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i11, hi11, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨imm, himm, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r1, p1⟩, hp1, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf1 with ⟨b, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  swap
  · exfalso
    try dsimp only at h
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := residual_err hr1
    have e := Result.ok_injective h; simp at e
  try dsimp only at h
  obtain ⟨⟨p2, first1⟩, hl1, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  cases (vidx_some hmo).symm.trans hop |> Option.some.inj
  try dsimp only at h
  obtain ⟨i12, hi12, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨wx, ar4⟩, hwx, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨⟨r2, p3⟩, hp3, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨cf2, hcf2, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf2 with ⟨x, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  swap
  · exfalso
    try dsimp only at h
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := residual_err hr1
    have e := Result.ok_injective h; simp at e
  try dsimp only at h
  obtain ⟨⟨p4, first2⟩, hl2, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨nd, hnd, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨v, ar5⟩, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨vs, hvs, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r3, p5⟩, hp5, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨cf3, hcf3, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf3 with ⟨e, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  swap
  · exfalso
    try dsimp only at h
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := residual_err hr1
    have e := Result.ok_injective h; simp at e
  try dsimp only at h
  obtain ⟨⟨p6, first3⟩, hl3, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  have eq := Result.ok_injective h
  simp only [Prod.mk.injEq, true_and] at eq
  obtain ⟨rfl, rfl, rfl, -, rfl, -, -⟩ := eq
  have e10 := lift_eq hi10
  have e11 := lift_eq hi11
  have e12 := lift_eq hi12
  subst e10 e11 e12
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, -, c10, c11, c12⟩ :=
    SegprodTrace.push_three
      (p := { p with resolved := some (m, f, n), resolver_pos := pos }) hp1 hl1 hp3 hl2 hp5 hl3
  exact ⟨a1, k, m, f, n, _, vidx_some ha1, hk, const_before_sound hk, dec, htb, $hbar,
    by rw [← hi8v]; exact hop, hsp, rfl, args, imm, roots, ws, wx, vs, r8,
    nd, v, b, x, e, ar1, ar2, ar3, ar4, vidx_some hr8, hws, hroots, hx, two_val himm, hwx, hnd, hv,
    BeamcProofs.CertCheck.SegprodData.one_ok hvs, c1, c2, c3, c4, c5, c6, c7, c8, c10, c11, c12⟩))

-- The heartbeats: the excluded `TailMfa` branch has one arm per `MachOp` after the barrier, each
-- closed by the same case split.
set_option maxHeartbeats 3000000 in
/-- **T8, the non-tail packed-MFA resolver's barrier** (`B_CALL_BIF` for an admitted builtin or `B_CALL_APPLY` for an export). -/
theorem one_op_applyMfaPacked_barrier_or_export {func k0 op : Std.U32} {imm : alloc.vec.Vec Std.U64}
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
      ((op = mach_verify.segprod.B_CALL_BIF ∧
        (∃ sm sf dm df,
          Slice.index_usize atoms (UScalar.cast .Usize m) = ok sm ∧
          Slice.index_usize atoms (UScalar.cast .Usize f) = ok sf ∧
          alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sm = ok dm ∧
          alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sf = ok df ∧
          mach_verify.linear.table.f0_builtin dm df (UScalar.cast .Usize n) = ok true) ∧
        (∃ ar1 r0 ar2 rs, mach_verify.segprod.xreg_words ar n = ok (.Ok args, ar1) ∧ p.ri.rets.val[0]? = some r0 ∧
          rs.val = [UScalar.cast .U32 r0] ∧ mach_verify.segprod.call_clobbers p' ar1 rs = ok (ws, ar2)) ∧
        (∃ own : Bool, mach_verify.segprod.resolver_tramp_at p' mf pos = ok own ∧
          imm.val = [UScalar.cast .U64 m, UScalar.cast .U64 f] ++ (if own then [1#u64] else [])))
      ∨
       (op = mach_verify.segprod.B_CALL_APPLY ∧
        (∃ tramp : Bool, mach_verify.segprod.resolver_tramp_at p' mf pos = ok tramp ∧
          imm.val = if tramp then [1#u64] else []) ∧
        m.val < atoms.val.length ∧ f.val < atoms.val.length ∧
        mach_verify.segprod.packed_export_call p' mf ar pos sp atoms m f n =
          ok (.Ok (.Step (.Barrier op imm args roots) ws), p', ar') ∧
        (∃ r0 ar1 rs ar2, p.ri.rets.val[0]? = some r0 ∧
          rs.val = [UScalar.cast .U32 r0] ∧
          mach_verify.segprod.call_clobbers p' ar1 rs = ok (ws, ar2)))) := by
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  obtain ⟨t1, ht1, h⟩ := (bind_eq_ok _ _ _).mp h
  have v1 := u32_max_sub (by unfold mach_verify.segprod.THUNK_CALL_BIF_DIRECT at ht1; exact ht1)
  have v0 := u32_max_sub (by unfold mach_verify.segprod.THUNK_APPLY_MFA_PACKED at hf; exact hf)
  by_cases e : func = t1
  · rw [if_pos e] at h
    exfalso
    have := congrArg UScalar.val e
    try simp at v1 v0
    scalar_tac
  rw [if_neg e] at h
  obtain ⟨t2, ht2, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hf] at ht2
  cases Result.ok_injective ht2
  rw [if_pos rfl] at h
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
  have hb_cases : b = false := by
    cases hb_v : b
    · rfl
    · rw [hb_v, if_pos rfl] at h
      exfalso
      clear dec hb hk ha1
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨w, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases w
      · rw [ite_eq_right (by decide)] at h
        cases Result.ok_injective h
      rw [ite_eq_left rfl] at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      obtain ⟨b2, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases b2
      · rw [if_neg Bool.false_ne_true] at h
        obtain ⟨b3, -, h⟩ := (bind_eq_ok _ _ _).mp h
        cases b3
        · rw [if_neg Bool.false_ne_true] at h
          have e := Result.ok_injective h; simp at e
        · rw [if_pos rfl] at h
          packed_tail_not_step
      · rw [if_pos rfl] at h
        packed_tail_not_step
  rw [hb_cases, if_neg Bool.false_ne_true] at h
  subst hb_cases
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · have e := Result.ok_injective h
    simp at e
  rename_i hb1t
  obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · obtain ⟨⟨r_e, p_e, ar_e⟩, hpe, he⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective he
    simp only [Prod.mk.injEq] at e
    obtain ⟨er, ep, ear, esp, -⟩ := e
    rw [er] at hpe
    obtain ⟨ep_eq, eop, eimm, hm_lt, hf_lt, hrets⟩ := packed_export_call_step hpe
    subst ep ear esp
    rw [ep_eq] at hpe
    rw [ep_eq]
    refine ⟨a1, k, m, f, n, vidx_some ha1, hk, const_before_sound hk, dec, rfl, rfl, hb,
      (by rw [hb1t] at hb1; exact hb1),
      Or.inr ⟨eop, eimm, hm_lt, hf_lt, hpe, hrets⟩⟩
  rename_i hb2t
  obtain ⟨own, hown, h⟩ := (bind_eq_ok _ _ _).mp h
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
  obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq,
    opt_verify.seg.StepKind.Barrier.injEq, and_assoc] at e
  obtain ⟨eop, eimm, eargs, -, ews, ep, -, esp, -⟩ := e
  subst eargs ews ep esp
  have er := lift_eq hr0
  have es := lift_eq hs4
  refine ⟨a1, k, m, f, n, vidx_some ha1, hk, const_before_sound hk, dec, rfl, rfl, hb,
    (by rw [hb1t] at hb1; exact hb1),
    Or.inl ⟨eop.symm, admitted_builtin_ok (by rw [hb2t] at hb2; exact hb2),
      ⟨ar1, i15, ar2, s4, hx, vidx_some hi15, (by rw [← es, ← er]; rfl), hws⟩,
      ⟨own, hown, by rw [← eimm]; exact bif_imm_val hv⟩⟩⟩

/-- **T8, the non-tail packed-MFA resolver's builtin (`B_CALL_BIF`) barrier.** -/
theorem one_op_applyMfaPacked_barrier {func k0 op : Std.U32} {imm : alloc.vec.Vec Std.U64}
    {args : alloc.vec.Vec Std.U32} {roots : alloc.vec.Vec opt_verify.seg.Loc} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (hf : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok func)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallFunc func k0) pos sp start on_path
      first prev sub = ok (.Ok (.Step (.Barrier op imm args roots) ws), p', ar', sp', on', first',
        prev', sub'))
    (hbif : op = mach_verify.segprod.B_CALL_BIF) :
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
      (∃ own : Bool, mach_verify.segprod.resolver_tramp_at p' mf pos = ok own ∧
        imm.val = [UScalar.cast .U64 m, UScalar.cast .U64 f] ++ (if own then [1#u64] else [])) := by
  obtain ⟨a1, k, m, f, n, h1, h2, h3, h4, h5, h6, h7, h8, hbr⟩ := one_op_applyMfaPacked_barrier_or_export hf h
  rcases hbr with ⟨hop, hadm, hcl, himm⟩ | ⟨hop, -⟩
  · exact ⟨a1, k, m, f, n, h1, h2, h3, h4, h5, h6, h7, h8, hadm, hcl, hop, himm⟩
  · rw [hop] at hbif
    unfold mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_CALL_BIF at hbif
    cases hbif

/-- **T8, the non-tail packed-MFA resolver's export (`B_CALL_APPLY`) barrier.** -/
theorem one_op_applyMfaPacked_export_barrier {func k0 op : Std.U32} {imm : alloc.vec.Vec Std.U64}
    {args : alloc.vec.Vec Std.U32} {roots : alloc.vec.Vec opt_verify.seg.Loc} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (hf : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok func)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallFunc func k0) pos sp start on_path
      first prev sub = ok (.Ok (.Step (.Barrier op imm args roots) ws), p', ar', sp', on', first',
        prev', sub'))
    (hexp : op = mach_verify.segprod.B_CALL_APPLY) :
    ∃ a1 k m f n, p.ri.args.val[1]? = some a1 ∧
      mach_verify.segprod.const_before mf pos a1 = ok (some k) ∧
      (∃ j, j < pos.val ∧ mf.ops.val[j]? = some (.MovRI a1 k) ∧ NoWriter mf a1 (j + 1) pos.val) ∧
      MfaDecode k m f n ∧
      p' = { p with resolved := some (m, f, n), resolver_pos := pos } ∧ sp' = sp ∧
      mach_verify.segprod.tail_mfa_at p' mf pos = ok false ∧
      mach_verify.segprod.resolver_call_at p' mf pos = ok true ∧
      op = mach_verify.segprod.B_CALL_APPLY ∧
      (∃ tramp : Bool, mach_verify.segprod.resolver_tramp_at p' mf pos = ok tramp ∧
        imm.val = if tramp then [1#u64] else []) ∧
      m.val < atoms.val.length ∧ f.val < atoms.val.length ∧
      (∃ r0 ar1 rs ar2, p.ri.rets.val[0]? = some r0 ∧
        rs.val = [UScalar.cast .U32 r0] ∧
        mach_verify.segprod.call_clobbers p' ar1 rs = ok (ws, ar2)) := by
  obtain ⟨a1, k, m, f, n, h1, h2, h3, h4, h5, h6, h7, h8, hbr⟩ := one_op_applyMfaPacked_barrier_or_export hf h
  rcases hbr with ⟨hop, -⟩ | ⟨hop, himm, hm, hf', -, hcl⟩
  · rw [hop] at hexp
    unfold mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_CALL_BIF at hexp
    cases hexp
  · exact ⟨a1, k, m, f, n, h1, h2, h3, h4, h5, h6, h7, h8, hop, himm, hm, hf', hcl⟩


set_option maxHeartbeats 3000000 in
/-- **T8, the packed-MFA resolver's tail call (`TailMfa`)**: `resolver; CmpRI cret, 0; Jcc Eq;
FrameExit; TailJmpInd cret`. The call is `Done`; it decoded `(m, f, n)` as the non-tail one does, the
target is an admitted builtin, and the `FrameExit` leaves the function's own frame. It pushed three
steps, linked in a row from `prev`: the `B_CALL_BIF` barrier, the frame exit's reloads
(`frame_exit_writes`), and the `End` that returns `rets[0]`. -/
theorem one_op_applyMfaPacked_tail {func k0 : Std.U32}
    (hf : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok func)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallFunc func k0) pos sp start on_path
      first prev sub = ok (.Ok .Done, p', ar', sp', on', first', prev', sub')) :
    ∃ a1 k m f n barOp, p.ri.args.val[1]? = some a1 ∧
      mach_verify.segprod.const_before mf pos a1 = ok (some k) ∧
      (∃ j, j < pos.val ∧ mf.ops.val[j]? = some (.MovRI a1 k) ∧ NoWriter mf a1 (j + 1) pos.val) ∧
      MfaDecode k m f n ∧
      mach_verify.segprod.tail_mfa_at { p with resolved := some (m, f, n), resolver_pos := pos }
        mf pos = ok true ∧
      ((barOp = mach_verify.segprod.B_CALL_BIF ∧
          ∃ sm sf dm df,
            Slice.index_usize atoms (UScalar.cast .Usize m) = ok sm ∧
            Slice.index_usize atoms (UScalar.cast .Usize f) = ok sf ∧
            alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sm = ok dm ∧
            alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sf = ok df ∧
            mach_verify.linear.table.f0_builtin dm df (UScalar.cast .Usize n) = ok true) ∨
        (barOp = mach_verify.segprod.B_TAIL_APPLY ∧
          mach_verify.segprod.admitted_builtin atoms m f n = ok false ∧
          mach_verify.segprod.packed_tail_apply_ok atoms m f n = ok true)) ∧
      mf.ops.val[pos.val + 3]? = some (.FrameExit mf.frame_size) ∧
      sp.val = -(mf.frame_size.val : Int) ∧ sp' = sp ∧
      ∃ args imm roots ws wx vs r8 nd v b x e ar1 ar2 ar3 ar4,
        p.ri.rets.val[0]? = some r8 ∧
        mach_verify.segprod.call_clobbers
          { p with resolved := some (m, f, n), resolver_pos := pos } ar
          (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 r8])) = ok (ws, ar1) ∧
        mach_verify.segprod.call_roots
          { p with resolved := some (m, f, n), resolver_pos := pos } mf ar1 pos sp =
            ok (roots, ar2) ∧
        mach_verify.segprod.xreg_words ar2 n = ok (.Ok args, ar3) ∧
        imm.val = [UScalar.cast .U64 m, UScalar.cast .U64 f] ∧
        mach_verify.segprod.frame_exit_writes mf ar3 sp (UScalar.hcast .I64 mf.frame_size) =
          ok (wx, ar4) ∧
        certcheck_mach.in_reg (UScalar.cast .U32 r8) = ok nd ∧
        ssa_sym.sym.Arena.intern ar4 nd = ok (v, ar') ∧ vs.val = [v] ∧
        b.val = p.steps.val.length ∧ x.val = p.steps.val.length + 1 ∧
        e.val = p.steps.val.length + 2 ∧
        p'.steps.val.length = p.steps.val.length + 3 ∧
        p'.steps.val[p.steps.val.length]? = some
          { SegprodTrace.fresh (.Barrier barOp imm args roots) ws with
            next := x } ∧
        p'.steps.val[p.steps.val.length + 1]? = some
          { SegprodTrace.fresh .Float wx with next := e } ∧
        p'.steps.val[p.steps.val.length + 2]? = some
          (SegprodTrace.fresh .End (alloc.vec.Vec.new _)) ∧
        p'.ends.val = p.ends.val ++ [(e, .Return vs)] ∧
        first' = (if first = opt_verify.seg.NONE then b else first) ∧
        (∀ j, j < p.steps.val.length → j ≠ prev.val → p'.steps.val[j]? = p.steps.val[j]?) ∧
        (prev ≠ opt_verify.seg.NONE → ∀ a, p.steps.val[prev.val]? = some a →
          p'.steps.val[prev.val]? = some { a with next := b }) := by
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  obtain ⟨t1, ht1, h⟩ := (bind_eq_ok _ _ _).mp h
  have v1 := u32_max_sub (by unfold mach_verify.segprod.THUNK_CALL_BIF_DIRECT at ht1; exact ht1)
  have v0 := u32_max_sub (by unfold mach_verify.segprod.THUNK_APPLY_MFA_PACKED at hf; exact hf)
  by_cases e : func = t1
  · rw [if_pos e] at h
    exfalso
    have := congrArg UScalar.val e
    try simp at v1 v0
    scalar_tac
  rw [if_neg e] at h
  obtain ⟨t2, ht2, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hf] at ht2
  cases Result.ok_injective ht2
  rw [if_pos rfl] at h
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
  obtain ⟨tb, htb, h⟩ := (bind_eq_ok _ _ _).mp h
  have dec : MfaDecode k m f n := by
    refine ⟨i4, i6, hi4, hi6, ?_, ?_, ?_⟩
    · rw [lift_eq hi3]; exact (lift_eq hm).symm
    · rw [lift_eq hi5]; exact (lift_eq hfm).symm
    · rw [lift_eq hi7]; exact (lift_eq hn).symm
  split at h
  swap
  · -- the non-tail resolver: an error or its barrier's `Step`, never `Done`
    exfalso
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    swap
    · have e := Result.ok_injective h
      simp at e
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    swap
    · obtain ⟨⟨r_e, p_e, ar_e⟩, hpe, he⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective he
      simp only [Prod.mk.injEq] at e
      rw [e.1] at hpe
      exact packed_export_call_not_done hpe
    obtain ⟨own, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
    rcases branch_cases hcf with ⟨val, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
    swap
    · try dsimp only at h
      res_close
    try dsimp only at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp at e
  rename_i htt
  obtain ⟨i8, hi8, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ob, hob, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · have e := Result.ok_injective h
    simp at e
  rename_i hobt
  rw [htt] at htb
  rw [hobt] at hob
  obtain ⟨hop, hsp⟩ := own_frame_exit_ok hob
  have hi8v : i8.val = pos.val + 3 := uadd_val' hi8
  obtain ⟨r8, hr8, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r0, hr0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨s, hs, h⟩ := (bind_eq_ok _ _ _).mp h
  have e0 := lift_eq hr0
  have es := lift_eq hs
  subst e0 es
  obtain ⟨p_ws, hws, h⟩ := (bind_eq_ok _ _ _).mp h
  cases p_ws with | mk ws ar1 =>
  obtain ⟨p_rt, hroots, h⟩ := (bind_eq_ok _ _ _).mp h
  cases p_rt with | mk roots ar2 =>
  obtain ⟨ab, hab, h⟩ := (bind_eq_ok _ _ _).mp h
  cases ab
  · rw [if_neg Bool.false_ne_true] at h
    obtain ⟨pt, hpt, h⟩ := (bind_eq_ok _ _ _).mp h
    cases pt
    · rw [if_neg Bool.false_ne_true] at h
      have e := Result.ok_injective h; simp at e
    · rw [if_pos rfl] at h
      packed_tail_done (.inr ⟨rfl, hab, hpt⟩)
  · rw [if_pos rfl] at h
    packed_tail_done (.inl ⟨rfl, admitted_builtin_ok hab⟩)

/-! ## The tail resolver over the packed or the unpacked call -/

/-- The loop that appends the x registers' words to `[m, f]`. -/
theorem apply_words_loop_val {args xs out : alloc.vec.Vec Std.U32}
    (h : mach_verify.segprod.apply_words_loop args xs 0#usize = ok out) : out.val = args.val ++ xs.val := by
  unfold mach_verify.segprod.apply_words_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x => x.2.val ≤ xs.val.length ∧ x.1.val = args.val ++ xs.val.take x.2.val)
    (fun y => y.val = args.val ++ xs.val) ?_ ?_ (args, 0#usize) out ⟨by simp, by simp⟩ h
  · rintro ⟨a, i⟩ ⟨a', i'⟩ ⟨hi, ha⟩ step
    dsimp only at hi ha step ⊢
    unfold mach_verify.segprod.apply_words_loop.body at step
    dsimp only at step
    split at step
    swap
    · cases Result.ok_injective step
    obtain ⟨w, hw, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨a1, ha1, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨i3, hi3, step⟩ := (bind_eq_ok _ _ _).mp step
    have e := Result.ok_injective step
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have hg := vidx_some hw
    have hl := (List.getElem?_eq_some_iff.mp hg).1
    have v3 : i3.val = i.val + 1 := by simpa using uadd_val' hi3
    refine ⟨by omega, ?_⟩
    rw [vec_push_val ha1, ha, v3, List.take_add_one, hg]
    simp
  · rintro ⟨a, i⟩ y ⟨hi, ha⟩ step
    dsimp only at hi ha step ⊢
    unfold mach_verify.segprod.apply_words_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i hlt
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e
      have hl : xs.val.length ≤ i.val := by scalar_tac
      rw [ha, List.take_of_length_le hl]

set_option maxHeartbeats 1000000 in
/-- **The argument words of a dynamic call** (`apply_words`): argument register 1 (and 2 when `lead = 2`),
then the first `n` x registers. -/
theorem apply_words_ok {lead : Std.Usize} {n : Std.U32} {args : alloc.vec.Vec Std.U32}
    {ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : mach_verify.segprod.apply_words p ar lead n sp = ok (.Ok args, ar1)) :
    (lead = 2#usize →
      ∃ a1 a2 w1 w2 xs ara arb, p.ri.args.val[1]? = some a1 ∧ p.ri.args.val[2]? = some a2 ∧
        mach_verify.segprod.reg p ar a1 sp = ok (w1, ara) ∧ mach_verify.segprod.reg p ara a2 sp = ok (w2, arb) ∧
        mach_verify.segprod.xreg_words arb n = ok (.Ok xs, ar1) ∧ args.val = w1 :: w2 :: xs.val) ∧
    (lead ≠ 2#usize →
      ∃ a1 w1 xs ara, p.ri.args.val[1]? = some a1 ∧
        mach_verify.segprod.reg p ar a1 sp = ok (w1, ara) ∧
        mach_verify.segprod.xreg_words ara n = ok (.Ok xs, ar1) ∧ args.val = w1 :: xs.val) := by
  unfold mach_verify.segprod.apply_words at h
  obtain ⟨a1, ha1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨w1, ara⟩, hw1, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨as0, has0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar0, as1⟩, h12, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨⟨r, ar2⟩, hx, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨xs, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  swap
  · exfalso
    try dsimp only at h
    res_close
  try dsimp only at h
  obtain ⟨args2, hargs, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  constructor
  · intro hl
    rw [if_pos hl] at h12
    obtain ⟨a2, ha2, h12⟩ := (bind_eq_ok _ _ _).mp h12
    obtain ⟨⟨w2, arb⟩, hw2, h12⟩ := (bind_eq_ok _ _ _).mp h12
    try dsimp only at h12
    obtain ⟨as1', has1', h12⟩ := (bind_eq_ok _ _ _).mp h12
    have e12 := Result.ok_injective h12
    simp only [Prod.mk.injEq] at e12
    obtain ⟨rfl, rfl⟩ := e12
    exact ⟨a1, a2, w1, w2, xs, ara, arb, vidx_some ha1, vidx_some ha2, hw1, hw2, hx, by
      rw [apply_words_loop_val hargs, vec_push_val has1', vec_push_val has0]; simp⟩
  · intro hne
    rw [if_neg hne] at h12
    have e12 := Result.ok_injective h12
    simp only [Prod.mk.injEq] at e12
    obtain ⟨rfl, rfl⟩ := e12
    exact ⟨a1, w1, xs, ara, vidx_some ha1, hw1, hx, by
      rw [apply_words_loop_val hargs, vec_push_val has0]; simp⟩

/-- **What an accepted `apply_tail` did** (`CallRt ApplyMfa`/`ApplyFun`; `CmpRI cret, 0; Jcc Eq; FrameExit; TailJmpInd cret`). -/
theorem apply_tail_ok {op : Std.U32} {lead : Std.Usize}
    (h : mach_verify.segprod.apply_tail p mf ar pos sp first prev op lead = ok (.Ok .Done, p', ar', first', prev')) :
    ∃ (ia : Std.Usize) (ac : Std.U8) (k : Std.U64), ia.val = lead.val + 1 ∧ p.ri.args.val[ia.val]? = some ac ∧
      mach_verify.segprod.count_before mf pos ac = ok (some k) ∧
      ¬ k > UScalar.cast .U64 BeamcCore.CertCheck.abi.CTX_X_REG_COUNT ∧
      mach_verify.segprod.tail_mfa_at p mf pos = ok true ∧
      mf.ops.val[pos.val + 3]? = some (.FrameExit mf.frame_size) ∧
      sp.val = -(mf.frame_size.val : Int) ∧
      ∃ args roots ws wx vs r8 nd v b x e ar1 ar2 ar3 ar4,
        mach_verify.segprod.apply_words p ar lead (UScalar.cast .U32 k) sp = ok (.Ok args, ar1) ∧
        p.ri.rets.val[0]? = some r8 ∧
        mach_verify.segprod.call_clobbers p ar1
          (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 r8])) = ok (ws, ar2) ∧
        mach_verify.segprod.call_roots p mf ar2 pos sp = ok (roots, ar3) ∧
        mach_verify.segprod.frame_exit_writes mf ar3 sp (UScalar.hcast .I64 mf.frame_size) =
          ok (wx, ar4) ∧
        certcheck_mach.in_reg (UScalar.cast .U32 r8) = ok nd ∧
        ssa_sym.sym.Arena.intern ar4 nd = ok (v, ar') ∧ vs.val = [v] ∧
        b.val = p.steps.val.length ∧ x.val = p.steps.val.length + 1 ∧
        e.val = p.steps.val.length + 2 ∧
        p'.steps.val.length = p.steps.val.length + 3 ∧
        p'.steps.val[p.steps.val.length]? = some
          { SegprodTrace.fresh (.Barrier op (alloc.vec.Vec.new Std.U64) args roots) ws
            with next := x } ∧
        p'.steps.val[p.steps.val.length + 1]? = some
          { SegprodTrace.fresh .Float wx with next := e } ∧
        p'.steps.val[p.steps.val.length + 2]? = some
          (SegprodTrace.fresh .End (alloc.vec.Vec.new _)) ∧
        p'.ends.val = p.ends.val ++ [(e, .Return vs)] ∧
        first' = (if first = opt_verify.seg.NONE then b else first) ∧
        (∀ j, j < p.steps.val.length → j ≠ prev.val → p'.steps.val[j]? = p.steps.val[j]?) ∧
        (prev ≠ opt_verify.seg.NONE → ∀ a, p.steps.val[prev.val]? = some a →
          p'.steps.val[prev.val]? = some { a with next := b }) := by
  unfold mach_verify.segprod.apply_tail at h
  obtain ⟨ia, hia, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ac, hac, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o, hk, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none =>
    have e := Result.ok_injective h
    simp at e
  | some k =>
  try dsimp only at h
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := lift_eq hi1
  split at h
  · have e := Result.ok_injective h
    simp at e
  rename_i kx
  obtain ⟨tb, htb, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · have e := Result.ok_injective h
    simp at e
  rename_i htt
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ob, hob, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · have e := Result.ok_injective h
    simp at e
  rename_i hobt
  rw [htt] at htb
  rw [hobt] at hob
  obtain ⟨hop, hsp⟩ := own_frame_exit_ok hob
  have hi2v : i2.val = pos.val + 3 := uadd_val' hi2
  obtain ⟨i7, hi7, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := lift_eq hi7
  obtain ⟨⟨r, ar1⟩, haw, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨args, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  swap
  · exfalso
    try dsimp only at h
    res_close
  try dsimp only at h
  obtain ⟨r8, hr8, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r0, hr0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨s, hs, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ws, ar2⟩, hws, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨⟨roots, ar3⟩, hroots, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨⟨r1, p1⟩, hp1, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf1 with ⟨b, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  swap
  · exfalso
    try dsimp only at h
    res_close
  try dsimp only at h
  obtain ⟨⟨p2, first1⟩, hl1, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨i9, hi9, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨wx, ar4⟩, hwx, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨⟨r2, p3⟩, hp3, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨cf2, hcf2, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf2 with ⟨x, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  swap
  · exfalso
    try dsimp only at h
    res_close
  try dsimp only at h
  obtain ⟨⟨p4, first2⟩, hl2, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨nd, hnd, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨v, ar5⟩, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨vs, hvs, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r3, p5⟩, hp5, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨cf3, hcf3, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf3 with ⟨e, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  swap
  · exfalso
    try dsimp only at h
    res_close
  try dsimp only at h
  obtain ⟨⟨p6, first3⟩, hl3, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  have eq := Result.ok_injective h
  simp only [Prod.mk.injEq, true_and] at eq
  obtain ⟨rfl, rfl, rfl, -⟩ := eq
  have e0 := lift_eq hr0
  have es := lift_eq hs
  have e9 := lift_eq hi9
  subst e0 es e9
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, -, c10, c11, c12⟩ :=
    SegprodTrace.push_three hp1 hl1 hp3 hl2 hp5 hl3
  exact ⟨ia, ac, k, uadd_val' hia, vidx_some hac, hk, kx, htb,
    by rw [← hi2v]; exact hop, hsp, args, roots, ws, wx, vs, r8, nd, v, b, x, e, ar1, ar2, ar3, ar4,
    haw, vidx_some hr8, hws, hroots, hwx, hnd, hv,
    BeamcProofs.CertCheck.SegprodData.one_ok hvs, c1, c2, c3, c4, c5, c6, c7, c8, c10, c11, c12⟩

/-- **What an accepted `apply_mfa_tail` did** (`apply_tail` with `op = B_TAIL_APPLY`, `lead = 2`). -/
theorem apply_mfa_tail_ok
    (h : mach_verify.segprod.apply_tail p mf ar pos sp first prev mach_verify.segprod.B_TAIL_APPLY 2#usize =
      ok (.Ok .Done, p', ar', first', prev')) :
    ∃ a1 a2 a3 k, p.ri.args.val[1]? = some a1 ∧ p.ri.args.val[2]? = some a2 ∧ p.ri.args.val[3]? = some a3 ∧
      mach_verify.segprod.count_before mf pos a3 = ok (some k) ∧
      ¬ k > UScalar.cast .U64 BeamcCore.CertCheck.abi.CTX_X_REG_COUNT ∧
      mach_verify.segprod.tail_mfa_at p mf pos = ok true ∧
      mf.ops.val[pos.val + 3]? = some (.FrameExit mf.frame_size) ∧
      sp.val = -(mf.frame_size.val : Int) ∧
      ∃ w1 w2 xs args roots ws wx vs r8 nd v b x e ara arb ar1 ar2 ar3 ar4,
        mach_verify.segprod.reg p ar a1 sp = ok (w1, ara) ∧
        mach_verify.segprod.reg p ara a2 sp = ok (w2, arb) ∧
        mach_verify.segprod.xreg_words arb (UScalar.cast .U32 k) = ok (.Ok xs, ar1) ∧
        args.val = w1 :: w2 :: xs.val ∧
        p.ri.rets.val[0]? = some r8 ∧
        mach_verify.segprod.call_clobbers p ar1
          (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 r8])) = ok (ws, ar2) ∧
        mach_verify.segprod.call_roots p mf ar2 pos sp = ok (roots, ar3) ∧
        mach_verify.segprod.frame_exit_writes mf ar3 sp (UScalar.hcast .I64 mf.frame_size) =
          ok (wx, ar4) ∧
        certcheck_mach.in_reg (UScalar.cast .U32 r8) = ok nd ∧
        ssa_sym.sym.Arena.intern ar4 nd = ok (v, ar') ∧ vs.val = [v] ∧
        b.val = p.steps.val.length ∧ x.val = p.steps.val.length + 1 ∧
        e.val = p.steps.val.length + 2 ∧
        p'.steps.val.length = p.steps.val.length + 3 ∧
        p'.steps.val[p.steps.val.length]? = some
          { SegprodTrace.fresh (.Barrier mach_verify.segprod.B_TAIL_APPLY (alloc.vec.Vec.new Std.U64) args roots) ws
            with next := x } ∧
        p'.steps.val[p.steps.val.length + 1]? = some
          { SegprodTrace.fresh .Float wx with next := e } ∧
        p'.steps.val[p.steps.val.length + 2]? = some
          (SegprodTrace.fresh .End (alloc.vec.Vec.new _)) ∧
        p'.ends.val = p.ends.val ++ [(e, .Return vs)] ∧
        first' = (if first = opt_verify.seg.NONE then b else first) ∧
        (∀ j, j < p.steps.val.length → j ≠ prev.val → p'.steps.val[j]? = p.steps.val[j]?) ∧
        (prev ≠ opt_verify.seg.NONE → ∀ a, p.steps.val[prev.val]? = some a →
          p'.steps.val[prev.val]? = some { a with next := b }) := by
  obtain ⟨ia, a3, k, hia, ha3, hk, kx, htb, hop, hsp, args, roots, ws, wx, vs, r8, nd, v, b, x, e,
    ar1, ar2, ar3, ar4, haw, hr8, hws, hroots, hwx, hnd, hv, hvs, c1, c2, c3, c4, c5, c6, c7, c8, c10, c11, c12⟩ :=
    apply_tail_ok h
  have hia3 : ia.val = 3 := by rw [hia]; decide
  rw [hia3] at ha3
  obtain ⟨a1, a2, w1, w2, xs, ara, arb, ha1, ha2, hw1, hw2, hx, hav⟩ := (apply_words_ok haw).1 rfl
  exact ⟨a1, a2, a3, k, ha1, ha2, ha3, hk, kx, htb, hop, hsp, w1, w2, xs, args, roots, ws, wx, vs, r8, nd, v, b, x, e,
    ara, arb, ar1, ar2, ar3, ar4, hw1, hw2, hx, hav, hr8, hws, hroots, hwx, hnd, hv, hvs, c1, c2, c3, c4, c5, c6, c7,
    c8, c10, c11, c12⟩

/-- **What an accepted `apply_fun_tail` did** (`apply_tail` with `op = B_TAIL_FUN`, `lead = 1`). -/
theorem apply_fun_tail_ok
    (h : mach_verify.segprod.apply_tail p mf ar pos sp first prev mach_verify.segprod.B_TAIL_FUN 1#usize =
      ok (.Ok .Done, p', ar', first', prev')) :
    ∃ a1 a2 k, p.ri.args.val[1]? = some a1 ∧ p.ri.args.val[2]? = some a2 ∧
      mach_verify.segprod.count_before mf pos a2 = ok (some k) ∧
      ¬ k > UScalar.cast .U64 BeamcCore.CertCheck.abi.CTX_X_REG_COUNT ∧
      mach_verify.segprod.tail_mfa_at p mf pos = ok true ∧
      mf.ops.val[pos.val + 3]? = some (.FrameExit mf.frame_size) ∧
      sp.val = -(mf.frame_size.val : Int) ∧
      ∃ w1 xs args roots ws wx vs r8 nd v b x e ara ar1 ar2 ar3 ar4,
        mach_verify.segprod.reg p ar a1 sp = ok (w1, ara) ∧
        mach_verify.segprod.xreg_words ara (UScalar.cast .U32 k) = ok (.Ok xs, ar1) ∧
        args.val = w1 :: xs.val ∧
        p.ri.rets.val[0]? = some r8 ∧
        mach_verify.segprod.call_clobbers p ar1
          (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 r8])) = ok (ws, ar2) ∧
        mach_verify.segprod.call_roots p mf ar2 pos sp = ok (roots, ar3) ∧
        mach_verify.segprod.frame_exit_writes mf ar3 sp (UScalar.hcast .I64 mf.frame_size) =
          ok (wx, ar4) ∧
        certcheck_mach.in_reg (UScalar.cast .U32 r8) = ok nd ∧
        ssa_sym.sym.Arena.intern ar4 nd = ok (v, ar') ∧ vs.val = [v] ∧
        b.val = p.steps.val.length ∧ x.val = p.steps.val.length + 1 ∧
        e.val = p.steps.val.length + 2 ∧
        p'.steps.val.length = p.steps.val.length + 3 ∧
        p'.steps.val[p.steps.val.length]? = some
          { SegprodTrace.fresh (.Barrier mach_verify.segprod.B_TAIL_FUN (alloc.vec.Vec.new Std.U64) args roots) ws
            with next := x } ∧
        p'.steps.val[p.steps.val.length + 1]? = some
          { SegprodTrace.fresh .Float wx with next := e } ∧
        p'.steps.val[p.steps.val.length + 2]? = some
          (SegprodTrace.fresh .End (alloc.vec.Vec.new _)) ∧
        p'.ends.val = p.ends.val ++ [(e, .Return vs)] ∧
        first' = (if first = opt_verify.seg.NONE then b else first) ∧
        (∀ j, j < p.steps.val.length → j ≠ prev.val → p'.steps.val[j]? = p.steps.val[j]?) ∧
        (prev ≠ opt_verify.seg.NONE → ∀ a, p.steps.val[prev.val]? = some a →
          p'.steps.val[prev.val]? = some { a with next := b }) := by
  obtain ⟨ia, a2, k, hia, ha2, hk, kx, htb, hop, hsp, args, roots, ws, wx, vs, r8, nd, v, b, x, e,
    ar1, ar2, ar3, ar4, haw, hr8, hws, hroots, hwx, hnd, hv, hvs, c1, c2, c3, c4, c5, c6, c7, c8, c10, c11, c12⟩ :=
    apply_tail_ok h
  have hia2 : ia.val = 2 := by rw [hia]; decide
  rw [hia2] at ha2
  obtain ⟨a1, w1, xs, ara, ha1, hw1, hx, hav⟩ := (apply_words_ok haw).2 (by decide)
  exact ⟨a1, a2, k, ha1, ha2, hk, kx, htb, hop, hsp, w1, xs, args, roots, ws, wx, vs, r8, nd, v, b, x, e,
    ara, ar1, ar2, ar3, ar4, hw1, hx, hav, hr8, hws, hroots, hwx, hnd, hv, hvs, c1, c2, c3, c4, c5, c6, c7,
    c8, c10, c11, c12⟩

set_option maxHeartbeats 1000000 in
/-- **What an accepted `apply_call` did** (`CallRt ApplyMfa`/`ApplyFun`; `CmpRI cret, 0; Jcc Eq; CallInd cret`). -/
theorem apply_call_ok {op : Std.U32} {lead : Std.Usize} {kind : opt_verify.seg.StepKind}
    {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.apply_call p mf ar pos sp op lead = ok (.Ok (.Step kind ws), p', ar')) :
    ∃ (ia : Std.Usize) (ac : Std.U8) (k : Std.U64), ia.val = lead.val + 1 ∧ p.ri.args.val[ia.val]? = some ac ∧
      mach_verify.segprod.count_before mf pos ac = ok (some k) ∧
      ¬ k > UScalar.cast .U64 BeamcCore.CertCheck.abi.CTX_X_REG_COUNT ∧
      p' = { p with resolved := none, resolver_pos := pos } ∧
      (∃ sp1 q sp2, mach_verify.segprod.call_safepoint mf pos = ok sp1 ∧ q.val = pos.val + 3 ∧
        mach_verify.segprod.call_safepoint mf q = ok sp2 ∧
        mach_verify.segprod.same_safepoint mf sp1 sp2 = ok true) ∧
      ∃ args roots r8 ar1 ar2,
        mach_verify.segprod.apply_words p ar lead (UScalar.cast .U32 k) sp = ok (.Ok args, ar1) ∧
        p.ri.rets.val[0]? = some r8 ∧
        mach_verify.segprod.call_clobbers p' ar1
          (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 r8])) = ok (ws, ar2) ∧
        mach_verify.segprod.call_roots p' mf ar2 pos sp = ok (roots, ar') ∧
        kind = .Barrier op (alloc.vec.Vec.new Std.U64) args roots := by
  unfold mach_verify.segprod.apply_call at h
  obtain ⟨ia, hia, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ac, hac, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o, hk, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none =>
    have e := Result.ok_injective h
    simp at e
  | some k =>
  try dsimp only at h
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := lift_eq hi1
  split at h
  · have e := Result.ok_injective h
    simp at e
  rename_i kx
  obtain ⟨sp1, hs1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨q, hq, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨sp2, hs2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨sb, hsb, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · have e := Result.ok_injective h
    simp at e
  rename_i hst
  rw [hst] at hsb
  obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := lift_eq hi5
  obtain ⟨⟨r, ar1⟩, haw, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨args, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  swap
  · exfalso
    try dsimp only at h
    res_close
  try dsimp only at h
  obtain ⟨r8, hr8, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r0, hr0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨s, hs, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ws1, ar2⟩, hws, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨⟨roots, ar3⟩, hroots, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq] at e
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := e
  have e0 := lift_eq hr0
  have es := lift_eq hs
  subst e0 es
  exact ⟨ia, ac, k, uadd_val' hia, vidx_some hac, hk, kx, rfl, ⟨sp1, q, sp2, hs1, uadd_val' hq, hs2, hsb⟩,
    args, roots, r8, ar1, ar2, haw, vidx_some hr8, hws, hroots, rfl⟩

/-- **What an accepted `apply_mfa_call` did** (`apply_call` with `op = B_CALL_APPLY`, `lead = 2`). -/
theorem apply_mfa_call_ok {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.apply_call p mf ar pos sp mach_verify.segprod.B_CALL_APPLY 2#usize =
      ok (.Ok (.Step kind ws), p', ar')) :
    ∃ a1 a2 a3 k, p.ri.args.val[1]? = some a1 ∧ p.ri.args.val[2]? = some a2 ∧ p.ri.args.val[3]? = some a3 ∧
      mach_verify.segprod.count_before mf pos a3 = ok (some k) ∧
      ¬ k > UScalar.cast .U64 BeamcCore.CertCheck.abi.CTX_X_REG_COUNT ∧
      p' = { p with resolved := none, resolver_pos := pos } ∧
      (∃ sp1 q sp2, mach_verify.segprod.call_safepoint mf pos = ok sp1 ∧ q.val = pos.val + 3 ∧
        mach_verify.segprod.call_safepoint mf q = ok sp2 ∧
        mach_verify.segprod.same_safepoint mf sp1 sp2 = ok true) ∧
      ∃ w1 w2 xs args roots r8 ara arb ar1 ar2,
        mach_verify.segprod.reg p ar a1 sp = ok (w1, ara) ∧
        mach_verify.segprod.reg p ara a2 sp = ok (w2, arb) ∧
        mach_verify.segprod.xreg_words arb (UScalar.cast .U32 k) = ok (.Ok xs, ar1) ∧
        args.val = w1 :: w2 :: xs.val ∧
        p.ri.rets.val[0]? = some r8 ∧
        mach_verify.segprod.call_clobbers p' ar1
          (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 r8])) = ok (ws, ar2) ∧
        mach_verify.segprod.call_roots p' mf ar2 pos sp = ok (roots, ar') ∧
        kind = .Barrier mach_verify.segprod.B_CALL_APPLY (alloc.vec.Vec.new Std.U64) args roots := by
  obtain ⟨ia, a3, k, hia, ha3, hk, kx, hp', hsp, args, roots, r8, ar1, ar2, haw, hr8, hws, hroots, hkind⟩ :=
    apply_call_ok h
  have hia3 : ia.val = 3 := by rw [hia]; decide
  rw [hia3] at ha3
  obtain ⟨a1, a2, w1, w2, xs, ara, arb, ha1, ha2, hw1, hw2, hx, hav⟩ := (apply_words_ok haw).1 rfl
  exact ⟨a1, a2, a3, k, ha1, ha2, ha3, hk, kx, hp', hsp, w1, w2, xs, args, roots, r8, ara, arb, ar1, ar2, hw1, hw2, hx,
    hav, hr8, hws, hroots, hkind⟩

/-- **What an accepted `apply_fun_call` did** (`apply_call` with `op = B_CALL_FUN`, `lead = 1`). -/
theorem apply_fun_call_ok {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.apply_call p mf ar pos sp mach_verify.segprod.B_CALL_FUN 1#usize =
      ok (.Ok (.Step kind ws), p', ar')) :
    ∃ a1 a2 k, p.ri.args.val[1]? = some a1 ∧ p.ri.args.val[2]? = some a2 ∧
      mach_verify.segprod.count_before mf pos a2 = ok (some k) ∧
      ¬ k > UScalar.cast .U64 BeamcCore.CertCheck.abi.CTX_X_REG_COUNT ∧
      p' = { p with resolved := none, resolver_pos := pos } ∧
      (∃ sp1 q sp2, mach_verify.segprod.call_safepoint mf pos = ok sp1 ∧ q.val = pos.val + 3 ∧
        mach_verify.segprod.call_safepoint mf q = ok sp2 ∧
        mach_verify.segprod.same_safepoint mf sp1 sp2 = ok true) ∧
      ∃ w1 xs args roots r8 ara ar1 ar2,
        mach_verify.segprod.reg p ar a1 sp = ok (w1, ara) ∧
        mach_verify.segprod.xreg_words ara (UScalar.cast .U32 k) = ok (.Ok xs, ar1) ∧
        args.val = w1 :: xs.val ∧
        p.ri.rets.val[0]? = some r8 ∧
        mach_verify.segprod.call_clobbers p' ar1
          (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 r8])) = ok (ws, ar2) ∧
        mach_verify.segprod.call_roots p' mf ar2 pos sp = ok (roots, ar') ∧
        kind = .Barrier mach_verify.segprod.B_CALL_FUN (alloc.vec.Vec.new Std.U64) args roots := by
  obtain ⟨ia, a2, k, hia, ha2, hk, kx, hp', hsp, args, roots, r8, ar1, ar2, haw, hr8, hws, hroots, hkind⟩ :=
    apply_call_ok h
  have hia2 : ia.val = 2 := by rw [hia]; decide
  rw [hia2] at ha2
  obtain ⟨a1, w1, xs, ara, ha1, hw1, hx, hav⟩ := (apply_words_ok haw).2 (by decide)
  exact ⟨a1, a2, k, ha1, ha2, hk, kx, hp', hsp, w1, xs, args, roots, r8, ara, ar1, ar2, hw1, hx, hav, hr8, hws,
    hroots, hkind⟩

/-- **The calls of a resolver**: `CallFunc` on the packed resolver's thunk, `CallRt ApplyMfa`, and `CallRt ApplyFun`. -/
def ResOp (op : beamc_core.mach.MachOp) : Prop :=
  (∃ func k, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok func ∧ op = .CallFunc func k) ∨
    (∃ k, op = .CallRt .ApplyMfa k) ∨
    ∃ k, op = .CallRt .ApplyFun k

namespace ResOp

variable {op : beamc_core.mach.MachOp}

theorem ne_jcc (h : ResOp op) (cond : beamc_core.mach.Cond) (l : Std.U32) : op ≠ .Jcc cond l := by
  rcases h with ⟨_, _, -, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> nofun

theorem ne_growStack (h : ResOp op) (n : Std.U32) : op ≠ .GrowStack n := by
  rcases h with ⟨_, _, -, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> nofun

/-- A `CallFunc` that is a resolver's is on the packed thunk. -/
theorem callFunc {f n : Std.U32} (h : ResOp (.CallFunc f n)) : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f := by
  rcases h with ⟨_, _, h, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
  exact h

/-- A `CallRt` that is a resolver's is `ApplyMfa` or `ApplyFun`. -/
theorem callRt {sym : beamc_core.mach.RtSym} {n : Std.U32} (h : ResOp (.CallRt sym n)) :
    sym = .ApplyMfa ∨ sym = .ApplyFun := by
  rcases h with ⟨_, _, -, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
  · exact .inl rfl
  · exact .inr rfl

end ResOp

/-- The barrier a tail resolver's call pushes. -/
def tailBar : beamc_core.mach.MachOp → Std.U32
  | .CallRt .ApplyFun _ => mach_verify.segprod.B_TAIL_FUN
  | .CallRt _ _ => mach_verify.segprod.B_TAIL_APPLY
  | _ => mach_verify.segprod.B_CALL_BIF

/-- **What a tail resolver's call did, whichever of the two it is** (`one_op_applyMfaPacked_tail`, `apply_mfa_tail_ok`):
the shape after it, the function's own frame exit, and the three steps, linked in a row from `prev`: a barrier whose
writes clobber the call's registers, the reloads, and the `End` that returns `rets[0]`. `q` is the producer as the
barrier's writes and roots were read, equal to `p` but for the resolver record. -/
theorem one_op_tailRes {op : beamc_core.mach.MachOp} (ho : ResOp op)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar op pos sp start on_path
      first prev sub = ok (.Ok .Done, p', ar', sp', on', first', prev', sub')) :
    mach_verify.segprod.tail_mfa_at p mf pos = ok true ∧
      mf.ops.val[pos.val + 3]? = some (.FrameExit mf.frame_size) ∧
      sp.val = -(mf.frame_size.val : Int) ∧ sp' = sp ∧
      ∃ (q : mach_verify.segprod.Prod) (barOp : Std.U32) (imm : alloc.vec.Vec Std.U64) (args : alloc.vec.Vec Std.U32)
        (roots : alloc.vec.Vec opt_verify.seg.Loc) (ws wx : alloc.vec.Vec opt_verify.seg.Write)
        (vs : alloc.vec.Vec Std.U32) (r8 : Std.U8) (nd : BeamcCore.Opt.ssa_sym.sym.Node) (v b x e : Std.U32)
        (ar1 ar2 ar3 ar3' ar4 : BeamcCore.Opt.ssa_sym.sym.Arena),
        (barOp = mach_verify.segprod.B_CALL_BIF ∨ barOp = mach_verify.segprod.B_TAIL_APPLY ∨
          barOp = mach_verify.segprod.B_TAIL_FUN) ∧
        ((∃ n, op = .CallRt .ApplyMfa n) → barOp = mach_verify.segprod.B_TAIL_APPLY) ∧
        SegprodTrace.Rest p q ∧
        p.ri.rets.val[0]? = some r8 ∧
        mach_verify.segprod.call_clobbers q ar1
          (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 r8])) = ok (ws, ar2) ∧
        mach_verify.segprod.call_roots q mf ar2 pos sp = ok (roots, ar3) ∧
        mach_verify.segprod.frame_exit_writes mf ar3' sp (UScalar.hcast .I64 mf.frame_size) =
          ok (wx, ar4) ∧
        certcheck_mach.in_reg (UScalar.cast .U32 r8) = ok nd ∧
        ssa_sym.sym.Arena.intern ar4 nd = ok (v, ar') ∧ vs.val = [v] ∧
        b.val = p.steps.val.length ∧ x.val = p.steps.val.length + 1 ∧
        e.val = p.steps.val.length + 2 ∧
        p'.steps.val.length = p.steps.val.length + 3 ∧
        p'.steps.val[p.steps.val.length]? = some
          { SegprodTrace.fresh (.Barrier barOp imm args roots) ws with next := x } ∧
        p'.steps.val[p.steps.val.length + 1]? = some
          { SegprodTrace.fresh .Float wx with next := e } ∧
        p'.steps.val[p.steps.val.length + 2]? = some
          (SegprodTrace.fresh .End (alloc.vec.Vec.new _)) ∧
        p'.ends.val = p.ends.val ++ [(e, .Return vs)] := by
  rcases ho with ⟨func, k, hf, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨a1, k, m, f, n, barOp, -, -, -, -, ht, hbar, hfe, hsp, e, args, imm, roots, ws, wx, vs, r8, nd, v, b, x, e',
      ar1, ar2, ar3, ar4, hr8, hcc, hcr, -, -, hfw, hnd, hi, hvs, c1, c2, c3, c4, c5, c6, c7, c8, -⟩ :=
      one_op_applyMfaPacked_tail hf h
    refine ⟨?_, hfe, hsp, e, { p with resolved := some (m, f, n), resolver_pos := pos }, barOp,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ar3, _,
      hbar.elim (fun x => .inl x.1) (fun x => .inr (.inl x.1)), (fun ⟨_, h⟩ => by cases h),
      ⟨?_, ?_, ?_, ?_⟩, hr8, hcc, hcr, hfw,
      hnd, hi, hvs, c1, c2, c3, c4, c5, c6, c7, c8⟩
    · have pb : ∀ l, mach_verify.segprod.prop_block { p with resolved := some (m, f, n), resolver_pos := pos } mf l =
          mach_verify.segprod.prop_block p mf l := fun _ => rfl
      unfold mach_verify.segprod.tail_mfa_at at ht ⊢
      simp only [pb] at ht
      exact ht
    all_goals rfl
  · obtain ⟨h, e, -, -⟩ := SegprodTrace.one_op_applyMfa_done h
    obtain ⟨_, _, _, _, -, -, -, -, -, ht, hfe, hsp, _, _, _, args, roots, ws, wx, vs, r8, nd, v, b, x, e', _, _,
      ar1,
      ar2, ar3, ar4, -, -, -, -, hr8, hcc, hcr, hfw, hnd, hi, hvs, c1, c2, c3, c4, c5, c6, c7, c8, -⟩ :=
      apply_mfa_tail_ok h
    exact ⟨ht, hfe, hsp, e, p, mach_verify.segprod.B_TAIL_APPLY, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ar3, _,
      .inr (.inl rfl), fun _ => rfl, .refl p, hr8, hcc, hcr, hfw,
      hnd, hi, hvs, c1, c2, c3, c4, c5, c6, c7, c8⟩
  · obtain ⟨h, e, -, -⟩ := SegprodTrace.one_op_applyFun_done h
    obtain ⟨_, _, _, -, -, -, -, ht, hfe, hsp, _, _, args, roots, ws, wx, vs, r8, nd, v, b, x, e', _,
      ar1, ar2, ar3, ar4, -, -, -, hr8, hcc, hcr, hfw, hnd, hi, hvs, c1, c2, c3, c4, c5, c6, c7, c8, -⟩ :=
      apply_fun_tail_ok h
    exact ⟨ht, hfe, hsp, e, p, mach_verify.segprod.B_TAIL_FUN, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ar3, _,
      .inr (.inr rfl), (fun ⟨_, h⟩ => by cases h), .refl p, hr8, hcc, hcr, hfw,
      hnd, hi, hvs, c1, c2, c3, c4, c5, c6, c7, c8⟩

end BeamcProofs.RouteB.E2
