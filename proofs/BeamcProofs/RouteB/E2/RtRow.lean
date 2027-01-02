import BeamcProofs.RouteB.E2.Apply
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.SsaSym.Extracted

/-!
# E2 producer, T14: `CallRt sym ⇒ Barrier{row}` by the runtime-entry table (L1)

The producer half of T14 (`segprod::rt_row_call`, V1b #1737): a runtime call whose symbol has a
row in `RT_ENTRIES` (`mach_verify::linear::table::rt_row`) is produced from that row.

* `rt_row_call_ok`: an accepted call has a row with a nonzero barrier, `suspends = false`,
  `0 < row.args < ri.args.len`, and its result is `Fresh`, `PrimDispatch` or `Arith` (a `Resolver` row,
  `ApplyMfa` / `ApplyFun`, is refused, `ERR_CALLRT`: #1737, Fable 01:31, E2-APPLYMFA-RESTATE):
  - **`Fresh`**: one `Barrier row.barrier [f] args roots` step, `f` the x-entry `LeaSym` of
    `ri.args[1]` before the call (`xentry_before`), `args` the first `n` X-register words, the
    writes `call_clobbers [cret]`; the producer is unchanged.
  - **`PrimDispatch`** (the shared primitive thunk): the opcode `code` of the descriptor
    `PrimDesc` loaded into `ri.args[1]` before the call (`prim_desc_before`, with its pairing key
    `key = code :: payload`, `encode::prim_key`) has an admitted row (`prim_row`,
    `ADMITTED_PRIMS`), and the call is that row's (`prim_query_call`): one
    `Barrier row.barrier key args roots` step (`prim_query_call_ok`).
  - **`Arith`** (`BifAdd`, `BifSub`): the slow path of a term `+` / `-` (`arith_call`), one
    `Barrier row.barrier [] [a, b, sp] []` step on the two operands and the stack pointer, the
    writes `call_clobbers [cret]` (`arith_call_ok`).
* `call_ind_ok` (with #1737's `one_op_callInd`): an accepted `CallInd reg` calls `cret`
  (`reg = cret`), the resolver is the op three back (`resolver_pos = pos - 3`) and
  `resolver_call_at` holds; no step: the resolver's record is cleared and the walk continues at
  `pos + 1`.
* `one_op_callRt_row`: `one_op` on `CallRt sym` for a symbol without its own rule is
  `rt_row_call`.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.E2

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)

/-! ## T14 `rt_row_call` -/

/-- **T14 `rt_row_call`**: an accepted runtime call has a row with a nonzero barrier, either not
`suspends` or `result = .Arith` (`BifMul`), `0 < row.args < ri.args.len`; a `Resolver` row is refused;
a `Fresh` row is one `Barrier row.barrier [f]` step on the first `n` X-register words; a `PrimDispatch`
row is the admitted primitive's row (`prim_query_call`) for the descriptor's opcode, keyed by the whole
descriptor; an `Arith` row is `arith_call`. -/
theorem rt_row_call_ok {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (Std.U32 × Std.U32)} {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize} {s : Std.I64}
    {sym : beamc_core.mach.RtSym} {o : mach_verify.segprod.Op} {p' : mach_verify.segprod.Prod}
    {ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : mach_verify.segprod.rt_row_call p mf sigs ar pos s sym = ok (.Ok o, p', ar')) :
    ∃ nt r, abi_names.native_thunk.NativeThunk.from_rt sym = ok nt ∧
      mach_verify.linear.table.rt_row nt = ok (some r) ∧
      r.barrier ≠ 0#u32 ∧ (r.suspends = false ∨ r.result = .Arith) ∧ 0 < r.args.val ∧ r.args.val < p.ri.args.val.length ∧
      ((∃ ra k, p.ri.args.val[r.args.val]? = some ra ∧
        mach_verify.segprod.count_before mf pos ra = ok (some k) ∧
      ((r.result = .Fresh ∧ p' = p ∧ k.val ≤ 65535 ∧
          ∃ r1 f, p.ri.args.val[1]? = some r1 ∧
            mach_verify.segprod.xentry_before mf pos r1 = ok (some f) ∧
          -- the closure's free count (#1737, T14-MAKEFUN): `args[2]` is `arity_src(f) - n`
          (∃ r2 k1 np x i7, p.ri.args.val[2]? = some r2 ∧
            mach_verify.segprod.const_before mf pos r2 = ok (some k1) ∧
            Slice.index_usize sigs (UScalar.cast .Usize f) = ok (np, x) ∧
            np - UScalar.cast .U32 k = ok i7 ∧ k1 = UScalar.cast .U64 i7) ∧
          ∃ args ar1, mach_verify.segprod.xreg_words ar (UScalar.cast .U32 k) = ok (.Ok args, ar1) ∧
          ∃ ws ar2 roots imm, mach_verify.segprod.call_clobbers p ar1
              (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 p.ri.cret])) = ok (ws, ar2) ∧
            mach_verify.segprod.call_roots p mf ar2 pos s = ok (roots, ar') ∧
            imm.val = [UScalar.cast .U64 f] ∧
            o = .Step (.Barrier r.barrier imm args roots) ws) ∨
       (r.result = .PrimDispatch ∧ p' = p ∧
          ∃ r1 code key prow i3 i4 i5 n_masked, p.ri.args.val[1]? = some r1 ∧
            mach_verify.segprod.prim_desc_before mf pos r1 = ok (some (code, key)) ∧
            mach_verify.linear.table.prim_row code = ok (some prow) ∧
            abi_names.PRIM_BRANCH_ONLY = ok i3 ∧
            i4 = k &&& i3 ∧ i5 = ~~~i3 ∧ n_masked = k &&& i5 ∧ n_masked.val ≤ 65535 ∧
            mach_verify.segprod.prim_query_call p mf ar pos s prow key (UScalar.cast .U32 n_masked) (i4 != 0#u64) =
              ok (.Ok o, ar')))) ∨
       (r.result = .Arith ∧ p' = p ∧
          mach_verify.segprod.arith_call p mf ar pos s r = ok (.Ok o, ar'))) := by
  unfold mach_verify.segprod.rt_row_call at h
  obtain ⟨nt, hnt, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ro, hro, h⟩ := (bind_eq_ok _ _ _).mp h
  cases ro with
  | none => have e := Result.ok_injective h; simp at e
  | some r =>
  try dsimp only at h
  obtain ⟨na, hna, h⟩ := (bind_eq_ok _ _ _).mp h
  have ena : UScalar.cast .Usize r.args = na := by
    first | exact Result.ok_injective hna | (simp only [lift] at hna; exact Result.ok_injective hna)
  have vna : na.val = r.args.val := by
    rw [← ena]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  by_cases hbar : r.barrier = 0#u32
  · rw [if_pos hbar] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
  rw [if_neg hbar] at h
  by_cases hsus : r.suspends = true
  · rw [if_pos hsus] at h
    obtain ⟨bne, hbne, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
    rename_i hnb
    have hres : r.result = .Arith := by
      unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at hbne
      obtain ⟨x, hx, hbne⟩ := (bind_eq_ok _ _ _).mp hbne
      have hne_false : bne = false := by
        cases hb : bne with
        | false => rfl
        | true => exact absurd hb hnb
      have hx' : x = true := by
        have e := Result.ok_injective hbne
        rw [hne_false] at e
        cases x with
        | false => simp at e
        | true => rfl
      subst hx'
      change mach_verify.linear.table.RtResult.Insts.CoreCmpPartialEqRtResult.eq r.result .Arith = ok true at hx
      unfold mach_verify.linear.table.RtResult.Insts.CoreCmpPartialEqRtResult.eq at hx
      have heq := Result.ok_injective hx
      cases hr : r.result with
      | Arith => rfl
      | Own => simp [hr, read_discriminant, BeamcCore.Verify.mach_verify.linear.table.RtResult.read_discriminant] at heq
      | Resolver => simp [hr, read_discriminant, BeamcCore.Verify.mach_verify.linear.table.RtResult.read_discriminant] at heq
      | Fresh => simp [hr, read_discriminant, BeamcCore.Verify.mach_verify.linear.table.RtResult.read_discriminant] at heq
      | PrimDispatch => simp [hr, read_discriminant, BeamcCore.Verify.mach_verify.linear.table.RtResult.read_discriminant] at heq
    split at h
    · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
    rename_i hna0
    try dsimp only at h
    split at h
    · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
    rename_i hlen
    have lenv : (alloc.vec.Vec.len p.ri.args).val = p.ri.args.val.length := by
      simp [alloc.vec.Vec.len]
    have na0 : 0 < na.val := by
      have : na ≠ 0#usize := hna0
      have : na.val ≠ 0 := fun e => this (by scalar_tac)
      omega
    have nal : na.val < p.ri.args.val.length := by
      have : ¬ na ≥ alloc.vec.Vec.len p.ri.args := hlen
      have : ¬ na.val ≥ (alloc.vec.Vec.len p.ri.args).val := by
        first | exact this | (intro c; exact this (by scalar_tac))
      omega
    rw [hres] at h
    dsimp only at h
    obtain ⟨⟨r2, ar1⟩, hq, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨nt, r, hnt, hro, hbar, .inr hres, by omega, by omega, .inr ⟨hres, rfl, hq⟩⟩
  · rw [if_neg hsus] at h
    have hsusf : r.suspends = false := by
      cases hs' : r.suspends with
      | false => rfl
      | true => exact absurd hs' hsus
    by_cases hna0 : na = 0#usize
    · rw [if_pos hna0] at h
      have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
    rw [if_neg hna0] at h
    try dsimp only at h
    by_cases hlen : na ≥ alloc.vec.Vec.len p.ri.args
    · rw [if_pos hlen] at h
      have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
    rw [if_neg hlen] at h
    have lenv : (alloc.vec.Vec.len p.ri.args).val = p.ri.args.val.length := by
      simp [alloc.vec.Vec.len]
    have na0 : 0 < na.val := by
      have : na ≠ 0#usize := hna0
      have : na.val ≠ 0 := fun e => this (by scalar_tac)
      omega
    have nal : na.val < p.ri.args.val.length := by
      have : ¬ na ≥ alloc.vec.Vec.len p.ri.args := hlen
      have : ¬ na.val ≥ (alloc.vec.Vec.len p.ri.args).val := by
        first | exact this | (intro c; exact this (by scalar_tac))
      omega
    refine ⟨nt, r, hnt, hro, hbar, .inl hsusf, by omega, by omega, ?_⟩
    split at h
    · have e := Result.ok_injective h; simp at e
    · -- Resolver: refused
      have e := Result.ok_injective h; simp at e
    · -- Fresh
      rename_i hres
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
      cases o1 with
      | none => have e := Result.ok_injective h; simp at e
      | some f =>
      try dsimp only at h
      obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨o2, ho2, h⟩ := (bind_eq_ok _ _ _).mp h
      cases o2 with
      | none => have e := Result.ok_injective h; simp at e
      | some k =>
      try dsimp only at h
      split at h
      swap
      · have e := Result.ok_injective h; simp at e
      rename_i hk
      obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨o3, ho3, h⟩ := (bind_eq_ok _ _ _).mp h
      cases o3 with
      | none => have e := Result.ok_injective h; simp at e
      | some k1 =>
      try dsimp only at h
      obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · have e := Result.ok_injective h; simp at e
      obtain ⟨i6, hi6, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨np, x⟩, hnp, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if np < n then _ else _) = _ at h
      split at h
      · have e := Result.ok_injective h; simp at e
      obtain ⟨i7, hi7, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i8, hi8, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · have e := Result.ok_injective h; simp at e
      rename_i hk1
      have e6 : UScalar.cast .Usize f = i6 := by
        first | exact Result.ok_injective hi6 | (simp only [lift] at hi6; exact Result.ok_injective hi6)
      have e8 : UScalar.cast .U64 i7 = i8 := by
        first | exact Result.ok_injective hi8 | (simp only [lift] at hi8; exact Result.ok_injective hi8)
      have hk1' : k1 = i8 := UScalar.eq_of_val_eq (by simpa using hk1)
      have hmain := h
      clear h
      subst e6 e8
      obtain ⟨⟨rx, ar1⟩, hx, h⟩ := (bind_eq_ok _ _ _).mp hmain
      try dsimp only at h
      obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
      rcases branch_cases hcf with ⟨args, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
      swap
      · try dsimp only at h
        obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨c', rfl⟩ := residual_err hr1
        have e := Result.ok_injective h
        simp at e
      try dsimp only at h
      obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨sl, hsl, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨ws, ar2⟩, hws, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      obtain ⟨⟨roots, ar3⟩, hroots, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      obtain ⟨i9, hi9, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have en : UScalar.cast .U32 k = n := by
        first | exact Result.ok_injective hn | (simp only [lift] at hn; exact Result.ok_injective hn)
      have ec : UScalar.cast .U32 p.ri.cret = c := by
        first | exact Result.ok_injective hc | (simp only [lift] at hc; exact Result.ok_injective hc)
      have es : Array.to_slice (Array.make 1#usize [c]) = sl := by
        first | exact Result.ok_injective hsl | (simp only [lift] at hsl; exact Result.ok_injective hsl)
      have e9 : UScalar.cast .U64 f = i9 := by
        first | exact Result.ok_injective hi9 | (simp only [lift] at hi9; exact Result.ok_injective hi9)
      subst en ec es e9
      have kle : k.val ≤ 65535 := by
        first | exact hk | exact UScalar.le_equiv.mp hk | (simp at hk; scalar_tac)
      refine .inl ⟨i2, k, by rw [← vna]; exact vidx_some hi2, ho2, Or.inl ⟨hres, rfl, kle, i1, f,
        vidx_some hi1, ho1, ⟨i3, k1, np, x, i7, vidx_some hi3, ho3, hnp, ?_, hk1'⟩,
        args, ar1, hx, ws, ar2, roots, v, hws, hroots, one_val hv, rfl⟩⟩
      first | exact hi7 | (rw [← en]; exact hi7)
    · -- PrimDispatch
      rename_i hres
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
      cases o1 with
      | none => have e := Result.ok_injective h; simp at e
      | some ck =>
      obtain ⟨code, key⟩ := ck
      try dsimp only at h
      obtain ⟨o2, ho2, h⟩ := (bind_eq_ok _ _ _).mp h
      cases o2 with
      | none => have e := Result.ok_injective h; simp at e
      | some prow =>
      try dsimp only at h
      obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨o3, ho3, h⟩ := (bind_eq_ok _ _ _).mp h
      cases o3 with
      | none => have e := Result.ok_injective h; simp at e
      | some k =>
      try dsimp only at h
      obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨nm, hnm, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · have e := Result.ok_injective h; simp at e
      rename_i hk
      obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨r2, ar1⟩, hq, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have en : UScalar.cast .U32 nm = n := by
        first | exact Result.ok_injective hn | (simp only [lift] at hn; exact Result.ok_injective hn)
      have e4 : k &&& i3 = i4 := by
        first | exact Result.ok_injective hi4 | (simp only [lift] at hi4; exact Result.ok_injective hi4)
      have e5 : ~~~i3 = i5 := by
        first | exact Result.ok_injective hi5 | (simp only [lift] at hi5; exact Result.ok_injective hi5)
      have enm : k &&& i5 = nm := by
        first | exact Result.ok_injective hnm | (simp only [lift] at hnm; exact Result.ok_injective hnm)
      subst en e4 e5 enm
      have kle : (k &&& ~~~i3).val ≤ 65535 := by
        have : ¬ (k &&& ~~~i3) > 65535#u64 := hk
        scalar_tac
      refine .inl ⟨i2, k, by rw [← vna]; exact vidx_some hi2, ho3, Or.inr ⟨hres, rfl, i1, code,
        key, prow, i3, _, _, _, vidx_some hi1, ho1, ho2, hi3, rfl, rfl, rfl, kle, hq⟩⟩
    · -- Arith
      rename_i hres
      obtain ⟨⟨r2, ar1⟩, hq, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact .inr ⟨hres, rfl, hq⟩

/-- **`arith_call`**: an accepted slow path of a term `+` / `-` / `*` is one `Barrier row.barrier [] args roots`
step, `a`, `b` the words of `ri.args[1]`, `ri.args[2]`, its writes `call_clobbers [cret]` (the barrier's result in `cret`).
If `row.collects || row.suspends` (`BifMul`), `args = [a, b]` and `roots = call_roots`; else (`BifAdd` / `BifSub`),
`args = [a, b, sp]` and `roots = []`. -/
theorem arith_call_ok {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize} {s : Std.I64}
    {row : BeamcCore.Verify.mach_verify.linear.table.RtEntry}
    {o : mach_verify.segprod.Op} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : mach_verify.segprod.arith_call p mf ar pos s row = ok (.Ok o, ar')) :
    ∃ r1 r2 a ar1 b ar2 ws ar3 imm args roots, p.ri.args.val[1]? = some r1 ∧
      mach_verify.segprod.reg p ar r1 s = ok (a, ar1) ∧ p.ri.args.val[2]? = some r2 ∧
      mach_verify.segprod.reg p ar1 r2 s = ok (b, ar2) ∧
      mach_verify.segprod.call_clobbers p ar2
        (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 p.ri.cret])) = ok (ws, ar3) ∧
      ((row.collects = true ∨ row.suspends = true) ∧ args.val = [a, b] ∧
          mach_verify.segprod.call_roots p mf ar3 pos s = ok (roots, ar') ∨
        row.collects = false ∧ row.suspends = false ∧
          (∃ n, mach_verify.segprod.sp_node ar3 s = ok (n, ar') ∧ args.val = [a, b, n]) ∧
          roots.val = []) ∧
      imm.val = [] ∧ o = .Step (.Barrier row.barrier imm args roots) ws := by
  have tail : ∀ {ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {a b : Std.U32},
      (do
        let (ws, ar3) ← mach_verify.segprod.call_clobbers p ar2
          (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 p.ri.cret]))
        let args ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U32) a
        let args1 ← alloc.vec.Vec.push args b
        let (ar4, args2, roots) ←
          if row.collects
          then do
            let (roots1, ar5) ← mach_verify.segprod.call_roots p mf ar3 pos s
            ok (ar5, args1, roots1)
          else
            if row.suspends
            then do
              let (roots1, ar5) ← mach_verify.segprod.call_roots p mf ar3 pos s
              ok (ar5, args1, roots1)
            else do
              let (i2, ar5) ← mach_verify.segprod.sp_node ar3 s
              let args3 ← alloc.vec.Vec.push args1 i2
              ok (ar5, args3, alloc.vec.Vec.new opt_verify.seg.Loc)
        ok (@core.result.Result.Ok mach_verify.segprod.Op Std.U16 (mach_verify.segprod.Op.Step
          (opt_verify.seg.StepKind.Barrier row.barrier (alloc.vec.Vec.new Std.U64) args2 roots) ws), ar4)) =
        ok (@core.result.Result.Ok mach_verify.segprod.Op Std.U16 o, ar') →
      ∃ ws ar3 imm args roots,
        mach_verify.segprod.call_clobbers p ar2
          (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 p.ri.cret])) = ok (ws, ar3) ∧
        ((row.collects = true ∨ row.suspends = true) ∧ args.val = [a, b] ∧
            mach_verify.segprod.call_roots p mf ar3 pos s = ok (roots, ar') ∨
          row.collects = false ∧ row.suspends = false ∧
            (∃ n, mach_verify.segprod.sp_node ar3 s = ok (n, ar') ∧ args.val = [a, b, n]) ∧
            roots.val = []) ∧
        imm.val = [] ∧ o = .Step (.Barrier row.barrier imm args roots) ws := by
    intro ar2 a b ht
    obtain ⟨⟨ws, ar3⟩, hws, ht⟩ := (bind_eq_ok _ _ _).mp ht
    try dsimp only at ht
    obtain ⟨v1, hv1, ht⟩ := (bind_eq_ok _ _ _).mp ht
    obtain ⟨v2, hv2, ht⟩ := (bind_eq_ok _ _ _).mp ht
    have hv1' : v1.val = [a] := by rw [vec_push_val hv1]; rfl
    have hv2' : v2.val = [a, b] := by rw [vec_push_val hv2, hv1']; rfl
    by_cases hc : row.collects = true
    · rw [if_pos hc] at ht
      obtain ⟨⟨ar4, args2, roots⟩, h1, ht⟩ := (bind_eq_ok _ _ _).mp ht
      obtain ⟨⟨roots1, ar5⟩, hr, h1⟩ := (bind_eq_ok _ _ _).mp h1
      have e1 := Result.ok_injective h1; simp only [Prod.mk.injEq] at e1; obtain ⟨rfl, rfl, rfl⟩ := e1
      have e := Result.ok_injective ht; simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨ws, ar3, _, v2, roots1, hws, .inl ⟨.inl hc, hv2', hr⟩, rfl, rfl⟩
    · rw [if_neg hc] at ht
      have hcf : row.collects = false := by cases h' : row.collects with | false => rfl | true => exact absurd h' hc
      by_cases hs : row.suspends = true
      · rw [if_pos hs] at ht
        obtain ⟨⟨ar4, args2, roots⟩, h1, ht⟩ := (bind_eq_ok _ _ _).mp ht
        obtain ⟨⟨roots1, ar5⟩, hr, h1⟩ := (bind_eq_ok _ _ _).mp h1
        have e1 := Result.ok_injective h1; simp only [Prod.mk.injEq] at e1; obtain ⟨rfl, rfl, rfl⟩ := e1
        have e := Result.ok_injective ht; simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨ws, ar3, _, v2, roots1, hws, .inl ⟨.inr hs, hv2', hr⟩, rfl, rfl⟩
      · rw [if_neg hs] at ht
        have hsf : row.suspends = false := by cases h' : row.suspends with | false => rfl | true => exact absurd h' hs
        obtain ⟨⟨ar4, args2, roots⟩, h1, ht⟩ := (bind_eq_ok _ _ _).mp ht
        obtain ⟨⟨n, ar5⟩, hn, h1⟩ := (bind_eq_ok _ _ _).mp h1
        obtain ⟨args3, hp, h1⟩ := (bind_eq_ok _ _ _).mp h1
        have e1 := Result.ok_injective h1; simp only [Prod.mk.injEq] at e1; obtain ⟨rfl, rfl, rfl⟩ := e1
        have e := Result.ok_injective ht; simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨ws, ar3, _, args3, _, hws, .inr ⟨hcf, hsf, ⟨n, hn, by rw [vec_push_val hp, hv2']; rfl⟩, rfl⟩, rfl, rfl⟩
  unfold mach_verify.segprod.arith_call at h
  try dsimp only at h
  by_cases hs0 : s = 0#i64
  · rw [if_pos hs0] at h
    by_cases hfm : mf.frame_size != 0#u32
    · rw [if_pos hfm] at h; have e := Result.ok_injective h; simp at e
    · rw [if_neg hfm] at h
      obtain ⟨j, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · have e := Result.ok_injective h; simp at e
      obtain ⟨b0, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      swap
      · have e := Result.ok_injective h; simp at e
      obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨a, ar1⟩, ha, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      obtain ⟨r2, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨b, ar2⟩, hb, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨sl, hsl, h⟩ := (bind_eq_ok _ _ _).mp h
      have ec : UScalar.cast .U32 p.ri.cret = c := by
        first | exact Result.ok_injective hc | (simp only [lift] at hc; exact Result.ok_injective hc)
      have es : Array.to_slice (Array.make 1#usize [c]) = sl := by
        first | exact Result.ok_injective hsl | (simp only [lift] at hsl; exact Result.ok_injective hsl)
      subst ec es
      obtain ⟨ws, ar3, imm, args, roots, hws, hbr, himm, ho⟩ := tail h
      exact ⟨r1, r2, a, ar1, b, ar2, ws, ar3, imm, args, roots, vidx_some hr1, ha, vidx_some hr2, hb, hws, hbr, himm, ho⟩
  · rw [if_neg hs0] at h
    obtain ⟨j, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
    obtain ⟨b0, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    swap
    · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨a, ar1⟩, ha, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨r2, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨b, ar2⟩, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨sl, hsl, h⟩ := (bind_eq_ok _ _ _).mp h
    have ec : UScalar.cast .U32 p.ri.cret = c := by
      first | exact Result.ok_injective hc | (simp only [lift] at hc; exact Result.ok_injective hc)
    have es : Array.to_slice (Array.make 1#usize [c]) = sl := by
      first | exact Result.ok_injective hsl | (simp only [lift] at hsl; exact Result.ok_injective hsl)
    subst ec es
    obtain ⟨ws, ar3, imm, args, roots, hws, hbr, himm, ho⟩ := tail h
    exact ⟨r1, r2, a, ar1, b, ar2, ws, ar3, imm, args, roots, vidx_some hr1, ha, vidx_some hr2, hb, hws, hbr, himm, ho⟩

/-- **`prim_query_call`**: an accepted call of an admitted primitive row with `nr` x-register results is one
`Barrier row.barrier key args roots` step (`key` the descriptor's, opcode and payload) on the first `n` X-register words.
Its writes are the call's clobbers (`cret` has no value) and the `nr` results (`xreg_results`), and the failure check right
after the call is folded into the propagation block (`exc_folds`). -/
theorem prim_query_call_ok {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize} {s : Std.I64}
    {row : mach_verify.linear.table.AdmittedPrim} {key : alloc.vec.Vec Std.U64} {n nr : Std.U32} {bo : Bool}
    {o : mach_verify.segprod.Op} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} (hr : row.result = .XRegs nr)
    (h : mach_verify.segprod.prim_query_call p mf ar pos s row key n bo = ok (.Ok o, ar')) :
    row.barrier ≠ 0#u32 ∧ (bo = true → row.branch_only = true) ∧
      (bo = false → mach_verify.segprod.exc_folds p mf pos 0#u64 = ok true) ∧
      ∃ args ar1, mach_verify.segprod.xreg_words ar n = ok (.Ok args, ar1) ∧
      ∃ ws0 ar2 ws ar3 roots,
        (if bo then
          mach_verify.segprod.call_clobbers p ar1
            (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 p.ri.cret])) = ok (ws0, ar2)
        else
          mach_verify.segprod.call_clobbers p ar1
            (Array.to_slice (Std.Array.empty Std.U32)) = ok (ws0, ar2)) ∧
        mach_verify.segprod.xreg_results ar2 ws0 nr = ok (ws, ar3) ∧
        mach_verify.segprod.call_roots p mf ar3 pos s = ok (roots, ar') ∧
        o = .Step (.Barrier row.barrier key args roots) ws := by
  unfold mach_verify.segprod.prim_query_call at h
  rw [hr] at h
  dsimp only at h
  split at h
  · have e := Result.ok_injective h; simp at e
  rename_i hbar
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · have e := Result.ok_injective h; simp at e
  cases bo with
  | true =>
    simp only [if_true] at h
    split at h
    swap
    · have e := Result.ok_injective h; simp at e
    rename_i hbo_row
    obtain ⟨⟨rx, ar1⟩, hx, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
    rcases branch_cases hcf with ⟨args, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
    swap
    · try dsimp only at h
      obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨c', rfl⟩ := residual_err hr1
      have e := Result.ok_injective h
      simp at e
    try dsimp only at h
    obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ar2, ws0⟩, hcc, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨sl, hsl, hcc⟩ := (bind_eq_ok _ _ _).mp hcc
    obtain ⟨⟨ws0', ar2'⟩, hws, hcc⟩ := (bind_eq_ok _ _ _).mp hcc
    have ec_pair := Result.ok_injective hcc
    simp only [Prod.mk.injEq] at ec_pair
    obtain ⟨rfl, rfl⟩ := ec_pair
    try dsimp only at h
    obtain ⟨⟨ws, ar3⟩, hxr, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨roots, ar4⟩, hroots, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have ec : UScalar.cast .U32 p.ri.cret = c := by
      first | exact Result.ok_injective hc | (simp only [lift] at hc; exact Result.ok_injective hc)
    have es : Array.to_slice (Array.make 1#usize [c]) = sl := by
      first | exact Result.ok_injective hsl | (simp only [lift] at hsl; exact Result.ok_injective hsl)
    subst ec es
    refine ⟨hbar, fun _ => by simpa using hbo_row, by simp, args, ar1, hx, ws0', ar2', ws, ar3, roots, by simpa using hws, hxr, hroots, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    swap
    · have e := Result.ok_injective h; simp at e
    rename_i hbt
    obtain rfl : b = true := hbt
    obtain ⟨⟨rx, ar1⟩, hx, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
    rcases branch_cases hcf with ⟨args, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
    swap
    · try dsimp only at h
      obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨c', rfl⟩ := residual_err hr1
      have e := Result.ok_injective h
      simp at e
    try dsimp only at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ar2, ws0⟩, hcc, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨sl, hsl, hcc⟩ := (bind_eq_ok _ _ _).mp hcc
    obtain ⟨⟨ws0', ar2'⟩, hws, hcc⟩ := (bind_eq_ok _ _ _).mp hcc
    have ec_pair := Result.ok_injective hcc
    simp only [Prod.mk.injEq] at ec_pair
    obtain ⟨rfl, rfl⟩ := ec_pair
    try dsimp only at h
    obtain ⟨⟨ws, ar3⟩, hxr, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨roots, ar4⟩, hroots, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have es : Array.to_slice (Std.Array.empty Std.U32) = sl := by
      first | exact Result.ok_injective hsl | (simp only [lift] at hsl; exact Result.ok_injective hsl)
    subst es
    refine ⟨hbar, by simp, fun _ => hb, args, ar1, hx, ws0', ar2', ws, ar3, roots, by simpa using hws, hxr, hroots, rfl⟩

/-- **`prim_query_call`** on a `Query` row: one `Barrier row.barrier key args roots` step, writing
`call_clobbers [cret]`, `bo = false`, `n = 2` for `IsFunctionArity` (code `2`), and `n = 3` for `NifStart` (code `49`). -/
theorem prim_query_call_query_ok {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize} {s : Std.I64}
    {row : mach_verify.linear.table.AdmittedPrim} {key : alloc.vec.Vec Std.U64} {n : Std.U32} {bo : Bool}
    {o : mach_verify.segprod.Op} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} (hr : row.result = .Query)
    (h : mach_verify.segprod.prim_query_call p mf ar pos s row key n bo = ok (.Ok o, ar')) :
    row.barrier ≠ 0#u32 ∧ bo = false ∧ (row.code = 2#u32 → n = 2#u32) ∧ (row.code = 49#u32 → n = 3#u32) ∧
      ∃ args ar1, mach_verify.segprod.xreg_words ar n = ok (.Ok args, ar1) ∧
      ∃ ws ar2 roots, mach_verify.segprod.call_clobbers p ar1
          (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 p.ri.cret])) = ok (ws, ar2) ∧
        mach_verify.segprod.call_roots p mf ar2 pos s = ok (roots, ar') ∧
        o = .Step (.Barrier row.barrier key args roots) ws := by
  unfold mach_verify.segprod.prim_query_call at h
  rw [hr] at h
  dsimp only at h
  split at h
  · have e := Result.ok_injective h; simp at e
  rename_i hbar
  cases bo with
  | true =>
    simp only [if_true] at h
    have e := Result.ok_injective h; simp at e
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    have hn2_imp : row.code = 2#u32 → n = 2#u32 := by
      intro hcode
      rw [hcode, if_pos rfl] at h
      by_cases hn2 : n = 2#u32
      · exact hn2
      · simp only [bne_iff_ne, ne_eq, hn2, not_false_eq_true, ite_true] at h
        have e := Result.ok_injective h; simp at e
    have hn3_imp : row.code = 49#u32 → n = 3#u32 := by
      intro hcode
      rw [hcode] at h
      simp only [show (49#u32 = 2#u32) ↔ False by decide, ite_false, ite_true] at h
      by_cases hn3 : n = 3#u32
      · exact hn3
      · simp only [bne_iff_ne, ne_eq, hn3, not_false_eq_true, ite_true] at h
        have e := Result.ok_injective h; simp at e
    replace h : (do
        let (r, ar1) ← mach_verify.segprod.xreg_words ar n
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let cret ← lift (UScalar.cast .U32 p.ri.cret)
          let s1 ← lift (Array.to_slice (Array.make 1#usize [ cret ]))
          let (ws, ar2) ← mach_verify.segprod.call_clobbers p ar1 s1
          let (roots, ar3) ← mach_verify.segprod.call_roots p mf ar2 pos s
          ok (core.result.Result.Ok (mach_verify.segprod.Op.Step
            (opt_verify.seg.StepKind.Barrier row.barrier key val roots) ws), ar3)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              mach_verify.segprod.Op (core.convert.FromSame Std.U16) residual
          ok (r1, ar1)) = ok (.Ok o, ar') := by
      repeat' split at h
      all_goals first | exact h | (have e := Result.ok_injective h; simp at e)
    obtain ⟨⟨rx, ar1⟩, hx, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
    rcases branch_cases hcf with ⟨args, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
    swap
    · try dsimp only at h
      obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨c', rfl⟩ := residual_err hr1
      have e := Result.ok_injective h
      simp at e
    try dsimp only at h
    obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨sl, hsl, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ws, ar2⟩, hws, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨roots, ar3⟩, hroots, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have ec : UScalar.cast .U32 p.ri.cret = c := by
      first | exact Result.ok_injective hc | (simp only [lift] at hc; exact Result.ok_injective hc)
    have es : Array.to_slice (Array.make 1#usize [c]) = sl := by
      first | exact Result.ok_injective hsl | (simp only [lift] at hsl; exact Result.ok_injective hsl)
    subst ec es
    exact ⟨hbar, rfl, hn2_imp, hn3_imp, args, ar1, hx, ws, ar2, roots, hws, hroots, rfl⟩

/-- **`prim_query_call`** on an `XRegsTail` row (both `bo = true` branch-only and `bo = false` `exc_folds`). -/
theorem prim_query_call_tail_ok {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize} {s : Std.I64}
    {row : mach_verify.linear.table.AdmittedPrim} {key : alloc.vec.Vec Std.U64} {n : Std.U32} {bo : Bool}
    {o : mach_verify.segprod.Op} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} (hr : row.result = .XRegsTail)
    (h : mach_verify.segprod.prim_query_call p mf ar pos s row key n bo = ok (.Ok o, ar')) :
    row.barrier ≠ 0#u32 ∧ 2 ≤ n.val ∧ (bo = true → row.branch_only = true) ∧
      (bo = false → mach_verify.segprod.exc_folds p mf pos 0#u64 = ok true) ∧
      ∃ nr, n - 1#u32 = ok nr ∧
      ∃ args ar1, mach_verify.segprod.xreg_words ar n = ok (.Ok args, ar1) ∧
      ∃ ws0 ar2 ws ar3 roots,
        (if bo then
          mach_verify.segprod.call_clobbers p ar1
            (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 p.ri.cret])) = ok (ws0, ar2)
        else
          mach_verify.segprod.call_clobbers p ar1
            (Array.to_slice (Std.Array.empty Std.U32)) = ok (ws0, ar2)) ∧
        mach_verify.segprod.xreg_results ar2 ws0 nr = ok (ws, ar3) ∧
        mach_verify.segprod.call_roots p mf ar3 pos s = ok (roots, ar') ∧
        o = .Step (.Barrier row.barrier key args roots) ws := by
  unfold mach_verify.segprod.prim_query_call at h
  rw [hr] at h
  dsimp only at h
  split at h
  · have e := Result.ok_injective h; simp at e
  rename_i hge
  obtain ⟨nr, hnr, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · have e := Result.ok_injective h; simp at e
  rename_i hbar
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · have e := Result.ok_injective h; simp at e
  cases bo with
  | true =>
    simp only [if_true] at h
    split at h
    swap
    · have e := Result.ok_injective h; simp at e
    rename_i hbo_row
    obtain ⟨⟨rx, ar1⟩, hx, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
    rcases branch_cases hcf with ⟨args, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
    swap
    · try dsimp only at h
      obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨c', rfl⟩ := residual_err hr1
      have e := Result.ok_injective h
      simp at e
    try dsimp only at h
    obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ar2, ws0⟩, hcc, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨sl, hsl, hcc⟩ := (bind_eq_ok _ _ _).mp hcc
    obtain ⟨⟨ws0', ar2'⟩, hws, hcc⟩ := (bind_eq_ok _ _ _).mp hcc
    have ec_pair := Result.ok_injective hcc
    simp only [Prod.mk.injEq] at ec_pair
    obtain ⟨rfl, rfl⟩ := ec_pair
    try dsimp only at h
    obtain ⟨⟨ws, ar3⟩, hxr, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨roots, ar4⟩, hroots, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have ec : UScalar.cast .U32 p.ri.cret = c := by
      first | exact Result.ok_injective hc | (simp only [lift] at hc; exact Result.ok_injective hc)
    have es : Array.to_slice (Array.make 1#usize [c]) = sl := by
      first | exact Result.ok_injective hsl | (simp only [lift] at hsl; exact Result.ok_injective hsl)
    subst ec es
    refine ⟨hbar, by scalar_tac, fun _ => by simpa using hbo_row, by simp, nr, hnr, args, ar1, hx, ws0', ar2', ws, ar3, roots, by simpa using hws, hxr, hroots, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    swap
    · have e := Result.ok_injective h; simp at e
    rename_i hbt
    obtain rfl : b = true := hbt
    obtain ⟨⟨rx, ar1⟩, hx, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
    rcases branch_cases hcf with ⟨args, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
    swap
    · try dsimp only at h
      obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨c', rfl⟩ := residual_err hr1
      have e := Result.ok_injective h
      simp at e
    try dsimp only at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ar2, ws0⟩, hcc, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨sl, hsl, hcc⟩ := (bind_eq_ok _ _ _).mp hcc
    obtain ⟨⟨ws0', ar2'⟩, hws, hcc⟩ := (bind_eq_ok _ _ _).mp hcc
    have ec_pair := Result.ok_injective hcc
    simp only [Prod.mk.injEq] at ec_pair
    obtain ⟨rfl, rfl⟩ := ec_pair
    try dsimp only at h
    obtain ⟨⟨ws, ar3⟩, hxr, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨roots, ar4⟩, hroots, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have es : Array.to_slice (Std.Array.empty Std.U32) = sl := by
      first | exact Result.ok_injective hsl | (simp only [lift] at hsl; exact Result.ok_injective hsl)
    subst es
    refine ⟨hbar, by scalar_tac, by simp, fun _ => hb, nr, hnr, args, ar1, hx, ws0', ar2', ws, ar3, roots, by simpa using hws, hxr, hroots, rfl⟩

/-- **A call of an admitted primitive is a `BAR_PRIM` barrier step.** -/
theorem prim_row_call_bar {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize} {s : Std.I64} {code : Std.U32}
    {row : mach_verify.linear.table.AdmittedPrim} {key : alloc.vec.Vec Std.U64} {n : Std.U32} {bo : Bool}
    {o : mach_verify.segprod.Op} (hr : mach_verify.linear.table.prim_row code = ok (some row))
    (h : mach_verify.segprod.prim_query_call p mf ar pos s row key n bo = ok (.Ok o, ar')) :
    ∃ args roots ws, o = .Step (.Barrier 7#u32 key args roots) ws := by
  rcases BeamcProofs.SsaSym.Ext.prim_row_result hr with hq | ht | ⟨nr, hx⟩
  · obtain ⟨-, -, -, -, args, _, -, ws, _, roots, -, -, ho⟩ := prim_query_call_query_ok hq h
    rw [BeamcProofs.SsaSym.Ext.prim_row_bar hr] at ho
    exact ⟨args, roots, ws, ho⟩
  · obtain ⟨-, -, -, -, _, _, args, _, -, _, _, ws, _, roots, -, -, -, ho⟩ := prim_query_call_tail_ok ht h
    rw [BeamcProofs.SsaSym.Ext.prim_row_bar hr] at ho
    exact ⟨args, roots, ws, ho⟩
  · obtain ⟨-, -, -, args, _, -, _, _, ws, _, roots, -, -, -, ho⟩ := prim_query_call_ok hx h
    rw [BeamcProofs.SsaSym.Ext.prim_row_bar hr] at ho
    exact ⟨args, roots, ws, ho⟩

/-! ## `call_ind`: the `CallInd` on the resolver right before it -/

theorem usub_val' {a b c : Std.Usize} (h : a - b = ok c) : c.val = a.val - b.val := by
  have := UScalar.sub_equiv a b
  rw [h] at this; simp at this; omega

/-- **T8 `call_ind`** (#1737, E2-APPLYMFA-RESTATE): an accepted `CallInd reg` calls `cret`, the
resolver is the op three back (`resolver_pos = pos - 3`, `≠ NOPOS`) with `resolver_call_at`, and
there is no step: `resolved` and `resolver_pos` are cleared, `last_callind := pos`, and the walk
goes on at `pos + 1`. -/
theorem call_ind_ok {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {pos : Std.Usize} {reg : Std.U8} {o : mach_verify.segprod.Op} {p' : mach_verify.segprod.Prod}
    (h : mach_verify.segprod.call_ind p mf pos reg = ok (.Ok o, p')) :
    reg = p.ri.cret ∧ p.resolver_pos ≠ mach_verify.segprod.NOPOS ∧ 3 ≤ pos.val ∧
      p.resolver_pos.val = pos.val - 3 ∧
      (mach_verify.segprod.resolver_call_at p mf p.resolver_pos = ok true ∨
        mach_verify.segprod.resolver_handler_call_at p mf p.resolver_pos = ok true) ∧
      (∃ i1, pos + 1#usize = ok i1 ∧ o = .Goto i1) ∧
      p' = { p with resolved := none, resolver_pos := mach_verify.segprod.NOPOS, last_callind := pos } := by
  unfold mach_verify.segprod.call_ind at h
  split at h
  · have e := Result.ok_injective h; simp at e
  rename_i hreg
  have hreg' : reg = p.ri.cret := by
    have h' := hreg; simp at h'
    first | exact UScalar.eq_equiv.mpr h' | (apply UScalar.val_injective; exact h') | scalar_tac
  split at h
  · have e := Result.ok_injective h; simp at e
  rename_i hnp
  split at h
  · have e := Result.ok_injective h; simp at e
  rename_i hpos
  have pos3 : 3 ≤ pos.val := by
    have : ¬ pos.val < 3 := by first | exact hpos | (intro c; exact hpos (by scalar_tac))
    omega
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have iv := usub_val' hi
  split at h
  · have e := Result.ok_injective h; simp at e
  rename_i hrp
  have hrp' : p.resolver_pos = i := by
    have h' := hrp; simp at h'
    first | exact UScalar.eq_equiv.mpr h' | (apply UScalar.val_injective; exact h') | scalar_tac
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  have hrpv : p.resolver_pos.val = pos.val - 3 := by rw [hrp', iv]; simp
  split at h
  · rename_i hbt
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine ⟨hreg', by simpa using hnp, pos3, hrpv, .inl ?_, ⟨i1, hi1, rfl⟩, rfl⟩
    first | (subst hbt; exact hb) | (simp only [hbt] at hb; exact hb) | (rw [← hbt]; exact hb)
  · obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    swap
    · have e := Result.ok_injective h; simp at e
    rename_i hbt1
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine ⟨hreg', by simpa using hnp, pos3, hrpv, .inr ?_, ⟨i1, hi1, rfl⟩, rfl⟩
    first | (subst hbt1; exact hb1) | (simp only [hbt1] at hb1; exact hb1) | (rw [← hbt1]; exact hb1)

variable {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
  {sigs : Slice (Std.U32 × Std.U32)} {atoms : Slice String} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
  {pos : Std.Usize} {sp : Std.I64} {start : Std.Usize} {on_path : alloc.vec.Vec Std.U32}
  {first prev : Std.U32} {sub : alloc.vec.Vec mach_verify.segprod.Task}
  {o : mach_verify.segprod.Op} {p' : mach_verify.segprod.Prod}
  {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {sp' : Std.I64} {on' : alloc.vec.Vec Std.U32}
  {first' prev' : Std.U32} {sub' : alloc.vec.Vec mach_verify.segprod.Task}

/-! ## `one_op` on a table row -/

/-- The runtime symbols without a rule of their own in `one_op`: their `CallRt` is
`rt_row_call`. -/
def RowSym : beamc_core.mach.RtSym → Prop
  | .RecvPeek | .RecvWait | .RecvRemove | .BifAdd | .BifSub | .BifMul | .BifDiv
  | .BifRem | .MakeFun | .Prim => True
  | _ => False

/-- **T14 dispatch**: `one_op` on `CallRt sym` for a `RowSym` is `rt_row_call`, the walk state
unchanged. -/
theorem one_op_callRt_row {sym : beamc_core.mach.RtSym} {k : Std.U32} (hs : RowSym sym)
    {r : core.result.Result mach_verify.segprod.Op Std.U16}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt sym k) pos sp start on_path
      first prev sub = ok (r, p', ar', sp', on', first', prev', sub')) :
    mach_verify.segprod.rt_row_call p mf sigs ar pos sp sym = ok (r, p', ar') ∧ sp' = sp ∧
      on' = on_path ∧ first' = first ∧ prev' = prev ∧ sub' = sub := by
  unfold mach_verify.segprod.one_op at h
  cases sym <;> simp only [RowSym] at hs <;>
  · try dsimp only at h
    obtain ⟨⟨r1, p1, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
    exact ⟨h1, rfl, rfl, rfl, rfl, rfl⟩

end BeamcProofs.RouteB.E2
