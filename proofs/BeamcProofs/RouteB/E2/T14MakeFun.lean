import BeamcProofs.RouteB.E2.Barrier

/-!
# E2 producer, T14 `CallRt MakeFun` (T14-MAKEFUN)

`segprod::rt_row_call` maps a `CallRt sym` whose `RT_ENTRIES` row is `Fresh` to one `Barrier` step.
For `MakeFun` (`LeaSym args[1], XEntry(f)`; `args[2] = k`; `args[3] = n`) that step is
`Barrier{B_MAKE_FUN, [f], x words 0..n}`, and the producer accepts it only when `k = np(f) − n`, `np(f)`
being the callee's parameter count from `sigs` (`check_program_cut` takes it from the source,
`entry_params`).

* `rt_row_call_fresh`: what a successful `rt_row_call` read and emitted, for any `sym`.
* `one_op_makeFun`: `one_op` on `CallRt MakeFun` is that `rt_row_call`, producer state unchanged.
* `rt_row_sound` / `rt_row_makeFun_row`: a row `rt_row` finds is a row of `RT_ENTRIES` with that key;
  `MakeFun`'s is `Fresh`, three arguments, barrier `BAR_MAKE_FUN`.
* `t14_makeFun`: all together: the step `Barrier{BAR_MAKE_FUN, [f], xreg_words n}` with `n` from
  `args[3]`, and the arity equation `k = np − n`.

What the registers hold at the call (`xentry_before` / `const_before` return the value the register
has at `pos`) is not stated here: that is `xentry_before_sound` / `const_before_sound`
(LOOKBACK-WRITERS, Lean half).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.E2

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)

theorem u32_u64_val (x : Std.U32) : (UScalar.cast .U64 x).val = x.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)

theorem u32_usize_val (x : Std.U32) : (UScalar.cast .Usize x).val = x.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)

theorem u64_u32_val (x : Std.U64) (h : x.val ≤ 65535) : (UScalar.cast .U32 x).val = x.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)

/-- A successful `rt_row_call`: the row is `Fresh`, the callee `f` comes from `xentry_before` on
`args[1]`, the x-register count `n` from `const_before` on `args[row.args]`, the user arity `k` from
`const_before` on `args[2]`, and `k = np − n` for the callee's parameter count `np` (`sigs[f]`). The
step is `Barrier{row.barrier, [f], xreg_words n, roots}`; the producer state is unchanged. -/
theorem rt_row_call_fresh {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (Std.U32 × Std.U32)} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize}
    {s : Std.I64} {sym : beamc_core.mach.RtSym} {o : mach_verify.segprod.Op}
    (h : mach_verify.segprod.rt_row_call p mf sigs ar pos s sym = ok (.Ok o, p', ar')) :
    p' = p ∧
    ∃ nt r, abi_names.native_thunk.NativeThunk.from_rt sym = ok nt ∧
      mach_verify.linear.table.rt_row nt = ok (some r) ∧
      r.result = .Fresh ∧ r.barrier ≠ 0#u32 ∧ r.suspends = false ∧
      0 < r.args.val ∧ r.args.val < p.ri.args.val.length ∧
    ∃ a1 f, p.ri.args.val[1]? = some a1 ∧ mach_verify.segprod.xentry_before mf pos a1 = ok (some f) ∧
    ∃ an n, p.ri.args.val[r.args.val]? = some an ∧
      mach_verify.segprod.const_before mf pos an = ok (some n) ∧ n.val ≤ 65535 ∧
    ∃ a2 k, p.ri.args.val[2]? = some a2 ∧ mach_verify.segprod.const_before mf pos a2 = ok (some k) ∧
    ∃ np fv, sigs.val[f.val]? = some (np, fv) ∧ n.val ≤ np.val ∧ k.val = np.val - n.val ∧
    ∃ args ar1, mach_verify.segprod.xreg_words ar (UScalar.cast .U32 n) = ok (.Ok args, ar1) ∧
    ∃ ws ar2 roots imm, mach_verify.segprod.call_clobbers p ar1
        (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 p.ri.cret])) = ok (ws, ar2) ∧
      mach_verify.segprod.call_roots p mf ar2 pos s = ok (roots, ar') ∧
      imm.val = [UScalar.cast .U64 f] ∧
      o = .Step (.Barrier r.barrier imm args roots) ws := by
  unfold mach_verify.segprod.rt_row_call at h
  obtain ⟨nt, hnt, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨orow, hrow, h⟩ := (bind_eq_ok _ _ _).mp h
  cases orow with
  | none => simp at h
  | some r =>
  dsimp only at h
  obtain ⟨na, hna, h⟩ := (bind_eq_ok _ _ _).mp h
  have ena : UScalar.cast .Usize r.args = na := by
    exact Result.ok_injective hna
  have vna : na.val = r.args.val := by
    rw [← ena]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  split at h
  · simp at h
  rename_i hb
  split at h
  · simp at h
  rename_i hs
  split at h
  · simp at h
  rename_i hn0
  split at h
  · simp at h
  rename_i hlt
  cases hres : r.result with
  | Own => simp only [hres] at h; simp at h
  | Resolver => simp only [hres] at h; simp at h
  | Fresh =>
  simp only [hres] at h
  obtain ⟨a1, ha1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o1 with
  | none => simp at h
  | some f =>
  dsimp only at h
  obtain ⟨an, han, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o2, ho2, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o2 with
  | none => simp at h
  | some n =>
  dsimp only at h
  split at h
  swap
  · simp at h
  rename_i hle
  obtain ⟨n32, hn32, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨a2, ha2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o3, ho3, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o3 with
  | none => simp at h
  | some k =>
  dsimp only at h
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · simp at h
  rename_i hf
  obtain ⟨i6, hi6, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨np, fv⟩, hsig, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if np < n32 then _ else _) = _ at h
  split at h
  · simp at h
  rename_i hnp
  obtain ⟨i7, hi7, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i8, hi8, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · simp at h
  rename_i hk
  obtain ⟨⟨r1, ar1⟩, hx, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨val, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  swap
  · dsimp only at h
    obtain ⟨r2, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := residual_err hr2
    simp at h
  dsimp only at h
  obtain ⟨cret, hcret, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨s1, hs1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ws, ar2⟩, hws, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨roots, ar3⟩, hroots, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i9, hi9, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  -- the lifted casts
  have en32 : UScalar.cast .U32 n = n32 := by
    exact Result.ok_injective hn32
  have e4 : UScalar.cast .Usize f = i4 := by
    exact Result.ok_injective hi4
  have e6 : UScalar.cast .Usize f = i6 := by
    exact Result.ok_injective hi6
  have e8 : UScalar.cast .U64 i7 = i8 := by
    exact Result.ok_injective hi8
  have ec : UScalar.cast .U32 p.ri.cret = cret := by
    exact Result.ok_injective hcret
  have es : Array.to_slice (Array.make 1#usize [cret]) = s1 := by
    exact Result.ok_injective hs1
  have e9 : UScalar.cast .U64 f = i9 := by
    exact Result.ok_injective hi9
  subst en32 e4 e6 e8 ec es e9
  -- values
  have hle' : n.val ≤ 65535 := by scalar_tac
  have vn : (UScalar.cast .U32 n).val = n.val := u64_u32_val n hle'
  have vf : (UScalar.cast .Usize f).val = f.val := u32_usize_val f
  have vi7 : (UScalar.cast .U64 i7).val = i7.val := u32_u64_val i7
  have hnp' : n.val ≤ np.val := by
    have : ¬ np.val < (UScalar.cast .U32 n).val := by exact hnp
    omega
  have vsub : i7.val = np.val - (UScalar.cast .U32 n).val := by
    have e := UScalar.sub_equiv np (UScalar.cast .U32 n)
    rw [hi7] at e
    obtain ⟨_, h1, _⟩ := e; omega
  have hk' : k = UScalar.cast .U64 i7 := by
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hk; exact hk
  have hkv : k.val = np.val - n.val := by rw [hk', vi7, vsub, vn]
  obtain ⟨hfi, hsig'⟩ := sidx_ok hsig
  have hsig2 : sigs.val[f.val]? = some (np, fv) := by
    rw [← vf, List.getElem?_eq_getElem hfi, hsig']
  have hlt' : r.args.val < p.ri.args.val.length := by
    have : ¬ na ≥ alloc.vec.Vec.len p.ri.args := hlt
    have hl : (alloc.vec.Vec.len p.ri.args).val = p.ri.args.val.length := by simp [alloc.vec.Vec.len]
    have : ¬ na.val ≥ (alloc.vec.Vec.len p.ri.args).val := by intro h'; exact this (by scalar_tac)
    omega
  have hpos : 0 < r.args.val := by
    have : na ≠ 0#usize := hn0
    have : na.val ≠ 0 := by intro h'; exact this (by scalar_tac)
    omega
  have han' : p.ri.args.val[r.args.val]? = some an := by rw [← vna]; exact vidx_some han
  refine ⟨rfl, nt, r, hnt, hrow, hres, ?_, ?_, by omega, hlt', a1, f, vidx_some ha1, ho1,
    an, n, han', ho2, hle', a2, k, vidx_some ha2, ho3, np, fv, hsig2, hnp', hkv,
    val, ar1, hx, ws, ar2, roots, v, hws, hroots, one_val hv, rfl⟩
  · exact hb
  · simpa using hs

/-- Partial-correctness induction for a loop that terminates by a measure, from `= ok`. -/
private theorem loop_ind {α β} (body : α → Result (ControlFlow α β)) (μ : α → Nat) (I : α → Prop)
    (Q : β → Prop)
    (hstep : ∀ x, I x → (∀ y, body x = ok (ControlFlow.done y) → Q y) ∧
      (∀ x', body x = ok (ControlFlow.cont x') → I x' ∧ μ x' < μ x)) :
    ∀ x y, I x → loop body x = ok y → Q y := by
  intro x
  induction h : μ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro y hx hl
    rw [loop.eq_1] at hl
    rw [bind_eq_ok] at hl
    obtain ⟨r, hr, hl⟩ := hl
    cases r with
    | done z => simp at hl; subst hl; exact (hstep x hx).1 z hr
    | cont x' =>
      simp only at hl
      obtain ⟨hi, hμ⟩ := (hstep x hx).2 x' hr
      exact ih (μ x') (h ▸ hμ) x' rfl y hi hl

/-! ## `rt_row`: the runtime table -/

theorem ctx_exc_class : mach_verify.linear.table.CTX_EXC_CLASS = ok 64#u16 := by
  unfold mach_verify.linear.table.CTX_EXC_CLASS; rfl
theorem ctx_exc_reason : mach_verify.linear.table.CTX_EXC_REASON = ok 128#u16 := by
  unfold mach_verify.linear.table.CTX_EXC_REASON; rfl
theorem ctx_exc_trace : mach_verify.linear.table.CTX_EXC_TRACE = ok 256#u16 := by
  unfold mach_verify.linear.table.CTX_EXC_TRACE; rfl
theorem ctx_stack_limit : mach_verify.linear.table.CTX_STACK_LIMIT = ok 16#u16 := by
  unfold mach_verify.linear.table.CTX_STACK_LIMIT; rfl
theorem ctx_saved_sp : mach_verify.linear.table.CTX_SAVED_SP = ok 2#u16 := by
  unfold mach_verify.linear.table.CTX_SAVED_SP; rfl

theorem ctx_exc : mach_verify.linear.table.CTX_EXC = ok 448#u16 := by
  unfold mach_verify.linear.table.CTX_EXC
  rw [ctx_exc_class, ctx_exc_reason, ctx_exc_trace]
  simp [lift]; rfl

theorem nt_eq_true {a b : BeamcCore.Mach.abi_names.native_thunk.NativeThunk}
    (h : abi_names.native_thunk.NativeThunk.Insts.CoreCmpPartialEqNativeThunk.eq a b = ok true) :
    a = b := by
  unfold abi_names.native_thunk.NativeThunk.Insts.CoreCmpPartialEqNativeThunk.eq at h
  cases a <;> cases b <;>
    simp_all [read_discriminant, BeamcCore.Mach.abi_names.native_thunk.NativeThunk.read_discriminant]

theorem aidx_mem {α} {n : Std.Usize} {a : Std.Array α n} {i : Std.Usize} {x : α}
    (h : Std.Array.index_usize a i = ok x) : x ∈ a.val := by
  unfold Std.Array.index_usize at h
  rcases hx : a.val[i.val]? with _ | y
  · have : a[i]? = a.val[i.val]? := rfl
    rw [this, hx] at h; simp at h
  · have : a[i]? = a.val[i.val]? := rfl
    rw [this, hx] at h
    cases Result.ok_injective h
    exact List.mem_of_getElem? hx

/-- **`rt_row` is sound** (for every key): a `Some r` is a row of `RT_ENTRIES` whose key is `k`. -/
theorem rt_row_sound {k : BeamcCore.Mach.abi_names.native_thunk.NativeThunk}
    {r : BeamcCore.Verify.mach_verify.linear.table.RtEntry}
    (h : mach_verify.linear.table.rt_row k = ok (some r)) :
    ∃ a, mach_verify.linear.table.RT_ENTRIES = ok a ∧ r ∈ a.val ∧ r.key = k := by
  unfold mach_verify.linear.table.rt_row mach_verify.linear.table.rt_row_loop at h
  let Q : Option BeamcCore.Verify.mach_verify.linear.table.RtEntry → Prop := fun y => ∀ r, y = some r →
    ∃ a, mach_verify.linear.table.RT_ENTRIES = ok a ∧ r ∈ a.val ∧ r.key = k
  refine loop_ind _ (fun i => 100 - i.val) (fun i => i.val ≤ 100) Q ?_ 0#usize (some r) (by simp) h r rfl
  intro i hi
  constructor
  · intro y hy r' hr'
    unfold mach_verify.linear.table.rt_row_loop.body at hy
    obtain ⟨a, ha, hy⟩ := (bind_eq_ok _ _ _).mp hy
    obtain ⟨s, hs, hy⟩ := (bind_eq_ok _ _ _).mp hy
    dsimp only at hy
    split at hy
    · have e := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at e
      subst e; simp at hr'
    · obtain ⟨e, he, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨b, hb, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hy
        obtain ⟨_, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
        simp at hy
      · simp only [↓reduceIte] at hy
        have e' := Result.ok_injective hy
        simp only [ControlFlow.done.injEq] at e'
        subst e'
        simp only [Option.some.injEq] at hr'
        subst hr'
        unfold mach_verify.linear.table.rt_entry_at at he
        obtain ⟨a2, ha2, he⟩ := (bind_eq_ok _ _ _).mp he
        exact ⟨a2, ha2, aidx_mem he, nt_eq_true hb⟩
  · intro i' hy
    unfold mach_verify.linear.table.rt_row_loop.body at hy
    obtain ⟨a, ha, hy⟩ := (bind_eq_ok _ _ _).mp hy
    obtain ⟨s, hs, hy⟩ := (bind_eq_ok _ _ _).mp hy
    dsimp only at hy
    split at hy
    · simp at hy
    rename_i hlt
    obtain ⟨e, he, hy⟩ := (bind_eq_ok _ _ _).mp hy
    obtain ⟨b, hb, hy⟩ := (bind_eq_ok _ _ _).mp hy
    cases b
    swap
    · simp at hy
    simp only [Bool.false_eq_true, ↓reduceIte] at hy
    obtain ⟨i2, hi2, hy⟩ := (bind_eq_ok _ _ _).mp hy
    have e' := Result.ok_injective hy
    simp only [ControlFlow.cont.injEq] at e'
    subst e'
    have v2 : i2.val = i.val + 1 := add1_val hi2
    have hl : i.val < 15 := by
      have es : Array.to_slice a = s := by
        exact Result.ok_injective hs
      subst es
      have : ¬ i.val ≥ (Slice.len (Array.to_slice a)).val := by intro h'; exact hlt (by scalar_tac)
      have hlen : (Slice.len (Array.to_slice a)).val = 15 := by
        simp [Slice.len, Array.to_slice]
      omega
    exact ⟨by omega, by omega⟩

/-- `MakeFun`'s row, read off the extracted `RT_ENTRIES` (`rt_row_sound`): `Fresh`, three arguments,
barrier `BAR_MAKE_FUN`, not suspending. -/
theorem rt_row_makeFun_row {r : BeamcCore.Verify.mach_verify.linear.table.RtEntry}
    (h : mach_verify.linear.table.rt_row .MakeFun = ok (some r)) :
    r.result = .Fresh ∧ r.args = 3#u8 ∧ r.barrier = mach_verify.linear.table.BAR_MAKE_FUN ∧
      r.suspends = false := by
  obtain ⟨a, ha, hmem, hkey⟩ := rt_row_sound h
  unfold mach_verify.linear.table.RT_ENTRIES at ha
  simp [ctx_exc, ctx_stack_limit, ctx_saved_sp, lift] at ha
  subst ha
  simp [Std.Array.make] at hmem
  rcases hmem with h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0 <;> simp_all

/-- `one_op` on `CallRt MakeFun` is `rt_row_call … MakeFun`; the walk state is unchanged. -/
theorem one_op_makeFun {safepoint}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .MakeFun safepoint) pos sp start on_path
      first prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub')) :
    sp' = sp ∧ on' = on_path ∧ first' = first ∧ prev' = prev ∧ sub' = sub ∧
      mach_verify.segprod.rt_row_call p mf sigs ar pos sp .MakeFun = ok (.Ok o, p', ar') := by
  unfold mach_verify.segprod.one_op at h
  dsimp only at h
  obtain ⟨⟨r, p1, ar1⟩, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  exact ⟨rfl, rfl, rfl, rfl, rfl, hc⟩

/-- **T14-MAKEFUN, the producer half**: a successful `one_op` on `CallRt MakeFun` read the callee `f`
off `LeaSym args[1], XEntry(f)` (`xentry_before`), the free-variable count `n` off `args[3]` and the
user arity `k` off `args[2]` (`const_before`), checked `k = np − n` against the callee's parameter
count `np` (`sigs[f]`), and emitted `Barrier{BAR_MAKE_FUN, [f], xreg_words n, roots}`, the producer
state unchanged. `MakeFun`'s row (three arguments, `BAR_MAKE_FUN`) is `rt_row_makeFun_row`. -/
theorem t14_makeFun {safepoint}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .MakeFun safepoint) pos sp start on_path
      first prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub')) :
    p' = p ∧ sp' = sp ∧
    ∃ a1 f, p.ri.args.val[1]? = some a1 ∧ mach_verify.segprod.xentry_before mf pos a1 = ok (some f) ∧
    ∃ a3 n, p.ri.args.val[3]? = some a3 ∧ mach_verify.segprod.const_before mf pos a3 = ok (some n) ∧
      n.val ≤ 65535 ∧
    ∃ a2 k, p.ri.args.val[2]? = some a2 ∧ mach_verify.segprod.const_before mf pos a2 = ok (some k) ∧
    ∃ np fv, sigs.val[f.val]? = some (np, fv) ∧ n.val ≤ np.val ∧ k.val = np.val - n.val ∧
    ∃ args ar1, mach_verify.segprod.xreg_words ar (UScalar.cast .U32 n) = ok (.Ok args, ar1) ∧
    ∃ ws roots imm, imm.val = [UScalar.cast .U64 f] ∧
      o = .Step (.Barrier mach_verify.linear.table.BAR_MAKE_FUN imm args roots) ws := by
  obtain ⟨hsp, -, -, -, -, hc⟩ := one_op_makeFun h
  obtain ⟨hp, nt, r, hnt, hrow, -, -, -, -, -, a1, f, ha1, hf, an, n, han, hn, hle, a2, k, ha2, hk,
    np, fv, hsig, hnp, hkv, args, ar1, hx, ws, ar2, roots, imm, -, -, himm, ho⟩ := rt_row_call_fresh hc
  have hnt' : nt = .MakeFun := by
    unfold abi_names.native_thunk.NativeThunk.from_rt at hnt
    exact (Result.ok_injective hnt).symm
  subst hnt'
  obtain ⟨-, hargs, hbar, -⟩ := rt_row_makeFun_row hrow
  rw [hargs] at han
  refine ⟨hp, hsp, a1, f, ha1, hf, an, n, by simpa using han, hn, hle, a2, k, ha2, hk, np, fv, hsig, hnp,
    hkv, args, ar1, hx, ws, roots, imm, himm, by rw [ho, hbar]⟩

end BeamcProofs.RouteB.E2
