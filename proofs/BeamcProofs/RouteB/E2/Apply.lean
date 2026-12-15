import BeamcProofs.RouteB.E2.Barrier
import BeamcProofs.Opt.EscapeLoop

/-!
# E2 producer, T8 through the MFA resolver: `ApplyMfaPacked` + `CallInd` / `TailMfa` (L1)

The narrow first version of T8 (RULES (d), P1 01:30): `CallFunc` on the `ApplyMfaPacked` thunk
resolves the packed MFA constant loaded into `ri.args[1]` (`const_before`) and records it in
`p.resolved`; the following `CallInd` is one `Barrier B_CALL_BIF [m, f]` step on the first `n`
X registers (`xreg_words`), with the clobbers of a call returning in `rets[0]`.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.E2

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)

variable {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
  {sigs : Slice (Std.U32 × Std.U32)} {atoms : Slice String} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
  {pos : Std.Usize} {sp : Std.I64} {start : Std.Usize} {on_path : alloc.vec.Vec Std.U32}
  {first prev : Std.U32} {sub : alloc.vec.Vec mach_verify.segprod.Task}
  {o : mach_verify.segprod.Op} {p' : mach_verify.segprod.Prod}
  {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {sp' : Std.I64} {on' : alloc.vec.Vec Std.U32}
  {first' prev' : Std.U32} {sub' : alloc.vec.Vec mach_verify.segprod.Task}

/-- **T8 `CallInd`** after a resolved `ApplyMfaPacked`: one `Barrier B_CALL_BIF [m, f] args` step,
`args` the words of the first `n` X registers, the writes the clobbers of a call returning in
`rets[0]`. -/
theorem one_op_callInd {a : Std.U8} {b : Std.U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallInd a b) pos sp start on_path first
      prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub')) :
    p' = p ∧ sp' = sp ∧ ∃ m f n, p.resolved = some (m, f, n) ∧
      ∃ args ar1, mach_verify.segprod.xreg_words ar n = ok (.Ok args, ar1) ∧
      ∃ r0, p.ri.rets.val[0]? = some r0 ∧
      ∃ ws imm ar2 roots, mach_verify.segprod.call_clobbers p ar1
          (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 r0])) = ok (ws, ar2) ∧
        mach_verify.segprod.call_roots p mf ar2 pos sp = ok (roots, ar') ∧
        imm.val = [UScalar.cast .U64 m, UScalar.cast .U64 f] ∧
        o = .Step (.Barrier mach_verify.segprod.B_CALL_BIF imm args roots) ws := by
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  cases hres : p.resolved with
  | none =>
    rw [hres] at h
    have e := Result.ok_injective h
    simp at e
  | some x =>
  rw [hres] at h
  obtain ⟨m, f, n⟩ := x
  try dsimp only at h
  obtain ⟨⟨r, ar1⟩, hx, h⟩ := (bind_eq_ok _ _ _).mp h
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
  obtain ⟨r0, hr0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨c0, hc0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨sl, hsl, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ws, ar2⟩, hws, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨⟨roots, ar3⟩, hroots, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := e
  have ec : UScalar.cast .U32 r0 = c0 := by
    first | exact Result.ok_injective hc0 | (simp only [lift] at hc0; exact Result.ok_injective hc0)
  have es : Array.to_slice (Array.make 1#usize [c0]) = sl := by
    first | exact Result.ok_injective hsl | (simp only [lift] at hsl; exact Result.ok_injective hsl)
  have e1 : UScalar.cast .U64 m = i1 := by
    first | exact Result.ok_injective hi1 | (simp only [lift] at hi1; exact Result.ok_injective hi1)
  have e2 : UScalar.cast .U64 f = i2 := by
    first | exact Result.ok_injective hi2 | (simp only [lift] at hi2; exact Result.ok_injective hi2)
  subst ec es e1 e2
  exact ⟨rfl, rfl, m, f, n, rfl, args, ar1, hx, r0, vidx_some hr0, ws, v, ar2, roots, hws, hroots,
    two_val hv, rfl⟩

/-! ## `ApplyMfaPacked` -/

theorem push_step_resolved {p : mach_verify.segprod.Prod} {kind ws r p1}
    (h : mach_verify.segprod.push_step p kind ws = ok (r, p1)) : p1.resolved = p.resolved := by
  unfold mach_verify.segprod.push_step at h
  try simp only [] at h
  split at h
  · cases Result.ok_injective h; rfl
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h; rfl

theorem link_resolved {p : mach_verify.segprod.Prod} {first prev i p1 first1}
    (h : mach_verify.segprod.link p first prev i = ok (p1, first1)) : p1.resolved = p.resolved := by
  unfold mach_verify.segprod.link at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h; rfl
  · cases Result.ok_injective h; rfl

theorem push_end_resolved {p : mach_verify.segprod.Prod} {e : opt_verify.seg.SegEnd} {r p1}
    (h : mach_verify.segprod.push_end p e = ok (r, p1)) : p1.resolved = p.resolved := by
  unfold mach_verify.segprod.push_end at h
  obtain ⟨⟨r0, p0⟩, hps, h⟩ := (bind_eq_ok _ _ _).mp h
  have keep := push_step_resolved hps
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨v, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · obtain ⟨w, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    exact keep
  · obtain ⟨r1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    exact keep



theorem write_clone (w : opt_verify.seg.Write) :
    opt_verify.seg.Write.Insts.CoreCloneClone.clone w = ok w := by
  obtain ⟨loc, val⟩ := w
  cases loc <;>
    simp [opt_verify.seg.Write.Insts.CoreCloneClone.clone, opt_verify.seg.Loc.Insts.CoreCloneClone.clone,
      core.clone.impls.CloneU32.clone, core.clone.impls.CloneU8.clone, lift] <;> rfl

/-- The copy loop after the resolver's `cret` clobber: the writes are `ws ++ rest`. -/
theorem one_op_loop0_ok {ws rest ws1 : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op_loop0 ws rest 0#usize = ok ws1) : ws1.val = ws.val ++ rest.val := by
  unfold mach_verify.segprod.one_op_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (z : alloc.vec.Vec opt_verify.seg.Write × Std.Usize) =>
      z.2.val ≤ rest.val.length ∧ z.1.val = ws.val ++ rest.val.take z.2.val)
    (fun y => y.val = ws.val ++ rest.val) ?_ ?_ _ _ ⟨by simp, by simp⟩ h
  · rintro ⟨w1, i⟩ ⟨w2, i2⟩ ⟨hle, hw⟩ step
    dsimp only at hle hw ⊢
    unfold mach_verify.segprod.one_op_loop0.body at step
    have lr : (alloc.vec.Vec.len rest).val = rest.val.length := by simp [alloc.vec.Vec.len]
    try simp only [] at step
    split at step
    · rename_i hlt
      obtain ⟨w, hw', step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨w', hcl, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨ws', hpush, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i', hi', step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [write_clone] at hcl
      cases Result.ok_injective hcl
      obtain ⟨hl, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hw'
      have iv := add1_val hi'
      refine ⟨by omega, ?_⟩
      rw [vec_push_val hpush, hw, iv, List.take_succ, List.getElem?_eq_getElem hl]
      simp
    · simp at step
  · rintro ⟨w1, i⟩ y ⟨hle, hw⟩ step
    dsimp only at hle hw
    unfold mach_verify.segprod.one_op_loop0.body at step
    have lr : (alloc.vec.Vec.len rest).val = rest.val.length := by simp [alloc.vec.Vec.len]
    try simp only [] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i hge
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e
      have : rest.val.length ≤ i.val := by
        have : ¬ i.val < (alloc.vec.Vec.len rest).val := by first | exact hge | simpa using hge
        omega
      rw [hw, List.take_of_length_le this]

/-- `link` only rewrites a step's `next`: every step keeps its kind and its writes. -/
theorem link_kind_writes {p : mach_verify.segprod.Prod} {first prev i p1 first1}
    (h : mach_verify.segprod.link p first prev i = ok (p1, first1)) :
    ∀ (b : Nat) (st : opt_verify.seg.SymStep), p.steps.val[b]? = some st →
      ∃ st', p1.steps.val[b]? = some st' ∧ st'.kind = st.kind ∧ st'.writes = st.writes := by
  intro b st hb
  unfold mach_verify.segprod.link at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨i1, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ss, back⟩, hm, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    obtain ⟨hi, hset⟩ := vec_index_mut_ok hm
    obtain ⟨hi', hss⟩ := vec_index_mut_val hm
    have hss' : ss = p.steps.val[i1.val]'hi' := hss
    have hset' := hset { ss with next := i }
    simp only at hset'
    show ∃ st', (back { ss with next := i }).val[b]? = some st' ∧ st'.kind = st.kind ∧
      st'.writes = st.writes
    rw [hset']
    by_cases e : b = i1.val
    · subst e
      rw [List.getElem?_eq_getElem hi] at hb
      cases Option.some.inj hb
      exact ⟨{ ss with next := i }, by simp [hi], by rw [hss'], by rw [hss']⟩
    · exact ⟨st, by rw [List.getElem?_set_ne (Ne.symm e), hb], rfl, rfl⟩
  · cases Result.ok_injective h
    exact ⟨st, hb, rfl, rfl⟩

/-- The packed MFA constant `k` decodes to `(m, f, n)` (16 bits each, `m` lowest). -/
def MfaDecode (k : Std.U64) (m f n : Std.U32) : Prop :=
  ∃ i4 i6 : Std.U64, (k >>> 16#i32) = ok i4 ∧ (k >>> 32#i32) = ok i6 ∧
    m = UScalar.cast .U32 (k &&& 65535#u64) ∧ f = UScalar.cast .U32 (i4 &&& 65535#u64) ∧
    n = UScalar.cast .U32 (i6 &&& 65535#u64)

/-- **T8 `CallFunc` on the `ApplyMfaPacked` thunk**: the packed MFA constant loaded into
`ri.args[1]` (`const_before`) is decoded into `(m, f, n)` and recorded in `resolved`; then either
* `TailMfa` (`tail_mfa_at`): one `Barrier B_CALL_BIF [m, f] args` step on the first `n` X registers
  with the clobbers of a call returning in `rets[0]`, and the segment ends `Return [rets[0]]`; or
* the resolver alone: one `Float` step clobbering `cret` and the call's caller-saved registers
  (the resolved code address has no machine tree); `CallInd` follows (`one_op_callInd`). -/
theorem one_op_applyMfaPacked {func k0 : Std.U32}
    (hf : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok func)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallFunc func k0) pos sp start on_path
      first prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub')) :
    sp' = sp ∧ ∃ a1 k m f n, p.ri.args.val[1]? = some a1 ∧
      mach_verify.segprod.const_before mf pos a1 = ok (some k) ∧ MfaDecode k m f n ∧
      p'.resolved = some (m, f, n) ∧ ∃ tail, mach_verify.segprod.tail_mfa_at
        { p with resolved := some (m, f, n) } mf pos = ok tail ∧
      ((tail = true ∧ o = .Done ∧ p'.ends.val.length = p.ends.val.length + 1 ∧
          ∃ args ar1 r0 ws ar2 imm, mach_verify.segprod.xreg_words ar n = ok (.Ok args, ar1) ∧
          p.ri.rets.val[0]? = some r0 ∧
          mach_verify.segprod.call_clobbers { p with resolved := some (m, f, n) } ar1
            (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 r0])) = ok (ws, ar2) ∧
          imm.val = [UScalar.cast .U64 m, UScalar.cast .U64 f] ∧
          ∃ roots ar3, mach_verify.segprod.call_roots { p with resolved := some (m, f, n) } mf ar2
            pos sp = ok (roots, ar3) ∧
          ∃ (b : Std.U32) (st : opt_verify.seg.SymStep), p'.steps.val[b.val]? = some st ∧
            st.kind = .Barrier mach_verify.segprod.B_CALL_BIF imm args roots ∧ st.writes = ws ∧
          ∃ n1 v1 vs, certcheck_mach.in_reg (UScalar.cast .U32 r0) = ok n1 ∧
            ssa_sym.sym.Arena.intern ar3 n1 = ok (v1, ar') ∧ vs.val = [v1] ∧
            ∃ e, p'.ends.val = p.ends.val ++ [(e, .Return vs)]) ∨
        (tail = false ∧ p' = { p with resolved := some (m, f, n) } ∧
          ∃ rest ws1, mach_verify.segprod.call_clobbers { p with resolved := some (m, f, n) } ar
            (Array.to_slice (Std.Array.empty Std.U32)) = ok (rest, ar') ∧
          ws1.val = { loc := .Reg (UScalar.cast .U32 p.ri.cret), val := opt_verify.seg.NONE } ::
            rest.val ∧ o = .Step .Float ws1)) := by
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  obtain ⟨t1, ht1, h⟩ := (bind_eq_ok _ _ _).mp h
  have v1 := u32_max_sub (by unfold mach_verify.segprod.THUNK_CALL_BIF_DIRECT at ht1; exact ht1)
  have v2 := u32_max_sub (by unfold mach_verify.segprod.THUNK_APPLY_MFA_PACKED at hf; exact hf)
  split at h
  · rename_i e
    exfalso
    have := congrArg UScalar.val e
    try simp at v1 v2
    omega
  obtain ⟨t2, ht2, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hf] at ht2
  cases Result.ok_injective ht2
  split at h
  swap
  · rename_i ne; exact absurd rfl ne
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
  obtain ⟨f, hf', h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i6, hi6, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i7, hi7, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have lift_eq : ∀ {α : Type} {x y : α}, (lift x : Result α) = ok y → x = y := by
    intro α x y hxy
    first | exact Result.ok_injective hxy | (simp only [lift] at hxy; exact Result.ok_injective hxy)
  have dec : MfaDecode k m f n := by
    refine ⟨i4, i6, hi4, hi6, ?_, ?_, ?_⟩
    · rw [← lift_eq hm, ← lift_eq hi3]
    · rw [← lift_eq hf', ← lift_eq hi5]
    · rw [← lift_eq hn, ← lift_eq hi7]
  obtain ⟨tail, htail, h⟩ := (bind_eq_ok _ _ _).mp h
  cases tail
  · -- the resolver alone
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨ws, hws, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨sl, hsl, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨rest, ar1⟩, hrest, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨ws1, hws1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := e
    have ec := lift_eq hc
    have es := lift_eq hsl
    subst ec es
    refine ⟨rfl, a1, k, m, f, n, vidx_some ha1, hk, dec, rfl, false, htail,
      .inr ⟨rfl, rfl, rest, ws1, hrest, ?_, rfl⟩⟩
    rw [one_op_loop0_ok hws1, vec_push_val hws]
    rfl
  · -- `TailMfa`
    simp only [↓reduceIte] at h
    obtain ⟨⟨r, ar1⟩, hx, h⟩ := (bind_eq_ok _ _ _).mp h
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
    obtain ⟨r0, hr0, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c0, hc0, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨sl, hsl, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ws, ar2⟩, hws, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨roots, ar3⟩, hroots, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨i9, hi9, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i10, hi10, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨r1, p1⟩, hps, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
    rcases branch_cases hcf1 with ⟨val1, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
    swap
    · try dsimp only at h
      obtain ⟨r2, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨c', rfl⟩ := residual_err hr2
      have e := Result.ok_injective h
      simp at e
    try dsimp only at h
    obtain ⟨⟨p2, first1⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨v1, ar4⟩, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨v2, hv2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨r2, p3⟩, hpe, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨cf2, hcf2, h⟩ := (bind_eq_ok _ _ _).mp h
    rcases branch_cases hcf2 with ⟨val2, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
    swap
    · try dsimp only at h
      obtain ⟨r3, hr3, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨c', rfl⟩ := residual_err hr3
      have e := Result.ok_injective h
      simp at e
    try dsimp only at h
    obtain ⟨⟨p4, first2⟩, hl2, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := e
    have ec := lift_eq hc0
    have es := lift_eq hsl
    have e9 := lift_eq hi9
    have e10 := lift_eq hi10
    subst ec es e9 e10
    obtain ⟨psteps, pidx, pends, -⟩ := push_step_ok hps
    have at1 : p1.steps.val[val1.val]? = some ⟨.Barrier mach_verify.segprod.B_CALL_BIF v args roots, ws,
        opt_verify.seg.NONE, opt_verify.seg.NONE, opt_verify.seg.NONE⟩ := by
      rw [psteps, pidx]; simp
    obtain ⟨st2, at2, k2, w2⟩ := link_kind_writes hl val1.val _ at1
    have at3 := push_end_prefix hpe val1.val st2 at2
    obtain ⟨st4, at4, k4, w4⟩ := link_kind_writes hl2 val1.val _ at3
    have ends3 : p3.ends.val = p.ends.val ++ [(val2, .Return v2)] := by
      rcases push_end_ok hpe with ⟨i, hi, e3⟩ | ⟨c', hc'⟩
      · cases hi
        rw [e3, link_ends hl, pends]
      · cases hc'
    have ends4 : p4.ends.val = p.ends.val ++ [(val2, .Return v2)] := by rw [link_ends hl2]; exact ends3
    have res4 : p4.resolved = some (m, f, n) := by
      rw [link_resolved hl2, push_end_resolved hpe, link_resolved hl, push_step_resolved hps]
    refine ⟨rfl, a1, k, m, f, n, vidx_some ha1, hk, dec, res4, true, htail,
      .inl ⟨rfl, rfl, by rw [ends4]; simp, args, ar1, r0, ws, ar2, v, hx, vidx_some hr0, hws,
        two_val hv, roots, ar3, hroots, val1, st4, at4, by rw [k4, k2], by rw [w4, w2], n1, v1, v2, hn1, hv1, one_val hv2,
        val2, ends4⟩⟩

end BeamcProofs.RouteB.E2
