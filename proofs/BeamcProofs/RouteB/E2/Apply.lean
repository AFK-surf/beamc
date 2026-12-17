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

/-- **T8 `CallInd`**: the step is `call_ind`'s (the resolver right before it, taken and
cleared; its inversions are `RouteB/E2/RtRow.lean`'s), the stack pointer unchanged. -/
theorem one_op_callInd {a : Std.U8} {b : Std.U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallInd a b) pos sp start on_path first
      prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub')) :
    sp' = sp ∧ mach_verify.segprod.call_ind p mf ar pos sp a = ok (.Ok o, p', ar') := by
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  obtain ⟨⟨r, p1, ar1⟩, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := e
  exact ⟨rfl, hc⟩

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

-- `one_op_applyMfaPacked` (T8 `CallFunc` on the `ApplyMfaPacked` thunk) is restated outside #1754:
-- its `TailMfa` branch now reloads the saved CSRs (`frame_exit_writes`) when the epilogue's
-- `FrameExit` follows, and the conclusion has to bind that op (`mf.ops[pos + 3]`). RULES.md
-- `E2-APPLYMFA-RESTATE`.

end BeamcProofs.RouteB.E2
