/-
Soundness of `verify_encoded` (V1.9, workflow E) for kind-0 steps on AArch64: the expectation
side. For a kind-0 step (`STEP_OP`, one op through `emit_op`) whose op is an `EffectOp` with an
`EncodedA64` block lemma, `a64::expect_step` re-emits exactly the words `emit_op` appends for the
op from a fresh emitter, with no field and no safepoint (`expect_a64_kind0`); `a64::check_step`
with no field and no safepoint is a plain comparison of those bytes with `.text` at the step's
address (`check_step_plain`).

A `MovRR` between integer registers may fuse with the next op (`fuse_mov`); the fused form
returns two ops, which `expect_step` rejects for a one-op step, so an accepted kind-0 `MovRR` did
not fuse (`emit_op_one_nofuse`).
-/
import BeamcProofs.Sim.MachToIsa.VerifyX86Kind0
import BeamcProofs.Sim.MachToIsa.A64EmitOp

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyA64

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err u8_slice_ne_false label_only_effect
  label_inside_one step_sps_effect vpush_ok bind_label_step_at record_sps_step_at)

/-! ## A one-op `MovRR` did not fuse -/

/-- A fusion test that answers `false` leaves the emitter alone. -/
theorem fuse_mov_false {e e2 : encode.aarch64.A64Emitter} {d a : Std.U8} {next : mach.MachOp}
    (h : encode.aarch64.A64Emitter.fuse_mov e d a next = ok (false, e2)) : e2 = e := by
  unfold encode.aarch64.A64Emitter.fuse_mov at h
  repeat' split at h
  all_goals first
    | (cases Result.ok_injective h; rfl)
    | (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h)

/-- `fuse_mov` with an FPR (or `sp` / `xzr`) operand answers `false`. -/
theorem fuse_mov_high (e : encode.aarch64.A64Emitter) (d a : Std.U8) (next : mach.MachOp)
    (h : 31 ≤ d.val ∨ 31 ≤ a.val) :
    encode.aarch64.A64Emitter.fuse_mov e d a next = ok (false, e) := by
  unfold encode.aarch64.A64Emitter.fuse_mov
  rcases h with h | h
  · rw [if_pos (show d >= 31#u8 from by show (31#u8 : Std.U8).val ≤ d.val; simpa using h)]
  · by_cases hd : d >= 31#u8
    · rw [if_pos hd]
    · rw [if_neg hd, if_pos (show a >= 31#u8 from by show (31#u8 : Std.U8).val ≤ a.val; simpa using h)]

/-- **An `emit_op` that consumed one op did not fuse**: the no-fusion premise of
`a64_emit_op_block` holds at that emitter. -/
theorem emit_op_one_nofuse {e e' : encode.aarch64.A64Emitter} {st st' : encode.aarch64.OpsState}
    {ops : Slice mach.MachOp} {i : Std.Usize} {pb : Std.U32} {op : mach.MachOp}
    (hop : ops.val[i.val]? = some op)
    (h : encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st')) :
    ∀ d s next, op = .MovRR d s → ops.val[i.val + 1]? = some next →
      encode.aarch64.A64Emitter.fuse_mov e d s next = ok (false, e) := by
  intro d s next hm hnext
  subst hm
  by_cases hhi : 31 ≤ d.val ∨ 31 ≤ s.val
  · exact fuse_mov_high e d s next hhi
  have hd : d.val < 31 := by omega
  have hs : s.val < 31 := by omega
  have hmax := usize_max_ge
  have hp := ops.property
  have hlen1 : i.val + 1 < ops.val.length := (List.getElem?_eq_some_iff.mp hnext).1
  unfold encode.aarch64.emit_op at h
  rw [slice_index_ok' ops i _ hop, bind_ok] at h
  simp only [fpr_lt d hd, fpr_lt s hs, ite_false] at h
  obtain ⟨i1, hi1, vi1⟩ := uadd_ok i 1#usize (by simp; scalar_tac)
  rw [hi1, bind_ok] at h
  have hlt : i1 < Slice.len ops := by
    show i1.val < ops.val.length; simp at vi1; omega
  have hix : Slice.index_usize ops i1 = ok next :=
    slice_index_ok' ops i1 next (by simp at vi1; rw [vi1]; exact hnext)
  simp only [hlt, ite_true, hix, bind_ok] at h
  obtain ⟨⟨e1, fz⟩, hblk, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨b, e2⟩, hf, hblk⟩ := (bind_eq_ok _ _ _).mp hblk
  have hx := Result.ok_injective hblk
  simp only [Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  cases b with
  | true =>
    try simp only [bind_ok, ite_true, ↓reduceIte] at h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    exact absurd (congrArg UScalar.val this.1) (by simp)
  | false =>
    rw [hf, fuse_mov_false hf]

/-! ## `rule_op` / `a64_rule` on a kind-0 effect step -/

/-- The first element of an accepted range index `v[a..b]` with `a < b` is `v[a]`. -/
theorem range_get0 {α : Type} {v : alloc.vec.Vec α} {a b : Std.Usize} {sub : Slice α} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice α) v
      { start := a, «end» := b } = ok sub)
    (hab : a.val < b.val) (hx : v.val[a.val]? = some x) : sub.val[0]? = some x := by
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  split at h
  · rename_i hc
    have hb : b.val ≤ v.slice.val.length := by
      have := hc.2; simpa [Slice.length, alloc.vec.Vec.deref] using this
    have h' := Result.ok_injective h
    rw [← h', Slice.from_val, List.getElem?_slice _ _ _ _ ⟨hb, by omega⟩]
    exact hx
  · simp at h

/-- The one-element slice `[x]`. -/
def slice1 {α : Type} (x : α) : Slice α := Slice.from [x] (by scalar_tac)

@[simp] theorem slice1_val {α : Type} (x : α) : (slice1 x).val = [x] := by simp [slice1]

/-- An accepted range index `v[a..a+1]` is the one-element slice `[v[a]]`. -/
theorem range_one {α : Type} {v : alloc.vec.Vec α} {a b : Std.Usize} {sub : Slice α} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice α) v
      { start := a, «end» := b } = ok sub)
    (hab : b.val = a.val + 1) (hx : v.val[a.val]? = some x) : sub = slice1 x := by
  have h0 := range_get0 h (by omega) hx
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  split at h
  · rename_i hc
    have hb : b.val ≤ v.slice.val.length := by
      have := hc.2; simpa [Slice.length, alloc.vec.Vec.deref] using this
    have h' := Result.ok_injective h
    have hl : sub.val.length = 1 := by
      rw [← h', Slice.from_val, List.slice_length]; omega
    rw [Slice.eq_iff, slice1_val]
    match hs : sub.val, hl with
    | [y], _ => rw [hs] at h0; simpa using h0
  · simp at h

/-- `a64_rule` on a kind-0 effect step is `emit_op` from the given emitter; when it consumed one
op, it appended a block of the op and left the rest of the state alone. -/
theorem a64_rule_kind0 {f : mach.PhysMachFunction} {s : encode.verify.Step}
    {em em' : encode.verify.a64.A64Em} {state state' : encode.verify.a64.State} {wide : Bool}
    {r : core.result.Result Std.Usize BeamcCore.Opt.CompileError} {op : mach.MachOp}
    (hk : s.kind = encode.verify.STEP_OP) (hc : s.count = 1#u32)
    (hop : f.ops.val[s.first.val]? = some op) (hE : EffectOp op) (hF : EncodedA64 op)
    (hb : em.e.buf.val.length + 20 ≤ U32.max)
    (hr : encode.verify.a64.a64_rule f s em state wide = ok (r, em', state'))
    (h1 : r = .Ok 1#usize) :
    em'.st = em.st ∧ em'.relocs = em.relocs ∧ em'.prim_fixups = em.prim_fixups ∧
      em'.tbz = em.tbz ∧ em'.fields = em.fields ∧
      ∃ ws, em'.e.buf.val = em.e.buf.val ++ (ws.map le32).flatten ∧
        BlockA64 ws (effOp op) (EffPre op) := by
  have hop' : (alloc.vec.Vec.deref f.ops).val[(UScalar.cast .Usize s.first).val]? = some op := by
    simpa [alloc.vec.Vec.deref] using hop
  have hne : ∀ k : Std.U8, k.val ≠ 0 → ¬ (s.kind = k) := by
    intro k hk' h; apply hk'; rw [← h, hk]; simp [encode.verify.STEP_OP]
  unfold encode.verify.a64.a64_rule at hr
  rw [if_neg (hne encode.verify.STEP_GROW (by simp [encode.verify.STEP_GROW])),
    if_neg (hne encode.verify.STEP_GROW_CALL (by simp [encode.verify.STEP_GROW_CALL])),
    if_neg (hne encode.verify.STEP_A64_PRIM_SITE (by simp [encode.verify.STEP_A64_PRIM_SITE])),
    if_neg (hne encode.verify.STEP_PRIM (by simp [encode.verify.STEP_PRIM])),
    if_neg (hne encode.verify.STEP_A64_SETUP (by simp [encode.verify.STEP_A64_SETUP])),
    if_neg (hne encode.verify.STEP_SITES (by simp [encode.verify.STEP_SITES])),
    if_neg (hne encode.verify.STEP_A64_PAIR (by simp [encode.verify.STEP_A64_PAIR])),
    if_neg (hne encode.verify.STEP_RT (by simp [encode.verify.STEP_RT])),
    if_neg (hne encode.verify.STEP_TABLE (by simp [encode.verify.STEP_TABLE])), if_pos hk] at hr
  unfold encode.verify.a64.rule_op at hr
  simp only [lift, bind_ok] at hr
  obtain ⟨en, hen, hr⟩ := (bind_eq_ok _ _ _).mp hr
  have ven := uadd_val hen
  obtain ⟨sub, hsub, hr⟩ := (bind_eq_ok _ _ _).mp hr
  have hop0 : sub.val[(0#usize : Std.Usize).val]? = some op :=
    range_get0 hsub (by rw [ven, hc]; simp) (by simpa using hop)
  obtain ⟨⟨n, ae, os⟩, hrun, hr⟩ := (bind_eq_ok _ _ _).mp hr
  have hr' := Result.ok_injective hr
  simp only [Prod.mk.injEq] at hr'
  obtain ⟨hr1, hr2, -⟩ := hr'
  subst hr2
  rw [h1] at hr1
  have hn : n = 1#usize := by injection hr1
  subst hn
  have hnf := emit_op_one_nofuse hop0 hrun
  obtain ⟨e'', ws, run, buf, blk⟩ := a64_emit_op_block em.e em.st sub
    0#usize 0#u32 op hop0 (straight_of_effectOp hE) hF hnf hb
  rw [run] at hrun
  have he := Result.ok_injective hrun
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl, rfl⟩ := he
  exact ⟨rfl, rfl, rfl, rfl, rfl, ws, buf, blk⟩

/-! ## The loops of `expect_step` on empty bookkeeping -/

theorem step_loop0_nil (v v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec Std.U8) (hv : v.val = [])
    (fields : alloc.vec.Vec encode.verify.a64.Field) :
    encode.verify.a64.expect_step_loop0 v v1 v2 fields 0#usize = ok fields := by
  unfold encode.verify.a64.expect_step_loop0; rw [loop]
  have : ¬ ((0#usize : Std.Usize) < alloc.vec.Vec.len v) := by
    intro hc; have : (0#usize : Std.Usize).val < v.val.length := hc; simp [hv] at this
  simp only [encode.verify.a64.expect_step_loop0.body, bind_ok, this, ite_false]

theorem step_loop1_nil (v : alloc.vec.Vec (Std.U32 × Std.U32)) (hv : v.val = [])
    (fields : alloc.vec.Vec encode.verify.a64.Field) :
    encode.verify.a64.expect_step_loop1 v fields 0#usize = ok fields := by
  unfold encode.verify.a64.expect_step_loop1; rw [loop]
  have : ¬ ((0#usize : Std.Usize) < alloc.vec.Vec.len v) := by
    intro hc; have : (0#usize : Std.Usize).val < v.val.length := hc; simp [hv] at this
  simp only [encode.verify.a64.expect_step_loop1.body, bind_ok, this, ite_false]

theorem step_loop2_nil (v : alloc.vec.Vec encode.FuncFixup) (hv : v.val = [])
    (fields : alloc.vec.Vec encode.verify.a64.Field) :
    encode.verify.a64.expect_step_loop2 v fields 0#usize = ok fields := by
  unfold encode.verify.a64.expect_step_loop2; rw [loop]
  have : ¬ ((0#usize : Std.Usize) < alloc.vec.Vec.len v) := by
    intro hc; have : (0#usize : Std.Usize).val < v.val.length := hc; simp [hv] at this
  simp only [encode.verify.a64.expect_step_loop2.body, bind_ok, this, ite_false]

theorem step_loop3_nil (prog : mach.PhysMachProgram) (i : Std.U8) (v : alloc.vec.Vec encode.aarch64.RelocReq)
    (hv : v.val = []) (fields : alloc.vec.Vec encode.verify.a64.Field) (b : Bool) :
    encode.verify.a64.expect_step_loop3 prog i v fields 0#usize b = ok (fields, b) := by
  unfold encode.verify.a64.expect_step_loop3; rw [loop]
  have : ¬ ((0#usize : Std.Usize) < alloc.vec.Vec.len v) := by
    intro hc; have : (0#usize : Std.Usize).val < v.val.length := hc; simp [hv] at this
  simp only [encode.verify.a64.expect_step_loop3.body, bind_ok, this, ite_false]

theorem step_loop4_nil (wide : Bool) (v : alloc.vec.Vec encode.prim_table.PrimFixup)
    (hv : v.val = []) (fields : alloc.vec.Vec encode.verify.a64.Field) :
    encode.verify.a64.expect_step_loop4 wide v fields 0#usize = ok fields := by
  unfold encode.verify.a64.expect_step_loop4; rw [loop]
  have : ¬ ((0#usize : Std.Usize) < alloc.vec.Vec.len v) := by
    intro hc; have : (0#usize : Std.Usize).val < v.val.length := hc; simp [hv] at this
  simp only [encode.verify.a64.expect_step_loop4.body, bind_ok, this, ite_false]

theorem step_loop5_nil (v : alloc.vec.Vec encode.Relocation) (hv : v.val = [])
    (fields : alloc.vec.Vec encode.verify.a64.Field) :
    encode.verify.a64.expect_step_loop5 v fields 0#usize = ok fields := by
  unfold encode.verify.a64.expect_step_loop5; rw [loop]
  have : ¬ ((0#usize : Std.Usize) < alloc.vec.Vec.len v) := by
    intro hc; have : (0#usize : Std.Usize).val < v.val.length := hc; simp [hv] at this
  simp only [encode.verify.a64.expect_step_loop5.body, bind_ok, this, ite_false]

/-! ## The expectation of a kind-0 effect step -/

set_option maxHeartbeats 800000 in
/-- **`expect_step` on a kind-0 effect step**: the expectation is the words `emit_op` appends for
the op, a block of it, with no field and no safepoint. -/
theorem expect_a64_kind0 {prog : mach.PhysMachProgram} {f : mach.PhysMachFunction}
    {s : encode.verify.Step} {state state' : encode.verify.a64.State}
    {ex : encode.verify.a64.Expect} {op : mach.MachOp}
    (hk : s.kind = encode.verify.STEP_OP) (hc : s.count = 1#u32)
    (hop : f.ops.val[s.first.val]? = some op) (hE : EffectOp op) (hF : EncodedA64 op)
    (h : encode.verify.a64.expect_step prog f s state = ok (.Ok ex, state')) :
    ∃ ws, ex.bytes.val = (ws.map le32).flatten ∧ ex.fields.val = [] ∧ ex.sps.val = [] ∧
      BlockA64 ws (effOp op) (EffPre op) := by
  have hmax := usize_max_ge
  have hcnt : UScalar.cast .Usize s.count = 1#usize := UScalar.eq_of_val_eq (by rw [hc]; simp)
  have hop' : (alloc.vec.Vec.deref f.ops).val[(UScalar.cast .Usize s.first).val]? = some op := by
    simpa [alloc.vec.Vec.deref] using hop
  unfold encode.verify.a64.expect_step at h
  obtain ⟨first, hfirst, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨count, hcount, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective (hfirst : ok (UScalar.cast .Usize s.first) = ok first)
  cases Result.ok_injective (hcount : ok (UScalar.cast .Usize s.count) = ok count)
  rw [hcnt] at h
  vsplit
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  vsplit
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨e0, he0, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective (he0 : ok { buf := alloc.vec.Vec.new Std.U8 } = ok e0)
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [label_only_effect (by simpa [alloc.vec.Vec.deref] using hop) hE] at hb
  cases Result.ok_injective hb
  rw [if_neg (by simp)] at h
  obtain ⟨v, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, em, state1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Err e => branch_err e
  | Ok val =>
  branch_ok val
  by_cases hv1 : val = 1#usize
  swap
  · rw [if_pos (by simpa using hv1)] at h; verr_absurd
  subst hv1
  rw [if_neg (by simp)] at h
  obtain ⟨hst, hrel, hpf, htbz, hfl, ws, hbuf, hblk⟩ := a64_rule_kind0 hk hc hop hE hF
    (by simp [alloc.vec.Vec.new, U32.max_eq]) hr rfl
  vsplit
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  vsplit
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [label_inside_one _ _ _ (by simp)] at hb1
  cases Result.ok_injective hb1
  rw [if_neg (by simp)] at h
  obtain ⟨fl0, hfl0, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [step_loop0_nil _ _ _ (by rw [hst]; rfl)] at hfl0
  cases Result.ok_injective hfl0
  obtain ⟨fl1, hfl1, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [step_loop1_nil _ (by rw [htbz]; rfl)] at hfl1
  cases Result.ok_injective hfl1
  obtain ⟨fl2, hfl2, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [step_loop2_nil _ (by rw [hst]; rfl)] at hfl2
  cases Result.ok_injective hfl2
  obtain ⟨⟨fl3, ok1⟩, hfl3, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [step_loop3_nil _ _ _ (by rw [hst]; rfl)] at hfl3
  have e3 := Result.ok_injective hfl3
  simp only [Prod.mk.injEq] at e3
  obtain ⟨rfl, rfl⟩ := e3
  first
    | (dsimp only at h; rw [if_pos rfl] at h)
    | rw [if_pos rfl] at h
    | simp only [↓reduceIte] at h
    | skip
  obtain ⟨fl4, hfl4, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [step_loop4_nil _ _ (by rw [hpf]; rfl)] at hfl4
  cases Result.ok_injective hfl4
  obtain ⟨fl5, hfl5, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [step_loop5_nil _ (by rw [hrel]; rfl)] at hfl5
  cases Result.ok_injective hfl5
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨isc, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨sv, hsps, hsv⟩ := step_sps_effect (c := 1#usize) _ isc (by simp) hop' hE
  rw [hsps] at hr1
  cases Result.ok_injective hr1
  branch_ok sv
  have e4 := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e4
  obtain ⟨rfl, _⟩ := e4
  refine ⟨ws, ?_, (by show em.fields.val = []; rw [hfl]; rfl), hsv, hblk⟩
  show em.e.buf.val = _
  rw [hbuf]
  simp [alloc.vec.Vec.new]

/-! ## `check_step` with no fields -/

/-- With no field and no safepoint, an accepted `check_step` compares the code at `at` with the
expected bytes: they are a prefix of `.text` from `at`. -/
theorem check_step_plain {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {pc : Std.U32} {ex : encode.verify.a64.Expect} {n : Std.U32}
    (hf : ex.fields.val = []) (hs : ex.sps.val = [])
    (h : encode.verify.a64.check_step prog out prims w fi pc ex = ok (.Ok n, w')) :
    pc.val + ex.bytes.val.length ≤ out.text.val.length ∧
      ex.bytes.val <+: out.text.val.drop pc.val := by
  unfold encode.verify.a64.check_step at h
  have hfe : alloc.vec.Vec.is_empty ex.fields = ok true := by
    simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, hf]
  have hse : alloc.vec.Vec.is_empty ex.sps = ok true := by
    simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, hs]
  simp only [lift, bind_ok, hfe, hse, ite_true] at h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  have vi2 := uadd_val hi2
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  rename_i hle
  obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
  have vi5 := uadd_val hi5
  obtain ⟨sl, hsl, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [core.slice.index.SliceIndexRangeFullSlice.index, alloc.vec.Vec.index, bind_ok] at h
  obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  rename_i hb2f
  have hb2f' : b2 = false := by simpa using hb2f
  subst hb2f'
  have heq := u8_slice_ne_false hb2
  have hv : sl.val = ex.bytes.val := by rw [heq]; rfl
  have hle' : i2.val ≤ out.text.val.length := by
    by_contra hc
    exact hle (by show (alloc.vec.Vec.len out.text).val < i2.val; simp; omega)
  have hpc : (UScalar.cast .Usize pc).val = pc.val := by simp
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at hsl
  split at hsl
  · have hsl' := Result.ok_injective hsl
    have hsv : sl.val = List.slice (UScalar.cast .Usize pc).val i5.val out.text.val := by
      rw [← hsl', Slice.from_val]; rfl
    rw [hv, hpc] at hsv
    refine ⟨?_, ?_⟩
    · have hl := congrArg List.length hsv
      rw [List.slice_length] at hl
      rw [hpc] at vi2 vi5
      omega
    · rw [hsv]; exact List.take_prefix _ _
  · simp at hsl

/-! ## The walk: a step with an expectation was compared at its address -/

set_option hygiene false in
/-- `a64_step` up to its placement (`a64_place` accepted). -/
macro "a64_head" : tactic => `(tactic| (
  unfold encode.verify.a64.a64_step at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  vsplit
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, w1, c1⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases r with val | e
  rotate_left
  branch_err e
  branch_ok val
  step_head))

set_option hygiene false in
/-- The checked tail of an accepted `a64_step` with expectation `ex`. -/
macro "a64_tail" : tactic => `(tactic| (
  try dsimp only at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  vsplit
  iterate 10 obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r3, w2⟩, hs, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases r3 with n | e
  rotate_left
  branch_err e
  branch_ok n
  obtain ⟨⟨r4, o2⟩, hrs, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases r4 with u2 | e
  rotate_left
  branch_err e
  branch_ok u2
  step_fin
  refine ⟨by rw [record_sps_step_at hrs]; exact hv', ?_⟩
  intro e' he'
  cases he'
  exact ⟨_, n, w2, hs⟩))

set_option maxHeartbeats 800000 in
/-- **A step the walk accepted** recorded one placement `(fi, first, pc)` in `step_at`, and, if
it has an expectation, checked it (`check_step`) at that `pc`. -/
theorem a64_step_ok_out {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk}
    {o o' : encode.verify.WalkOut} {fi : Std.Usize}
    {s : encode.verify.Step} {c c' : encode.verify.Cursor} {ex : Option encode.verify.a64.Expect}
    (h : encode.verify.a64.a64_step prog out prims w o fi s c ex = ok (.Ok (), w', o', c')) :
    ∃ pc : Std.U32, o'.step_at.val = o.step_at.val ++ [(UScalar.cast .U32 fi, s.first, pc)] ∧
      ∀ e, ex = some e → ∃ w0 n w1,
        encode.verify.a64.check_step prog out prims w0 fi pc e = ok (.Ok n, w1) := by
  cases ex with
  | none =>
    a64_head
    split at h
    · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      verr_absurd
    · try dsimp only at h
      verr_absurd
  | some ex =>
    a64_head
    split at h
    · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      a64_tail
    · a64_tail

/-! ## The loops of `a64::walk_function` and `a64::prepare` -/

theorem walk_loop_false (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (prims : encode.prim_table.PrimTable) (w : encode.verify.Walk) (o : encode.verify.WalkOut)
    (fi : Std.Usize)
    (steps : Slice encode.verify.Step) (pre : Slice (Option encode.verify.a64.Expect))
    (c : encode.verify.Cursor) (s : Str) (s1 : String) (k : Std.Usize)
    {w' : encode.verify.Walk} {o' : encode.verify.WalkOut} {c' : encode.verify.Cursor} {b : Bool}
    {s' : Str} {s1' : String}
    (h : encode.verify.a64.walk_function_loop prog.atom_table prog.functions prog.exports
        prog.literals prog.on_load prog.records out.target out.atom_table out.text out.relocs
        out.funcs out.rodata out.relro out.literal_bss_size out.relro_relocs out.symbols
        out.stack_maps out.pcln out.reflection_atoms out.reds_sites out.step_addrs out.safepoint_rets prims w o fi
      steps pre c false s s1 k = ok (w', o', c', b, s', s1')) :
    b = false := by
  unfold encode.verify.a64.walk_function_loop at h
  rw [loop] at h
  obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [encode.verify.a64.walk_function_loop.body, Bool.false_eq_true, ite_false,
    ite_self] at hb
  cases Result.ok_injective hb
  dsimp only at h
  have h := Result.ok_injective h
  simp only [Prod.mk.injEq] at h
  exact h.2.2.2.1.symm

/-- **The walk's loop**: if it ends with `run_ok`, it only appended to `step_at`, and every step
from `k` on was accepted by `a64_step` into a `step_at` that the end result extends. -/
theorem walk_loop_all (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (prims : encode.prim_table.PrimTable) (fi : Std.Usize)
    (steps : Slice encode.verify.Step) (pre : Slice (Option encode.verify.a64.Expect)) :
    ∀ n (k : Std.Usize) (w : encode.verify.Walk) (o : encode.verify.WalkOut)
      (c : encode.verify.Cursor) (s : Str)
      (s1 : String) {w' : encode.verify.Walk} {o' : encode.verify.WalkOut}
      {c' : encode.verify.Cursor} {s' : Str} {s1' : String},
      steps.val.length - k.val = n →
      encode.verify.a64.walk_function_loop prog.atom_table prog.functions prog.exports
        prog.literals prog.on_load prog.records out.target out.atom_table out.text out.relocs
        out.funcs out.rodata out.relro out.literal_bss_size out.relro_relocs out.symbols
        out.stack_maps out.pcln out.reflection_atoms out.reds_sites out.step_addrs out.safepoint_rets prims w o fi
        steps pre c true s s1 k = ok (w', o', c', true, s', s1') →
      o.step_at.val <+: o'.step_at.val ∧
      ∀ j st e, k.val ≤ j → steps.val[j]? = some st → pre.val[j]? = some e →
        ∃ wj oj cj wj' oj' cj',
          encode.verify.a64.a64_step prog out prims wj oj fi st cj e = ok (.Ok (), wj', oj', cj') ∧
          oj'.step_at.val <+: o'.step_at.val := by
  intro n
  induction n with
  | zero =>
    intro k w o c s s1 w' o' c' s' s1' hn h
    have hge : ¬ (k < Slice.len steps) := by
      intro hc; have : k.val < steps.val.length := hc; omega
    unfold encode.verify.a64.walk_function_loop at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.a64.walk_function_loop.body, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    obtain ⟨_, rfl, _⟩ := h
    refine ⟨List.prefix_refl _, ?_⟩
    intro j st e hkj hst _
    have := (List.getElem?_eq_some_iff.mp hst).1
    omega
  | succ n ih =>
    intro k w o c s s1 w' o' c' s' s1' hn h
    have hlt : k < Slice.len steps := by
      show k.val < steps.val.length; omega
    unfold encode.verify.a64.walk_function_loop at h
    rw [loop] at h
    have hmax := usize_max_ge
    have hp := steps.property
    obtain ⟨k1, hk1, vk1⟩ := uadd_ok k 1#usize (by simp; scalar_tac)
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.a64.walk_function_loop.body, hlt, ite_true] at hb
    obtain ⟨step, hstep, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨e0, he0, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨⟨r, w1, o2, c1⟩, hr, hb⟩ := (bind_eq_ok _ _ _).mp hb
    cases r with
    | Err e =>
      have hstp : ok stp = ok (cont (w1, o2, c1, false, e.stage, e.message, k1)) := by
        rw [← hb]; simp [hk1]
      cases Result.ok_injective hstp
      dsimp only at h
      exact absurd (walk_loop_false prog out prims _ _ fi steps pre _ _ _ _ (by
        unfold encode.verify.a64.walk_function_loop; exact h)) (by simp)
    | Ok u =>
      have hstp : ok stp = ok (cont (w1, o2, c1, true, s, s1, k1)) := by
        rw [← hb]; simp [hk1]
      cases Result.ok_injective hstp
      dsimp only at h
      have hrest := ih k1 w1 o2 c1 s s1 (by simp at vk1; omega) (by
        unfold encode.verify.a64.walk_function_loop; exact h)
      cases u
      obtain ⟨pc, hpc, _⟩ := a64_step_ok_out hr
      refine ⟨List.IsPrefix.trans (by rw [hpc]; exact List.prefix_append _ _) hrest.1, ?_⟩
      intro j st e hkj hst he
      rcases Nat.lt_or_ge k.val j with hj | hj
      · exact hrest.2 j st e (by simp at vk1; omega) hst he
      · have hkj' : j = k.val := by omega
        subst hkj'
        obtain ⟨hi1, rfl⟩ := sidx_ok _ _ _ hstep
        obtain ⟨hi2, rfl⟩ := sidx_ok _ _ _ he0
        rw [List.getElem?_eq_getElem hi1, Option.some.injEq] at hst
        rw [List.getElem?_eq_getElem hi2, Option.some.injEq] at he
        subst hst he
        exact ⟨w, o, c, w1, o2, c1, hr, hrest.1⟩

theorem prepare_loop_false (prog : mach.PhysMachProgram) (prims : encode.prim_table.PrimTable)
    (f : mach.PhysMachFunction) (steps : Slice encode.verify.Step)
    (state : encode.verify.a64.State)
    (out : alloc.vec.Vec (Option encode.verify.a64.Expect)) (s : Str) (s1 : String) (k : Std.Usize)
    {out1 : alloc.vec.Vec (Option encode.verify.a64.Expect)} {b : Bool} {s' : Str} {s1' : String}
    (h : encode.verify.a64.prepare_loop prog.atom_table prog.functions prog.exports prog.literals
      prog.on_load prog.records prims steps f.id f.mod_atom f.fun_atom f.arity f.nparams f.nrets
      f.frame_size f.saved_csr_mask f.num_labels f.ops f.jump_tables f.safepoints f.regalloc
      f.regalloc_source f.prims state out false s s1 k = ok (out1, b, s', s1')) :
    b = false := by
  unfold encode.verify.a64.prepare_loop at h
  rw [loop] at h
  obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [encode.verify.a64.prepare_loop.body, Bool.false_eq_true, ite_false, ite_self] at hb
  cases Result.ok_injective hb
  dsimp only at h
  have h := Result.ok_injective h
  simp only [Prod.mk.injEq] at h
  exact h.2.1.symm

/-- **The preparation loop**: if it ends with `run_ok`, each step from `k` on has its
expectation at its index, produced by `prepare_step` from some state. -/
theorem prepare_loop_all (prog : mach.PhysMachProgram) (prims : encode.prim_table.PrimTable)
    (f : mach.PhysMachFunction) (steps : Slice encode.verify.Step) :
    ∀ n (k : Std.Usize) (state : encode.verify.a64.State)
      (out : alloc.vec.Vec (Option encode.verify.a64.Expect))
      (s : Str) (s1 : String) {out1 : alloc.vec.Vec (Option encode.verify.a64.Expect)} {s' : Str}
      {s1' : String},
      steps.val.length - k.val = n → out.val.length = k.val →
      encode.verify.a64.prepare_loop prog.atom_table prog.functions prog.exports prog.literals
        prog.on_load prog.records prims steps f.id f.mod_atom f.fun_atom f.arity f.nparams f.nrets
        f.frame_size f.saved_csr_mask f.num_labels f.ops f.jump_tables f.safepoints f.regalloc
        f.regalloc_source f.prims state out true s s1 k = ok (out1, true, s', s1') →
      out.val <+: out1.val ∧
      ∀ j st, k.val ≤ j → steps.val[j]? = some st →
        ∃ ex state0 state0', out1.val[j]? = some (some ex) ∧
          encode.verify.a64.prepare_step prog prims f st state0 = ok (.Ok ex, state0') := by
  intro n
  induction n with
  | zero =>
    intro k state out s s1 out1 s' s1' hn hl h
    have hge : ¬ (k < Slice.len steps) := by
      intro hc; have : k.val < steps.val.length := hc; omega
    unfold encode.verify.a64.prepare_loop at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.a64.prepare_loop.body, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    refine ⟨List.prefix_refl _, ?_⟩
    intro j st hkj hst
    have := (List.getElem?_eq_some_iff.mp hst).1
    omega
  | succ n ih =>
    intro k state out s s1 out1 s' s1' hn hl h
    have hlt : k < Slice.len steps := by
      show k.val < steps.val.length; omega
    have hmax := usize_max_ge
    have hp := steps.property
    obtain ⟨k1, hk1, vk1⟩ := uadd_ok k 1#usize (by simp; scalar_tac)
    unfold encode.verify.a64.prepare_loop at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.a64.prepare_loop.body, hlt, ite_true] at hb
    obtain ⟨step, hstep, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨⟨r, state1⟩, hr, hb⟩ := (bind_eq_ok _ _ _).mp hb
    cases r with
    | Err e =>
      have hstp : ok stp = ok (cont (state1, out, false, e.stage, e.message, k1)) := by
        rw [← hb]; simp [hk1]
      cases Result.ok_injective hstp
      dsimp only at h
      exact absurd (prepare_loop_false prog prims f steps _ _ _ _ _ (by
        unfold encode.verify.a64.prepare_loop; exact h)) (by simp)
    | Ok ex =>
      have hstp : ok stp = (do
          let out2 ← alloc.vec.Vec.push out (some ex)
          ok (cont (state1, out2, true, s, s1, k1))) := by
        rw [← hb]; simp [hk1]
      obtain ⟨out2, hout2, hstp⟩ := (bind_eq_ok _ _ _).mp hstp.symm
      have vout2 := BeamcProofs.Ssa.push_ok out (some ex) out2 hout2
      cases Result.ok_injective hstp
      dsimp only at h
      obtain ⟨hpre, hall⟩ := ih k1 state1 out2 s s1 (by simp at vk1; omega)
        (by simp at vk1; rw [vout2]; simp; omega) (by
          unfold encode.verify.a64.prepare_loop; exact h)
      refine ⟨(List.prefix_append _ _).trans (vout2 ▸ hpre), ?_⟩
      intro j st hkj hst
      rcases Nat.lt_or_ge k.val j with hj | hj
      · exact hall j st (by simp at vk1; omega) hst
      · have hkj' : j = k.val := by omega
        subst hkj'
        obtain ⟨hi1, rfl⟩ := sidx_ok _ _ _ hstep
        rw [List.getElem?_eq_getElem hi1, Option.some.injEq] at hst
        subst hst
        refine ⟨ex, state, state1, ?_, hr⟩
        obtain ⟨t, ht⟩ := hpre
        rw [← ht, vout2]
        simp [hl]

/-! ## Per-function soundness for kind-0 steps -/

/-- **Where the walk placed a step.** If `a64::walk_function` accepts function `fi`, every step
`j` it walked has a placement `(fi, first, pc)` in the resulting `step_at`; if the step has an
expectation, the walk checked it (`check_step`) at that `pc`. -/
theorem walk_function_placed {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk}
    {o o' : encode.verify.WalkOut} {fi : Std.Usize}
    {steps : Slice encode.verify.Step} {lb : Std.Usize}
    {pre : Slice (Option encode.verify.a64.Expect)} {f : mach.PhysMachFunction}
    (hf : prog.functions.val[fi.val]? = some f)
    (hw : encode.verify.a64.walk_function prog out prims w o fi steps lb pre = ok (.Ok (), w', o'))
    {j : Nat} {st : encode.verify.Step} {e : Option encode.verify.a64.Expect}
    (hst : steps.val[j]? = some st) (he : pre.val[j]? = some e) :
    ∃ pc : Std.U32, (UScalar.cast .U32 fi, st.first, pc) ∈ o'.step_at.val ∧
      ∀ ex, e = some ex → ∃ w0 n w1,
        encode.verify.a64.check_step prog out prims w0 fi pc ex = ok (.Ok n, w1) := by
  have hfx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.PhysMachFunction)
      prog.functions fi = ok f := vec_index_at _ _ _ hf
  have h := hw
  unfold encode.verify.a64.walk_function at h
  simp only [hfx, bind_ok, lift] at h
  obtain ⟨cf, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h <;> try verr_absurd
  try dsimp only at h
  vsplit
  vsplit
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨w1, o2, c, run, s', s1'⟩, hwl, h⟩ := (bind_eq_ok _ _ _).mp h
  cases run with
  | false => first | (simp at h) | (dsimp only at h; simp at h)
  | true =>
  have ho : o' = o2 := by
    clear hwl
    change (if c.in_call_stub = true then _ else _) = _ at h
    split at h
    · obtain ⟨⟨r, w2⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
      cases r with
      | Err e => branch_err e
      | Ok u =>
        branch_ok u
        vsplit
        split at h
        · verr_absurd
        · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
          out_last
    · vsplit
      split at h
      · verr_absurd
      · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        out_last
  subst ho
  obtain ⟨_, hall⟩ := walk_loop_all prog out prims fi steps pre _ 0#usize _ _ _ _ _ rfl hwl
  obtain ⟨wj, oj, cj, wj', oj', cj', hxs, hpfx⟩ := hall j st e (by simp) hst he
  obtain ⟨pc, hpc, hcb⟩ := a64_step_ok_out hxs
  exact ⟨pc, hpfx.subset (by rw [hpc]; simp), hcb⟩

/-- `a64::prepare` gives every step an expectation slot. -/
theorem prepare_a64_some {prog : mach.PhysMachProgram} {prims : encode.prim_table.PrimTable}
    {fi : Std.Usize} {steps : Slice encode.verify.Step}
    {pre : alloc.vec.Vec (Option encode.verify.a64.Expect)} {f : mach.PhysMachFunction}
    (hf : prog.functions.val[fi.val]? = some f)
    (hp : encode.verify.a64.prepare prog prims fi steps = ok (.Ok pre))
    {j : Nat} {st : encode.verify.Step} (hst : steps.val[j]? = some st) :
    ∃ e, (alloc.vec.Vec.deref pre).val[j]? = some e := by
  have hfx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.PhysMachFunction)
      prog.functions fi = ok f := vec_index_at _ _ _ hf
  -- the expectation of step `j`
  unfold encode.verify.a64.prepare at hp
  simp only [hfx, bind_ok, alloc.vec.Vec.with_capacity] at hp
  iterate 6 obtain ⟨_, _, hp⟩ := (bind_eq_ok _ _ _).mp hp
  obtain ⟨⟨out1, run_ok, s, s1⟩, hloop, hp⟩ := (bind_eq_ok _ _ _).mp hp
  cases run_ok with
  | false => simp at hp
  | true =>
  try dsimp only at hp
  try simp only [ite_true] at hp
  have hp := Result.ok_injective hp
  simp only [core.result.Result.Ok.injEq] at hp
  subst out1
  obtain ⟨_, hall⟩ := prepare_loop_all prog prims f steps _ 0#usize _ _ _ _ rfl
    (by simp [alloc.vec.Vec.new]) hloop
  obtain ⟨ex, state0, state0', hpre, hstep⟩ := hall j st (by simp) hst
  exact ⟨some ex, by simpa [alloc.vec.Vec.deref] using hpre⟩

/-- **Kind-0 soundness of the validator's per-function pass, AArch64.** If `a64::prepare` and
`a64::walk_function` accept function `fi`, every kind-0 step of it whose op is an effect op with a
block lemma has, at the address `pc` the walk recorded for it in `step_at`, words that implement
the op. -/
theorem walk_function_kind0 {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk}
    {o o' : encode.verify.WalkOut} {fi : Std.Usize}
    {steps : Slice encode.verify.Step} {lb : Std.Usize}
    {pre : alloc.vec.Vec (Option encode.verify.a64.Expect)} {f : mach.PhysMachFunction}
    (hf : prog.functions.val[fi.val]? = some f)
    (hp : encode.verify.a64.prepare prog prims fi steps = ok (.Ok pre))
    (hw : encode.verify.a64.walk_function prog out prims w o fi steps lb (alloc.vec.Vec.deref pre) =
      ok (.Ok (), w', o'))
    {j : Nat} {st : encode.verify.Step} {op : mach.MachOp} (hst : steps.val[j]? = some st)
    (hk : st.kind = encode.verify.STEP_OP) (hc : st.count = 1#u32)
    (hop : f.ops.val[st.first.val]? = some op) (hE : EffectOp op) (hF : EncodedA64 op) :
    ∃ pc : Std.U32, (UScalar.cast .U32 fi, st.first, pc) ∈ o'.step_at.val ∧
      a64BlockAt out.text.val pc.val op := by
  have hfx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.PhysMachFunction)
      prog.functions fi = ok f := vec_index_at _ _ _ hf
  -- the expectation of step `j`
  unfold encode.verify.a64.prepare at hp
  simp only [hfx, bind_ok, alloc.vec.Vec.with_capacity] at hp
  iterate 6 obtain ⟨_, _, hp⟩ := (bind_eq_ok _ _ _).mp hp
  obtain ⟨⟨out1, run_ok, s, s1⟩, hloop, hp⟩ := (bind_eq_ok _ _ _).mp hp
  cases run_ok with
  | false => simp at hp
  | true =>
  try dsimp only at hp
  try simp only [ite_true] at hp
  have hp := Result.ok_injective hp
  simp only [core.result.Result.Ok.injEq] at hp
  subst out1
  obtain ⟨_, hall⟩ := prepare_loop_all prog prims f steps _ 0#usize _ _ _ _ rfl
    (by simp [alloc.vec.Vec.new]) hloop
  obtain ⟨ex, state0, state0', hpre, hstep⟩ := hall j st (by simp) hst
  obtain ⟨ws, hbs, hfields, hsps, hblk⟩ := expect_a64_kind0 hk hc hop hE hF hstep
  have hpre' : (alloc.vec.Vec.deref pre).val[j]? = some (some ex) := by
    simpa [alloc.vec.Vec.deref] using hpre
  obtain ⟨pc, hmem, hcb⟩ := walk_function_placed hf hw hst hpre'
  obtain ⟨w0, n, w1', hcb⟩ := hcb ex rfl
  obtain ⟨hle, hpfx⟩ := check_step_plain hfields hsps hcb
  exact ⟨pc, hmem, ws, codeAt_of_prefix (hbs ▸ hpfx) (by omega), hblk⟩

/-- The same as `StepEncoded` of the step at the address `pc` the walk recorded for it. -/
theorem walk_function_kind0_stepEncoded {prog : mach.PhysMachProgram}
    {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk}
    {o o' : encode.verify.WalkOut} {fi : Std.Usize}
    {steps : Slice encode.verify.Step} {lb : Std.Usize}
    {pre : alloc.vec.Vec (Option encode.verify.a64.Expect)} {f : mach.PhysMachFunction}
    {run : Nat → List mach.MachOp → List mach.MachOp → Drop → Prop}
    (hf : prog.functions.val[fi.val]? = some f)
    (hp : encode.verify.a64.prepare prog prims fi steps = ok (.Ok pre))
    (hw : encode.verify.a64.walk_function prog out prims w o fi steps lb (alloc.vec.Vec.deref pre) =
      ok (.Ok (), w', o'))
    (hF : ∀ op ∈ f.ops.val, EffectOp op → EncodedA64 op)
    {j : Nat} {st : encode.verify.Step} (hst : steps.val[j]? = some st)
    (hk : st.kind = encode.verify.STEP_OP) (hc : st.count = 1#u32) :
    ∃ pc : Std.U32, (UScalar.cast .U32 fi, st.first, pc) ∈ o'.step_at.val ∧
      StepEncoded (a64BlockAt out.text.val) run f.ops.val pc.val st := by
  by_cases hop : ∃ op, f.ops.val[st.first.val]? = some op ∧ EffectOp op
  · obtain ⟨op, hop, hE⟩ := hop
    obtain ⟨pc, hmem, hat⟩ := walk_function_kind0 hf hp hw hst hk hc hop hE
      (hF op (List.mem_of_getElem? hop) hE)
    refine ⟨pc, hmem, stepEncoded_kind0 (by rw [hk]; simp [encode.verify.STEP_OP]) (by rw [hc]; simp) ?_⟩
    intro op' hs hE'
    have : op' = op := by
      have h1 : stepOps f.ops.val st = [op] := by
        simp [stepOps, hc, List.take_one, List.head?_drop, hop]
      rw [h1] at hs; simpa using hs.symm
    subst this; exact hat
  · obtain ⟨e, he⟩ := prepare_a64_some hf hp hst
    obtain ⟨pc, hmem, _⟩ := walk_function_placed hf hw hst he
    refine ⟨pc, hmem, stepEncoded_kind0 (by rw [hk]; simp [encode.verify.STEP_OP]) (by rw [hc]; simp) ?_⟩
    intro op' hs hE'
    exfalso; apply hop
    refine ⟨op', ?_, hE'⟩
    have : (f.ops.val.drop st.first.val).take 1 = [op'] := by simpa [stepOps, hc] using hs
    simpa [List.take_one, List.head?_drop] using congrArg List.head? this

/-! ## Up to `verify_encoded` -/

theorem target_a64_ne_x86 {t : BeamcCore.Opt.Target}
    (ht : t = .LinuxAArch64 ∨ t = .MacOSAArch64) :
    core.cmp.PartialEq.ne.trait_default Target.Insts.CoreCmpPartialEqTarget t
      BeamcCore.Opt.Target.LinuxX86_64 = ok true := by
  rcases ht with rfl | rfl <;>
  (simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    Target.Insts.CoreCmpPartialEqTarget.eq, read_discriminant, BeamcCore.Opt.Target.read_discriminant] <;> decide)

/-- `walk_one` on AArch64 is `a64::walk_function` on the function's steps and its AArch64
expectations. -/
theorem walk_one_a64 {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {steps : Slice (alloc.vec.Vec encode.verify.Step)} {lb spb : Std.Usize}
    {sp sp' : Slice Std.U32} {pf : encode.verify.PreparedFunc} {o o' : encode.verify.WalkOut}
    (h : encode.verify.walk_one prog out prims w o fi steps lb spb sp true pf =
      ok (.Ok (), w', o', sp')) :
    ∃ v w0 o0 w1 o1, steps.val[fi.val]? = some v ∧
      encode.verify.a64.walk_function prog out prims w0 o0 fi (alloc.vec.Vec.deref v) lb
        (alloc.vec.Vec.deref pf.a64) = ok (.Ok (), w1, o1) := by
  unfold encode.verify.walk_one at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [ite_true] at h
  obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, w1, o1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Err e => branch_err e
  | Ok u =>
    cases u
    obtain ⟨hi, rfl⟩ := sidx_ok _ _ _ hv
    exact ⟨_, _, _, w1, o1, List.getElem?_eq_getElem hi, hr⟩

theorem chunk_loop_false (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (pre : Slice encode.verify.PreparedFunc) (hi : Std.Usize)
    (steps : alloc.vec.Vec (alloc.vec.Vec encode.verify.Step)) (prims : encode.prim_table.PrimTable)
    (a64 : Bool) (lbs sbs : alloc.vec.Vec Std.Usize) (k : Std.Usize) (sp : alloc.vec.Vec Std.U32)
    (o : encode.verify.WalkOut) (w : encode.verify.Walk) (s : Str) (s1 : String)
    {sp' : alloc.vec.Vec Std.U32} {o' : encode.verify.WalkOut} {w' : encode.verify.Walk} {b : Bool}
    {s' : Str} {s1' : String}
    (h : encode.verify.walk_chunk_loop1 prog.atom_table prog.functions prog.exports prog.literals
      prog.on_load prog.records out.target out.atom_table out.text out.relocs out.funcs out.rodata
      out.relro out.literal_bss_size out.relro_relocs out.symbols out.stack_maps out.pcln
      out.reflection_atoms out.reds_sites out.step_addrs out.safepoint_rets pre hi steps prims a64 lbs sbs k sp o w
      false s s1 = ok (sp', o', w', b, s', s1')) :
    b = false := by
  unfold encode.verify.walk_chunk_loop1 at h
  rw [loop] at h
  obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [encode.verify.walk_chunk_loop1.body, Bool.false_eq_true, ite_false, ite_self] at hb
  cases Result.ok_injective hb
  dsimp only at h
  have h := Result.ok_injective h
  simp only [Prod.mk.injEq] at h
  exact h.2.2.2.1.symm

/-- **The chunk loop** (AArch64): ending with `run_ok`, it ran `walk_one` successfully on every
function from `k` to `hi`. -/
theorem chunk_loop_all (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (pre : Slice encode.verify.PreparedFunc) (hi : Std.Usize)
    (steps : alloc.vec.Vec (alloc.vec.Vec encode.verify.Step)) (prims : encode.prim_table.PrimTable)
    (lbs sbs : alloc.vec.Vec Std.Usize) :
    ∀ n (k : Std.Usize) (sp : alloc.vec.Vec Std.U32) (o : encode.verify.WalkOut)
      (w : encode.verify.Walk) (s : Str) (s1 : String)
      {sp' : alloc.vec.Vec Std.U32} {o' : encode.verify.WalkOut} {w' : encode.verify.Walk}
      {s' : Str} {s1' : String},
      hi.val - k.val = n →
      encode.verify.walk_chunk_loop1 prog.atom_table prog.functions prog.exports prog.literals
        prog.on_load prog.records out.target out.atom_table out.text out.relocs out.funcs out.rodata
        out.relro out.literal_bss_size out.relro_relocs out.symbols out.stack_maps out.pcln
        out.reflection_atoms out.reds_sites out.step_addrs out.safepoint_rets pre hi steps prims true lbs sbs k sp o w
        true s s1 = ok (sp', o', w', true, s', s1') →
      ∀ (j : Std.Usize) pf, k.val ≤ j.val → j.val < hi.val → pre.val[j.val]? = some pf →
        ∃ wj oj lb spb spj wj' oj' spj', encode.verify.walk_one prog out prims wj oj j
          (alloc.vec.Vec.deref steps) lb spb spj true pf = ok (.Ok (), wj', oj', spj') := by
  intro n
  induction n with
  | zero =>
    intro k sp o w s s1 sp' o' w' s' s1' hn _ j pf hkj hj _
    omega
  | succ n ih =>
    intro k sp o w s s1 sp' o' w' s' s1' hn h j pf hkj hj hpf
    have hlt : k < hi := by
      show k.val < hi.val; omega
    have hmax := usize_max_ge
    obtain ⟨k1, hk1, vk1⟩ := uadd_ok k 1#usize (by simp; scalar_tac)
    unfold encode.verify.walk_chunk_loop1 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.walk_chunk_loop1.body, hlt, ite_true] at hb
    obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨⟨s3, back⟩, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨pf0, hpf0, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨⟨r, w1, o1, s4⟩, hr, hb⟩ := (bind_eq_ok _ _ _).mp hb
    cases r with
    | Err e =>
      have hstp : ok stp = ok (cont (k1, back s4, o1, w1, false, e.stage, e.message)) := by
        rw [← hb]; simp [hk1]
      cases Result.ok_injective hstp
      dsimp only at h
      exact absurd (chunk_loop_false prog out pre hi steps prims true lbs sbs _ _ _ _ _ _ (by
        unfold encode.verify.walk_chunk_loop1; exact h)) (by simp)
    | Ok u =>
      have hstp : ok stp = ok (cont (k1, back s4, o1, w1, true, s, s1)) := by
        rw [← hb]; simp [hk1]
      cases Result.ok_injective hstp
      dsimp only at h
      rcases Nat.lt_or_ge k.val j.val with hkj' | hkj'
      · exact ih k1 _ o1 w1 s s1 (by simp at vk1; omega) (by
          unfold encode.verify.walk_chunk_loop1; exact h) j pf (by simp at vk1; omega) hj hpf
      · have hjk : j = k := UScalar.eq_of_val_eq (by omega)
        subst hjk
        obtain ⟨hi1, rfl⟩ := sidx_ok _ _ _ hpf0
        rw [List.getElem?_eq_getElem hi1, Option.some.injEq] at hpf
        subst hpf
        cases u
        exact ⟨_, _, _, _, _, _, _, _, hr⟩

set_option maxHeartbeats 1000000 in
/-- An accepted `walk_chunk` over all functions of an AArch64 program ran `walk_one` successfully
on each. -/
theorem walk_chunk_a64 {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {pre : Slice encode.verify.PreparedFunc} {n : Std.Usize}
    {val : encode.verify.WalkChunk}
    (ht : out.target = .LinuxAArch64 ∨ out.target = .MacOSAArch64)
    (hn : n = alloc.vec.Vec.len prog.functions)
    (h : encode.verify.walk_chunk prog out wit pre 0#usize n = ok (.Ok val)) :
    ∀ (j : Std.Usize) pf, j.val < n.val → pre.val[j.val]? = some pf →
      ∃ wj oj lb spb spj wj' oj' spj', encode.verify.walk_one prog out wit.prims wj oj j
        (alloc.vec.Vec.deref wit.steps) lb spb spj true pf = ok (.Ok (), wj', oj', spj') := by
  unfold encode.verify.walk_chunk at h
  obtain ⟨a64, ha64, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [target_a64_ne_x86 ht] at ha64
  cases Result.ok_injective ha64
  vsplit
  vsplit
  vsplit
  vsplit
  vsplit
  obtain ⟨⟨lbs, sbs⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r, _, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Err e => branch_err e
  | Ok vb =>
  branch_ok vb
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨spp, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨sp1, o, w, run, s, s1⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  cases run with
  | false => first | (simp at h) | (dsimp only at h; simp at h)
  | true =>
  intro j pf hj hpf
  have hall := chunk_loop_all prog out pre n wit.steps wit.prims lbs sbs
    (n.val - (0#usize : Std.Usize).val) 0#usize spp _ _ _ _ rfl hl
  exact hall j pf (by simp) hj hpf

/-- `prepare_function` on AArch64 is `a64::prepare` on the function's steps. -/
theorem prepare_function_a64 {prog : mach.PhysMachProgram} {wit : encode.EncodeWitness}
    {t : BeamcCore.Opt.Target} {fi : Std.Usize} {pf : encode.verify.PreparedFunc}
    (ht : t = .LinuxAArch64 ∨ t = .MacOSAArch64)
    (h : encode.verify.prepare_function prog wit t fi = ok (.Ok pf)) :
    ∃ v, wit.steps.val[fi.val]? = some v ∧
      encode.verify.a64.prepare prog wit.prims fi (alloc.vec.Vec.deref v) = ok (.Ok pf.a64) := by
  unfold encode.verify.prepare_function at h
  vsplit
  vsplit
  rcases ht with rfl | rfl
  all_goals
    try dsimp only at h
    obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    cases r with
    | Err e => simp at h
    | Ok v1 =>
      have h := Result.ok_injective h
      simp only [core.result.Result.Ok.injEq] at h
      subst h
      obtain ⟨hi, rfl⟩ := vidx_ok _ _ _ hv
      exact ⟨_, List.getElem?_eq_getElem hi, hr⟩

/-- **Kind-0 soundness of `verify_encoded` on AArch64.** If the extracted validator accepts the
encoder's output for a program, every kind-0 step of every function whose op is an effect op with
a block lemma has words in `.text` that implement the op (at the address the validator compared
it, given here existentially). -/
theorem verify_encoded_kind0 {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {stats}
    (ht : out.target = .LinuxAArch64 ∨ out.target = .MacOSAArch64)
    (h : encode.verify.verify_encoded prog out wit = ok (.Ok stats))
    {fi : Std.Usize} {f : mach.PhysMachFunction} {ss : alloc.vec.Vec encode.verify.Step}
    (hf : prog.functions.val[fi.val]? = some f) (hss : wit.steps.val[fi.val]? = some ss)
    {j : Nat} {st : encode.verify.Step} {op : mach.MachOp} (hst : ss.val[j]? = some st)
    (hk : st.kind = encode.verify.STEP_OP) (hc : st.count = 1#u32)
    (hop : f.ops.val[st.first.val]? = some op) (hE : EffectOp op) (hF : EncodedA64 op) :
    ∃ pc : Nat, a64BlockAt out.text.val pc op := by
  have hfl : fi.val < prog.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  unfold encode.verify.verify_encoded at h
  obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Err e => simp at h
  | Ok p =>
  unfold encode.verify.verify_encoded_coverage at hr
  obtain ⟨all, _, hvp, hall⟩ := VerifyX86.coverage_loop_ok prog out wit _ 0#usize _ rfl
    (by simp [alloc.vec.Vec.with_capacity]) hr
  obtain ⟨pf, hpf, hprep⟩ := hall fi (by simp) hfl
  obtain ⟨v, hv, hpa⟩ := prepare_function_a64 ht hprep
  rw [hss, Option.some.injEq] at hv
  subst hv
  obtain ⟨val, hch⟩ := VerifyX86.verify_prepared_chunk hvp
  obtain ⟨_, _, _, _, _, _, _, _, hwo⟩ := walk_chunk_a64 ht rfl hch fi pf (by simpa using hfl)
    (by simpa [alloc.vec.Vec.deref] using hpf)
  obtain ⟨v', w0, o0, w1, o1, hv', hwf⟩ := walk_one_a64 hwo
  have : v' = ss := by
    have := hv'.symm.trans (by simpa [alloc.vec.Vec.deref] using hss)
    simpa using this
  subst this
  obtain ⟨pc, _, hb⟩ := walk_function_kind0 hf hpa hwf (by simpa [alloc.vec.Vec.deref] using hst)
    hk hc hop hE hF
  exact ⟨pc.val, hb⟩

end BeamcProofs.Sim.VerifyA64
