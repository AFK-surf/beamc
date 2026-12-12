/-
Soundness of `verify_encoded` (V1.9, workflow E) for kind-0 steps on x86-64: when the extracted
validator accepts a function, every kind-0 step (`STEP_OP`, one op through `emit_op`) whose op is
an `EffectOp` has, at the address the validator placed it, bytes that implement the op
(`x86BlockAt`), hence meets `StepEncoded`.

The chain, read off `encode/verify.rs`:
* `prepare_x86` re-emits each step (`expect_x86` → `x86_rule` → `x86_rule_op` → `emit_op` from a
  fresh emitter after the step's phase padding) into an `Expect`; for a kind-0 effect op the
  expectation is exactly the bytes `emit_op` appends, with no relocation fields and no safepoint
  (`expect_x86_kind0`).
* `walk_function` places each step (`x86_place`) and, for a step with an expectation, compares the
  code at that address with it (`x86_straight_len` → `check_bytes`); with no fields this is a plain
  slice comparison (`check_bytes_plain`).
-/
import BeamcProofs.EncodeVerify
import BeamcProofs.Sim.MachToIsa.StepEncodedOp
import BeamcProofs.Ssa.VerifyCommon

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify

/-! ## Checked arithmetic read backwards -/

theorem uadd_val {ty} {x y z : UScalar ty} (h : x + y = ok z) : z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  rw [h] at e
  exact e.2.1

theorem from_residual_err {T : Type} (e : BeamcCore.Opt.CompileError) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame BeamcCore.Opt.CompileError) (.Err e) = ok (.Err e) := by
  change Std.bind (ok e) _ = _
  rw [bind_ok]

set_option hygiene false in
/-- An error result never reads as success (only the head of `h` is read). -/
macro "verr_absurd" : tactic => `(tactic| first
  | (exact absurd (Result.ok_injective h) (by simp))
  | (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
     exact absurd (Result.ok_injective h) (by simp)))

set_option hygiene false in
/-- Read `branch (Err e)` in `h` and close the goal: the result is an error. -/
macro "branch_err" e:term : tactic => `(tactic| (
  try dsimp only at h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective
    (hcf : ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err $e)) = ok cf)
  try dsimp only at h
  obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
  try (rw [from_residual_err] at hr1; cases Result.ok_injective hr1)
  exact absurd (Result.ok_injective h) (by simp)))

set_option hygiene false in
/-- Read `branch (Ok v)` in `h`. -/
macro "branch_ok" v:term : tactic => `(tactic| (
  try dsimp only at h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective
    (hcf : ok (core.ops.control_flow.ControlFlow.Continue $v) = ok cf)
  try dsimp only at h))

set_option hygiene false in
/-- Split the head `if` of `h` (after unfolding `have`s), closing the error branch. -/
macro "vsplit" : tactic => `(tactic| (
  try dsimp only at h
  split at h <;> try verr_absurd))

/-! ## Slice equality -/

theorem u8_slice_ne_false {s s1 : Slice Std.U8}
    (h : core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)
      s s1 = ok false) : s = s1 := by
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 s s1 (by
    intro x y
    simp [core.cmp.PartialEqU8, liftFun2, WP.spec_ok])
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  have hb' : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1 = ok b := hb
  rw [hb', WP.spec_ok] at hs
  have hbt : b = true := by cases b <;> simp_all
  exact hs.mp hbt

/-! ## `check_bytes` with no fields -/

/-- With no relocation field and no safepoint, an accepted `check_bytes` compares the code at
`at` with the expected bytes: they are a prefix of `.text` from `at`. -/
theorem check_bytes_plain {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {pc : Std.U32} {ex : encode.verify.Expect} {n : Std.U32}
    (hf : ex.fields.val = []) (hs : ex.sps.val = [])
    (h : encode.verify.check_bytes prog out prims w fi pc ex = ok (.Ok n, w')) :
    pc.val + ex.bytes.val.length ≤ out.text.val.length ∧
      ex.bytes.val <+: out.text.val.drop pc.val := by
  unfold encode.verify.check_bytes at h
  simp only [lift, bind_ok] at h
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  have vi3 := uadd_val hi3
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  rename_i hle
  have hfe : alloc.vec.Vec.is_empty ex.fields = ok true := by
    simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, hf]
  have hse : alloc.vec.Vec.is_empty ex.sps = ok true := by
    simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, hs]
  simp only [hfe, hse, bind_ok, ite_true] at h
  obtain ⟨i6, hi6, h⟩ := (bind_eq_ok _ _ _).mp h
  have vi6 := uadd_val hi6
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
  have hle' : i3.val ≤ out.text.val.length := by
    by_contra hc
    exact hle (by show (alloc.vec.Vec.len out.text).val < i3.val; simp; omega)
  have hpc : (UScalar.cast .Usize pc).val = pc.val := by simp
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at hsl
  split at hsl
  · have hsl' := Result.ok_injective hsl
    have hsv : sl.val = List.slice (UScalar.cast .Usize pc).val (UScalar.cast .Usize i6).val
        out.text.val := by
      rw [← hsl', Slice.from_val]; rfl
    rw [hv, hpc] at hsv
    refine ⟨?_, ?_⟩
    · have hl := congrArg List.length hsv
      rw [List.slice_length] at hl
      rw [hpc] at vi3
      omega
    · rw [hsv]; exact List.take_prefix _ _
  · simp at hsl

/-! ## The loops of `expect_x86` -/

/-- The phase padding pushes `phase` zero bytes. -/
theorem expect_loop0_len (ph : Std.U8) :
    ∀ n (e : encode.x86_64.X86Emitter) (k : Std.Usize), k.val + n = ph.val →
      e.buf.val.length + n ≤ U32.max →
      ∃ e1, encode.verify.expect_x86_loop0 ph e k = ok e1 ∧
        e1.buf.val.length = e.buf.val.length + n := by
  intro n
  induction n with
  | zero =>
    intro e k hk _
    unfold encode.verify.expect_x86_loop0; rw [loop]
    have : ¬ (k < UScalar.cast .Usize ph) := by
      intro hc; have : k.val < (UScalar.cast .Usize ph).val := hc; simp at this; omega
    simp only [encode.verify.expect_x86_loop0.body, lift, bind_ok, this, ite_false]
    exact ⟨e, rfl, rfl⟩
  | succ n ih =>
    intro e k hk hb
    unfold encode.verify.expect_x86_loop0; rw [loop]
    have hlt : k < UScalar.cast .Usize ph := by
      show k.val < (UScalar.cast .Usize ph).val; simp; omega
    have hmax := usize_max_ge
    obtain ⟨k1, hk1, vk1⟩ := uadd_ok k 1#usize (by simp; scalar_tac)
    simp only [encode.verify.expect_x86_loop0.body, lift, bind_ok, hlt, ite_true,
      push_ok e.buf 0#u8 (by omega), hk1]
    obtain ⟨e1, h1, l1⟩ := ih ⟨alloc.vec.Vec.from (e.buf.val ++ [0#u8])
      (vec_len_ok _ (by simp; omega))⟩ k1 (by simp at vk1; omega) (by simp; omega)
    unfold encode.verify.expect_x86_loop0 at h1
    simp only [encode.verify.expect_x86_loop0.body, lift, bind_ok] at h1
    exact ⟨e1, h1, by simp at l1; omega⟩

/-- `loop8` copies the buffer from `k` on. -/
theorem expect_loop8_copy (v : alloc.vec.Vec Std.U8) :
    ∀ n (k : Std.Usize) (bytes r : alloc.vec.Vec Std.U8), v.val.length - k.val = n →
      encode.verify.expect_x86_loop8 k v bytes = ok r → r.val = bytes.val ++ v.val.drop k.val := by
  intro n
  induction n with
  | zero =>
    intro k bytes r hk h
    unfold encode.verify.expect_x86_loop8 at h; rw [loop] at h
    have : ¬ (k < alloc.vec.Vec.len v) := by
      intro hc; have : k.val < v.val.length := hc; omega
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.expect_x86_loop8.body, this, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    cases Result.ok_injective h
    simp [List.drop_eq_nil_of_le (by omega : v.val.length ≤ k.val)]
  | succ n ih =>
    intro k bytes r hk h
    unfold encode.verify.expect_x86_loop8 at h; rw [loop] at h
    have hlt : k < alloc.vec.Vec.len v := by
      show k.val < v.val.length; omega
    have hk' : k.val < v.val.length := by omega
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.expect_x86_loop8.body, hlt, ite_true] at hb
    obtain ⟨x, hx, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hx
    obtain ⟨b1, hb1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have vb1 := BeamcProofs.Ssa.push_ok _ _ _ hb1
    obtain ⟨k1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have vk1 := uadd_val hk1
    cases Result.ok_injective hb
    dsimp only at h
    have := ih k1 b1 r (by simp at vk1; omega) (by unfold encode.verify.expect_x86_loop8; exact h)
    rw [this, vb1]
    simp at vk1
    rw [vk1, List.drop_eq_getElem_cons hk']
    simp

theorem expect_loop1_nil (base : Std.U32) (v : alloc.vec.Vec encode.FuncFixup) (hv : v.val = [])
    (fields : alloc.vec.Vec encode.verify.Field) :
    encode.verify.expect_x86_loop1 0#usize base v fields = ok fields := by
  unfold encode.verify.expect_x86_loop1; rw [loop]
  have : ¬ ((0#usize : Std.Usize) < alloc.vec.Vec.len v) := by
    intro hc; have : (0#usize : Std.Usize).val < v.val.length := hc; simp [hv] at this
  simp only [encode.verify.expect_x86_loop1.body, bind_ok, this, ite_false]

theorem expect_loop2_nil (prog : mach.PhysMachProgram) (base : Std.U32)
    (v : alloc.vec.Vec encode.x86_64.RelocReq) (hv : v.val = [])
    (fields : alloc.vec.Vec encode.verify.Field) (b : Bool) :
    encode.verify.expect_x86_loop2 prog 0#usize base v fields b = ok (fields, b) := by
  unfold encode.verify.expect_x86_loop2; rw [loop]
  have : ¬ ((0#usize : Std.Usize) < alloc.vec.Vec.len v) := by
    intro hc; have : (0#usize : Std.Usize).val < v.val.length := hc; simp [hv] at this
  simp only [encode.verify.expect_x86_loop2.body, bind_ok, this, ite_false]

theorem expect_loop3_nil (base : Std.U32) (v : alloc.vec.Vec (Std.U32 × mach.SymRef)) (hv : v.val = [])
    (fields : alloc.vec.Vec encode.verify.Field) :
    encode.verify.expect_x86_loop3 0#usize base v fields = ok fields := by
  unfold encode.verify.expect_x86_loop3; rw [loop]
  have : ¬ ((0#usize : Std.Usize) < alloc.vec.Vec.len v) := by
    intro hc; have : (0#usize : Std.Usize).val < v.val.length := hc; simp [hv] at this
  simp only [encode.verify.expect_x86_loop3.body, bind_ok, this, ite_false]

theorem expect_loop4_nil (base : Std.U32) (v : alloc.vec.Vec encode.prim_table.PrimFixup)
    (hv : v.val = []) (fields : alloc.vec.Vec encode.verify.Field) :
    encode.verify.expect_x86_loop4 0#usize base v fields = ok fields := by
  unfold encode.verify.expect_x86_loop4; rw [loop]
  have : ¬ ((0#usize : Std.Usize) < alloc.vec.Vec.len v) := by
    intro hc; have : (0#usize : Std.Usize).val < v.val.length := hc; simp [hv] at this
  simp only [encode.verify.expect_x86_loop4.body, bind_ok, this, ite_false]

theorem expect_loop5_nil (v : alloc.vec.Vec encode.Relocation) (hv : v.val = []) (base : Std.U32)
    (b : Bool) : encode.verify.expect_x86_loop5 v 0#usize base b = ok b := by
  unfold encode.verify.expect_x86_loop5; rw [loop]
  have : ¬ ((0#usize : Std.Usize) < alloc.vec.Vec.len v) := by
    intro hc; have : (0#usize : Std.Usize).val < v.val.length := hc; simp [hv] at this
  simp only [encode.verify.expect_x86_loop5.body, bind_ok, this, ite_false]

theorem expect_loop6_nil (v : alloc.vec.Vec encode.Relocation) (hv : v.val = []) (base : Std.U32)
    (fields : alloc.vec.Vec encode.verify.Field) :
    encode.verify.expect_x86_loop6 v 0#usize base fields = ok fields := by
  unfold encode.verify.expect_x86_loop6; rw [loop]
  have : ¬ ((0#usize : Std.Usize) < alloc.vec.Vec.len v) := by
    intro hc; have : (0#usize : Std.Usize).val < v.val.length := hc; simp [hv] at this
  simp only [encode.verify.expect_x86_loop6.body, bind_ok, this, ite_false]

theorem expect_loop7_nil (base : Std.U32) (v : alloc.vec.Vec encode.verify.Field) (hv : v.val = [])
    (fields : alloc.vec.Vec encode.verify.Field) :
    encode.verify.expect_x86_loop7 0#usize base v fields = ok fields := by
  unfold encode.verify.expect_x86_loop7; rw [loop]
  have : ¬ ((0#usize : Std.Usize) < alloc.vec.Vec.len v) := by
    intro hc; have : (0#usize : Std.Usize).val < v.val.length := hc; simp [hv] at this
  simp only [encode.verify.expect_x86_loop7.body, bind_ok, this, ite_false]

/-! ## Small facts about a kind-0 effect step -/

theorem label_only_effect {s : encode.verify.Step} {ops : Slice mach.MachOp} {op : mach.MachOp}
    (hop : ops.val[s.first.val]? = some op) (hE : EffectOp op) :
    encode.verify.label_only s ops = ok false := by
  have hix : Slice.index_usize ops (UScalar.cast .Usize s.first) = ok op :=
    slice_index_ok' ops _ op (by simpa using hop)
  unfold encode.verify.label_only
  simp only [lift, bind_ok]
  split_ifs <;> first
    | rfl
    | (simp only [hix, bind_ok]; cases op <;> simp_all [EffectOp])

theorem label_inside_one (ops : Slice mach.MachOp) (first c : Std.Usize) (hc : c.val = 1) :
    encode.verify.label_inside ops first c = ok false := by
  unfold encode.verify.label_inside encode.verify.label_inside_loop; rw [loop]
  have : ¬ ((1#usize : Std.Usize) < c) := by
    intro h; have : (1#usize : Std.Usize).val < c.val := h; simp at this; omega
  simp only [encode.verify.label_inside_loop.body, this, ite_false, bind_ok]

theorem op_safepoint_effect {op : mach.MachOp} (hE : EffectOp op) :
    encode.verify.op_safepoint op = ok core.num.U32.MAX := by
  cases op <;> simp_all [EffectOp, encode.verify.op_safepoint]

theorem step_sps_effect {ops : Slice mach.MachOp} {first c : Std.Usize} {op : mach.MachOp}
    (len : Std.U32) (b : Bool) (hc : c.val = 1) (hop : ops.val[first.val]? = some op)
    (hE : EffectOp op) :
    ∃ v, encode.verify.step_sps ops first c len b = ok (.Ok v) ∧ v.val = [] := by
  have hlen : first.val < ops.val.length := (List.getElem?_eq_some_iff.mp hop).1
  have hmax := usize_max_ge
  have hp := ops.property
  obtain ⟨i, hi, vi⟩ := uadd_ok first 0#usize (by simp; scalar_tac)
  have hix : Slice.index_usize ops i = ok op := slice_index_ok' ops i op (by
    rw [vi]; simpa using hop)
  obtain ⟨k1, hk1, vk1⟩ := uadd_ok (0#usize : Std.Usize) 1#usize (by simp; omega)
  have hlt : (0#usize : Std.Usize) < c := by
    show (0#usize : Std.Usize).val < c.val; simp; omega
  have hge : ¬ (k1 < c) := by
    intro h; have : k1.val < c.val := h; simp at vk1; omega
  refine ⟨alloc.vec.Vec.new _, ?_, rfl⟩
  unfold encode.verify.step_sps encode.verify.step_sps_loop
  rw [loop]
  simp only [encode.verify.step_sps_loop.body, hlt, ite_true, hi, bind_ok, hix,
    op_safepoint_effect hE, bne_self_eq_false, Bool.false_eq_true, ite_false, hk1]
  rw [loop]
  simp only [encode.verify.step_sps_loop.body, hge, ite_false, bind_ok]
  have h1 : ¬ (alloc.vec.Vec.len (alloc.vec.Vec.new (Std.U32 × Std.U32)) > 1#usize) := by
    intro h; have : (1#usize : Std.Usize).val < (alloc.vec.Vec.len (alloc.vec.Vec.new (Std.U32 × Std.U32))).val := h
    simp at this
  have h2 : ¬ (alloc.vec.Vec.len (alloc.vec.Vec.new (Std.U32 × Std.U32)) = 1#usize) := by
    intro h; have := congrArg UScalar.val h; simp at this
  simp only [h1, h2, ite_false]

/-- `x86_rule` on a kind-0 effect step is `emit_op` from the given emitter: it appends a block
of the op and leaves the rest of the state alone. -/
theorem x86_rule_kind0 {f : mach.PhysMachFunction} {s : encode.verify.Step}
    {em em' : encode.verify.X86Em} {sites sites' : encode.native.cold_copies.Sites}
    {rel rel' : alloc.vec.Vec encode.Relocation} {r : core.result.Result Std.Usize BeamcCore.Opt.CompileError}
    {op : mach.MachOp}
    (hk : s.kind = encode.verify.STEP_OP)
    (hop : f.ops.val[s.first.val]? = some op) (hE : EffectOp op) (hF : EncodedX86 op)
    (hb : em.e.buf.val.length + 10 ≤ U32.max)
    (hr : encode.verify.x86_rule f s em sites rel false = ok (r, em', sites', rel')) :
    r = .Ok 1#usize ∧ em'.st = em.st ∧ em'.prim_fixups = em.prim_fixups ∧
      em'.table_fields = em.table_fields ∧ rel' = rel ∧
      ∃ bs, em'.e.buf.val = em.e.buf.val ++ bs ∧ BlockX86 bs (effOp op) (EffPre op) := by
  obtain ⟨e', bs, run, buf, blk⟩ := x86_emit_op_block em.e em.st (alloc.vec.Vec.deref f.ops)
    (UScalar.cast .Usize s.first) 0#u32 op (by simpa [alloc.vec.Vec.deref] using hop)
    (straight_of_effectOp hE) hF hb
  unfold encode.verify.x86_rule at hr
  rw [if_pos hk] at hr
  unfold encode.verify.x86_rule_op at hr
  simp only [lift, bind_ok, Bool.false_eq_true, ite_false] at hr
  rw [run, bind_ok] at hr
  have hr' := Result.ok_injective hr
  simp only [Prod.mk.injEq] at hr'
  obtain ⟨hr1, hr2, _, hr4⟩ := hr'
  subst hr1 hr2 hr4
  exact ⟨rfl, rfl, rfl, rfl, rfl, bs, buf, blk⟩

/-! ## The expectation of a kind-0 effect step -/

set_option maxHeartbeats 800000 in
/-- **`expect_x86` on a kind-0 effect step** (no stack shift): the expectation is the bytes
`emit_op` appends for the op, a block of it, with no field and no safepoint. -/
theorem expect_x86_kind0 {prog : mach.PhysMachProgram} {f : mach.PhysMachFunction}
    {s : encode.verify.Step} {sites sites' : encode.native.cold_copies.Sites}
    {relocs relocs' : alloc.vec.Vec encode.Relocation} {ex : encode.verify.Expect}
    {op : mach.MachOp}
    (hk : s.kind = encode.verify.STEP_OP) (hc : s.count = 1#u32)
    (hop : f.ops.val[s.first.val]? = some op) (hE : EffectOp op) (hF : EncodedX86 op)
    (h : encode.verify.expect_x86 prog f s sites relocs false = ok (.Ok ex, sites', relocs')) :
    ∃ bs, ex.bytes.val = bs ∧ ex.fields.val = [] ∧ ex.sps.val = [] ∧
      BlockX86 bs (effOp op) (EffPre op) := by
  have hmax := usize_max_ge
  have hcnt : UScalar.cast .Usize s.count = 1#usize := UScalar.eq_of_val_eq (by rw [hc]; simp)
  have hop' : (alloc.vec.Vec.deref f.ops).val[(UScalar.cast .Usize s.first).val]? = some op := by
    simpa [alloc.vec.Vec.deref] using hop
  unfold encode.verify.expect_x86 at h
  obtain ⟨first, hfirst, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨count, hcount, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective (hfirst : ok (UScalar.cast .Usize s.first) = ok first)
  cases Result.ok_injective (hcount : ok (UScalar.cast .Usize s.count) = ok count)
  rw [hcnt] at h
  rw [if_neg (by intro h0; have := congrArg UScalar.val h0; simp at this)] at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have vi := uadd_val hi
  have hlen : s.first.val < f.ops.val.length := (List.getElem?_eq_some_iff.mp hop).1
  dsimp only at h
  rw [if_neg (show ¬ (i > alloc.vec.Vec.len f.ops) from by
    intro hc; have : (alloc.vec.Vec.len f.ops).val < i.val := hc; simp at this vi; omega)] at h
  -- the phase padding
  obtain ⟨e0, he0, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective (he0 : ok { buf := alloc.vec.Vec.new Std.U8 } = ok e0)
  obtain ⟨e1, he1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨e1', he1', l1⟩ := expect_loop0_len s.phase s.phase.val
    ⟨alloc.vec.Vec.new _⟩ 0#usize (by simp) (by clear h; simp; scalar_tac)
  cases Result.ok_injective (he1.symm.trans he1')
  replace l1 : e1.buf.val.length = s.phase.val := by
    rw [l1]; show List.length ([] : List Std.U8) + _ = _; simp
  have hph : s.phase.val ≤ 255 := by clear h; scalar_tac
  obtain ⟨base, hbase, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective (hbase : ok (UScalar.cast .U32 (alloc.vec.Vec.len e1.buf)) = ok base)
  -- not a label, not a table
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [label_only_effect (by simpa [alloc.vec.Vec.deref] using hop) hE] at hb
  cases Result.ok_injective hb
  rw [if_neg (by simp)] at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨scr1, hscr1, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective (hscr1 : ok (alloc.vec.Vec.new encode.Relocation) = ok scr1)
  -- the rule is `emit_op`
  obtain ⟨⟨r, em, sites1, scr2⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hr1, hst, hpf, htf, hrel, bs, hbuf, hblk⟩ := x86_rule_kind0 hk hop hE hF
    (show e1.buf.val.length + 10 ≤ U32.max by
      clear h hr
      have := hph; simp only [U32.max_eq]; omega) hr
  subst hr1 hrel
  branch_ok 1#usize
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [if_neg (by simp)] at h
  rw [if_neg (by rw [hst]; simp)] at h
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [label_inside_one _ _ _ (by simp)] at hb1
  cases Result.ok_injective hb1
  rw [if_neg (by simp)] at h
  -- no field
  obtain ⟨fl1, hfl1, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [expect_loop1_nil _ _ (by rw [hst]; rfl)] at hfl1
  cases Result.ok_injective hfl1
  obtain ⟨⟨fl2, ok1⟩, hfl2, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [expect_loop2_nil _ _ _ (by rw [hst]; rfl)] at hfl2
  have e2 := Result.ok_injective hfl2
  simp only [Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  simp only [↓reduceIte] at h
  obtain ⟨fl3, hfl3, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [expect_loop3_nil _ _ (by rw [hst]; rfl)] at hfl3
  cases Result.ok_injective hfl3
  obtain ⟨fl4, hfl4, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [expect_loop4_nil _ _ (by rw [hpf]; rfl)] at hfl4
  cases Result.ok_injective hfl4
  obtain ⟨ok2, hok2, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [expect_loop5_nil _ rfl] at hok2
  cases Result.ok_injective hok2
  rw [if_pos rfl] at h
  obtain ⟨fl5, hfl5, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [expect_loop6_nil _ rfl] at hfl5
  cases Result.ok_injective hfl5
  obtain ⟨fl6, hfl6, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [expect_loop7_nil _ _ (by rw [htf]; rfl)] at hfl6
  cases Result.ok_injective hfl6
  -- no safepoint
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b2, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v, hsps, hv⟩ := step_sps_effect (c := 1#usize) _ b2 (by simp) hop' hE
  rw [hsps] at hr1
  cases Result.ok_injective hr1
  branch_ok v
  -- the bytes
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨k, hkk, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective (hkk : ok (UScalar.cast .Usize (UScalar.cast .U32 (alloc.vec.Vec.len e1.buf))) = ok k)
  obtain ⟨bytes1, hby, h⟩ := (bind_eq_ok _ _ _).mp h
  have vby := expect_loop8_copy _ _ _ _ _ rfl hby
  obtain ⟨b3, hb3, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [show alloc.vec.Vec.is_empty em.st.fix_pos = ok true by rw [hst]; rfl] at hb3
  cases Result.ok_injective hb3
  rw [if_pos rfl] at h
  have e3 := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e3
  obtain ⟨rfl, _, _⟩ := e3
  refine ⟨bs, ?_, rfl, hv, hblk⟩
  show bytes1.val = bs
  rw [vby, hbuf]
  have hkv : (UScalar.cast .Usize (UScalar.cast .U32 (alloc.vec.Vec.len e1.buf))).val =
      e1.buf.val.length := by
    clear h; simp; scalar_tac
  simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, hkv]

/-! ## The walk: a step with an expectation was compared at its address -/

theorem x86_straight_len_ok {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {s : encode.verify.Step} {pc : Std.U32} {outlined : Bool} {ex : encode.verify.Expect}
    {n : Std.U32}
    (h : encode.verify.x86_straight_len prog out prims w fi s pc outlined ex = ok (.Ok n, w')) :
    ∃ w0, encode.verify.check_bytes prog out prims w0 fi pc ex = ok (.Ok n, w') := by
  unfold encode.verify.x86_straight_len at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  exact ⟨_, h⟩

/-! ## What the walk records (`WalkOut`) -/

theorem vpush_ok {α} {v : alloc.vec.Vec α} {x : α} {w : alloc.vec.Vec α}
    (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · simp at h; subst h; simp
  · simp at h

set_option hygiene false in
/-- Close `h : ok (r, o) = ok (r', o')` on `o'.step_at = o.step_at` (`o` a record update). -/
macro "out_fin" : tactic => `(tactic| (
  try dsimp only at h
  have h := Result.ok_injective h
  simp only [Prod.mk.injEq] at h
  obtain ⟨_, rfl⟩ := h
  rfl))

/-- `bind_label` only binds a label: the step placements are unchanged. -/
theorem bind_label_step_at {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {o o' : encode.verify.WalkOut}
    {f : mach.PhysMachFunction} {s : encode.verify.Step} {c : encode.verify.Cursor}
    {pc : Std.U32} {outlined : Bool} {r}
    (h : encode.verify.bind_label prog out prims o f s c pc outlined = ok (r, o')) :
    o'.step_at = o.step_at := by
  unfold encode.verify.bind_label at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · out_fin
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    out_fin
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    out_fin
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    out_fin
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
  out_fin

theorem record_sps_loop_step_at (pc : Std.U32) (sps : Slice (Std.U32 × Std.U32)) :
    ∀ n (o : encode.verify.WalkOut) (ok1 : Bool) (k : Std.Usize) {o' : encode.verify.WalkOut}
      {b : Bool}, sps.val.length - k.val = n →
      encode.verify.record_sps_loop o pc sps ok1 k = ok (o', b) → o'.step_at = o.step_at := by
  intro n
  induction n with
  | zero =>
    intro o ok1 k o' b hn h
    have hge : ¬ (k < Slice.len sps) := by
      intro hc; have : k.val < sps.val.length := hc; omega
    unfold encode.verify.record_sps_loop at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.record_sps_loop.body, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    rw [← h.1]
  | succ n ih =>
    intro o ok1 k o' b hn h
    have hlt : k < Slice.len sps := by
      show k.val < sps.val.length; omega
    have hmax := usize_max_ge
    have hp := sps.property
    obtain ⟨k1, hk1, vk1⟩ := uadd_ok k 1#usize (by simp; scalar_tac)
    unfold encode.verify.record_sps_loop at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.record_sps_loop.body, hlt, ite_true] at hb
    obtain ⟨⟨sp, off⟩, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    try dsimp only at hb
    obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    try dsimp only at hb
    obtain ⟨⟨v, ok2⟩, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    try dsimp only at hb
    obtain ⟨k1', hk1', hb⟩ := (bind_eq_ok _ _ _).mp hb
    rw [hk1] at hk1'
    cases Result.ok_injective hk1'
    cases Result.ok_injective hb
    dsimp only at h
    exact ih { o with sp_pcs := v } ok2 k1 (by simp at vk1; omega)
      (by unfold encode.verify.record_sps_loop; exact h)

/-- `record_sps` only records safepoint addresses: the step placements are unchanged. -/
theorem record_sps_step_at {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {o o' : encode.verify.WalkOut} {pc : Std.U32}
    {sps : Slice (Std.U32 × Std.U32)} {r}
    (h : encode.verify.record_sps prog out prims o pc sps = ok (r, o')) :
    o'.step_at = o.step_at := by
  unfold encode.verify.record_sps at h
  obtain ⟨⟨o1, ok1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := record_sps_loop_step_at pc sps _ o true 0#usize rfl h1
  change (if ok1 = true then _ else _) = _ at h
  split at h
  · have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    rw [← h.2, e]
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    rw [← h.2, e]

set_option hygiene false in
/-- Read the tail of an accepted `x86_step` / `a64_step` down to its result and substitute
`o'`. -/
macro "step_fin" : tactic => `(tactic| (
  iterate 7 (try dsimp only at h
             obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h)
  try dsimp only at h
  have h := congrArg (fun x => x.2.2.1) (Result.ok_injective h)
  dsimp only at h
  subst h))

set_option hygiene false in
/-- Read the tail of an accepted `walk_function` down to its result: its `WalkOut` is `o'`. -/
macro "out_last" : tactic => `(tactic| (
  try dsimp only at h
  exact (congrArg (fun x => x.2.2) (Result.ok_injective h)).symm))

set_option hygiene false in
/-- The head of an accepted `x86_step` / `a64_step`, down to the `step_at` push: names the
address `pc` and proves `hv' : v.val = o.step_at.val ++ [(fi, first, pc)]`. -/
macro "step_head" : tactic => `(tactic| (
  obtain ⟨pc, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r1, o1⟩, hbl, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases r1 with u | e
  rotate_left
  branch_err e
  branch_ok u
  obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  have hfi : i5 = UScalar.cast .U32 fi := by
    simp only [lift] at hi5; exact (Result.ok_injective hi5).symm
  have hv' : v.val = o.step_at.val ++ [(UScalar.cast .U32 fi, s.first, pc)] := by
    rw [vpush_ok hv, bind_label_step_at hbl, hfi]
  refine ⟨pc, ?_⟩))

set_option hygiene false in
/-- `x86_step` up to its placement (`x86_place` accepted). -/
macro "x86_head" : tactic => `(tactic| (
  unfold encode.verify.x86_step at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  vsplit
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

set_option maxHeartbeats 800000 in
/-- **A step the walk accepted** recorded one placement `(fi, first, pc)` in `step_at`, and, if
it has an expectation, compared it (`check_bytes`) at that `pc`. -/
theorem x86_step_ok_out {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk}
    {o o' : encode.verify.WalkOut} {fi : Std.Usize}
    {s : encode.verify.Step} {c c' : encode.verify.Cursor} {ex : Option encode.verify.Expect}
    (h : encode.verify.x86_step prog out prims w o fi s c ex = ok (.Ok (), w', o', c')) :
    ∃ pc : Std.U32, o'.step_at.val = o.step_at.val ++ [(UScalar.cast .U32 fi, s.first, pc)] ∧
      ∀ e, ex = some e → ∃ w0 n w1,
        encode.verify.check_bytes prog out prims w0 fi pc e = ok (.Ok n, w1) := by
  cases ex with
  | none =>
    x86_head
    split at h
    · iterate 4 obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      vsplit
      obtain ⟨⟨r2, w2⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
      cases r2 with
      | Err e => branch_err e
      | Ok n =>
      branch_ok n
      step_fin
      exact ⟨hv', fun e he => by cases he⟩
    · iterate 3 obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      vsplit
      obtain ⟨⟨r2, w2⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
      cases r2 with
      | Err e => branch_err e
      | Ok n =>
      branch_ok n
      step_fin
      exact ⟨hv', fun e he => by cases he⟩
  | some ex =>
    x86_head
    split at h
    · iterate 4 obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      vsplit
      obtain ⟨⟨r2, w2⟩, hs, h⟩ := (bind_eq_ok _ _ _).mp h
      cases r2 with
      | Err e => branch_err e
      | Ok n =>
      branch_ok n
      obtain ⟨⟨r3, o2⟩, hrs, h⟩ := (bind_eq_ok _ _ _).mp h
      cases r3 with
      | Err e => branch_err e
      | Ok u2 =>
      branch_ok u2
      step_fin
      refine ⟨by rw [record_sps_step_at hrs]; exact hv', ?_⟩
      intro e' he'
      cases he'
      obtain ⟨w0, hc⟩ := x86_straight_len_ok hs
      exact ⟨w0, n, w2, hc⟩
    · iterate 3 obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      vsplit
      obtain ⟨⟨r2, w2⟩, hs, h⟩ := (bind_eq_ok _ _ _).mp h
      cases r2 with
      | Err e => branch_err e
      | Ok n =>
      branch_ok n
      obtain ⟨⟨r3, o2⟩, hrs, h⟩ := (bind_eq_ok _ _ _).mp h
      cases r3 with
      | Err e => branch_err e
      | Ok u2 =>
      branch_ok u2
      step_fin
      refine ⟨by rw [record_sps_step_at hrs]; exact hv', ?_⟩
      intro e' he'
      cases he'
      obtain ⟨w0, hc⟩ := x86_straight_len_ok hs
      exact ⟨w0, n, w2, hc⟩

/-! ## The loops of `walk_function` and `prepare_x86` -/

/-- The walk's loop over `run_ok = false` stays false. -/
theorem walk_loop_false (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (prims : encode.prim_table.PrimTable) (w : encode.verify.Walk) (o : encode.verify.WalkOut)
    (fi : Std.Usize)
    (steps : Slice encode.verify.Step) (pre : Slice (Option encode.verify.Expect))
    (c : encode.verify.Cursor) (s : Str) (s1 : String) (k : Std.Usize)
    {w' : encode.verify.Walk} {o' : encode.verify.WalkOut} {c' : encode.verify.Cursor} {b : Bool}
    {s' : Str} {s1' : String}
    (h : encode.verify.walk_function_loop prog.atom_table prog.functions prog.exports prog.literals
      prog.on_load prog.records out.target out.atom_table out.text out.relocs out.funcs out.rodata
      out.relro out.literal_bss_size out.relro_relocs out.symbols out.stack_maps out.pcln
      out.reflection_atoms out.reds_sites out.step_addrs out.safepoint_rets prims w o fi steps pre c false s s1 k =
      ok (w', o', c', b, s', s1')) :
    b = false := by
  unfold encode.verify.walk_function_loop at h
  rw [loop] at h
  obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [encode.verify.walk_function_loop.body, Bool.false_eq_true, ite_false, ite_self] at hb
  cases Result.ok_injective hb
  dsimp only at h
  have h := Result.ok_injective h
  simp only [Prod.mk.injEq] at h
  exact h.2.2.2.1.symm

/-- **The walk's loop**: if it ends with `run_ok`, it only appended to `step_at`, and every step
from `k` on was accepted by `x86_step`, each from some walk state and cursor, into a `step_at`
that the end result extends. -/
theorem walk_loop_all (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (prims : encode.prim_table.PrimTable) (fi : Std.Usize)
    (steps : Slice encode.verify.Step) (pre : Slice (Option encode.verify.Expect)) :
    ∀ n (k : Std.Usize) (w : encode.verify.Walk) (o : encode.verify.WalkOut)
      (c : encode.verify.Cursor) (s : Str)
      (s1 : String) {w' : encode.verify.Walk} {o' : encode.verify.WalkOut}
      {c' : encode.verify.Cursor} {s' : Str} {s1' : String},
      steps.val.length - k.val = n →
      encode.verify.walk_function_loop prog.atom_table prog.functions prog.exports prog.literals
      prog.on_load prog.records out.target out.atom_table out.text out.relocs out.funcs out.rodata
      out.relro out.literal_bss_size out.relro_relocs out.symbols out.stack_maps out.pcln
      out.reflection_atoms out.reds_sites out.step_addrs out.safepoint_rets prims w o fi steps pre c true s s1 k =
        ok (w', o', c', true, s', s1') →
      o.step_at.val <+: o'.step_at.val ∧
      ∀ j st e, k.val ≤ j → steps.val[j]? = some st → pre.val[j]? = some e →
        ∃ wj oj cj wj' oj' cj',
          encode.verify.x86_step prog out prims wj oj fi st cj e = ok (.Ok (), wj', oj', cj') ∧
          oj'.step_at.val <+: o'.step_at.val := by
  intro n
  induction n with
  | zero =>
    intro k w o c s s1 w' o' c' s' s1' hn h
    have hge : ¬ (k < Slice.len steps) := by
      intro hc; have : k.val < steps.val.length := hc; omega
    unfold encode.verify.walk_function_loop at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.walk_function_loop.body, hge, ite_false] at hb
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
    unfold encode.verify.walk_function_loop at h
    rw [loop] at h
    have hmax := usize_max_ge
    have hp := steps.property
    obtain ⟨k1, hk1, vk1⟩ := uadd_ok k 1#usize (by simp; scalar_tac)
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.walk_function_loop.body, hlt, ite_true] at hb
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
        unfold encode.verify.walk_function_loop; exact h)) (by simp)
    | Ok u =>
      have hstp : ok stp = ok (cont (w1, o2, c1, true, s, s1, k1)) := by
        rw [← hb]; simp [hk1]
      cases Result.ok_injective hstp
      dsimp only at h
      have hrest := ih k1 w1 o2 c1 s s1 (by simp at vk1; omega) (by
        unfold encode.verify.walk_function_loop; exact h)
      cases u
      obtain ⟨pc, hpc, _⟩ := x86_step_ok_out hr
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
    (relocs : alloc.vec.Vec encode.Relocation) (sites : encode.native.cold_copies.Sites)
    (out : alloc.vec.Vec (Option encode.verify.Expect)) (s : Str) (s1 : String) (k : Std.Usize)
    {out1 : alloc.vec.Vec (Option encode.verify.Expect)} {b : Bool} {s' : Str} {s1' : String}
    (h : encode.verify.prepare_x86_loop prog.atom_table prog.functions prog.exports prog.literals
      prog.on_load prog.records prims steps f.id f.mod_atom f.fun_atom f.arity f.nparams f.nrets
      f.frame_size f.saved_csr_mask f.num_labels f.ops f.jump_tables f.safepoints f.regalloc
      f.regalloc_source f.prims relocs sites out false s s1 k = ok (out1, b, s', s1')) :
    b = false := by
  unfold encode.verify.prepare_x86_loop at h
  rw [loop] at h
  obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [encode.verify.prepare_x86_loop.body, Bool.false_eq_true, ite_false, ite_self] at hb
  cases Result.ok_injective hb
  dsimp only at h
  have h := Result.ok_injective h
  simp only [Prod.mk.injEq] at h
  exact h.2.1.symm

/-- **The preparation loop**: if it ends with `run_ok`, each step from `k` on has its
expectation at its index, produced by `prepare_x86_step` from some cold-copy and relocation
state. -/
theorem prepare_loop_all (prog : mach.PhysMachProgram) (prims : encode.prim_table.PrimTable)
    (f : mach.PhysMachFunction) (steps : Slice encode.verify.Step) :
    ∀ n (k : Std.Usize) (relocs : alloc.vec.Vec encode.Relocation)
      (sites : encode.native.cold_copies.Sites) (out : alloc.vec.Vec (Option encode.verify.Expect))
      (s : Str) (s1 : String) {out1 : alloc.vec.Vec (Option encode.verify.Expect)} {s' : Str}
      {s1' : String},
      steps.val.length - k.val = n → out.val.length = k.val →
      encode.verify.prepare_x86_loop prog.atom_table prog.functions prog.exports prog.literals
        prog.on_load prog.records prims steps f.id f.mod_atom f.fun_atom f.arity f.nparams f.nrets
        f.frame_size f.saved_csr_mask f.num_labels f.ops f.jump_tables f.safepoints f.regalloc
        f.regalloc_source f.prims relocs sites out true s s1 k = ok (out1, true, s', s1') →
      out.val <+: out1.val ∧
      ∀ j st, k.val ≤ j → steps.val[j]? = some st →
        ∃ o sites0 relocs0 sites0' relocs0', out1.val[j]? = some o ∧
          encode.verify.prepare_x86_step prog prims f st sites0 relocs0 = ok (.Ok o, sites0', relocs0') := by
  intro n
  induction n with
  | zero =>
    intro k relocs sites out s s1 out1 s' s1' hn hl h
    have hge : ¬ (k < Slice.len steps) := by
      intro hc; have : k.val < steps.val.length := hc; omega
    unfold encode.verify.prepare_x86_loop at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.prepare_x86_loop.body, hge, ite_false] at hb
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
    intro k relocs sites out s s1 out1 s' s1' hn hl h
    have hlt : k < Slice.len steps := by
      show k.val < steps.val.length; omega
    have hmax := usize_max_ge
    have hp := steps.property
    obtain ⟨k1, hk1, vk1⟩ := uadd_ok k 1#usize (by simp; scalar_tac)
    unfold encode.verify.prepare_x86_loop at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.prepare_x86_loop.body, hlt, ite_true] at hb
    obtain ⟨step, hstep, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨⟨r, sites1, relocs1⟩, hr, hb⟩ := (bind_eq_ok _ _ _).mp hb
    cases r with
    | Err e =>
      have hstp : ok stp = ok (cont (relocs1, sites1, out, false, e.stage, e.message, k1)) := by
        rw [← hb]; simp [hk1]
      cases Result.ok_injective hstp
      dsimp only at h
      exact absurd (prepare_loop_false prog prims f steps _ _ _ _ _ _ (by
        unfold encode.verify.prepare_x86_loop; exact h)) (by simp)
    | Ok o =>
      have hstp : ok stp = (do
          let out2 ← alloc.vec.Vec.push out o
          ok (cont (relocs1, sites1, out2, true, s, s1, k1))) := by
        rw [← hb]; simp [hk1]
      obtain ⟨out2, hout2, hstp⟩ := (bind_eq_ok _ _ _).mp hstp.symm
      have vout2 := BeamcProofs.Ssa.push_ok out o out2 hout2
      cases Result.ok_injective hstp
      dsimp only at h
      obtain ⟨hpre, hall⟩ := ih k1 relocs1 sites1 out2 s s1 (by simp at vk1; omega)
        (by simp at vk1; rw [vout2]; simp; omega) (by
          unfold encode.verify.prepare_x86_loop; exact h)
      refine ⟨(List.prefix_append _ _).trans (vout2 ▸ hpre), ?_⟩
      intro j st hkj hst
      rcases Nat.lt_or_ge k.val j with hj | hj
      · exact hall j st (by simp at vk1; omega) hst
      · have hkj' : j = k.val := by omega
        subst hkj'
        obtain ⟨hi1, rfl⟩ := sidx_ok _ _ _ hstep
        rw [List.getElem?_eq_getElem hi1, Option.some.injEq] at hst
        subst hst
        refine ⟨o, sites, relocs, sites1, relocs1, ?_, hr⟩
        obtain ⟨t, ht⟩ := hpre
        rw [← ht, vout2]
        simp [hl]

/-! ## Per-function soundness for kind-0 steps -/

theorem op_is_branch_effect {op : mach.MachOp} (hE : EffectOp op) :
    encode.verify.op_is_branch op = ok false := by
  cases op <;> simp_all [EffectOp, encode.verify.op_is_branch]

/-- `prepare_x86_step` on a kind-0 effect step outside a call stub gives the expectation
`expect_x86` computes without the stack shift. -/
theorem prepare_step_kind0 {prog : mach.PhysMachProgram} {prims : encode.prim_table.PrimTable}
    {f : mach.PhysMachFunction} {s : encode.verify.Step}
    {sites sites' : encode.native.cold_copies.Sites} {relocs relocs' : alloc.vec.Vec encode.Relocation}
    {o : Option encode.verify.Expect} {op : mach.MachOp}
    (hk : s.kind = encode.verify.STEP_OP) (hop : f.ops.val[s.first.val]? = some op)
    (hE : EffectOp op) (hout1 : s.out ≠ encode.verify.OUT_CALL_FIRST)
    (hout2 : s.out ≠ encode.verify.OUT_CALL_NEXT)
    (h : encode.verify.prepare_x86_step prog prims f s sites relocs = ok (.Ok o, sites', relocs')) :
    ∃ ex sites1, o = some ex ∧
      encode.verify.expect_x86 prog f s sites1 relocs false = ok (.Ok ex, sites', relocs') := by
  have hix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.MachOp) f.ops
      (UScalar.cast .Usize s.first) = ok op := vec_index_at f.ops _ op (by simpa using hop)
  unfold encode.verify.prepare_x86_step at h
  simp only [lift, bind_ok] at h
  vsplit
  obtain ⟨sites1, _, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [hix, bind_ok, op_is_branch_effect hE, Bool.and_false, Bool.false_eq_true,
    ite_false, hout1, decide_false, hout2] at h
  obtain ⟨⟨r, sites2, relocs1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Err e => branch_err e
  | Ok ex =>
    branch_ok ex
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨ex, sites1, rfl, hr⟩

/-- **Where the walk placed a step.** If `walk_function` accepts function `fi`, every step `j`
it walked has a placement `(fi, first, pc)` in the resulting `step_at`; if the step has an
expectation, the walk compared it (`check_bytes`) at that `pc`. -/
theorem walk_function_placed {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk}
    {o o' : encode.verify.WalkOut} {fi : Std.Usize}
    {steps : Slice encode.verify.Step} {lb : Std.Usize}
    {pre : Slice (Option encode.verify.Expect)} {f : mach.PhysMachFunction}
    (hf : prog.functions.val[fi.val]? = some f)
    (hw : encode.verify.walk_function prog out prims w o fi steps lb pre = ok (.Ok (), w', o'))
    {j : Nat} {st : encode.verify.Step} {e : Option encode.verify.Expect}
    (hst : steps.val[j]? = some st) (he : pre.val[j]? = some e) :
    ∃ pc : Std.U32, (UScalar.cast .U32 fi, st.first, pc) ∈ o'.step_at.val ∧
      ∀ ex, e = some ex → ∃ w0 n w1,
        encode.verify.check_bytes prog out prims w0 fi pc ex = ok (.Ok n, w1) := by
  have hfx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.PhysMachFunction)
      prog.functions fi = ok f := vec_index_at _ _ _ hf
  have h := hw
  unfold encode.verify.walk_function at h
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
        · out_last
    · vsplit
      split at h
      · verr_absurd
      · out_last
  subst ho
  obtain ⟨_, hall⟩ := walk_loop_all prog out prims fi steps pre _ 0#usize _ _ _ _ _ rfl hwl
  obtain ⟨wj, oj, cj, wj', oj', cj', hxs, hpfx⟩ := hall j st e (by simp) hst he
  obtain ⟨pc, hpc, hcb⟩ := x86_step_ok_out hxs
  exact ⟨pc, hpfx.subset (by rw [hpc]; simp), hcb⟩

/-- `prepare_x86` gives every step an expectation slot. -/
theorem prepare_x86_some {prog : mach.PhysMachProgram} {prims : encode.prim_table.PrimTable}
    {fi : Std.Usize} {steps : Slice encode.verify.Step}
    {pre : alloc.vec.Vec (Option encode.verify.Expect)} {f : mach.PhysMachFunction}
    (hf : prog.functions.val[fi.val]? = some f)
    (hp : encode.verify.prepare_x86 prog prims fi steps = ok (.Ok pre))
    {j : Nat} {st : encode.verify.Step} (hst : steps.val[j]? = some st) :
    ∃ e, (alloc.vec.Vec.deref pre).val[j]? = some e := by
  have hfx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.PhysMachFunction)
      prog.functions fi = ok f := vec_index_at _ _ _ hf
  -- the expectation of step `j`
  unfold encode.verify.prepare_x86 at hp
  simp only [hfx, bind_ok, alloc.vec.Vec.with_capacity] at hp
  obtain ⟨sites0, _, hp⟩ := (bind_eq_ok _ _ _).mp hp
  obtain ⟨_, _, hp⟩ := (bind_eq_ok _ _ _).mp hp
  obtain ⟨⟨out1, run_ok, s, s1⟩, hloop, hp⟩ := (bind_eq_ok _ _ _).mp hp
  cases run_ok with
  | false => simp at hp
  | true =>
  try dsimp only at hp
  try simp only [ite_true] at hp
  have hp := Result.ok_injective hp
  simp only [core.result.Result.Ok.injEq] at hp
  subst out1
  obtain ⟨_, hall⟩ := prepare_loop_all prog prims f steps _ 0#usize _ _ _ _ _ rfl
    (by simp [alloc.vec.Vec.new]) hloop
  obtain ⟨o, sites2, relocs2, sites2', relocs2', hpre, hstep⟩ := hall j st (by simp) hst
  exact ⟨o, by simpa [alloc.vec.Vec.deref] using hpre⟩

/-- **Kind-0 soundness of the validator's per-function pass, x86-64.** If `prepare_x86` and
`walk_function` accept function `fi`, every kind-0 step of it outside a call stub whose op is an
effect op with a block lemma has, at the address `pc` the walk recorded for it in `step_at`, bytes
that implement the op. -/
theorem walk_function_kind0 {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk}
    {o o' : encode.verify.WalkOut} {fi : Std.Usize}
    {steps : Slice encode.verify.Step} {lb : Std.Usize}
    {pre : alloc.vec.Vec (Option encode.verify.Expect)} {f : mach.PhysMachFunction}
    (hf : prog.functions.val[fi.val]? = some f)
    (hp : encode.verify.prepare_x86 prog prims fi steps = ok (.Ok pre))
    (hw : encode.verify.walk_function prog out prims w o fi steps lb (alloc.vec.Vec.deref pre) =
      ok (.Ok (), w', o'))
    {j : Nat} {st : encode.verify.Step} {op : mach.MachOp} (hst : steps.val[j]? = some st)
    (hk : st.kind = encode.verify.STEP_OP) (hc : st.count = 1#u32)
    (hout1 : st.out ≠ encode.verify.OUT_CALL_FIRST) (hout2 : st.out ≠ encode.verify.OUT_CALL_NEXT)
    (hop : f.ops.val[st.first.val]? = some op) (hE : EffectOp op) (hF : EncodedX86 op) :
    ∃ pc : Std.U32, (UScalar.cast .U32 fi, st.first, pc) ∈ o'.step_at.val ∧
      x86BlockAt out.text.val pc.val op := by
  have hfx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.PhysMachFunction)
      prog.functions fi = ok f := vec_index_at _ _ _ hf
  -- the expectation of step `j`
  unfold encode.verify.prepare_x86 at hp
  simp only [hfx, bind_ok, alloc.vec.Vec.with_capacity] at hp
  obtain ⟨sites0, _, hp⟩ := (bind_eq_ok _ _ _).mp hp
  obtain ⟨_, _, hp⟩ := (bind_eq_ok _ _ _).mp hp
  obtain ⟨⟨out1, run_ok, s, s1⟩, hloop, hp⟩ := (bind_eq_ok _ _ _).mp hp
  cases run_ok with
  | false => simp at hp
  | true =>
  try dsimp only at hp
  try simp only [ite_true] at hp
  have hp := Result.ok_injective hp
  simp only [core.result.Result.Ok.injEq] at hp
  subst out1
  obtain ⟨_, hall⟩ := prepare_loop_all prog prims f steps _ 0#usize _ _ _ _ _ rfl
    (by simp [alloc.vec.Vec.new]) hloop
  obtain ⟨o, sites2, relocs2, sites2', relocs2', hpre, hstep⟩ := hall j st (by simp) hst
  obtain ⟨ex, sites3, rfl, hex⟩ := prepare_step_kind0 hk hop hE hout1 hout2 hstep
  obtain ⟨bs, hbs, hfields, hsps, hblk⟩ := expect_x86_kind0 hk hc hop hE hF hex
  have hpre' : (alloc.vec.Vec.deref pre).val[j]? = some (some ex) := by
    simpa [alloc.vec.Vec.deref] using hpre
  obtain ⟨pc, hmem, hcb⟩ := walk_function_placed hf hw hst hpre'
  obtain ⟨w0, n, w1', hcb⟩ := hcb ex rfl
  obtain ⟨hle, hpfx⟩ := check_bytes_plain hfields hsps hcb
  exact ⟨pc, hmem, bs, x86BytesAt_of_prefix (hbs ▸ hpfx) (by omega), hblk⟩

/-- The same as `StepEncoded` of the step at the address `pc` the walk recorded for it. -/
theorem walk_function_kind0_stepEncoded {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk}
    {o o' : encode.verify.WalkOut} {fi : Std.Usize}
    {steps : Slice encode.verify.Step} {lb : Std.Usize}
    {pre : alloc.vec.Vec (Option encode.verify.Expect)} {f : mach.PhysMachFunction}
    {run : Nat → List mach.MachOp → List mach.MachOp → Drop → Prop}
    (hf : prog.functions.val[fi.val]? = some f)
    (hp : encode.verify.prepare_x86 prog prims fi steps = ok (.Ok pre))
    (hw : encode.verify.walk_function prog out prims w o fi steps lb (alloc.vec.Vec.deref pre) =
      ok (.Ok (), w', o'))
    (hF : ∀ op ∈ f.ops.val, EffectOp op → EncodedX86 op)
    {j : Nat} {st : encode.verify.Step} (hst : steps.val[j]? = some st)
    (hk : st.kind = encode.verify.STEP_OP) (hc : st.count = 1#u32)
    (hout1 : st.out ≠ encode.verify.OUT_CALL_FIRST) (hout2 : st.out ≠ encode.verify.OUT_CALL_NEXT) :
    ∃ pc : Std.U32, (UScalar.cast .U32 fi, st.first, pc) ∈ o'.step_at.val ∧
      StepEncoded (x86BlockAt out.text.val) run f.ops.val pc.val st := by
  by_cases hop : ∃ op, f.ops.val[st.first.val]? = some op ∧ EffectOp op
  · obtain ⟨op, hop, hE⟩ := hop
    obtain ⟨pc, hmem, hat⟩ := walk_function_kind0 hf hp hw hst hk hc hout1 hout2 hop hE
      (hF op (List.mem_of_getElem? hop) hE)
    refine ⟨pc, hmem, stepEncoded_kind0 (by rw [hk]; simp [encode.verify.STEP_OP]) (by rw [hc]; simp) ?_⟩
    intro op' hs hE'
    have : op' = op := by
      have h1 : stepOps f.ops.val st = [op] := by
        simp [stepOps, hc, List.take_one, List.head?_drop, hop]
      rw [h1] at hs; simpa using hs.symm
    subst this; exact hat
  · obtain ⟨e, he⟩ := prepare_x86_some hf hp hst
    obtain ⟨pc, hmem, _⟩ := walk_function_placed hf hw hst he
    refine ⟨pc, hmem, stepEncoded_kind0 (by rw [hk]; simp [encode.verify.STEP_OP]) (by rw [hc]; simp) ?_⟩
    intro op' hs hE'
    exfalso; apply hop
    refine ⟨op', ?_, hE'⟩
    have : (f.ops.val.drop st.first.val).take 1 = [op'] := by simpa [stepOps, hc] using hs
    simpa [List.take_one, List.head?_drop] using congrArg List.head? this

/-! ## Up to `verify_encoded` -/

theorem target_ne_self (t : BeamcCore.Opt.Target) :
    core.cmp.PartialEq.ne.trait_default Target.Insts.CoreCmpPartialEqTarget t t = ok false := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    Target.Insts.CoreCmpPartialEqTarget.eq]

/-- `walk_one` on x86-64 is `walk_function` on the function's steps and its x86 expectations. -/
theorem walk_one_x86 {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {steps : Slice (alloc.vec.Vec encode.verify.Step)} {lb spb : Std.Usize}
    {sp sp' : Slice Std.U32} {pf : encode.verify.PreparedFunc} {o o' : encode.verify.WalkOut}
    (h : encode.verify.walk_one prog out prims w o fi steps lb spb sp false pf =
      ok (.Ok (), w', o', sp')) :
    ∃ v w0 o0 w1 o1, steps.val[fi.val]? = some v ∧
      encode.verify.walk_function prog out prims w0 o0 fi (alloc.vec.Vec.deref v) lb
        (alloc.vec.Vec.deref pf.x86) = ok (.Ok (), w1, o1) := by
  unfold encode.verify.walk_one at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [Bool.false_eq_true, ite_false] at h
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
      out.reflection_atoms out.reds_sites out.step_addrs out.safepoint_rets pre hi steps prims a64 lbs sbs k sp o w false s s1 =
      ok (sp', o', w', b, s', s1')) :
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

/-- **The chunk loop**: ending with `run_ok`, it ran `walk_one` successfully on every function
from `k` to `hi`. -/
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
        out.reflection_atoms out.reds_sites out.step_addrs out.safepoint_rets pre hi steps prims false lbs sbs k sp o w true s s1 =
          ok (sp', o', w', true, s', s1') →
      ∀ (j : Std.Usize) pf, k.val ≤ j.val → j.val < hi.val → pre.val[j.val]? = some pf →
        ∃ wj oj lb spb spj wj' oj' spj', encode.verify.walk_one prog out prims wj oj j
          (alloc.vec.Vec.deref steps) lb spb spj false pf = ok (.Ok (), wj', oj', spj') := by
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
      exact absurd (chunk_loop_false prog out pre hi steps prims false lbs sbs _ _ _ _ _ _ (by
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
/-- An accepted `walk_chunk` over all functions of an x86-64 program ran `walk_one` successfully
on each. -/
theorem walk_chunk_x86 {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {pre : Slice encode.verify.PreparedFunc} {n : Std.Usize}
    {val : encode.verify.WalkChunk} (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (hn : n = alloc.vec.Vec.len prog.functions)
    (h : encode.verify.walk_chunk prog out wit pre 0#usize n = ok (.Ok val)) :
    ∀ (j : Std.Usize) pf, j.val < n.val → pre.val[j.val]? = some pf →
      ∃ wj oj lb spb spj wj' oj' spj', encode.verify.walk_one prog out wit.prims wj oj j
        (alloc.vec.Vec.deref wit.steps) lb spb spj false pf = ok (.Ok (), wj', oj', spj') := by
  unfold encode.verify.walk_chunk at h
  obtain ⟨a64, ha64, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [ht, target_ne_self] at ha64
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
  have hall := chunk_loop_all prog out pre n wit.steps wit.prims lbs sbs (n.val - (0#usize : Std.Usize).val)
    0#usize spp _ _ _ _ rfl hl
  exact hall j pf (by simp) hj hpf

theorem verify_prepared_chunk {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {pre : Slice encode.verify.PreparedFunc} {p}
    (h : encode.verify.verify_prepared prog out wit pre = ok (.Ok p)) :
    ∃ val, encode.verify.walk_chunk prog out wit pre 0#usize (alloc.vec.Vec.len prog.functions) =
      ok (.Ok val) := by
  unfold encode.verify.verify_prepared at h
  obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Err e => branch_err e
  | Ok val => exact ⟨val, hr⟩

/-- `prepare_function` on x86-64 is `prepare_x86` on the function's steps. -/
theorem prepare_function_x86 {prog : mach.PhysMachProgram} {wit : encode.EncodeWitness}
    {fi : Std.Usize} {pf : encode.verify.PreparedFunc}
    (h : encode.verify.prepare_function prog wit BeamcCore.Opt.Target.LinuxX86_64 fi = ok (.Ok pf)) :
    ∃ v, wit.steps.val[fi.val]? = some v ∧
      encode.verify.prepare_x86 prog wit.prims fi (alloc.vec.Vec.deref v) = ok (.Ok pf.x86) := by
  unfold encode.verify.prepare_function at h
  vsplit
  vsplit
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

/-- **The coverage loop**: ending in `Ok`, it prepared every function from `fi` on with
`prepare_function`, then ran `verify_prepared` on all of them. -/
theorem coverage_loop_ok (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (wit : encode.EncodeWitness) :
    ∀ n (fi : Std.Usize) (pre : alloc.vec.Vec encode.verify.PreparedFunc) {p},
      prog.functions.val.length - fi.val = n → pre.val.length = fi.val →
      encode.verify.verify_encoded_coverage_loop prog.atom_table prog.functions prog.exports
        prog.literals prog.on_load prog.records out wit pre fi = ok (.Ok p) →
      ∃ all : alloc.vec.Vec encode.verify.PreparedFunc, pre.val <+: all.val ∧
        encode.verify.verify_prepared prog out wit (alloc.vec.Vec.deref all) = ok (.Ok p) ∧
        ∀ (j : Std.Usize), fi.val ≤ j.val → j.val < prog.functions.val.length →
          ∃ pf, all.val[j.val]? = some pf ∧
            encode.verify.prepare_function prog wit out.target j = ok (.Ok pf) := by
  intro n
  induction n with
  | zero =>
    intro fi pre p hn hl h
    have hge : ¬ (fi < alloc.vec.Vec.len prog.functions) := by
      intro hc; have : fi.val < prog.functions.val.length := hc; omega
    unfold encode.verify.verify_encoded_coverage_loop at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.verify_encoded_coverage_loop.body, hge, ite_false] at hb
    obtain ⟨r, hr, hb⟩ := (bind_eq_ok _ _ _).mp hb
    cases Result.ok_injective hb
    dsimp only at h
    cases Result.ok_injective h
    refine ⟨pre, List.prefix_refl _, hr, ?_⟩
    intro j hj hj'
    omega
  | succ n ih =>
    intro fi pre p hn hl h
    have hlt : fi < alloc.vec.Vec.len prog.functions := by
      show fi.val < prog.functions.val.length; omega
    have hmax := usize_max_ge
    have hpl := prog.functions.property
    obtain ⟨fi1, hfi1, vfi1⟩ := uadd_ok fi 1#usize (by simp; scalar_tac)
    unfold encode.verify.verify_encoded_coverage_loop at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.verify_encoded_coverage_loop.body, hlt, ite_true] at hb
    obtain ⟨r, hr, hb⟩ := (bind_eq_ok _ _ _).mp hb
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_residual_err] at hb
      cases Result.ok_injective hb
      dsimp only at h
      cases Result.ok_injective h
    | Ok pf =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
      obtain ⟨pre1, hpre1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have vpre1 := BeamcProofs.Ssa.push_ok pre pf pre1 hpre1
      simp only [hfi1, bind_ok] at hb
      cases Result.ok_injective hb
      dsimp only at h
      obtain ⟨all, hpfx, hvp, hall⟩ := ih fi1 pre1 (by simp at vfi1; omega)
        (by simp at vfi1; rw [vpre1]; simp; omega) (by
          unfold encode.verify.verify_encoded_coverage_loop; exact h)
      refine ⟨all, (List.prefix_append _ _).trans (vpre1 ▸ hpfx), hvp, ?_⟩
      intro j hj hj'
      rcases Nat.lt_or_ge fi.val j.val with hk | hk
      · exact hall j (by simp at vfi1; omega) hj'
      · have hjk : j = fi := UScalar.eq_of_val_eq (by omega)
        subst hjk
        refine ⟨pf, ?_, hr⟩
        obtain ⟨t, ht⟩ := hpfx
        rw [← ht, vpre1]
        simp [hl]

/-- **Kind-0 soundness of `verify_encoded` on x86-64.** If the extracted validator accepts the
encoder's output for a program, every kind-0 step outside a call stub, of every function, whose op
is an effect op with a block lemma, has bytes in `.text` that implement the op, at the address the
validator compared it. -/
theorem verify_encoded_kind0 {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {stats} (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded prog out wit = ok (.Ok stats))
    {fi : Std.Usize} {f : mach.PhysMachFunction} {ss : alloc.vec.Vec encode.verify.Step}
    (hf : prog.functions.val[fi.val]? = some f) (hss : wit.steps.val[fi.val]? = some ss)
    {j : Nat} {st : encode.verify.Step} {op : mach.MachOp} (hst : ss.val[j]? = some st)
    (hk : st.kind = encode.verify.STEP_OP) (hc : st.count = 1#u32)
    (hout1 : st.out ≠ encode.verify.OUT_CALL_FIRST) (hout2 : st.out ≠ encode.verify.OUT_CALL_NEXT)
    (hop : f.ops.val[st.first.val]? = some op) (hE : EffectOp op) (hF : EncodedX86 op) :
    ∃ pc : Nat, x86BlockAt out.text.val pc op := by
  have hfl : fi.val < prog.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  unfold encode.verify.verify_encoded at h
  obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Err e => simp at h
  | Ok p =>
  unfold encode.verify.verify_encoded_coverage at hr
  obtain ⟨all, _, hvp, hall⟩ := coverage_loop_ok prog out wit _ 0#usize _ rfl
    (by simp [alloc.vec.Vec.with_capacity]) hr
  obtain ⟨pf, hpf, hprep⟩ := hall fi (by simp) hfl
  rw [ht] at hprep
  obtain ⟨v, hv, hpx⟩ := prepare_function_x86 hprep
  rw [hss, Option.some.injEq] at hv
  subst hv
  obtain ⟨val, hch⟩ := verify_prepared_chunk hvp
  obtain ⟨_, _, _, _, _, _, _, _, hwo⟩ := walk_chunk_x86 ht rfl hch fi pf (by simpa using hfl)
    (by simpa [alloc.vec.Vec.deref] using hpf)
  obtain ⟨v', w0, o0, w1, o1, hv', hwf⟩ := walk_one_x86 hwo
  have : v' = ss := by
    have := hv'.symm.trans (by simpa [alloc.vec.Vec.deref] using hss)
    simpa using this
  subst this
  obtain ⟨pc, _, hb⟩ := walk_function_kind0 hf hpx hwf (by simpa [alloc.vec.Vec.deref] using hst)
    hk hc hout1 hout2 hop hE hF
  exact ⟨pc.val, hb⟩

end BeamcProofs.Sim.VerifyX86
