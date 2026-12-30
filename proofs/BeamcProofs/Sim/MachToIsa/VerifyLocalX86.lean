/-
Workflow E, E3-In (x86-64): the local layout and site facts `nativeMachEv` reads (`ENC-IN-X86`),
from `verify_encoded_layout`. The op address function is `encAddr out addrs i`: the validator's
step address for each op, the function's text end past its last op. With the cursor runs of
`VerifyCursorX86` it is the walk's cursor at every op index up to the end.
-/
import BeamcProofs.Sim.MachToIsa.VerifyCursorX86
import BeamcProofs.EncodeVerifyPrimId

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyLocalX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err)
open BeamcProofs.Sim.VerifyCursorX86

/-- Op `k` of function `i`'s address: its validated step address, the function's text end past
its last op (as `Top.encAddr`). -/
def encAddr (out : encode.CompiledProgram) (addrs : alloc.vec.Vec (alloc.vec.Vec Std.U32))
    (i k : Nat) : Nat :=
  if k < (((addrs.val.map (·.val))[i]?).getD []).length then EncodeVerify.stepAddr addrs i k
  else ((out.funcs.val[i]?).map (fun cf => cf.text_offset.val + cf.text_len.val)).getD 0

/-! ## `split_rows`: one row per function, as long as its steps -/

theorem sr_inner_len (flat : Slice Std.U32) (steps : Slice (alloc.vec.Vec encode.verify.Step))
    (fi : Std.Usize) (hfi : fi.val < steps.val.length) :
    ∀ n (j : Std.Usize) (row : alloc.vec.Vec Std.U32) (k : Std.Usize) {j' : Std.Usize}
      {row' : alloc.vec.Vec Std.U32},
      (steps.val[fi.val]).val.length - k.val = n → k.val ≤ (steps.val[fi.val]).val.length →
      encode.verify.split_rows_loop0_loop0 flat steps j fi row k = ok (j', row') →
      row'.val.length = row.val.length + ((steps.val[fi.val]).val.length - k.val) := by
  have hv : Slice.index_usize steps fi = ok steps.val[fi.val] := by
    unfold Slice.index_usize
    simp [hfi]
  intro n
  induction n with
  | zero =>
    intro j row k j' row' hn hk h
    unfold encode.verify.split_rows_loop0_loop0 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    have hge : ¬ (k < alloc.vec.Vec.len steps.val[fi.val]) := by
      intro hc; have : k.val < (steps.val[fi.val]).val.length := hc; omega
    simp only [encode.verify.split_rows_loop0_loop0.body, hv, bind_ok, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    omega
  | succ n ih =>
    intro j row k j' row' hn hk h
    have hlt : k < alloc.vec.Vec.len steps.val[fi.val] := by
      show k.val < (steps.val[fi.val]).val.length; omega
    have hmax := usize_max_ge
    unfold encode.verify.split_rows_loop0_loop0 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.split_rows_loop0_loop0.body, hv, bind_ok, hlt, ite_true] at hb
    obtain ⟨x, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨row1, hrow1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨j1, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨k1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    cases Result.ok_injective hb
    dsimp only at h
    have vk1 := uadd_val hk1
    have vr := BeamcProofs.Ssa.push_ok _ _ _ hrow1
    have := ih j1 row1 k1 (by simp at vk1; omega) (by simp at vk1; omega)
      (by unfold encode.verify.split_rows_loop0_loop0; exact h)
    rw [this, vr]
    simp at vk1 ⊢
    omega

theorem sr_outer_len (flat : Slice Std.U32) (steps : Slice (alloc.vec.Vec encode.verify.Step)) :
    ∀ n (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (j fi : Std.Usize)
      {out' : alloc.vec.Vec (alloc.vec.Vec Std.U32)},
      steps.val.length - fi.val = n → out.val.length = fi.val → fi.val ≤ steps.val.length →
      encode.verify.split_rows_loop0 flat steps out j fi = ok out' →
      out'.val.length = steps.val.length ∧
      ∀ i, fi.val ≤ i → (hi : i < steps.val.length) →
        ∃ r : alloc.vec.Vec Std.U32, out'.val[i]? = some r ∧
          r.val.length = (steps.val[i]).val.length := by
  intro n
  induction n with
  | zero =>
    intro out j fi out' hn hl hfl h
    have hge : ¬ (fi < Slice.len steps) := by
      intro hc; have : fi.val < steps.val.length := hc; omega
    unfold encode.verify.split_rows_loop0 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.split_rows_loop0.body, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    cases Result.ok_injective h
    refine ⟨by omega, fun i h1 h2 => by omega⟩
  | succ n ih =>
    intro out j fi out' hn hl hfl h
    have hlt : fi < Slice.len steps := by
      show fi.val < steps.val.length; omega
    have hmax := usize_max_ge
    have hp := steps.property
    unfold encode.verify.split_rows_loop0 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.split_rows_loop0.body, hlt, ite_true] at hb
    obtain ⟨v, hv, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨⟨j1, row1⟩, hrow, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨out1, hout1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨fi1, hfi1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    cases Result.ok_injective hb
    dsimp only at h
    have vfi1 := uadd_val hfi1
    have vo := BeamcProofs.Ssa.push_ok _ _ _ hout1
    obtain ⟨hi1, rfl⟩ := sidx_ok _ _ _ hv
    have hrl := sr_inner_len flat steps fi hi1 _ j _ 0#usize rfl (by simp) hrow
    obtain ⟨hlen, hrows⟩ := ih out1 j1 fi1 (by simp at vfi1; omega)
      (by rw [vo]; simp at vfi1; simp; omega) (by simp at vfi1; omega)
      (by unfold encode.verify.split_rows_loop0; exact h)
    refine ⟨hlen, fun i h1 h2 => ?_⟩
    rcases Nat.lt_or_ge fi.val i with hk | hk
    · exact hrows i (by simp at vfi1; omega) h2
    · have hik : i = fi.val := by omega
      subst hik
      obtain ⟨hl1, hrest⟩ := VerifyStepAddr.sr_outer flat steps _ out1 j1 fi1 rfl
        (by rw [vo]; simp at vfi1; simp; omega)
        (by unfold encode.verify.split_rows_loop0; exact h)
      refine ⟨row1, ?_, ?_⟩
      · rw [hl1 fi.val (by rw [vo]; simp; omega), vo]
        simp [hl]
      · rw [hrl]
        simp [alloc.vec.Vec.with_capacity]

/-- **`steps_by_function`'s rows**: one per function, as long as the function's steps. -/
theorem sbf_rows {sa : Slice (Std.U32 × Std.U32 × Std.U32)}
    {steps : Slice (alloc.vec.Vec encode.verify.Step)}
    {addrs : alloc.vec.Vec (alloc.vec.Vec Std.U32)}
    (h : encode.verify.steps_by_function sa steps = ok (.Ok addrs)) :
    addrs.val.length = steps.val.length ∧ ∀ i, (hi : i < steps.val.length) →
      ∃ r : alloc.vec.Vec Std.U32, addrs.val[i]? = some r ∧
        r.val.length = (steps.val[i]).val.length := by
  unfold encode.verify.steps_by_function at h
  simp only [lift, bind_ok] at h
  split at h
  · verr_absurd
  split at h
  · verr_absurd
  obtain ⟨keys1, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨order, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨expected, _, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  split at h
  · verr_absurd
  obtain ⟨incr, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · verr_absurd
  obtain ⟨⟨ok1, flat1⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if ok1 = true then _ else _) = _ at h
  split at h
  · obtain ⟨v, hsr, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    unfold encode.verify.split_rows at hsr
    obtain ⟨hlen, hrows⟩ := sr_outer_len _ steps _ _ 0#usize 0#usize rfl
      (by simp [alloc.vec.Vec.with_capacity]) (by simp) hsr
    exact ⟨hlen, fun i hi => hrows i (by simp) hi⟩
  · verr_absurd

open VerifyStepAddr in
/-- The validator's `step_addrs` has exactly one row per witness row. -/
theorem layout_addrs_len {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets))) :
    addrs.val.length = wit.steps.val.length := by
  unfold encode.verify.verify_encoded_layout at h
  obtain ⟨all, _, ⟨val, chunks, t, hwc, hch, hfin, hp⟩, _⟩ :=
    layout_loop_ok prog out wit _ 0#usize _ rfl (by simp [alloc.vec.Vec.with_capacity]) h
  obtain ⟨sa, -, hsbf⟩ := finish_sbf (fun _ => True) (by intros; trivial) hfin
  have haddr : t.2.2.2.1 = addrs := by
    simp only [Prod.mk.injEq] at hp; exact hp.2.1.symm
  rw [haddr] at hsbf
  simpa [alloc.vec.Vec.deref] using (sbf_rows hsbf).1

open VerifyStepAddr in
/-- The validator's `step_addrs` has one row per function, as long as its steps. -/
theorem layout_rows {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets))) :
    ∀ i, (hi : i < wit.steps.val.length) →
      ∃ r : alloc.vec.Vec Std.U32, addrs.val[i]? = some r ∧
        r.val.length = (wit.steps.val[i]).val.length := by
  unfold encode.verify.verify_encoded_layout at h
  obtain ⟨all, _, ⟨val, chunks, t, hwc, hch, hfin, hp⟩, _⟩ :=
    layout_loop_ok prog out wit _ 0#usize _ rfl (by simp [alloc.vec.Vec.with_capacity]) h
  obtain ⟨sa, -, hsbf⟩ := finish_sbf (fun _ => True) (by intros; trivial) hfin
  have haddr : t.2.2.2.1 = addrs := by
    simp only [Prod.mk.injEq] at hp; exact hp.2.1.symm
  rw [haddr] at hsbf
  intro i hi
  obtain ⟨r, h1, h2⟩ := (sbf_rows hsbf).2 i (by simpa [alloc.vec.Vec.deref] using hi)
  exact ⟨r, h1, by simpa [alloc.vec.Vec.deref] using h2⟩

/-- **The op address function is the cursor** (x86-64, narrow build): `encAddr out addrs fi k`
is function `fi`'s run cursor `Cs fi k` at every op index `k` up to the end. -/
theorem encAddr_cursor {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    {pre : Slice encode.verify.PreparedFunc} {Cs : Nat → Nat → encode.verify.Cursor}
    (hsa : ∀ (fi : Std.Usize) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (st : encode.verify.Step), wit.steps.val[fi.val]? = some v → v.val[j]? = some st →
      EncodeVerify.stepAddr addrs fi.val j = (Cs fi.val j).cur.val)
    {Ws : Nat → Nat → encode.verify.Walk} {fi : Std.Usize}
    (hr : RunX86 prog out wit.prims pre (alloc.vec.Vec.deref wit.steps) fi (Ws fi.val) (Cs fi.val))
    {v : alloc.vec.Vec encode.verify.Step} (hv : wit.steps.val[fi.val]? = some v)
    {k : Nat} (hk : k ≤ v.val.length) :
    encAddr out addrs fi.val k = (Cs fi.val k).cur.val := by
  have hi : fi.val < wit.steps.val.length := (List.getElem?_eq_some_iff.mp hv).1
  obtain ⟨r, hr', hrl⟩ := layout_rows h fi.val hi
  have hvv : wit.steps.val[fi.val] = v := by
    rw [List.getElem?_eq_getElem hi] at hv; exact Option.some.inj hv
  rw [hvv] at hrl
  have hrow : (((addrs.val.map (·.val))[fi.val]?).getD []).length = v.val.length := by
    simp [hr', hrl]
  unfold encAddr
  rw [hrow]
  rcases Nat.lt_or_ge k v.val.length with hlt | hge
  · rw [if_pos hlt]
    exact hsa fi v k _ hv (List.getElem?_eq_getElem hlt)
  · have hke : k = v.val.length := by omega
    subst hke
    rw [if_neg (Nat.lt_irrefl _)]
    obtain ⟨f, v', pf, cf, O, lb, -, hv', -, hcf, -, -, -, hend⟩ := hr
    have hv'' : wit.steps.val[fi.val]? = some v' := by simpa [alloc.vec.Vec.deref] using hv'
    rw [hv, Option.some.injEq] at hv''
    subst hv''
    rw [hcf, hend]
    rfl

/-! ## Labels: a label step emits nothing -/

theorem label_only_label {s : encode.verify.Step} {ops : Slice mach.MachOp} {l : Std.U32}
    (hk : s.kind = encode.verify.STEP_OP) (hc : s.count = 1#u32)
    (hop : ops.val[s.first.val]? = some (.Label l)) :
    encode.verify.label_only s ops = ok true := by
  have hix : Slice.index_usize ops (UScalar.cast .Usize s.first) = ok (.Label l) :=
    slice_index_ok' ops _ _ (by simpa using hop)
  have hlt : s.first.val < ops.val.length := (List.getElem?_eq_some_iff.mp hop).1
  have hc' := VerifyStepAddr.cast_usize_u32 s.first
  unfold encode.verify.label_only
  simp only [lift, bind_ok, hk, hc, ite_true]
  rw [if_pos (show UScalar.cast .Usize s.first < Slice.len ops by
    show (UScalar.cast .Usize s.first).val < ops.val.length; omega)]
  simp [hix]

/-- **A label step's expectation is empty.** -/
theorem expect_x86_label {prog : mach.PhysMachProgram} {f : mach.PhysMachFunction}
    {s : encode.verify.Step} {sites sites' : encode.native.cold_copies.Sites}
    {relocs relocs' : alloc.vec.Vec encode.Relocation} {ex : encode.verify.Expect}
    {l : Std.U32} {rsp : Bool}
    (hk : s.kind = encode.verify.STEP_OP) (hc : s.count = 1#u32)
    (hop : f.ops.val[s.first.val]? = some (.Label l))
    (h : encode.verify.expect_x86 prog f s sites relocs rsp = ok (.Ok ex, sites', relocs')) :
    ex.bytes.val = [] ∧ ex.fields.val = [] ∧ ex.sps.val = [] := by
  have hmax := usize_max_ge
  have hcnt : UScalar.cast .Usize s.count = 1#usize := UScalar.eq_of_val_eq (by rw [hc]; simp)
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
  obtain ⟨e0, he0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨e1, he1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨base, hbase, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [label_only_label hk hc (by simpa [alloc.vec.Vec.deref] using hop)] at hb
  cases Result.ok_injective hb
  simp only [ite_true] at h
  have h := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h
  obtain ⟨rfl, -, -⟩ := h
  simp [alloc.vec.Vec.new]

/-- **A plain check moves the cursor by the expected bytes**: `check_bytes` without fields or
safepoints returns the length of the expected bytes, which are in `.text` at the cursor. -/
theorem check_bytes_plain_len {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {pc : Std.U32} {ex : encode.verify.Expect} {n : Std.U32}
    (hf : ex.fields.val = []) (hs : ex.sps.val = [])
    (h : encode.verify.check_bytes prog out prims w fi pc ex = ok (.Ok n, w')) :
    n.val = ex.bytes.val.length ∧ pc.val + ex.bytes.val.length ≤ out.text.val.length ∧
      ex.bytes.val <+: out.text.val.drop pc.val := by
  obtain ⟨hle0, hpfx⟩ := VerifyX86.check_bytes_plain hf hs h
  refine ⟨?_, hle0, hpfx⟩
  unfold encode.verify.check_bytes at h
  simp only [lift, bind_ok] at h
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  have vi3 := uadd_val hi3
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  rename_i hle
  have hle' : i3.val ≤ out.text.val.length := by
    by_contra hc
    exact hle (by show (alloc.vec.Vec.len out.text).val < i3.val; simp; omega)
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
  have heq := VerifyX86.u8_slice_ne_false hb2
  have hv : sl.val = ex.bytes.val := by rw [heq]; rfl
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hn
  obtain ⟨rfl, -⟩ := hn
  have hpc : (UScalar.cast .Usize pc).val = pc.val := by simp
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at hsl
  split at hsl
  · have hsl' := Result.ok_injective hsl
    have hsv : sl.val = List.slice (UScalar.cast .Usize pc).val (UScalar.cast .Usize i6).val
        out.text.val := by
      rw [← hsl', Slice.from_val]; rfl
    rw [hv, hpc] at hsv
    have hl := congrArg List.length hsv
    rw [List.slice_length] at hl
    have hi6c := VerifyStepAddr.cast_usize_u32 i6
    have hac := VerifyStepAddr.cast_usize_u32 (UScalar.cast .U32 (alloc.vec.Vec.len ex.bytes))
    have hpc' := VerifyStepAddr.cast_usize_u32 pc
    have htr : (UScalar.cast .U32 (alloc.vec.Vec.len ex.bytes)).val ≤ (alloc.vec.Vec.len ex.bytes).val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_le _ _
    simp only [alloc.vec.Vec.len] at hac vi3 vi6 htr ⊢
    omega
  · simp at hsl

/-- **An accepted `check_bytes` step lies inside `.text`**: `pc + |ex.bytes| ≤ |.text|` (the bound
is checked on the `usize` length, before its `u32` cast), with no premise on the length. With
`walk_chunk_text_len` it bounds `|ex.bytes|` by `u32::MAX`. -/
theorem check_bytes_len_le_text {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {pc : Std.U32} {ex : encode.verify.Expect} {n : Std.U32}
    (h : encode.verify.check_bytes prog out prims w fi pc ex = ok (.Ok n, w')) :
    pc.val + ex.bytes.val.length ≤ out.text.val.length := by
  unfold encode.verify.check_bytes at h
  simp only [lift, bind_ok] at h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  have vi2 := uadd_val hi2
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  rename_i hle
  have hpc := VerifyStepAddr.cast_usize_u32 pc
  have hle' : i2.val ≤ out.text.val.length := by
    by_contra hc
    exact hle (by show (alloc.vec.Vec.len out.text).val < i2.val; simp; omega)
  have hbl : (alloc.vec.Vec.len ex.bytes).val = ex.bytes.val.length := by simp [alloc.vec.Vec.len]
  omega

/-! ## The prepared expectation of each step -/

/-- Step `j` of function `fi`'s prepared x86-64 expectation is `prepare_x86_step`'s. -/
theorem prep_step {prog : mach.PhysMachProgram} {wit : encode.EncodeWitness}
    {fi : Std.Usize} {pf : encode.verify.PreparedFunc} {f : mach.PhysMachFunction}
    (hf : prog.functions.val[fi.val]? = some f)
    (hprep : encode.verify.prepare_function prog wit BeamcCore.Opt.Target.LinuxX86_64 fi =
      ok (.Ok pf))
    {v : alloc.vec.Vec encode.verify.Step} (hv : wit.steps.val[fi.val]? = some v)
    {j : Nat} {st : encode.verify.Step} (hst : v.val[j]? = some st) :
    ∃ o sites0 relocs0 sites0' relocs0', pf.x86.val[j]? = some o ∧
      encode.verify.prepare_x86_step prog wit.prims f st sites0 relocs0 =
        ok (.Ok o, sites0', relocs0') := by
  obtain ⟨v', hv', hpx⟩ := VerifyX86.prepare_function_x86 hprep
  rw [hv, Option.some.injEq] at hv'
  subst hv'
  have hfx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.PhysMachFunction)
      prog.functions fi = ok f := vec_index_at _ _ _ hf
  have hp := hpx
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
  obtain ⟨_, hall'⟩ := VerifyX86.prepare_loop_all prog wit.prims f _ _ 0#usize _ _ _ _ _ rfl
    (by simp [alloc.vec.Vec.new]) hloop
  obtain ⟨o, s0, r0, s0', r0', hpre, hstep⟩ :=
    hall' j st (by simp) (by simpa [alloc.vec.Vec.deref] using hst)
  exact ⟨o, s0, r0, s0', r0', by rw [← hp]; exact hpre, hstep⟩

/-- A label step's prepared expectation is empty. -/
theorem prepare_step_label {prog : mach.PhysMachProgram} {prims : encode.prim_table.PrimTable}
    {f : mach.PhysMachFunction} {s : encode.verify.Step}
    {sites sites' : encode.native.cold_copies.Sites}
    {relocs relocs' : alloc.vec.Vec encode.Relocation}
    {o : Option encode.verify.Expect} {l : Std.U32}
    (hk : s.kind = encode.verify.STEP_OP) (hc : s.count = 1#u32)
    (hop : f.ops.val[s.first.val]? = some (.Label l))
    (h : encode.verify.prepare_x86_step prog prims f s sites relocs = ok (.Ok o, sites', relocs')) :
    ∃ ex, o = some ex ∧ ex.bytes.val = [] ∧ ex.fields.val = [] ∧ ex.sps.val = [] := by
  have hix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.MachOp) f.ops
      (UScalar.cast .Usize s.first) = ok (.Label l) := vec_index_at f.ops _ _ (by simpa using hop)
  have hbr : encode.verify.op_is_branch (.Label l) = ok false := by
    simp [encode.verify.op_is_branch]
  unfold encode.verify.prepare_x86_step at h
  simp only [lift, bind_ok] at h
  vsplit
  obtain ⟨sites1, _, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [hix, bind_ok, hbr, Bool.and_false, Bool.false_eq_true, ite_false] at h
  split at h <;>
  · obtain ⟨⟨r, sites2, relocs1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    cases r with
    | Err e => branch_err e
    | Ok ex =>
      branch_ok ex
      have h := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      exact ⟨ex, rfl, expect_x86_label hk hc hop hr⟩


/-! ## Each op at its index -/

/-- The narrow-build hypotheses on the witness steps: one op per step, outside any call stub;
a `Label` op is its own `STEP_OP` step. (`verify_certified_narrowKinds`, V1b #1348, gives the
first two; the label clause from the step rules.) -/
structure NarrowWit (prog : mach.PhysMachProgram) (wit : encode.EncodeWitness) : Prop where
  out_none : ∀ (i : Nat) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
    (st : encode.verify.Step), wit.steps.val[i]? = some v →
    v.val[j]? = some st → st.out = encode.verify.OUT_NONE
  count_one : ∀ (i : Nat) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
    (st : encode.verify.Step), wit.steps.val[i]? = some v →
    v.val[j]? = some st → st.count = 1#u32
  label_op : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
    (j : Nat) (st : encode.verify.Step) (l : Std.U32), prog.functions.val[i]? = some f →
    wit.steps.val[i]? = some v → v.val[j]? = some st →
    f.ops.val[st.first.val]? = some (.Label l) → st.kind = encode.verify.STEP_OP

/-- **Each op at its index** (x86-64, narrow build): function `fi` has one cursor run `Cs fi`;
`encAddr k` is its cursor at every op index up to the end; op `k` is step `k`, with its prepared
expectation `e`, and the next op is `len` bytes on, `len` what step `k` checked. -/
theorem layout_ops {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit) :
    ∃ (pre : Slice encode.verify.PreparedFunc) (Ws : Nat → Nat → encode.verify.Walk)
      (Cs : Nat → Nat → encode.verify.Cursor),
      ∀ (fi : Std.Usize) (f : mach.PhysMachFunction), prog.functions.val[fi.val]? = some f →
        RunX86 prog out wit.prims pre (alloc.vec.Vec.deref wit.steps) fi (Ws fi.val) (Cs fi.val) ∧
        (∀ k, k ≤ f.ops.val.length → encAddr out addrs fi.val k = (Cs fi.val k).cur.val) ∧
        ∀ (k : Nat) (op : mach.MachOp), f.ops.val[k]? = some op →
          ∃ (v : alloc.vec.Vec encode.verify.Step) (st : encode.verify.Step)
            (pf : encode.verify.PreparedFunc) (e : Option encode.verify.Expect) (len : Std.U32),
            wit.steps.val[fi.val]? = some v ∧ v.val[k]? = some st ∧ st.first.val = k ∧
            st.count = 1#u32 ∧ pre.val[fi.val]? = some pf ∧
            encode.verify.prepare_function prog wit out.target fi = ok (.Ok pf) ∧
            pf.x86.val[k]? = some e ∧
            (Cs fi.val (k + 1)).cur.val = (Cs fi.val k).cur.val + len.val ∧
            (∀ x, e = some x → ∃ w0 w1,
              encode.verify.check_bytes prog out wit.prims w0 fi (Cs fi.val k).cur x =
                ok (.Ok len, w1)) ∧
            (e = none → ∃ w0 w1,
              encode.verify.x86_branch_len prog out wit.prims w0 fi st (Cs fi.val k).cur false =
                ok (.Ok len, w1)) := by
  obtain ⟨pre, Ws, Cs, hruns, hsa⟩ := verify_encoded_layout_cursor ht h hw.out_none
  refine ⟨pre, Ws, Cs, fun fi f hf => ?_⟩
  have hfl : fi.val < prog.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  obtain ⟨⟨pf, hpf, hprep⟩, hr⟩ := hruns fi hfl
  obtain ⟨f', v, pf', cf, O, lb, hf', hv', hpf', -, -, -, -, -⟩ := hr
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  have hv : wit.steps.val[fi.val]? = some v := by simpa [alloc.vec.Vec.deref] using hv'
  have hcnt : ∀ (j : Nat) (st : encode.verify.Step), v.val[j]? = some st → st.count.val = 1 := by
    intro j st hst; rw [hw.count_one _ v j st hv hst]; rfl
  obtain ⟨-, hfirst, hlen⟩ := (hruns fi hfl).2.first_eq hv'  hcnt
  have hvl := hlen f hf
  refine ⟨hruns fi hfl |>.2, fun k hk => encAddr_cursor h hsa (hruns fi hfl).2 hv (by omega),
    fun k op hop => ?_⟩
  have hk : k < v.val.length := by
    have := (List.getElem?_eq_some_iff.mp hop).1; omega
  obtain ⟨f'', pf'', st, e, op', hf'', hpf'', hst, hej, -, -, -, len, hl, hcb, hbr⟩ :=
    (hruns fi hfl).2.step hv' hk
  rw [hpf, Option.some.injEq] at hpf''
  subst hpf''
  rw [hf, Option.some.injEq] at hf''
  subst hf''
  refine ⟨v, st, pf, e, len, hv, hst, hfirst k st hst, hw.count_one _ v k st hv hst, hpf, hprep,
    hej, hl, hcb, hbr⟩

/-- Function `i` as a `Usize` index. -/
theorem fn_usize {prog : mach.PhysMachProgram} {i : Nat} (hi : i < prog.functions.val.length) :
    ∃ fi : Std.Usize, fi.val = i := by
  have hpl := prog.functions.property
  exact ⟨UScalar.ofNatCore i (by scalar_tac), UScalar.ofNatCore_val_eq _⟩

theorem fnOps_of {prog : mach.PhysMachProgram} {i : Nat} {f : mach.PhysMachFunction}
    (hf : prog.functions.val[i]? = some f) : BeamcProofs.Sim.fnOps prog i = f.ops.val := by
  simp [BeamcProofs.Sim.fnOps, hf]

/-- **`X86LocalLayout.label`**: a label advances nothing, `encAddr (k + 1) = encAddr k`. -/
theorem local_label {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit) :
    ∀ i, i < prog.functions.val.length → ∀ k l, LabelAt (BeamcProofs.Sim.fnOps prog i) l k →
      encAddr out addrs i (k + 1) = encAddr out addrs i k := by
  obtain ⟨pre, Ws, Cs, H⟩ := layout_ops ht h hw
  intro i hi k l hlab
  obtain ⟨fi, rfl⟩ := fn_usize hi
  have hf : prog.functions.val[fi.val]? = some prog.functions.val[fi.val] :=
    List.getElem?_eq_getElem hi
  obtain ⟨-, henc, hops⟩ := H fi _ hf
  have hop : (prog.functions.val[fi.val]).ops.val[k]? = some (.Label l) := by
    unfold LabelAt at hlab; rwa [fnOps_of hf] at hlab
  have hk : k < (prog.functions.val[fi.val]).ops.val.length := (List.getElem?_eq_some_iff.mp hop).1
  obtain ⟨v, st, pf, e, len, hv, hst, hfirst, hc, -, hprep, hej, hl, hcb, -⟩ := hops k _ hop
  rw [ht] at hprep
  obtain ⟨o, s0, r0, s0', r0', ho, hstep⟩ := prep_step hf hprep hv hst
  rw [hej, Option.some.injEq] at ho
  subst ho
  have hop' : (prog.functions.val[fi.val]).ops.val[st.first.val]? = some (.Label l) := by
    rw [hfirst]; exact hop
  obtain ⟨ex, rfl, hb, hfl, hsp⟩ := prepare_step_label
    (hw.label_op _ _ v k st l hf hv hst hop') hc hop' hstep
  obtain ⟨w0, w1, hcb'⟩ := hcb ex rfl
  obtain ⟨hn, -, -⟩ := check_bytes_plain_len hfl hsp hcb'
  rw [henc (k + 1) (by omega), henc k (by omega), hl, hn, hb]
  simp

/-- `check_bytes` with fields returns the expectation's byte count (as a `u32`). -/
theorem check_bytes_n_fields {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {pc : Std.U32} {ex : encode.verify.Expect} {n : Std.U32}
    (hf : ex.fields.val ≠ [])
    (h : encode.verify.check_bytes prog out prims w fi pc ex = ok (.Ok n, w')) :
    n = UScalar.cast .U32 (alloc.vec.Vec.len ex.bytes) := by
  unfold encode.verify.check_bytes at h
  simp only [lift, bind_ok] at h
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  have hfe : alloc.vec.Vec.is_empty ex.fields = ok false := by
    simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, hf]
  simp only [hfe, bind_ok, Bool.false_eq_true, ite_false] at h
  obtain ⟨⟨w1, ok1⟩, hl2, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if ok1 = true then _ else _) = _ at h
  split at h
  swap
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨w2, run_ok, s1, s2⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if run_ok = true then _ else _) = _ at h
  split at h
  · have hn := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hn
    exact hn.1.symm
  · simp at h

/-- A `u32` cast of a small length is the length. -/
theorem cast_len_small {α} (v : alloc.vec.Vec α) (h : v.val.length < 2 ^ 32) :
    (UScalar.cast .U32 (alloc.vec.Vec.len v)).val = v.val.length := by
  have h' : v.val.length < 4294967296 := h
  simp [UScalar.cast_val_eq, Nat.mod_eq_of_lt h']

/-- `steps_by_function` refuses more than `u32::MAX` functions. -/
theorem sbf_count {sa : Slice (Std.U32 × Std.U32 × Std.U32)}
    {steps : Slice (alloc.vec.Vec encode.verify.Step)}
    {addrs : alloc.vec.Vec (alloc.vec.Vec Std.U32)}
    (h : encode.verify.steps_by_function sa steps = ok (.Ok addrs)) :
    steps.val.length ≤ U32.max := by
  unfold encode.verify.steps_by_function at h
  simp only [lift, bind_ok] at h
  split at h
  · verr_absurd
  rename_i hle
  have h1 : ¬ ((UScalar.cast .Usize core.num.U32.MAX).val < (Slice.len steps).val) := hle
  have hc := VerifyStepAddr.cast_usize_u32 core.num.U32.MAX
  have h3 := UScalar.hmax core.num.U32.MAX
  have h5 : core.num.U32.MAX.val ≤ U32.max := by scalar_tac
  have h6 := U32.max_eq
  have h4 : (Slice.len steps).val = steps.val.length := rfl
  omega

/-- `walk_chunk` checks one witness row per function. -/
theorem walk_chunk_steps_len {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {pre : Slice encode.verify.PreparedFunc} {lo hi : Std.Usize}
    {val : encode.verify.WalkChunk}
    (h : encode.verify.walk_chunk prog out wit pre lo hi = ok (.Ok val)) :
    wit.steps.val.length = prog.functions.val.length := by
  unfold encode.verify.walk_chunk at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  vsplit
  rename_i h1
  simp at h1; exact h1

/-- `walk_chunk` ran `walk_bases`, which bounds `.text` by `u32::MAX`. -/
theorem walk_chunk_text_len {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {pre : Slice encode.verify.PreparedFunc} {lo hi : Std.Usize}
    {val : encode.verify.WalkChunk}
    (h : encode.verify.walk_chunk prog out wit pre lo hi = ok (.Ok val)) :
    out.text.val.length ≤ U32.max := by
  unfold encode.verify.walk_chunk at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  vsplit
  vsplit
  vsplit
  vsplit
  vsplit
  obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases r with v | e
  · exact BeamcProofs.EncodeVerify.PrimId.walk_bases_text hr
  · branch_err e

open VerifyStepAddr in
/-- **At most `u32::MAX` functions** when `verify_encoded_layout` accepts. -/
theorem layout_fn_count {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets))) :
    prog.functions.val.length ≤ U32.max := by
  unfold encode.verify.verify_encoded_layout at h
  obtain ⟨all, _, ⟨val, chunks, t, hwc, hch, hfin, hp⟩, _⟩ :=
    layout_loop_ok prog out wit _ 0#usize _ rfl (by simp [alloc.vec.Vec.with_capacity]) h
  obtain ⟨sa, -, hsbf⟩ := finish_sbf (fun _ => True) (by intros; trivial) hfin
  have := sbf_count hsbf
  rw [← walk_chunk_steps_len hwc]
  simpa [alloc.vec.Vec.deref] using this

open VerifyStepAddr in
/-- **`.text` has at most `u32::MAX` bytes** when `verify_encoded_layout` accepts. -/
theorem layout_text_len {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets))) :
    out.text.val.length ≤ U32.max := by
  unfold encode.verify.verify_encoded_layout at h
  obtain ⟨all, _, ⟨val, chunks, t, hwc, -, -, -⟩, _⟩ :=
    layout_loop_ok prog out wit _ 0#usize _ rfl (by simp [alloc.vec.Vec.with_capacity]) h
  exact walk_chunk_text_len hwc

end BeamcProofs.Sim.VerifyLocalX86
