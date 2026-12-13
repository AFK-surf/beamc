/-
Workflow E (x86-64, narrow build): the return address the walk records for a safepoint
(`sp_pcs`, `record_sps`) is the address after its call op. A call step's expectation lists its
safepoint with the step's byte count as offset (`step_sps`), the walk records it at the step's
cursor plus that offset, which is the next step's cursor, and no later step overwrites it.
-/
import BeamcProofs.Sim.MachToIsa.VerifySiteCallX86
import BeamcProofs.Opt.Interf.Base

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifySpPcsX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err vpush_ok bind_label_step_at expect_loop0_len
  expect_loop8_copy)
open BeamcProofs.Sim.VerifyCursorX86

/-! ## `step_sps` on a one-op call step -/

/-- A one-op step whose op has safepoint `sp` (not `NO_SAFEPOINT`): `step_sps` lists it alone,
at offset `len`. -/
theorem step_sps_sp {ops : Slice mach.MachOp} {first c : Std.Usize} {op : mach.MachOp}
    {len : Std.U32} {b : Bool} {sp : Std.U32} {v : alloc.vec.Vec (Std.U32 × Std.U32)}
    (hc : c.val = 1) (hop : ops.val[first.val]? = some op)
    (hsp : encode.verify.op_safepoint op = ok sp) (hne : sp ≠ core.num.U32.MAX)
    (h : encode.verify.step_sps ops first c len b = ok (.Ok v)) :
    v.val = [(sp, len)] := by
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
  have hbne : (sp != core.num.U32.MAX) = true := by simpa using hne
  obtain ⟨v1, hv1⟩ : ∃ v1, alloc.vec.Vec.push (alloc.vec.Vec.new (Std.U32 × Std.U32)) (sp, len) =
      ok v1 := by
    unfold alloc.vec.Vec.push
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · rename_i hn; exfalso; apply hn; simp [alloc.vec.Vec.new]; scalar_tac
  have vv1 := vpush_ok hv1
  have hloop : encode.verify.step_sps_loop ops first c len (alloc.vec.Vec.new (Std.U32 × Std.U32))
      0#usize = ok v1 := by
    unfold encode.verify.step_sps_loop
    rw [loop]
    simp only [encode.verify.step_sps_loop.body, hlt, ite_true, hi, bind_ok, hix, hsp, hbne,
      hv1, hk1]
    rw [loop]
    simp only [encode.verify.step_sps_loop.body, hge, ite_false, bind_ok]
  unfold encode.verify.step_sps at h
  rw [hloop, bind_ok] at h
  have h1 : ¬ (alloc.vec.Vec.len v1 > 1#usize) := by
    intro h; have : (1#usize : Std.Usize).val < (alloc.vec.Vec.len v1).val := h
    simp [alloc.vec.Vec.len, vv1, alloc.vec.Vec.new] at this
  rw [if_neg h1] at h
  dsimp only at h
  have hv : v = v1 := by
    repeat' split at h
    all_goals first
      | (have e := Result.ok_injective h; simp only [core.result.Result.Ok.injEq] at e; exact e.symm)
      | (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h)
  subst hv
  simpa [alloc.vec.Vec.new] using vv1

/-! ## An accepted expectation of a one-op step -/

set_option maxHeartbeats 1600000 in
/-- **`expect_x86` on a one-op, non-label step**: its safepoint list is `step_sps` of the op
with the expectation's byte count as offset. -/
theorem expect_x86_sps {prog : mach.PhysMachProgram} {f : mach.PhysMachFunction}
    {s : encode.verify.Step} {sites sites' : encode.native.cold_copies.Sites}
    {relocs relocs' : alloc.vec.Vec encode.Relocation} {ex : encode.verify.Expect}
    {op : mach.MachOp} {rsp : Bool}
    (hc : s.count = 1#u32) (hop : f.ops.val[s.first.val]? = some op) (hnl : ∀ l, op ≠ .Label l)
    (hbl : ex.bytes.val.length ≤ U32.max)
    (h : encode.verify.expect_x86 prog f s sites relocs rsp = ok (.Ok ex, sites', relocs')) :
    ∃ (len : Std.U32) (b : Bool), len.val = ex.bytes.val.length ∧
      encode.verify.step_sps (alloc.vec.Vec.deref f.ops) (UScalar.cast .Usize s.first) 1#usize
        len b = ok (.Ok ex.sps) := by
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
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [VerifyLocalX86.label_only_nonLabel (by simpa [alloc.vec.Vec.deref] using hop) hnl] at hb
  cases Result.ok_injective hb
  rw [if_neg (by simp)] at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, em, sites1, scr2⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases r with val | e
  rotate_left
  · branch_err e
  branch_ok val
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  vsplit
  vsplit
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  vsplit
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨fl2, ok1⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if ok1 = true then _ else _) = _ at h
  vsplit
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  vsplit
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i6, hi6, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b2, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases r1 with val1 | e
  rotate_left
  · branch_err e
  branch_ok val1
  obtain ⟨i8, hi8, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i9, hi9, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨k, hkk, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨bytes1, hby, h⟩ := (bind_eq_ok _ _ _).mp h
  have vby := expect_loop8_copy _ _ _ _ _ rfl hby
  -- the result is `{ bytes := bytes1, fields := _, sps := val1 }` on both accepting paths
  have hex : ex.bytes = bytes1 ∧ ex.sps = val1 := by
    obtain ⟨b3, _, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · have e3 := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e3
      obtain ⟨rfl, _, _⟩ := e3
      exact ⟨rfl, rfl⟩
    · obtain ⟨isb, _, h⟩ := (bind_eq_ok _ _ _).mp h
      repeat' (try dsimp only at h); split at h
      all_goals first
        | (have e3 := Result.ok_injective h
           simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e3
           obtain ⟨rfl, _, _⟩ := e3
           exact ⟨rfl, rfl⟩)
        | (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h)
        | (simp at h)
  obtain ⟨hb1, hs1⟩ := hex
  -- lengths
  have hk8 : k.val = e1.buf.val.length := by
    simp only [lift] at hkk
    have := Result.ok_injective hkk
    rw [← this]
    clear h; simp; scalar_tac
  have hbytes : ex.bytes.val.length = em.e.buf.val.length - e1.buf.val.length := by
    rw [hb1, vby, hk8]; simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
  refine ⟨i5, b2, ?_, ?_⟩
  · have v5 := UScalar.sub_equiv i4 (UScalar.cast .U32 (alloc.vec.Vec.len e1.buf))
    rw [hi5] at v5
    simp only [lift] at hi4
    have e4 := Result.ok_injective hi4
    have hbase : (UScalar.cast .U32 (alloc.vec.Vec.len e1.buf)).val = e1.buf.val.length := by
      clear h; simp; scalar_tac
    have h4 : i4.val = em.e.buf.val.length % 2 ^ 32 := by
      rw [← e4]; clear h; simp
    have hb2 := hbl; rw [hbytes] at hb2; simp only [U32.max_eq] at hb2
    have he1 : e1.buf.val.length ≤ 255 := by omega
    rw [hbytes]
    simp at v5
    omega
  · rw [hs1]; exact hr1

/-! ## `record_sps` -/

/-- What `record_sps` does to `sp_pcs` when it accepts: each listed safepoint, in order, was
unset (`NO_SAFEPOINT`) and becomes `pc + off`. -/
def RecSps (pc : Nat) : List Std.U32 → List (Std.U32 × Std.U32) → List Std.U32 → Prop
  | v, [], v' => v' = v
  | v, (sp, off) :: r, v' => sp.val < v.length ∧ v[sp.val]? = some core.num.U32.MAX ∧
      ∃ x : Std.U32, x.val = pc + off.val ∧ RecSps pc (v.set sp.val x) r v'

theorem record_sps_loop_false (pc : Std.U32) (sps : Slice (Std.U32 × Std.U32)) :
    ∀ n (o : encode.verify.WalkOut) (k : Std.Usize) {o' : encode.verify.WalkOut} {b : Bool},
      sps.val.length - k.val = n →
      encode.verify.record_sps_loop o pc sps false k = ok (o', b) → b = false := by
  intro n
  induction n with
  | zero =>
    intro o k o' b hn h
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
    exact h.2.symm
  | succ n ih =>
    intro o k o' b hn h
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
    obtain ⟨⟨v, ok2⟩, hv, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have hok2 : ok2 = false := by
      split at hv
      · have := Result.ok_injective hv; simp only [Prod.mk.injEq] at this; exact this.2.symm
      · obtain ⟨_, _, hv⟩ := (bind_eq_ok _ _ _).mp hv
        split at hv
        · have := Result.ok_injective hv; simp only [Prod.mk.injEq] at this; exact this.2.symm
        · obtain ⟨_, _, hv⟩ := (bind_eq_ok _ _ _).mp hv
          obtain ⟨_, _, hv⟩ := (bind_eq_ok _ _ _).mp hv
          have := Result.ok_injective hv; simp only [Prod.mk.injEq] at this; exact this.2.symm
    subst hok2
    try dsimp only at hb
    obtain ⟨k1', hk1', hb⟩ := (bind_eq_ok _ _ _).mp hb
    rw [hk1] at hk1'
    cases Result.ok_injective hk1'
    cases Result.ok_injective hb
    dsimp only at h
    exact ih { o with sp_pcs := v } k1 (by simp at vk1; omega)
      (by unfold encode.verify.record_sps_loop; exact h)

theorem record_sps_loop_spec (pc : Std.U32) (sps : Slice (Std.U32 × Std.U32)) :
    ∀ n (o : encode.verify.WalkOut) (k : Std.Usize) {o' : encode.verify.WalkOut},
      sps.val.length - k.val = n →
      encode.verify.record_sps_loop o pc sps true k = ok (o', true) →
      o' = { o with sp_pcs := o'.sp_pcs } ∧
        RecSps pc.val o.sp_pcs.val (sps.val.drop k.val) o'.sp_pcs.val := by
  intro n
  induction n with
  | zero =>
    intro o k o' hn h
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
    obtain ⟨rfl, -⟩ := h
    refine ⟨rfl, ?_⟩
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ n ih =>
    intro o k o' hn h
    have hlt : k < Slice.len sps := by
      show k.val < sps.val.length; omega
    have hmax := usize_max_ge
    have hp := sps.property
    obtain ⟨k1, hk1, vk1⟩ := uadd_ok k 1#usize (by simp; scalar_tac)
    unfold encode.verify.record_sps_loop at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.record_sps_loop.body, hlt, ite_true] at hb
    obtain ⟨⟨sp, off⟩, hpk, hb⟩ := (bind_eq_ok _ _ _).mp hb
    try dsimp only at hb
    obtain ⟨idx, hidx, hb⟩ := (bind_eq_ok _ _ _).mp hb
    try dsimp only at hb
    obtain ⟨⟨v, ok2⟩, hv, hb⟩ := (bind_eq_ok _ _ _).mp hb
    try dsimp only at hb
    obtain ⟨k1', hk1', hb⟩ := (bind_eq_ok _ _ _).mp hb
    rw [hk1] at hk1'
    cases Result.ok_injective hk1'
    cases Result.ok_injective hb
    dsimp only at h
    have hrest : encode.verify.record_sps_loop { o with sp_pcs := v } pc sps ok2 k1 = ok (o', true) := by
      unfold encode.verify.record_sps_loop; exact h
    have hidxv : idx.val = sp.val := by
      simp only [lift] at hidx
      rw [← Result.ok_injective hidx]; exact VerifyStepAddr.cast_usize_u32 sp
    have hpk' : sps.val[k.val]? = some (sp, off) := by
      obtain ⟨hk, he⟩ := sidx_ok _ _ _ hpk
      rw [he]; exact List.getElem?_eq_getElem hk
    have hdrop : sps.val.drop k.val = (sp, off) :: sps.val.drop k1.val := by
      have : k1.val = k.val + 1 := by simp at vk1; omega
      rw [this, List.drop_eq_getElem_cons (by omega)]
      congr 1
      exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hpk')
    -- the accepting arm of the update
    split at hv
    · have := Result.ok_injective hv; simp only [Prod.mk.injEq] at this
      obtain ⟨-, rfl⟩ := this
      cases record_sps_loop_false pc sps _ _ k1 rfl hrest
    · rename_i hin
      obtain ⟨i2, hi2, hv⟩ := (bind_eq_ok _ _ _).mp hv
      split at hv
      · have := Result.ok_injective hv; simp only [Prod.mk.injEq] at this
        obtain ⟨-, rfl⟩ := this
        cases record_sps_loop_false pc sps _ _ k1 rfl hrest
      · rename_i hmx
        obtain ⟨i3, hi3, hv⟩ := (bind_eq_ok _ _ _).mp hv
        obtain ⟨⟨xx, back⟩, hmut, hv⟩ := (bind_eq_ok _ _ _).mp hv
        have := Result.ok_injective hv; simp only [Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        obtain ⟨hil, -, rfl⟩ := VerifyStepAddr.vidx_mut_ok hmut
        obtain ⟨e1, e2⟩ := ih { o with sp_pcs := alloc.vec.Vec.set o.sp_pcs idx i3 } k1
          (by simp at vk1; omega) hrest
        refine ⟨by rw [e1], ?_⟩
        rw [hdrop]
        obtain ⟨hl2, rfl⟩ := vidx_ok _ _ _ hi2
        refine ⟨by rw [← hidxv]; exact hil, ?_, i3, ?_, ?_⟩
        · rw [← hidxv, List.getElem?_eq_getElem hl2]
          congr 1
          exact UScalar.eq_of_val_eq (by simpa using hmx)
        · have := uadd_val hi3; simpa using this
        · have : (alloc.vec.Vec.set o.sp_pcs idx i3).val = o.sp_pcs.val.set sp.val i3 := by
            rw [alloc.vec.Vec.set_val_eq, hidxv]
          rw [← this]; exact e2

/-- **`record_sps` accepting**: only `sp_pcs` changes, as `RecSps` says. -/
theorem record_sps_spec {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {o o' : encode.verify.WalkOut} {pc : Std.U32}
    {sps : Slice (Std.U32 × Std.U32)}
    (h : encode.verify.record_sps prog out prims o pc sps = ok (.Ok (), o')) :
    o' = { o with sp_pcs := o'.sp_pcs } ∧ RecSps pc.val o.sp_pcs.val sps.val o'.sp_pcs.val := by
  unfold encode.verify.record_sps at h
  obtain ⟨⟨o1, ok1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if ok1 = true then _ else _) = _ at h
  split at h
  · rename_i hok
    subst hok
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have := record_sps_loop_spec pc sps _ o 0#usize rfl h1
    simpa using this
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h

/-! ## `bind_label` -/

theorem bind_label_sp_pcs {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {o o' : encode.verify.WalkOut}
    {f : mach.PhysMachFunction} {s : encode.verify.Step} {c : encode.verify.Cursor}
    {pc : Std.U32} {outlined : Bool} {r}
    (h : encode.verify.bind_label prog out prims o f s c pc outlined = ok (r, o')) :
    o'.sp_pcs = o.sp_pcs := by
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

/-! ## `x86_step` -/

set_option maxHeartbeats 800000 in
/-- **A step the walk accepted** recorded its placement `(fi, first, pc)` and, on `sp_pcs`:
nothing without an expectation, what `record_sps` does at `pc` with the expectation's list. -/
theorem x86_step_sp {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk}
    {o o' : encode.verify.WalkOut} {fi : Std.Usize}
    {s : encode.verify.Step} {c c' : encode.verify.Cursor} {ex : Option encode.verify.Expect}
    (h : encode.verify.x86_step prog out prims w o fi s c ex = ok (.Ok (), w', o', c')) :
    ∃ pc : Std.U32, o'.step_at.val = o.step_at.val ++ [(UScalar.cast .U32 fi, s.first, pc)] ∧
      (ex = none → o'.sp_pcs = o.sp_pcs) ∧
      ∀ e, ex = some e → RecSps pc.val o.sp_pcs.val e.sps.val o'.sp_pcs.val := by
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
      refine ⟨hv', fun _ => ?_, fun e he => by simp at he⟩
      have := bind_label_sp_pcs hbl; simpa using this
    · iterate 3 obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      vsplit
      obtain ⟨⟨r2, w2⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
      cases r2 with
      | Err e => branch_err e
      | Ok n =>
      branch_ok n
      step_fin
      refine ⟨hv', fun _ => ?_, fun e he => by simp at he⟩
      have := bind_label_sp_pcs hbl; simpa using this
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
      refine ⟨?_, ?_, ?_⟩
      · rw [VerifyX86.record_sps_step_at hrs]; exact hv'
      · intro hn; simp at hn
      intro e' he'
      simp only [Option.some.injEq] at he'
      subst he'
      cases u2
      have := (record_sps_spec hrs).2
      simpa [bind_label_sp_pcs hbl] using this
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
      refine ⟨?_, ?_, ?_⟩
      · rw [VerifyX86.record_sps_step_at hrs]; exact hv'
      · intro hn; simp at hn
      intro e' he'
      simp only [Option.some.injEq] at he'
      subst he'
      cases u2
      have := (record_sps_spec hrs).2
      simpa [bind_label_sp_pcs hbl] using this

/-! ## `RecSps` facts -/

theorem RecSps.length {pc : Nat} : ∀ {v : List Std.U32} {sps : List (Std.U32 × Std.U32)}
    {v' : List Std.U32}, RecSps pc v sps v' →
    v'.length = v.length
  | _, [], _, h => by simp only [RecSps] at h; rw [h]
  | v, (sp, off) :: r, v', h => by
    obtain ⟨-, -, x, -, h⟩ := h
    rw [RecSps.length h, List.length_set]

/-- An entry `RecSps` changed was unset and is now at least `pc`. -/
theorem RecSps.get {pc : Nat} : ∀ {v : List Std.U32} {sps : List (Std.U32 × Std.U32)}
    {v' : List Std.U32}, RecSps pc v sps v' →
    ∀ (i : Nat) (x : Std.U32), v'[i]? = some x → v[i]? = some x ∨ (v[i]? = some core.num.U32.MAX ∧ pc ≤ x.val)
  | _, [], _, h => by simp only [RecSps] at h; subst h; exact fun i x hx => Or.inl hx
  | v, (sp, off) :: r, v', h => by
    obtain ⟨hl, hm, y, hy, h⟩ := h
    intro i x hx
    rcases RecSps.get h i x hx with h1 | ⟨h1, h2⟩
    · by_cases hi : i = sp.val
      · subst hi
        rw [List.getElem?_set_self hl] at h1
        cases h1
        exact Or.inr ⟨hm, by omega⟩
      · rw [List.getElem?_set_ne (Ne.symm hi)] at h1
        exact Or.inl h1
    · by_cases hi : i = sp.val
      · subst hi
        exact Or.inr ⟨hm, h2⟩
      · rw [List.getElem?_set_ne (Ne.symm hi)] at h1
        exact Or.inr ⟨h1, h2⟩

/-- A one-safepoint `RecSps`: the entry becomes `pc + off`. -/
theorem RecSps.single {pc : Nat} {v v' : List Std.U32} {sp off : Std.U32}
    (h : RecSps pc v [(sp, off)] v') :
    ∃ x : Std.U32, v'[sp.val]? = some x ∧ x.val = pc + off.val ∧ sp.val < v.length := by
  obtain ⟨hl, -, x, hx, h⟩ := h
  simp only [RecSps] at h
  subst h
  exact ⟨x, List.getElem?_set_self hl, hx, hl⟩

/-! ## Along a narrow run of steps -/

section Seq
variable {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
  {prims : encode.prim_table.PrimTable} {fi : Std.Usize} {f : mach.PhysMachFunction}
  {steps : Slice encode.verify.Step} {pre : Slice (Option encode.verify.Expect)}
  {W : Nat → encode.verify.Walk} {O : Nat → encode.verify.WalkOut}
  {C : Nat → encode.verify.Cursor}

/-- The cursor only moves forward along a narrow run. -/
theorem seq_cur_mono (hs : NarrowSeq prog out prims fi f steps pre W O C 0)
    (hst : (C 0).in_call_stub = false) :
    ∀ a d, a + d ≤ steps.val.length → (C a).cur.val ≤ (C (a + d)).cur.val := by
  intro a d
  induction d with
  | zero => intro _; exact le_rfl
  | succ d ih =>
    intro had
    have hinv := hs.inv hst (a + d) (by omega)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, len, hlen, _⟩ :=
      hs.step (j := a + d) (Nat.zero_le _) (by omega) (by simpa using hinv.1)
    have := ih (by omega)
    rw [show a + (d + 1) = a + d + 1 by omega, hlen]
    omega

/-- Step `m` of a narrow run, on `sp_pcs`: it recorded at its cursor. -/
theorem seq_step_sp (hs : NarrowSeq prog out prims fi f steps pre W O C 0)
    (hst : (C 0).in_call_stub = false) {m : Nat} (hm : m < steps.val.length) :
    ∃ e, pre.val[m]? = some e ∧ (e = none → (O (m + 1)).sp_pcs = (O m).sp_pcs) ∧
      ∀ x, e = some x → RecSps (C m).cur.val (O m).sp_pcs.val x.sps.val (O (m + 1)).sp_pcs.val := by
  have hinv := hs.inv hst m (by omega)
  obtain ⟨st, e, op, hsm, hem, -, -, -, -, -, hsa, -⟩ :=
    hs.step (j := m) (Nat.zero_le _) hm (by simpa using hinv.1)
  obtain ⟨pc, hpc, hn, hsome⟩ := x86_step_sp (hs.hseq m st e (Nat.zero_le _) hsm hem)
  have hpc' : pc = (C m).cur := by
    rw [hsa] at hpc
    have := List.append_cancel_left hpc
    simp only [List.cons.injEq, Prod.mk.injEq, and_true, true_and] at this
    exact this.symm
  subst hpc'
  exact ⟨e, hem, hn, hsome⟩

/-- **A recorded return address stays**: once `sp_pcs[sp]` holds a value no later than the
cursor, no later step of the run changes it (a step only fills unset entries, at or after its
cursor; so the value could change only if it were `NO_SAFEPOINT` itself, and then the new one
is `NO_SAFEPOINT` again). -/
theorem seq_sp_keep (hs : NarrowSeq prog out prims fi f steps pre W O C 0)
    (hst : (C 0).in_call_stub = false) {a : Nat} {sp : Nat} {x0 : Std.U32}
    (h0 : (O a).sp_pcs.val[sp]? = some x0) (hx0 : x0.val ≤ (C a).cur.val) :
    ∀ d, a + d ≤ steps.val.length → (O (a + d)).sp_pcs.val[sp]? = some x0 := by
  intro d
  induction d with
  | zero => intro _; exact h0
  | succ d ih =>
    intro had
    have ih' := ih (by omega)
    obtain ⟨e, -, hn, hsome⟩ := seq_step_sp hs hst (m := a + d) (by omega)
    rw [show a + (d + 1) = a + d + 1 by omega]
    cases e with
    | none => rw [hn rfl]; exact ih'
    | some x =>
      have hR := hsome x rfl
      have hlen := hR.length
      have hlt : sp < (O (a + d + 1)).sp_pcs.val.length := by
        rw [hlen]; exact (List.getElem?_eq_some_iff.mp ih').1
      obtain ⟨y, hy⟩ : ∃ y, (O (a + d + 1)).sp_pcs.val[sp]? = some y :=
        ⟨_, List.getElem?_eq_getElem hlt⟩
      rcases hR.get sp y hy with h1 | ⟨h1, h2⟩
      · rw [ih'] at h1; cases h1; exact hy
      · rw [ih'] at h1
        cases h1
        have hm := seq_cur_mono hs hst a d (by omega)
        have hmx : core.num.U32.MAX.val = 2 ^ 32 - 1 := by
          (simp [core.num.U32.MAX]) <;> first | rfl | decide | simp [U32.rMax, U32.numBits]
        have hyle : y.val ≤ core.num.U32.MAX.val := by
          rw [hmx]; scalar_tac
        have : y = core.num.U32.MAX := UScalar.eq_of_val_eq (by omega)
        rw [hy, this]
end Seq

/-! ## `walk_one`: the function's safepoint returns copied out -/

/-- `walk_one`'s copy-out: entry `i < nsp` of the function's `sp_pcs` lands at `sp_base + i`, the
rest of the slice is unchanged. -/
theorem walk_one_loop1_spec (o : encode.verify.WalkOut) (sp_base nsp : Std.Usize) :
    ∀ n (s : Slice Std.U32) (k : Std.Usize) {o' : encode.verify.WalkOut} {s' : Slice Std.U32},
      nsp.val - k.val = n →
      encode.verify.walk_one_loop1 o sp_base s nsp k = ok (o', s') →
      s'.val.length = s.val.length ∧
      (∀ i, k.val ≤ i → i < nsp.val → ∃ x, o.sp_pcs.val[i]? = some x ∧
        s'.val[sp_base.val + i]? = some x) ∧
      (∀ q, (q < sp_base.val + k.val ∨ sp_base.val + nsp.val ≤ q) → s'.val[q]? = s.val[q]?) := by
  intro n
  induction n with
  | zero =>
    intro s k o' s' hn h
    have hge : ¬ (k < nsp) := by
      intro hc; have : k.val < nsp.val := hc; omega
    unfold encode.verify.walk_one_loop1 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.walk_one_loop1.body, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, fun i h1 h2 => by omega, fun q _ => rfl⟩
  | succ n ih =>
    intro s k o' s' hn h
    have hlt : k < nsp := by
      show k.val < nsp.val; omega
    unfold encode.verify.walk_one_loop1 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.walk_one_loop1.body, hlt, ite_true] at hb
    obtain ⟨x, hx, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨i1, hi1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨s2, hs2, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨k1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have vi1 := uadd_val hi1
    have vk1 := uadd_val hk1
    cases Result.ok_injective hb
    dsimp only at h
    obtain ⟨hu, hs2v⟩ := BeamcCore.Opt.InterfProofs.update_ok _ _ _ _ hs2
    obtain ⟨hxl, rfl⟩ := vidx_ok _ _ _ hx
    obtain ⟨hl, hin, hout⟩ := ih s2 k1 (by simp at vk1; omega)
      (by unfold encode.verify.walk_one_loop1; exact h)
    have vi1' : i1.val = sp_base.val + k.val := by simpa using vi1
    have vk1' : k1.val = k.val + 1 := by simp at vk1; omega
    refine ⟨by rw [hl, hs2v, List.length_set], fun i h1 h2 => ?_, fun q hq => ?_⟩
    · rcases Nat.eq_or_lt_of_le h1 with e | lt
      · subst e
        refine ⟨_, List.getElem?_eq_getElem hxl, ?_⟩
        rw [hout (sp_base.val + k.val) (by omega), hs2v, ← vi1', List.getElem?_set_self hu]
      · exact hin i (by omega) h2
    · rw [hout q (by omega), hs2v, List.getElem?_set_ne (by omega)]

set_option maxHeartbeats 800000 in
/-- **`walk_one` on x86-64, narrow, with its safepoint returns**: as `walk_one_cursor`, the run
starts from a fresh `sp_pcs` (every entry unset), and the slice it returns holds the run's final
`sp_pcs` at `sp_base`, the rest unchanged. -/
theorem walk_one_sp {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {steps : Slice (alloc.vec.Vec encode.verify.Step)} {lb spb : Std.Usize}
    {sp sp' : Slice Std.U32} {pf : encode.verify.PreparedFunc} {o o' : encode.verify.WalkOut}
    {f : mach.PhysMachFunction} (hf : prog.functions.val[fi.val]? = some f)
    (hnar : ∀ (v : alloc.vec.Vec encode.verify.Step) (j : Nat) (st : encode.verify.Step),
      steps.val[fi.val]? = some v → v.val[j]? = some st →
      st.out = encode.verify.OUT_NONE)
    (h : encode.verify.walk_one prog out prims w o fi steps lb spb sp false pf =
      ok (.Ok (), w', o', sp')) :
    ∃ (v : alloc.vec.Vec encode.verify.Step) (cf : encode.CompiledFunc)
      (W : Nat → encode.verify.Walk) (O : Nat → encode.verify.WalkOut)
      (C : Nat → encode.verify.Cursor),
      steps.val[fi.val]? = some v ∧ out.funcs.val[fi.val]? = some cf ∧
      NarrowSeq prog out prims fi f (alloc.vec.Vec.deref v) (alloc.vec.Vec.deref pf.x86) W O C 0 ∧
      W 0 = w ∧ W v.val.length = w' ∧
      (O 0).step_at = o.step_at ∧ (O 0).labels = o.labels ∧ O v.val.length = o' ∧
      C 0 = { cur := cf.text_offset, stub := 0#u32, in_call_stub := false, next_op := 0#usize,
              label_base := lb } ∧
      (C v.val.length).next_op.val = f.ops.val.length ∧
      (C v.val.length).cur.val = cf.text_offset.val + cf.text_len.val ∧
      (O 0).sp_pcs.val = List.replicate f.safepoints.val.length core.num.U32.MAX ∧
      sp'.val.length = sp.val.length ∧
      (∀ i, i < f.safepoints.val.length → ∃ x, o'.sp_pcs.val[i]? = some x ∧
        sp'.val[spb.val + i]? = some x) ∧
      (∀ q, (q < spb.val ∨ spb.val + f.safepoints.val.length ≤ q) → sp'.val[q]? = sp.val[q]?) := by
  have hfx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.PhysMachFunction)
      prog.functions fi = ok f := vec_index_at _ _ _ hf
  unfold encode.verify.walk_one at h
  rw [hfx, bind_ok] at h
  obtain ⟨v0, hv0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hv0e : v0.val = [] := by
    simp only [BeamcCore.Opt.alloc.vec.Vec.clear] at hv0
    have := Result.ok_injective hv0
    rw [← this]; rfl
  have hv1e : v1.val = List.replicate f.safepoints.val.length core.num.U32.MAX := by
    have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 v0
      (alloc.vec.Vec.len f.safepoints) core.num.U32.MAX rfl
    rw [hv1] at spec
    have content := (WP.spec_ok v1).mp spec
    rw [content, hv0e]
    simp [List.resize, alloc.vec.Vec.len]
  simp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, w1, o1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Err e => branch_err e
  | Ok u =>
    cases u
    branch_ok ()
    obtain ⟨⟨o2, sp2⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    obtain ⟨_, rfl, rfl, rfl⟩ := h
    have ho2 := VerifyStepAddr.walk_one_loop1_out _ _ _ o1 _ 0#usize rfl hl
    obtain ⟨hsl, hsin, hsout⟩ := walk_one_loop1_spec o1 spb _ _ sp 0#usize rfl hl
    subst ho2
    obtain ⟨hi, rfl⟩ := sidx_ok _ _ _ hv
    have hv' : steps.val[fi.val]? = some steps.val[fi.val] := List.getElem?_eq_getElem hi
    obtain ⟨cf, W, O, C, hcf, hs, hW, hWe, hO, hOe, hC0, hne, hce⟩ := walk_function_cursor hf
      (fun j st hst => hnar _ j st hv' (by simpa [alloc.vec.Vec.deref] using hst)) hr
    have hnsp : (alloc.vec.Vec.len f.safepoints).val = f.safepoints.val.length := by
      simp [alloc.vec.Vec.len]
    refine ⟨_, cf, W, O, C, hv', hcf, hs, hW, ?_, by rw [hO], by rw [hO], ?_, hC0, ?_, ?_,
      by rw [hO, hv1e], hsl, fun i hi' => ?_, fun q hq => ?_⟩
    · simpa [alloc.vec.Vec.deref] using hWe
    · simpa [alloc.vec.Vec.deref] using hOe
    · simpa [alloc.vec.Vec.deref] using hne
    · simpa [alloc.vec.Vec.deref] using hce
    · exact hsin i (Nat.zero_le _) (by rw [hnsp]; exact hi')
    · exact hsout q (by simpa [hnsp] using hq)

/-! ## A function's run: what its final `sp_pcs` holds -/

/-- Along a narrow run from a fresh `sp_pcs`, its length stays. -/
theorem seq_sp_len {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {fi : Std.Usize} {f : mach.PhysMachFunction}
    {steps : Slice encode.verify.Step} {pre : Slice (Option encode.verify.Expect)}
    {W : Nat → encode.verify.Walk} {O : Nat → encode.verify.WalkOut}
    {C : Nat → encode.verify.Cursor}
    (hs : NarrowSeq prog out prims fi f steps pre W O C 0) (hst : (C 0).in_call_stub = false) :
    ∀ d, d ≤ steps.val.length → (O d).sp_pcs.val.length = (O 0).sp_pcs.val.length := by
  intro d
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro hd
    obtain ⟨e, -, hn, hsome⟩ := seq_step_sp hs hst (m := d) (by omega)
    cases e with
    | none => rw [hn rfl]; exact ih (by omega)
    | some x => rw [(hsome x rfl).length]; exact ih (by omega)

/-- **A call step's return address in its run's final `sp_pcs`**: step `j` with expectation `ex`
listing safepoint `sp` at offset `off`, where the next cursor is `off` on, leaves
`cursor j + off` at `sp`, and nothing after it changes that. -/
theorem seq_sp_final {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {fi : Std.Usize} {f : mach.PhysMachFunction}
    {steps : Slice encode.verify.Step} {pre : Slice (Option encode.verify.Expect)}
    {W : Nat → encode.verify.Walk} {O : Nat → encode.verify.WalkOut}
    {C : Nat → encode.verify.Cursor}
    (hs : NarrowSeq prog out prims fi f steps pre W O C 0) (hst : (C 0).in_call_stub = false)
    {j : Nat} (hj : j < steps.val.length) {ex : encode.verify.Expect} {sp off : Std.U32}
    (hex : pre.val[j]? = some (some ex)) (hsps : ex.sps.val = [(sp, off)])
    (hoff : (C (j + 1)).cur.val = (C j).cur.val + off.val) :
    sp.val < (O 0).sp_pcs.val.length ∧ ∃ x : Std.U32,
      (O steps.val.length).sp_pcs.val[sp.val]? = some x ∧ x.val = (C j).cur.val + off.val := by
  obtain ⟨e, he, -, hsome⟩ := seq_step_sp hs hst hj
  rw [hex, Option.some.injEq] at he
  subst he
  have hR := hsome ex rfl
  rw [hsps] at hR
  obtain ⟨x, hx, hxv, hlt⟩ := hR.single
  have hl := seq_sp_len hs hst j (by omega)
  refine ⟨by rw [← hl]; exact hlt, x, ?_, hxv⟩
  have := seq_sp_keep hs hst (a := j + 1) hx (by omega) (steps.val.length - (j + 1)) (by omega)
  rwa [show j + 1 + (steps.val.length - (j + 1)) = steps.val.length by omega] at this

/-! ## The chunk loop: every function's call returns in the chunk's `sp_pcs` -/

/-- What the chunk loop leaves in the global `sp_pcs` for function `g`'s run `C`, whose functions'
safepoint slots start at `b`: each call step's return address at `b + sp`. -/
def SpAt (fs : List mach.PhysMachFunction) (pre : Slice encode.verify.PreparedFunc)
    (sbs : alloc.vec.Vec Std.Usize)
    (sp : alloc.vec.Vec Std.U32) (g : Nat) (C : Nat → encode.verify.Cursor) : Prop :=
  ∀ (pf : encode.verify.PreparedFunc) (ex : encode.verify.Expect) (j : Nat) (sp0 off : Std.U32)
    (b : Std.Usize), pre.val[g]? = some pf → pf.x86.val[j]? = some (some ex) →
    ex.sps.val = [(sp0, off)] → (C (j + 1)).cur.val = (C j).cur.val + off.val →
    sbs.val[g]? = some b →
    (∀ f, fs[g]? = some f → sp0.val < f.safepoints.val.length) ∧
    ∃ x : Std.U32, sp.val[b.val + sp0.val]? = some x ∧ x.val = (C j).cur.val + off.val

set_option maxHeartbeats 1600000 in
/-- **The chunk loop, narrow** (x86-64), with the safepoint returns: one run per function walked,
every placement it records lies in its function's run, and the global `sp_pcs` holds each
function's call returns at its slot base (the slots of function `g` lie in
`[sbs g, sbs (g + 1))`). -/
theorem chunk_loop_sp (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (pre : Slice encode.verify.PreparedFunc) (hi : Std.Usize)
    (steps : alloc.vec.Vec (alloc.vec.Vec encode.verify.Step))
    (prims : encode.prim_table.PrimTable)
    (lbs sbs : alloc.vec.Vec Std.Usize) (hhi : hi.val ≤ prog.functions.val.length)
    (hnar : ∀ (i : Nat) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (st : encode.verify.Step), steps.val[i]? = some v →
      v.val[j]? = some st → st.out = encode.verify.OUT_NONE)
    (hsb : ∀ g (f : mach.PhysMachFunction), g < hi.val → prog.functions.val[g]? = some f →
      ∃ b b' : Std.Usize, sbs.val[g]? = some b ∧ sbs.val[g + 1]? = some b' ∧
        b.val + f.safepoints.val.length ≤ b'.val) :
    ∀ n (k : Std.Usize) (sp : alloc.vec.Vec Std.U32) (o : encode.verify.WalkOut)
      (w : encode.verify.Walk) (s : Str) (s1 : String)
      {sp' : alloc.vec.Vec Std.U32} {o' : encode.verify.WalkOut} {w' : encode.verify.Walk}
      {s' : Str} {s1' : String},
      hi.val - k.val = n →
      encode.verify.walk_chunk_loop0 prog.atom_table prog.functions prog.exports prog.literals
        prog.on_load prog.records out.target out.atom_table out.text out.relocs out.funcs out.rodata
        out.relro out.literal_bss_size out.relro_relocs out.symbols out.stack_maps out.pcln
        out.reflection_atoms out.reds_sites out.step_addrs out.safepoint_rets pre hi steps prims false
        lbs sbs k sp o w true s s1 = ok (sp', o', w', true, s', s1') →
      ∃ (Ws : Nat → Nat → encode.verify.Walk) (Cs : Nat → Nat → encode.verify.Cursor),
        (∀ fi : Std.Usize, k.val ≤ fi.val → fi.val < hi.val →
          RunX86 prog out prims pre (alloc.vec.Vec.deref steps) fi (Ws fi.val) (Cs fi.val)) ∧
        (∀ e ∈ o'.step_at.val, e ∈ o.step_at.val ∨
          GoodCurX86 prog out prims pre (alloc.vec.Vec.deref steps) Cs k.val e) ∧
        sp'.val.length = sp.val.length ∧
        (k.val < hi.val → ∀ b : Std.Usize, sbs.val[k.val]? = some b →
          ∀ q, q < b.val → sp'.val[q]? = sp.val[q]?) ∧
        (∀ g, k.val ≤ g → g < hi.val → SpAt prog.functions.val pre sbs sp' g (Cs g)) := by
  intro n
  induction n with
  | zero =>
    intro k sp o w s s1 sp' o' w' s' s1' hn h
    have hge : ¬ (k < hi) := by
      intro hc; have : k.val < hi.val := hc; omega
    unfold encode.verify.walk_chunk_loop0 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.walk_chunk_loop0.body, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, _⟩ := h
    let c0 : encode.verify.Cursor := ⟨0#u32, 0#u32, false, 0#usize, 0#usize⟩
    exact ⟨fun _ _ => w, fun _ _ => c0,
      fun fi h1 h2 => absurd (by omega : k.val < hi.val) hge,
      fun e he => Or.inl he, rfl, fun h1 => absurd (by omega : k.val < hi.val) hge,
      fun g h1 h2 => absurd (by omega : k.val < hi.val) hge⟩
  | succ n ih =>
    intro k sp o w s s1 sp' o' w' s' s1' hn h
    have hlt : k < hi := by
      show k.val < hi.val; omega
    have hmax := usize_max_ge
    obtain ⟨k1, hk1, vk1⟩ := uadd_ok k 1#usize (by simp; scalar_tac)
    unfold encode.verify.walk_chunk_loop0 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.walk_chunk_loop0.body, hlt, ite_true] at hb
    obtain ⟨lbk, hlbk, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨sbk, hsbk, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨⟨s3, back⟩, hsd, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have hp : (s3, back) = alloc.vec.Vec.deref_mut sp := by
      simp only [lift] at hsd; exact (Result.ok_injective hsd).symm
    have hs3 : s3.val = sp.val := by
      have : s3 = (alloc.vec.Vec.deref_mut sp).1 := by rw [← hp]
      rw [this]; rfl
    have hback : ∀ t, (back t).val = t.val := by
      have : back = (alloc.vec.Vec.deref_mut sp).2 := by rw [← hp]
      intro t; rw [this]; rfl
    obtain ⟨pf0, hpf0, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨⟨r, w1, o1, s4⟩, hr, hb⟩ := (bind_eq_ok _ _ _).mp hb
    cases r with
    | Err e =>
      have hstp : ok stp = ok (cont (k1, back s4, o1, w1, false, e.stage, e.message)) := by
        rw [← hb]; simp [hk1]
      cases Result.ok_injective hstp
      dsimp only at h
      exact absurd (VerifyX86.chunk_loop_false prog out pre hi steps prims false lbs sbs _ _ _ _ _ _
        (by unfold encode.verify.walk_chunk_loop0; exact h)) (by simp)
    | Ok u =>
      have hstp : ok stp = ok (cont (k1, back s4, o1, w1, true, s, s1)) := by
        rw [← hb]; simp [hk1]
      cases Result.ok_injective hstp
      dsimp only at h
      have vk1' : k1.val = k.val + 1 := by simp at vk1; omega
      obtain ⟨Ws, Cs, hruns, hrest, hlen', hframe, hspat⟩ := ih k1 _ o1 w1 s s1 (by omega) (by
        unfold encode.verify.walk_chunk_loop0; exact h)
      obtain ⟨hlbi, rfl⟩ := vidx_ok _ _ _ hlbk
      obtain ⟨hsbi, rfl⟩ := vidx_ok _ _ _ hsbk
      cases u
      obtain ⟨hi1, rfl⟩ := sidx_ok _ _ _ hpf0
      have hk : k.val < prog.functions.val.length := by
        have : k.val < hi.val := hlt; omega
      have hfk := List.getElem?_eq_getElem hk
      obtain ⟨v, cf, W, O, C, hv, hcf, hs, hWw, hWw', hO0, hOl, hOe, hC0, hne, hce, hO0sp, hs4l,
          hs4in, hs4out⟩ :=
        walk_one_sp hfk (fun v j st hv hst => hnar _ v j st
          (by simpa [alloc.vec.Vec.deref] using hv) hst) hr
      have hst0 : (C 0).in_call_stub = false := by rw [hC0]
      obtain ⟨bk, bk1, hbk, hbk1, hbkle⟩ := hsb k.val _ hlt hfk
      have hbkv : sbs.val[k.val] = bk := by
        rw [List.getElem?_eq_getElem hsbi] at hbk; exact Option.some.inj hbk
      refine ⟨fun i => if i = k.val then W else Ws i, fun i => if i = k.val then C else Cs i,
        ?_, ?_, ?_, ?_, ?_⟩
      · intro fi h1 h2
        by_cases hfi : fi.val = k.val
        · simp only [hfi, if_true]
          have hfi' : fi = k := UScalar.eq_of_val_eq hfi
          subst hfi'
          exact ⟨_, v, _, cf, O, _, hfk, hv, List.getElem?_eq_getElem hi1, hcf, hs, hC0, hne, hce⟩
        · simp only [hfi, if_false]
          exact hruns fi (by omega) h2
      · intro e he
        rcases hrest e he with h1 | ⟨fi, v', j, st, hlo, hv', hst, rfl⟩
        · have hmem := hs.mem hst0 (alloc.vec.Vec.deref v).val.length (by omega) e
            (by rw [Nat.zero_add]; simpa [alloc.vec.Vec.deref, hOe] using h1)
          rcases hmem with h2 | ⟨j, st, -, hj, hst, rfl⟩
          · exact Or.inl (by rw [hO0] at h2; exact h2)
          · refine Or.inr ⟨k, v, j, st, le_rfl, hv, by simpa [alloc.vec.Vec.deref] using hst, ?_⟩
            simp
        · refine Or.inr ⟨fi, v', j, st, by omega, hv', hst, ?_⟩
          simp only [show fi.val ≠ k.val by omega, if_false]
      · rw [hlen', hback, hs4l, hs3]
      · intro _ b hb q hq
        rw [hbk] at hb; cases hb
        have hq1 : ∀ b1 : Std.Usize, sbs.val[k1.val]? = some b1 → q < b1.val := by
          intro b1 hb1; rw [vk1', hbk1] at hb1; cases hb1; omega
        rcases Nat.lt_or_ge k1.val hi.val with hk1 | hk1
        · rw [hframe hk1 bk1 (by rw [vk1']; exact hbk1) q (hq1 bk1 (by rw [vk1']; exact hbk1)),
            hback, hs4out q (Or.inl (by rw [hbkv]; exact hq)), hs3]
        · -- the last function: the rest of the loop does nothing
          have hsame : sp' = back s4 := by
            have hzero : hi.val - k1.val = 0 := by omega
            rw [loop] at h
            obtain ⟨stp, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
            have hge' : ¬ (k1 < hi) := by intro hc; have : k1.val < hi.val := hc; omega
            simp only [encode.verify.walk_chunk_loop0.body, hge', ite_false] at hb2
            cases Result.ok_injective hb2
            dsimp only at h
            have h := Result.ok_injective h
            simp only [Prod.mk.injEq] at h
            exact h.1.symm
          rw [hsame, hback, hs4out q (Or.inl (by rw [hbkv]; exact hq)), hs3]
      · intro g h1 h2
        by_cases hg : g = k.val
        · subst hg
          simp only [if_true]
          intro pf ex j sp0 off b hpf hex hsps hoff hb
          rw [List.getElem?_eq_getElem hi1, Option.some.injEq] at hpf
          subst hpf
          rw [hbk] at hb; cases hb
          have hjl : j < (alloc.vec.Vec.deref v).val.length := by
            have hpl := hs.hpre
            have : j < (alloc.vec.Vec.deref pre.val[k.val].x86).val.length :=
              (List.getElem?_eq_some_iff.mp (by simpa [alloc.vec.Vec.deref] using hex)).1
            omega
          obtain ⟨hspl, x, hx, hxv⟩ := seq_sp_final hs hst0 hjl
            (by simpa [alloc.vec.Vec.deref] using hex) hsps hoff
          rw [hO0sp] at hspl
          simp only [List.length_replicate] at hspl
          obtain ⟨y, hy, hys⟩ := hs4in sp0.val hspl
          have hlen'' : (alloc.vec.Vec.deref v).val.length = v.val.length := by
            simp [alloc.vec.Vec.deref]
          rw [hlen'', hOe] at hx
          rw [hx, Option.some.injEq] at hy
          subst hy
          refine ⟨fun f hf => by rw [hfk, Option.some.injEq] at hf; subst hf; exact hspl, x, ?_, hxv⟩
          rcases Nat.lt_or_ge k1.val hi.val with hk1 | hk1
          · rw [hframe hk1 bk1 (by rw [vk1']; exact hbk1) _ (by omega), hback]
            rw [← hbkv]; exact hys
          · have hsame : sp' = back s4 := by
              rw [loop] at h
              obtain ⟨stp, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
              have hge' : ¬ (k1 < hi) := by intro hc; have : k1.val < hi.val := hc; omega
              simp only [encode.verify.walk_chunk_loop0.body, hge', ite_false] at hb2
              cases Result.ok_injective hb2
              dsimp only at h
              have h := Result.ok_injective h
              simp only [Prod.mk.injEq] at h
              exact h.1.symm
            rw [hsame, hback, ← hbkv]; exact hys
        · simp only [hg, if_false]
          exact hspat g (by omega) h2

/-- `walk_chunk`'s copy of the chunk's slots: entries `k ..< sbs[hi]` of `sp_pcs`, appended. -/
theorem chunk_loop2_spec (hi : Std.Usize) (sbs : alloc.vec.Vec Std.Usize)
    (spp : alloc.vec.Vec Std.U32) (e : Std.Usize) (he : sbs.val[hi.val]? = some e)
    (hle : e.val ≤ spp.val.length) :
    ∀ n (acc : alloc.vec.Vec Std.U32) (k : Std.Usize) {r : alloc.vec.Vec Std.U32},
      e.val - k.val = n →
      encode.verify.walk_chunk_loop1 hi sbs spp acc k = ok r →
      r.val = acc.val ++ (spp.val.drop k.val).take (e.val - k.val) := by
  have hmax := usize_max_ge
  have hix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) sbs hi = ok e :=
    vec_index_at _ _ _ he
  intro n
  induction n with
  | zero =>
    intro acc k r hn h
    have hge : ¬ (k < e) := by intro hc; have : k.val < e.val := hc; omega
    unfold encode.verify.walk_chunk_loop1 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.walk_chunk_loop1.body, hix, bind_ok, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    rw [← Result.ok_injective h, hn]
    simp
  | succ n ih =>
    intro acc k r hn h
    have hlt : k < e := by show k.val < e.val; omega
    unfold encode.verify.walk_chunk_loop1 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.walk_chunk_loop1.body, hix, bind_ok, hlt, ite_true] at hb
    obtain ⟨x, hx, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨acc1, hacc1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨k1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have vk1 := uadd_val hk1
    cases Result.ok_injective hb
    dsimp only at h
    have va := vpush_ok hacc1
    obtain ⟨hxl, rfl⟩ := vidx_ok _ _ _ hx
    have vk1' : k1.val = k.val + 1 := by simp at vk1; omega
    rw [ih acc1 k1 (by omega) (by unfold encode.verify.walk_chunk_loop1; exact h), va, vk1',
      List.drop_eq_getElem_cons hxl, show e.val - k.val = (e.val - (k.val + 1)) + 1 by omega,
      List.take_succ_cons]
    simp

set_option maxHeartbeats 1600000 in
/-- **An accepted narrow `walk_chunk`** (x86-64, all functions), with the safepoint returns: one
run per function, every placement in its function's run, and the chunk's `sp` holds every call
step's return address at its function's slot base. -/
theorem walk_chunk_sp {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {pre : Slice encode.verify.PreparedFunc} {n : Std.Usize}
    {val : encode.verify.WalkChunk} (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (hn : n = alloc.vec.Vec.len prog.functions)
    (hnar : ∀ (i : Nat) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (st : encode.verify.Step), wit.steps.val[i]? = some v →
      v.val[j]? = some st → st.out = encode.verify.OUT_NONE)
    (hsb : ∀ lbs sbs, encode.verify.walk_bases_of prog = ok (lbs, sbs) →
      (∃ z : Std.Usize, sbs.val[0]? = some z ∧ z.val = 0) ∧
      ∀ g (f : mach.PhysMachFunction), prog.functions.val[g]? = some f →
        ∃ b b' : Std.Usize, sbs.val[g]? = some b ∧ sbs.val[g + 1]? = some b' ∧
          b.val + f.safepoints.val.length = b'.val)
    (h : encode.verify.walk_chunk prog out wit pre 0#usize n = ok (.Ok val)) :
    ∃ (Ws : Nat → Nat → encode.verify.Walk) (Cs : Nat → Nat → encode.verify.Cursor)
      (lbs sbs : alloc.vec.Vec Std.Usize),
      encode.verify.walk_bases_of prog = ok (lbs, sbs) ∧
      (∀ fi : Std.Usize, fi.val < n.val →
        RunX86 prog out wit.prims pre (alloc.vec.Vec.deref wit.steps) fi (Ws fi.val) (Cs fi.val)) ∧
      (∀ e ∈ val.o.step_at.val,
        GoodCurX86 prog out wit.prims pre (alloc.vec.Vec.deref wit.steps) Cs 0 e) ∧
      val.lo = 0#usize ∧ val.hi = n ∧
      (∀ g, g < n.val → SpAt prog.functions.val pre sbs val.sp g (Cs g)) := by
  unfold encode.verify.walk_chunk at h
  obtain ⟨a64, ha64, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [ht, VerifyX86.target_ne_self] at ha64
  cases Result.ok_injective ha64
  vsplit
  vsplit
  vsplit
  vsplit
  vsplit
  obtain ⟨⟨lbs, sbs⟩, hwb, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨z0, hz0, hsbf⟩ := (hsb lbs sbs hwb).1
  have hsbf' := (hsb lbs sbs hwb).2
  obtain ⟨r, hwbs, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Err e => branch_err e
  | Ok vb =>
  branch_ok vb
  obtain ⟨cov0, hcov0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i4, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨lab0, hlab0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨spp, hspp, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨sp1, o, w, run, s, s1⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  cases run with
  | false => first | (simp at h) | (dsimp only at h; simp at h)
  | true =>
  have hnv : n.val = prog.functions.val.length := by rw [hn]; simp
  -- the slot bases
  have hmono : ∀ g d, g + d ≤ prog.functions.val.length → ∀ b b' : Std.Usize,
      sbs.val[g]? = some b → sbs.val[g + d]? = some b' → b.val ≤ b'.val := by
    intro g d
    induction d with
    | zero => intro _ b b' h1 h2; rw [Nat.add_zero, h1, Option.some.injEq] at h2; subst h2; exact le_rfl
    | succ d ih =>
      intro hd b b' h1 h2
      obtain ⟨c, c', hc, hc', hcc⟩ := hsbf' (g + d) _
        (List.getElem?_eq_getElem (by omega : g + d < prog.functions.val.length))
      have := ih (by omega) b c h1 hc
      rw [show g + (d + 1) = g + d + 1 by omega, hc', Option.some.injEq] at h2
      subst h2; omega
  obtain ⟨Ws, Cs, hruns, hnew, hsplen, -, hspat⟩ :=
    chunk_loop_sp prog out pre n wit.steps wit.prims lbs sbs
    (by rw [hnv]) hnar (fun g f hg hf => by
      obtain ⟨b, b', h1, h2, h3⟩ := hsbf' g f hf
      exact ⟨b, b', h1, h2, by omega⟩)
    (n.val - (0#usize : Std.Usize).val) 0#usize spp _ _ _ _ rfl hl
  change Std.bind _ _ = _ at h
  obtain ⟨i6, hi6, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i7, hi7, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i8, hi8, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨spc, hspc, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨⟨r1, w1⟩, hent, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r1 with
  | Err e => branch_err e
  | Ok v1 =>
  branch_ok v1
  have h := Result.ok_injective h
  simp only [core.result.Result.Ok.injEq] at h
  subst h
  -- `sp_pcs` was `sbs[n]` long, and the chunk's `sp` is all of it
  obtain ⟨hi6l, rfl⟩ := vidx_ok _ _ _ hi6
  obtain ⟨hi7l, rfl⟩ := vidx_ok _ _ _ hi7
  obtain ⟨hi5l, rfl⟩ := vidx_ok _ _ _ hi5
  have hz : sbs.val[0] = z0 := by
    have h0 : sbs.val[0]? = some z0 := by simpa using hz0
    rw [List.getElem?_eq_getElem (by simpa using hi7l)] at h0; exact Option.some.inj h0
  have hspl : spp.val.length = (sbs.val[n.val]).val := by
    have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
      (sbs.val[(alloc.vec.Vec.len prog.functions).val]'hi5l) core.num.U32.MAX rfl
    rw [hspp] at spec
    have content := (WP.spec_ok spp).mp spec
    rw [content]; subst hn; simp [List.resize, alloc.vec.Vec.new]
  have hcopy := chunk_loop2_spec n sbs sp1 sbs.val[n.val] (List.getElem?_eq_getElem hi6l)
    (by rw [hsplen, hspl]) _ _ _ rfl hspc
  try simp only [hz] at hcopy
  refine ⟨Ws, Cs, lbs, sbs, hwb, fun fi hfi => hruns fi (by simp) hfi, ?_, rfl, rfl, ?_⟩
  · intro e he
    rcases hnew e he with h1 | h1
    · simp [alloc.vec.Vec.new] at h1
    · simpa using h1
  · intro g hg pf ex j sp0 off b hpf hex hsps hoff hb
    obtain ⟨hlt, x, hx, hxv⟩ := hspat g (by simp) hg pf ex j sp0 off b hpf hex hsps hoff hb
    refine ⟨hlt, x, ?_, hxv⟩
    -- the slot is below `sbs[n]`
    have hfg : g < prog.functions.val.length := by omega
    obtain ⟨b1, b1', hb1, hb1', hbb⟩ := hsbf' g _ (List.getElem?_eq_getElem hfg)
    rw [hb, Option.some.injEq] at hb1
    subst hb1
    have hsp0 := hlt _ (List.getElem?_eq_getElem hfg)
    have hup := hmono (g + 1) (n.val - (g + 1)) (by omega) b1' sbs.val[n.val] hb1'
      (by rw [show g + 1 + (n.val - (g + 1)) = n.val by omega]; exact List.getElem?_eq_getElem hi6l)
    rw [hcopy]
    show (([] : List Std.U32) ++ _)[_]? = _
    simp only [List.nil_append]
    have h0 : (sbs.val[(0#usize : Std.Usize).val]'(by simpa using hi7l)).val = 0 := by
      simp only [show (0#usize : Std.Usize).val = 0 from rfl, hz]; exact hsbf
    simp only [h0, List.drop_zero, Nat.sub_zero]
    rw [List.getElem?_take_of_lt (by omega)]
    exact hx

/-! ## The validated layout: every call's return address in the chunk's `sp` -/

/-- `check_bytes` returns the expected byte count, for a step with a field or a safepoint. -/
theorem check_bytes_len {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {pc : Std.U32} {ex : encode.verify.Expect} {n : Std.U32}
    (hs : ex.sps.val ≠ []) (hbl : ex.bytes.val.length ≤ U32.max)
    (h : encode.verify.check_bytes prog out prims w fi pc ex = ok (.Ok n, w')) :
    n.val = ex.bytes.val.length := by
  by_cases hf : ex.fields.val = []
  · exact (VerifyLocalX86.check_bytes_sps_len hf hs hbl h).1
  · rw [VerifyLocalX86.check_bytes_n_fields hf h]
    have : ex.bytes.val.length < 2 ^ 32 := by
      have := hbl; simp only [U32.max_eq] at this; omega
    clear h; simp; omega

theorem op_safepoint_call {op : mach.MachOp} {sp : Std.U32}
    (hsp : encode.verify.op_safepoint op = ok sp) (hne : sp ≠ core.num.U32.MAX) :
    (∀ l, op ≠ .Label l) ∧ encode.verify.op_is_branch op = ok false := by
  cases op <;> simp_all [encode.verify.op_safepoint, encode.verify.op_is_branch] <;>
    first | (subst hsp; exact absurd rfl hne) | skip

open VerifyStepAddr in
set_option maxHeartbeats 1600000 in
/-- **Every call's return address, in the walk's chunk** (x86-64, narrow build): when
`verify_encoded_layout` accepts through the one chunk `val`, for each call op `k` of function `g`
with safepoint `sp` (not `NO_SAFEPOINT`), `sp` is one of `g`'s safepoints and the chunk's `sp`
holds `encAddr g (k + 1)` at `g`'s slot base plus `sp`. -/
theorem call_sp_of_walk {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : VerifyLocalX86.NarrowWit prog wit)
    (hsb : ∀ lbs sbs, encode.verify.walk_bases_of prog = ok (lbs, sbs) →
      (∃ z : Std.Usize, sbs.val[0]? = some z ∧ z.val = 0) ∧
      ∀ g (f : mach.PhysMachFunction), prog.functions.val[g]? = some f →
        ∃ b b' : Std.Usize, sbs.val[g]? = some b ∧ sbs.val[g + 1]? = some b' ∧
          b.val + f.safepoints.val.length = b'.val)
    (hbl : ∀ (fi : Std.Usize) (f : mach.PhysMachFunction) (pf : encode.verify.PreparedFunc) (k : Nat)
      (op : mach.MachOp) (sp0 : Std.U32) (ex : encode.verify.Expect),
      prog.functions.val[fi.val]? = some f → f.ops.val[k]? = some op →
      encode.verify.op_safepoint op = ok sp0 → sp0 ≠ core.num.U32.MAX →
      encode.verify.prepare_function prog wit out.target fi = ok (.Ok pf) →
      pf.x86.val[k]? = some (some ex) → ex.bytes.val.length ≤ U32.max)
    {all : alloc.vec.Vec encode.verify.PreparedFunc} {val : encode.verify.WalkChunk}
    {chunks : alloc.vec.Vec encode.verify.WalkChunk} {t : _}
    (hall : ∀ (j : Std.Usize), j.val < prog.functions.val.length → ∃ pf,
      all.val[j.val]? = some pf ∧ encode.verify.prepare_function prog wit out.target j = ok (.Ok pf))
    (hwc : encode.verify.walk_chunk prog out wit (alloc.vec.Vec.deref all) 0#usize
      (alloc.vec.Vec.len prog.functions) = ok (.Ok val))
    (hch : chunks.val = [val])
    (hfin : encode.verify.finish_walk_sites prog out wit chunks = ok (.Ok t))
    (haddr : t.2.2.2.1 = addrs) :
    val.lo = 0#usize ∧ val.hi = alloc.vec.Vec.len prog.functions ∧
    ∃ lbs sbs, encode.verify.walk_bases_of prog = ok (lbs, sbs) ∧
      ∀ (g : Nat) (f : mach.PhysMachFunction) (k : Nat) (op : mach.MachOp) (sp0 : Std.U32),
        prog.functions.val[g]? = some f → f.ops.val[k]? = some op →
        encode.verify.op_safepoint op = ok sp0 → sp0 ≠ core.num.U32.MAX →
        sp0.val < f.safepoints.val.length ∧ ∃ (b : Std.Usize) (x : Std.U32),
          sbs.val[g]? = some b ∧ val.sp.val[b.val + sp0.val]? = some x ∧
          x.val = VerifyLocalX86.encAddr out addrs g (k + 1) := by
  obtain ⟨Ws, Cs, lbs, sbs, hwb, hruns, hgood, hlo, hhi, hspat⟩ :=
    walk_chunk_sp ht rfl hw.out_none hsb hwc
  -- the step addresses are the runs' cursors
  obtain ⟨sa, hsa, hsbf⟩ := finish_sbf
    (GoodCurX86 prog out wit.prims (alloc.vec.Vec.deref all) (alloc.vec.Vec.deref wit.steps) Cs 0)
    (by intro c hcm e he; rw [hch] at hcm; simp at hcm; subst hcm; exact hgood e he) hfin
  rw [haddr] at hsbf
  obtain ⟨hinc, hspec⟩ := sbf_spec hsbf
  have hsa' : ∀ (fi : Std.Usize) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (st : encode.verify.Step), wit.steps.val[fi.val]? = some v → v.val[j]? = some st →
      EncodeVerify.stepAddr addrs fi.val j = (Cs fi.val j).cur.val := by
    intro fi v j st hv hst
    obtain ⟨e, hemem, hkey, hae⟩ :=
      hspec fi.val v j st (by simpa [alloc.vec.Vec.deref] using hv) hst
    obtain ⟨fi', v', j', st', -, hv', hst', rfl⟩ := hsa e hemem
    rw [keyOf_cast] at hkey
    have hv'' : wit.steps.val[fi'.val]? = some v' := by simpa [alloc.vec.Vec.deref] using hv'
    obtain ⟨hii, hjj⟩ := key_unique (L := wit.steps.val)
      (by simpa [alloc.vec.Vec.deref] using hinc) hv'' hst' hv hst hkey
    have hfi : fi' = fi := UScalar.eq_of_val_eq hii
    subst hfi hjj
    obtain ⟨row, hrow, hpcj⟩ := Option.bind_eq_some_iff.mp hae
    simp [EncodeVerify.stepAddr, hrow, hpcj]
  refine ⟨hlo, hhi, lbs, sbs, hwb, fun g f k op sp0 hf hop hsp hne => ?_⟩
  have hgl : g < prog.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  obtain ⟨fi, rfl⟩ := VerifyLocalX86.fn_usize hgl
  have hr := hruns fi (by simpa using hgl)
  obtain ⟨pf, hpf, hprep⟩ := hall fi hgl
  have hpf' : (alloc.vec.Vec.deref all).val[fi.val]? = some pf := by
    simpa [alloc.vec.Vec.deref] using hpf
  obtain ⟨f1, v, pf1, cf, O, lb, hf1, hv', hpf1, -, -, -, -, -⟩ := hr
  rw [hf, Option.some.injEq] at hf1
  subst hf1
  rw [hpf', Option.some.injEq] at hpf1
  subst hpf1
  have hv : wit.steps.val[fi.val]? = some v := by simpa [alloc.vec.Vec.deref] using hv'
  have hcnt : ∀ (j : Nat) (st : encode.verify.Step), v.val[j]? = some st → st.count.val = 1 := by
    intro j st hst; rw [hw.count_one _ v j st hv hst]; rfl
  obtain ⟨-, hfirst, hlen⟩ := (hruns fi (by simpa using hgl)).first_eq hv' hcnt
  have hvl := hlen f hf
  have hk : k < v.val.length := by
    have := (List.getElem?_eq_some_iff.mp hop).1; omega
  obtain ⟨f2, pf2, st, e, op2, hf2, hpf2, hst, hej, hop2, -, -, len, hl, hcb, -⟩ :=
    (hruns fi (by simpa using hgl)).step hv' hk
  rw [hpf', Option.some.injEq] at hpf2
  subst hpf2
  rw [hf, Option.some.injEq] at hf2
  subst hf2
  have hstk : st.first.val = k := hfirst k st hst
  rw [hstk, hop, Option.some.injEq] at hop2
  subst hop2
  obtain ⟨hnl, hbr⟩ := op_safepoint_call hsp hne
  -- the call step has an expectation, listing its safepoint at its byte count
  have hprep' := hprep
  rw [ht] at hprep'
  obtain ⟨o, sites0, relocs0, sites0', relocs0', hpo, hps⟩ :=
    VerifyLocalX86.prep_step hf hprep' hv hst
  rw [hej, Option.some.injEq] at hpo
  subst hpo
  have hout := hw.out_none _ v k st hv hst
  obtain ⟨ex, sites1, rfl, hexp⟩ := VerifyLocalX86.prepare_step_gen
    (by rw [hstk]; exact hop) hbr (by rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_FIRST])
    (by rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_NEXT]) hps
  have hbl' : ex.bytes.val.length ≤ U32.max := hbl fi f pf k op sp0 ex hf hop hsp hne hprep hej
  have hc1 := hw.count_one _ v k st hv hst
  obtain ⟨len', b2, hlen', hss⟩ := expect_x86_sps hc1 (by rw [hstk]; exact hop) hnl hbl' hexp
  have hsps : ex.sps.val = [(sp0, len')] := by
    refine step_sps_sp (op := op) (by simp) ?_ hsp hne hss
    simpa [alloc.vec.Vec.deref, VerifyStepAddr.cast_usize_u32, hstk] using hop
  obtain ⟨w0, w1, hcb'⟩ := hcb ex rfl
  have hn := check_bytes_len (by rw [hsps]; simp) hbl' hcb'
  have hoff : (Cs fi.val (k + 1)).cur.val = (Cs fi.val k).cur.val + len'.val := by
    rw [hl, hn, hlen']
  obtain ⟨b, b', hb, -, -⟩ := (hsb lbs sbs hwb).2 fi.val f hf
  obtain ⟨hsplt, x, hx, hxv⟩ := hspat fi.val (by simpa using hgl) pf ex k sp0 len' b hpf' hej
    hsps hoff hb
  refine ⟨hsplt f hf, b, x, hb, hx, ?_⟩
  rw [hxv, ← hoff]
  exact (VerifyLocalX86.encAddr_cursor h hsa' (hruns fi (by simpa using hgl)) hv (by omega)).symm

end BeamcProofs.Sim.VerifySpPcsX86
