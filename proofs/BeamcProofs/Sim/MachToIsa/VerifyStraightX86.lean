/-
Workflow E, E3-In (x86-64): the expectation of a kind-0 effect step is a block whose run stays
inside its bytes (`expect_x86_kind0` with `x86_emit_op_blockIn`).
-/
import BeamcProofs.Sim.MachToIsa.X86EmitOpIn
import BeamcProofs.Sim.MachToIsa.VerifyLocalX86

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify

/-- `x86_rule` on a kind-0 effect step is `emit_op` from the given emitter: it appends a block
of the op and leaves the rest of the state alone. -/
theorem x86_rule_kind0In {f : mach.PhysMachFunction} {s : encode.verify.Step}
    {em em' : encode.verify.X86Em} {sites sites' : encode.native.cold_copies.Sites}
    {rel rel' : alloc.vec.Vec encode.Relocation} {r : core.result.Result Std.Usize BeamcCore.Opt.CompileError}
    {op : mach.MachOp}
    (hk : s.kind = encode.verify.STEP_OP)
    (hop : f.ops.val[s.first.val]? = some op) (hE : EffectOp op) (hF : EncodedX86 op)
    (hb : em.e.buf.val.length + 10 ≤ U32.max)
    (hr : encode.verify.x86_rule f s em sites rel false = ok (r, em', sites', rel')) :
    r = .Ok 1#usize ∧ em'.st = em.st ∧ em'.prim_fixups = em.prim_fixups ∧
      em'.table_fields = em.table_fields ∧ rel' = rel ∧
      ∃ bs, em'.e.buf.val = em.e.buf.val ++ bs ∧ BlockInX86 bs (effOp op) (EffPre op) ∧
        X86DebitEncoding op bs := by
  obtain ⟨e', bs, run, buf, blk⟩ := x86_emit_op_blockIn em.e em.st (alloc.vec.Vec.deref f.ops)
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
  exact ⟨rfl, rfl, rfl, rfl, rfl, bs, buf, blk,
    x86_emit_op_debit em.e em.st (alloc.vec.Vec.deref f.ops) (UScalar.cast .Usize s.first) 0#u32 op
      (by simpa [alloc.vec.Vec.deref] using hop) run buf hb⟩

set_option maxHeartbeats 800000 in
/-- **`expect_x86` on a kind-0 effect step** (no stack shift): the expectation is the bytes
`emit_op` appends for the op, a block of it, with no field and no safepoint. -/
theorem expect_x86_kind0In {prog : mach.PhysMachProgram} {f : mach.PhysMachFunction}
    {s : encode.verify.Step} {sites sites' : encode.native.cold_copies.Sites}
    {relocs relocs' : alloc.vec.Vec encode.Relocation} {ex : encode.verify.Expect}
    {op : mach.MachOp}
    (hk : s.kind = encode.verify.STEP_OP) (hc : s.count = 1#u32)
    (hop : f.ops.val[s.first.val]? = some op) (hE : EffectOp op) (hF : EncodedX86 op)
    (h : encode.verify.expect_x86 prog f s sites relocs false = ok (.Ok ex, sites', relocs')) :
    ∃ bs, ex.bytes.val = bs ∧ ex.fields.val = [] ∧ ex.sps.val = [] ∧
      BlockInX86 bs (effOp op) (EffPre op) ∧ X86DebitEncoding op bs := by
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
  obtain ⟨hr1, hst, hpf, htf, hrel, bs, hbuf, hblk, hdeb⟩ := x86_rule_kind0In hk hop hE hF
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
  refine ⟨bs, ?_, rfl, hv, hblk, hdeb⟩
  show bytes1.val = bs
  rw [vby, hbuf]
  have hkv : (UScalar.cast .Usize (UScalar.cast .U32 (alloc.vec.Vec.len e1.buf))).val =
      e1.buf.val.length := by
    clear h; simp; scalar_tac
  simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, hkv]

end BeamcProofs.Sim.VerifyX86
