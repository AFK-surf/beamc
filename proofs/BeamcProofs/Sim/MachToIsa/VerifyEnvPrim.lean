/-
Workflow E, E5b: `PrimDesc` steps at the validator's step addresses. The step's expectation is
`emit_primitive_id`'s bytes with one `Prim` field; `check_bytes` compares the rest and reads the
id from the field, `check_prim` checks it against the emitted primitive table row.
-/
import BeamcProofs.Sim.MachToIsa.VerifyEnvField
import BeamcProofs.Sim.MachToIsa.X86BlockSym

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyEnvPrim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err label_inside_one expect_loop0_len
  expect_loop1_nil expect_loop2_nil expect_loop3_nil expect_loop5_nil
  expect_loop6_nil expect_loop7_nil expect_loop8_copy)
open BeamcProofs.Sim.VerifyEnvKind0 (label_only_env step_sps_env)
open BeamcProofs.Sim.VerifyEnvField (fieldPos check_bytes_fields)

/-! ## Reading a 32-bit field back -/

theorem le32_bytes (x0 x1 x2 x3 : BitVec 8) :
    let v : BitVec 32 := x0.setWidth 32 ||| ((x1.setWidth 24 ||| ((x2.setWidth 16 |||
        ((x3.setWidth 8 ||| ((BitVec.ofNat 0 0).setWidth 8 <<< 8)).setWidth 16 <<< 8)).setWidth 24
          <<< 8)).setWidth 32 <<< 8)
    v.setWidth 8 = x0 ∧ (v >>> 8).setWidth 8 = x1 ∧ (v >>> 16).setWidth 8 = x2 ∧
      (v >>> 24).setWidth 8 = x3 := by
  intro v; simp only [v]; refine ⟨?_, ?_, ?_, ?_⟩ <;> bitblast

theorem le32_from_le (a b c d : Std.U8) :
    le32 (core.num.U32.from_le_bytes (Array.make 4#usize [a, b, c, d])).bv = [a, b, c, d] := by
  have h1 : (core.num.U32.from_le_bytes (Array.make 4#usize [a, b, c, d])).bv =
      (BitVec.fromLEBytes [a.bv, b.bv, c.bv, d.bv]).cast (by simp) := rfl
  have h2 : (BitVec.fromLEBytes [a.bv, b.bv, c.bv, d.bv]).cast (by simp) =
      (a.bv.setWidth 32 ||| ((b.bv.setWidth 24 ||| ((c.bv.setWidth 16 |||
        ((d.bv.setWidth 8 ||| ((BitVec.ofNat 0 0).setWidth 8 <<< 8)).setWidth 16 <<< 8)).setWidth 24
          <<< 8)).setWidth 32 <<< 8) : BitVec 32) := rfl
  rw [h1, h2]
  obtain ⟨e0, e1, e2, e3⟩ := le32_bytes a.bv b.bv c.bv d.bv
  simp only [le32]
  rw [e0, e1, e2, e3]

/-- **`rd32`**: reading `v` at `p`, the four bytes there are `le32 v`. -/
theorem rd32_spec {s : Slice Std.U8} {p : Std.Usize} {v : Std.U32}
    (h : encode.verify.rd32 s p = ok (some v)) :
    p.val + 4 ≤ s.val.length ∧ ∀ k < 4, s.val[p.val + k]? = (le32 v.bv)[k]? := by
  unfold encode.verify.rd32 at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have vi := uadd_val hi
  dsimp only at h
  split at h
  swap
  · simp at h
  rename_i hle
  have hle' : p.val + 4 ≤ s.val.length := by
    have : i.val ≤ (Slice.len s).val := hle
    simp at this vi; omega
  obtain ⟨a, ha, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i7, hi7, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨d, hd, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v', hv', h⟩ := (bind_eq_ok _ _ _).mp h
  have h := Result.ok_injective h
  simp only [Option.some.injEq] at h
  subst h
  simp only [lift] at hv'
  cases Result.ok_injective hv'
  have v3 := uadd_val hi3; have v5 := uadd_val hi5; have v7 := uadd_val hi7
  obtain ⟨_, rfl⟩ := sidx_ok _ _ _ ha
  obtain ⟨_, rfl⟩ := sidx_ok _ _ _ hb
  obtain ⟨_, rfl⟩ := sidx_ok _ _ _ hc
  obtain ⟨_, rfl⟩ := sidx_ok _ _ _ hd
  refine ⟨hle', fun k hk => ?_⟩
  rw [le32_from_le]
  try simp only at v3 v5 v7
  interval_cases k
  · simp
  · simp [v3]
  · simp [v5]
  · simp [v7]

theorem prefix_of_getElem? {α} {bs t : List α} (hl : bs.length ≤ t.length)
    (h : ∀ q < bs.length, t[q]? = bs[q]?) : bs <+: t := by
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem?
  intro q
  rw [List.getElem?_take]
  split_ifs with h1
  · exact (h q h1).symm
  · rw [List.getElem?_eq_none (by omega)]

/-! ## `PrimDesc` (x86-64) -/

/-- `emit_primitive_id` appends `primIdBytes dst 0` and records the id field, the last four
bytes, for `local`. -/
theorem x86_emit_primitive_id_fix (e : Em) (fixups : alloc.vec.Vec encode.prim_table.PrimFixup)
    (d : Std.U8) (l : Std.U32) (h : e.buf.val.length + 6 ≤ U32.max)
    (hf : fixups.val.length + 1 ≤ U32.max) :
    ∃ (e' : Em) (fixups' : alloc.vec.Vec encode.prim_table.PrimFixup) (q : Std.U32),
      encode.x86_64.emit_primitive_id e fixups d l = ok (e', fixups') ∧
      e'.buf.val = e.buf.val ++ primIdBytes d 0 ∧ q.val + 4 = e'.buf.val.length ∧
      fixups'.val = fixups.val ++ [{ pos := q, «local» := l }] := by
  obtain ⟨e1, he1, hb1⟩ := mov_ri_zero_emits e d h
  have hl : 5 ≤ (primIdBytes d 0).length := by simp [primIdBytes, le32]
  have hlen : (primIdBytes d 0).length ≤ 6 := by
    have := rexBytes_length false 0#u8 0#u8 d false
    simp [primIdBytes, le32]; omega
  have hc : (UScalar.cast .U32 (alloc.vec.Vec.len e1.buf)).val = e1.buf.val.length := by
    have : e1.buf.val.length ≤ U32.max := by rw [hb1, List.length_append]; omega
    simp only [alloc.vec.Vec.len] at *; scalar_tac
  obtain ⟨q, hq, vq⟩ := usub_ok (UScalar.cast .U32 (alloc.vec.Vec.len e1.buf)) 4#u32 (by
    rw [hc, hb1, List.length_append]; change 4 ≤ _; omega)
  refine ⟨e1, _, q, by
    simp only [encode.x86_64.emit_primitive_id, he1, bind_ok, lift, hq, push_ok _ _ hf]
    rfl, hb1, ?_, ?_⟩
  · have h4 : (4#u32 : Std.U32).val = 4 := rfl
    have hlen1 : e1.buf.val.length = e.buf.val.length + (primIdBytes d 0).length := by
      rw [hb1, List.length_append]
    rw [vq, hc, h4]; omega
  · simp only [alloc.vec.Vec.from_val]

theorem x86_rule_prim_emit {f : mach.PhysMachFunction} {s : encode.verify.Step}
    {em em' : encode.verify.X86Em} {sites sites' : encode.native.cold_copies.Sites}
    {rel rel' : alloc.vec.Vec encode.Relocation} {r : core.result.Result Std.Usize BeamcCore.Opt.CompileError}
    {d : Std.U8} {l : Std.U32}
    (hk : s.kind = encode.verify.STEP_PRIM) (hop : f.ops.val[s.first.val]? = some (.PrimDesc d l))
    (hl : em.e.buf.val.length + 6 ≤ U32.max) (hpf : em.prim_fixups.val = [])
    (hr : encode.verify.x86_rule f s em sites rel false = ok (r, em', sites', rel')) :
    r = .Ok 1#usize ∧ em'.st = em.st ∧ em'.table_fields = em.table_fields ∧ rel' = rel ∧
      em'.e.buf.val = em.e.buf.val ++ primIdBytes d 0 ∧
      ∃ q : Std.U32, q.val + 4 = em'.e.buf.val.length ∧
        em'.prim_fixups.val = [{ pos := q, «local» := l }] := by
  have hix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.MachOp) f.ops
      (UScalar.cast .Usize s.first) = ok (.PrimDesc d l) := vec_index_at f.ops _ _ (by simpa using hop)
  unfold encode.verify.x86_rule at hr
  rw [if_neg (by rw [hk]; unfold encode.verify.STEP_PRIM encode.verify.STEP_OP; decide),
    if_neg (by rw [hk]; unfold encode.verify.STEP_PRIM encode.verify.STEP_GROW_CALL; decide),
    if_neg (by rw [hk]; unfold encode.verify.STEP_PRIM encode.verify.STEP_SITES; decide), if_pos hk] at hr
  unfold encode.verify.x86_rule_prim at hr
  simp only [lift, bind_ok, hix] at hr
  obtain ⟨e', fx', q, he, hb, hq, hfx⟩ :=
    x86_emit_primitive_id_fix em.e em.prim_fixups d l hl (by rw [hpf]; simp [u32_max_eq])
  rw [he, bind_ok] at hr
  have hr' := Result.ok_injective hr
  simp only [Prod.mk.injEq] at hr'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hr'
  exact ⟨rfl, rfl, rfl, rfl, hb, q, hq, by rw [hfx, hpf]; rfl⟩

theorem expect_loop4_one (base q l : Std.U32) (v : alloc.vec.Vec encode.prim_table.PrimFixup)
    (hv : v.val = [{ pos := q, «local» := l }]) (hq : base.val ≤ q.val)
    (fields : alloc.vec.Vec encode.verify.Field) (hfl : fields.val.length + 1 ≤ U32.max) :
    ∃ r p, encode.verify.expect_x86_loop4 0#usize base v fields = ok r ∧
      r.val = fields.val ++ [.Prim p l] ∧ p.val = q.val - base.val := by
  have hmax := usize_max_ge
  have hix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice encode.prim_table.PrimFixup)
      v 0#usize = ok { pos := q, «local» := l } := vec_index_at v _ _ (by simp [hv])
  obtain ⟨p, hp, vp⟩ := usub_ok q base hq
  obtain ⟨k1, hk1, vk1⟩ := uadd_ok (0#usize : Std.Usize) 1#usize (by simp; omega)
  have hlt : (0#usize : Std.Usize) < alloc.vec.Vec.len v := by
    show (0#usize : Std.Usize).val < v.val.length; simp [hv]
  have hge : ¬ (k1 < alloc.vec.Vec.len v) := by
    intro h; have : k1.val < v.val.length := h; simp [hv] at this vk1; omega
  unfold encode.verify.expect_x86_loop4
  rw [loop]
  simp only [encode.verify.expect_x86_loop4.body, hlt, ite_true, hix, bind_ok, hp,
    push_ok _ _ hfl, hk1]
  rw [loop]
  simp only [encode.verify.expect_x86_loop4.body, hge, ite_false, bind_ok]
  exact ⟨_, p, rfl, by simp only [alloc.vec.Vec.from_val], vp⟩


set_option maxHeartbeats 800000 in
/-- **`expect_x86` on a `PrimDesc` step** (no stack shift): the expectation is
`primIdBytes dst 0` with one `Prim` field, its last four bytes. -/
theorem expect_x86_prim {prog : mach.PhysMachProgram} {f : mach.PhysMachFunction}
    {s : encode.verify.Step} {sites sites' : encode.native.cold_copies.Sites}
    {relocs relocs' : alloc.vec.Vec encode.Relocation} {ex : encode.verify.Expect}
    {d : Std.U8} {l : Std.U32}
    (hk : s.kind = encode.verify.STEP_PRIM) (hc : s.count = 1#u32)
    (hop : f.ops.val[s.first.val]? = some (.PrimDesc d l))
    (h : encode.verify.expect_x86 prog f s sites relocs false = ok (.Ok ex, sites', relocs')) :
    ∃ p : Std.U32, ex.bytes.val = primIdBytes d 0 ∧ ex.fields.val = [.Prim p l] ∧
      p.val + 4 = (primIdBytes d 0).length ∧ ex.sps.val = [] := by
  have hmax := usize_max_ge
  have hE : EnvEffectOp (.PrimDesc d l) := trivial
  have hcnt : UScalar.cast .Usize s.count = 1#usize := UScalar.eq_of_val_eq (by rw [hc]; simp)
  have hop' : (alloc.vec.Vec.deref f.ops).val[(UScalar.cast .Usize s.first).val]? =
      some (.PrimDesc d l) := by
    simpa [alloc.vec.Vec.deref] using hop
  have hpl : 5 ≤ (primIdBytes d 0).length := by simp [primIdBytes, le32]
  have hpl6 : (primIdBytes d 0).length ≤ 6 := by
    have := rexBytes_length false 0#u8 0#u8 d false
    simp [primIdBytes, le32]; omega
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
  have hbv : (UScalar.cast .U32 (alloc.vec.Vec.len e1.buf)).val = e1.buf.val.length := by
    clear h; simp; scalar_tac
  -- not a label, not a table
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [label_only_env (by simpa [alloc.vec.Vec.deref] using hop) hE] at hb
  cases Result.ok_injective hb
  rw [if_neg (by simp)] at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨scr1, hscr1, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective (hscr1 : ok (alloc.vec.Vec.new encode.Relocation) = ok scr1)
  -- the rule is `emit_primitive_id`
  obtain ⟨⟨r, em, sites1, scr2⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hr1, hst, htf, hrel, hbuf, q, hq, hpf⟩ := x86_rule_prim_emit hk hop
    (show e1.buf.val.length + 6 ≤ U32.max by clear h hr; simp only [U32.max_eq]; omega) rfl hr
  subst hr1 hrel
  dsimp only at hbuf hq
  branch_ok 1#usize
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [if_neg (by simp)] at h
  rw [if_neg (by rw [hst]; simp)] at h
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [label_inside_one _ _ _ (by simp)] at hb1
  cases Result.ok_injective hb1
  rw [if_neg (by simp)] at h
  -- one field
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
  obtain ⟨r4, p, hr4, vr4, vp⟩ := expect_loop4_one _ q l _ hpf
    (by rw [hbv]; rw [hbuf, List.length_append] at hq; omega) (alloc.vec.Vec.new _)
    (by simp [alloc.vec.Vec.new, U32.max_eq])
  rw [hr4] at hfl4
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
  obtain ⟨v, hsps, hv⟩ := step_sps_env (c := 1#usize) _ b2 (by simp) hop' hE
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
  refine ⟨p, ?_, by simpa [alloc.vec.Vec.new] using vr4, ?_, hv⟩
  · show bytes1.val = _
    rw [vby, hbuf]
    have hkv : (UScalar.cast .Usize (UScalar.cast .U32 (alloc.vec.Vec.len e1.buf))).val =
        e1.buf.val.length := by
      clear h; simp; scalar_tac
    simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, hkv]
  · rw [vp, hbv]; rw [hbuf, List.length_append] at hq; omega

/-- `check_field` on a `Prim` field reads the id at `at + pos` and checks it against the
primitive table (`check_prim`). -/
theorem check_field_prim {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {pc p l : Std.U32}
    (h : encode.verify.check_field prog out prims w fi pc (.Prim p l) = ok (.Ok (), w')) :
    ∃ (v : Std.U32) (w1 : encode.verify.Walk), pc.val + p.val + 4 ≤ out.text.val.length ∧
      (∀ k < 4, out.text.val[pc.val + p.val + k]? = (le32 v.bv)[k]?) ∧
      encode.verify.check_prim prog out prims w fi l v = ok (.Ok (), w1) := by
  unfold encode.verify.check_field encode.verify.field_prim at h
  simp only [bind_ok, lift] at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have vi := uadd_val hi
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none =>
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  | some v =>
    have hci : (UScalar.cast .Usize i).val = pc.val + p.val := by
      have := usize_max_ge; rw [← vi]; simp <;> scalar_tac
    obtain ⟨hle, hk⟩ := rd32_spec ho
    rw [hci] at hle hk
    obtain ⟨⟨r, w1⟩, hcp, h⟩ := (bind_eq_ok _ _ _).mp h
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok u =>
      cases u
      exact ⟨v, w1, by simpa [alloc.vec.Vec.deref] using hle,
        fun k hk4 => by simpa [alloc.vec.Vec.deref] using hk k hk4, hcp⟩

/-- **`PrimDesc` on x86-64 at the validator's step address.** The bytes there are
`mov dst32, id` with `id` the 32-bit field `verify_encoded` checked against the primitive
table row of the function's descriptor `l` (`check_prim`); under `env.prims l = id` they
implement the op. -/
theorem verify_encoded_layout_primDesc {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    {fi : Std.Usize} {f : mach.PhysMachFunction} {ss : alloc.vec.Vec encode.verify.Step}
    (hf : prog.functions.val[fi.val]? = some f) (hss : wit.steps.val[fi.val]? = some ss)
    {j : Nat} {st : encode.verify.Step} {d : Std.U8} {l : Std.U32} (hst : ss.val[j]? = some st)
    (hk : st.kind = encode.verify.STEP_PRIM) (hc : st.count = 1#u32)
    (hout1 : st.out ≠ encode.verify.OUT_CALL_FIRST) (hout2 : st.out ≠ encode.verify.OUT_CALL_NEXT)
    (hop : f.ops.val[st.first.val]? = some (.PrimDesc d l)) (hd : d.val < 16) :
    ∃ id : Std.U32, X86BytesAt out.text.val (EncodeVerify.stepAddr addrs fi.val j)
        (primIdBytes d id.bv) ∧
      BlockX86 (primIdBytes d id.bv) (effOp (.PrimDesc d l))
        (fun m => EffPre (.PrimDesc d l) m ∧ m.env.prims l = id.bv.setWidth 64) ∧
      ∃ w0 w1, encode.verify.check_prim prog out wit.prims w0 fi l id = ok (.Ok (), w1) := by
  obtain ⟨pc, pre, hsa, hpx, hpl⟩ := VerifyEnvKind0.layout_placed_x86 ht h hf hss hst
  rw [hsa]
  obtain ⟨ex, hpre, _, _, _, _, hex⟩ := VerifyEnvKind0.prepare_env (op := .PrimDesc d l) hf hpx
    (by simpa [alloc.vec.Vec.deref] using hst) hop trivial hout1 hout2
  obtain ⟨p, hbs, hfs, hp4, _⟩ := expect_x86_prim hk hc hop hex
  have hpl6 : (primIdBytes d 0).length ≤ 6 := by
    have := rexBytes_length false 0#u8 0#u8 d false
    simp [primIdBytes, le32]; omega
  obtain ⟨w0, n, w1, hcb⟩ := hpl ex hpre
  obtain ⟨hle, hout, hfld⟩ := check_bytes_fields (by rw [hfs]; simp)
    (by rw [hbs]; simp only [U32.max_eq]; omega) hcb
  obtain ⟨w2, w3, hcf⟩ := hfld (.Prim p l) (by rw [hfs]; simp)
  obtain ⟨v, w4, hle4, hv, hcp⟩ := check_field_prim hcf
  refine ⟨v, x86BytesAt_of_prefix (prefix_of_getElem? ?_ fun q hq => ?_) (by omega),
    x86_primDesc_block d l v.bv hd, w2, w4, hcp⟩
  · simp only [List.length_drop]; rw [hbs] at hle
    have : (primIdBytes d v.bv).length = (primIdBytes d 0).length := by simp [primIdBytes, le32]
    omega
  · -- `primIdBytes d id = head ++ le32 id`, the field is `le32 id`
    set hd' := rexBytes false 0#u8 0#u8 d false ++ [(⟨0xB8#8 ||| (d.bv &&& 7#8)⟩ : Std.U8)]
    have hsplit : ∀ id, primIdBytes d id = hd' ++ le32 id := by
      intro id; simp [primIdBytes, hd']
    have hpv : p.val = hd'.length := by
      have := hsplit 0; rw [this, List.length_append] at hp4; simp [le32] at hp4; omega
    rw [List.getElem?_drop]
    rw [hsplit, List.length_append] at hq
    simp only [le32, List.length_cons, List.length_nil] at hq
    by_cases hq1 : q < hd'.length
    · have := hout q (by rw [hbs, hsplit, List.length_append]; simp [le32]; omega)
        (by rw [hfs]; simp [fieldPos]; omega)
      rw [this, hbs, hsplit, hsplit, List.getElem?_append_left hq1, List.getElem?_append_left hq1]
    · have hk4 : q - p.val < 4 := by omega
      have := hv (q - p.val) hk4
      rw [show pc.val + p.val + (q - p.val) = pc.val + q by omega] at this
      rw [this, hsplit, List.getElem?_append_right (by omega), hpv]


end BeamcProofs.Sim.VerifyEnvPrim
