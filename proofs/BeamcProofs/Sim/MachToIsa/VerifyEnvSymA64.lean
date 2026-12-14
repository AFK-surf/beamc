/-
Workflow E, E5b: AArch64 `LeaSym` at the validator's step addresses. `emit_op` writes
`adrp dst, #0; add dst, dst, #0` and requests a page and a low-12 relocation for them;
`expect_step` turns them into two `Reloc` fields (`AArch64AdrpPage21` / `AArch64AddLo12`, addend
0, the symbol `sym_ref_name` names) and `check_step` asks both words to be the emitted ones and
claims exactly those relocations at them. That the linker resolves them to `env.syms sym` is the
`TCB-LINK` premise row.
-/
import BeamcProofs.Sim.MachToIsa.VerifyEnvSym
import BeamcProofs.Sim.MachToIsa.VerifyEnvPrimA64

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyEnvSymA64

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err label_inside_one)
open BeamcProofs.Sim (slice_index_ok')
open BeamcProofs (uadd_ok usub_ok)
open BeamcProofs.Sim.VerifyEnvPrim (rd32_spec prefix_of_getElem?)
open BeamcProofs.Sim.VerifyEnvSym (claim_reloc_spec as_str_val utf8Bytes_inj)
open BeamcProofs.Sim.VerifyEnvPrimA64 (le32_inj u32_add_zero)

/-! ## The expectation -/

/-- The `LeaSym` arm of `emit_op` from an empty buffer: `adrp dst, #0; add dst, dst, #0`, with a
page and a low-12 request at their positions 0 and 4. -/
theorem a64_emit_leaSym_req (e : encode.aarch64.A64Emitter) (st : encode.aarch64.OpsState)
    (ops : Slice mach.MachOp) (i : Std.Usize) (pb : Std.U32) (d : Std.U8) (sym : mach.SymRef)
    (hop : ops.val[i.val]? = some (.LeaSym d sym)) (he : e.buf.val = [])
    (hr : st.relocs.val = []) :
    ∃ (e' : encode.aarch64.A64Emitter) (st' : encode.aarch64.OpsState) (w1 w2 : Std.U32),
      encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st') ∧
      e'.buf.val = ([w1.bv, w2.bv].map le32).flatten ∧
      decodeA64 w1.bv = some (.adr true (d.bv.setWidth 5) 0 0) ∧
      decodeA64 w2.bv = some (.addSubImm false false false (d.bv.setWidth 5) (d.bv.setWidth 5) 0) ∧
      st'.relocs.val = [.SymPage 0#u32 sym, .SymLo12 4#u32 sym] ∧
      st'.fix_pos = st.fix_pos ∧ st'.func_fixups = st.func_fixups ∧ st'.bad = st.bad := by
  obtain ⟨a, ha, hda⟩ := adrp_spec d 0#i32
  obtain ⟨b, hb, hdb⟩ := addsub_imm_spec false false d d 0#u32 false
  obtain ⟨e1, he1, hb1⟩ := w_spec e a (by rw [he]; simp [U32.max_eq])
  obtain ⟨e2, he2, hb2⟩ := w_spec e1 b (by rw [hb1, he]; simp [le32, U32.max_eq])
  have hpos : encode.aarch64.A64Emitter.pos e = ok 0#u32 := by
    unfold encode.aarch64.A64Emitter.pos
    show ok (UScalar.cast .U32 (alloc.vec.Vec.len e.buf)) = ok 0#u32
    congr 1
    apply UScalar.eq_of_val_eq
    simp [alloc.vec.Vec.len, he]
  obtain ⟨p4, hp4, vp4⟩ := uadd_ok (0#u32 : Std.U32) 4#u32 (by simp [U32.max_eq])
  have hp4' : p4 = 4#u32 := UScalar.eq_of_val_eq (by simp at vp4 ⊢; omega)
  subst hp4'
  have hl1 : st.relocs.val.length + 1 ≤ U32.max := by rw [hr]; simp [U32.max_eq]
  refine ⟨e2, _, a, b, by
      simp only [encode.aarch64.emit_op, slice_index_ok' ops i _ hop, bind_ok, hpos, ha, he1, hp4,
        hb, he2, push_ok _ _ hl1]
      rw [push_ok _ _ (by simp [alloc.vec.Vec.from_val, hr, U32.max_eq])]
      simp only [bind_ok]
      try rfl,
    by rw [hb2, hb1, he]; simp, hda, hdb, by simp [alloc.vec.Vec.from_val, hr], by rfl, by rfl,
    by rfl⟩

/-- `a64_rule` on a kind-0 step: whatever `emit_op` returns. -/
theorem a64_rule_emit_st {f : mach.PhysMachFunction} {s : encode.verify.Step}
    {em em' : encode.verify.a64.A64Em} {state state' : encode.verify.a64.State} {wide : Bool}
    {r : core.result.Result Std.Usize BeamcCore.Opt.CompileError}
    (hk : s.kind = encode.verify.STEP_OP) (hc : s.count = 1#u32) {op : mach.MachOp}
    (hop : f.ops.val[s.first.val]? = some op) {e' : encode.aarch64.A64Emitter}
    {st' : encode.aarch64.OpsState}
    (hemit : encode.aarch64.emit_op em.e em.st (VerifyA64.slice1 op) 0#usize 0#u32 =
      ok (1#usize, e', st'))
    (hr : encode.verify.a64.a64_rule f s em state wide = ok (r, em', state')) :
    r = .Ok 1#usize ∧ em'.st = st' ∧ em'.e = e' ∧ em'.relocs = em.relocs ∧
      em'.prim_fixups = em.prim_fixups ∧ em'.tbz = em.tbz ∧ em'.fields = em.fields := by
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
  have hs1 : sub = VerifyA64.slice1 op :=
    VerifyA64.range_one hsub (by rw [ven, hc]; simp) (by simpa using hop)
  subst hs1
  obtain ⟨⟨n, ae, os⟩, hrun, hr⟩ := (bind_eq_ok _ _ _).mp hr
  rw [hemit] at hrun
  have he := Result.ok_injective hrun
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have hr' := Result.ok_injective hr
  simp only [Prod.mk.injEq] at hr'
  obtain ⟨rfl, rfl, -⟩ := hr'
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `a64_rule` on a kind-0 `LeaSym` step from an empty buffer and no requests. -/
theorem a64_rule_leaSym {f : mach.PhysMachFunction} {s : encode.verify.Step}
    {em em' : encode.verify.a64.A64Em} {state state' : encode.verify.a64.State} {wide : Bool}
    {r : core.result.Result Std.Usize BeamcCore.Opt.CompileError} {d : Std.U8} {sym : mach.SymRef}
    (hk : s.kind = encode.verify.STEP_OP) (hc : s.count = 1#u32)
    (hop : f.ops.val[s.first.val]? = some (.LeaSym d sym))
    (he : em.e.buf.val = []) (hrq : em.st.relocs.val = [])
    (hr : encode.verify.a64.a64_rule f s em state wide = ok (r, em', state')) :
    ∃ w1 w2 : Std.U32, r = .Ok 1#usize ∧ em'.e.buf.val = ([w1.bv, w2.bv].map le32).flatten ∧
      decodeA64 w1.bv = some (.adr true (d.bv.setWidth 5) 0 0) ∧
      decodeA64 w2.bv = some (.addSubImm false false false (d.bv.setWidth 5) (d.bv.setWidth 5) 0) ∧
      em'.st.relocs.val = [.SymPage 0#u32 sym, .SymLo12 4#u32 sym] ∧
      em'.st.fix_pos = em.st.fix_pos ∧ em'.st.func_fixups = em.st.func_fixups ∧
      em'.st.bad = em.st.bad ∧ em'.relocs = em.relocs ∧ em'.prim_fixups = em.prim_fixups ∧
      em'.tbz = em.tbz ∧ em'.fields = em.fields := by
  obtain ⟨e', st', w1, w2, hem, hbuf, hd1, hd2, hrel, hfp, hff, hbad⟩ := a64_emit_leaSym_req em.e
    em.st (VerifyA64.slice1 (mach.MachOp.LeaSym d sym)) 0#usize 0#u32 d sym (by simp) he hrq
  obtain ⟨hr1, hst, hee, hrl, hpf, htbz, hfl⟩ := a64_rule_emit_st hk hc hop hem hr
  rw [hst, hee]
  exact ⟨w1, w2, hr1, hbuf, hd1, hd2, hrel, hfp, hff, hbad, hrl, hpf, htbz, hfl⟩

/-- `expect_step`'s relocation loop on the two `LeaSym` requests: two `Reloc` fields named by
`sym_ref_name`. -/
theorem step_loop3_lea {prog : mach.PhysMachProgram} {sym : mach.SymRef}
    {v : alloc.vec.Vec encode.aarch64.RelocReq}
    (hv : v.val = [.SymPage 0#u32 sym, .SymLo12 4#u32 sym])
    {fields fl : alloc.vec.Vec encode.verify.a64.Field} {ok1 : Bool}
    (hfl : fields.val = [])
    {i : Std.U8} (h : encode.verify.a64.expect_step_loop3 prog i v fields 0#usize true = ok (fl, ok1)) :
    ∃ nm, encode.sym_ref_name prog sym = ok nm ∧
      fl.val = [.Reloc 0#u32 nm .AArch64AdrpPage21 0#i64, .Reloc 4#u32 nm .AArch64AddLo12 0#i64] ∧
      ok1 = true := by
  have hmax := usize_max_ge
  have hix0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice encode.aarch64.RelocReq)
      v 0#usize = ok (.SymPage 0#u32 sym) := vec_index_at v _ _ (by simp [hv])
  have hlt0 : (0#usize : Std.Usize) < alloc.vec.Vec.len v := by
    show (0#usize : Std.Usize).val < v.val.length; simp [hv]
  unfold encode.verify.a64.expect_step_loop3 at h
  rw [loop] at h
  obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [encode.verify.a64.expect_step_loop3.body, hlt0, ite_true, hix0, bind_ok] at hc
  obtain ⟨⟨f1, o1⟩, hf1, hc⟩ := (bind_eq_ok _ _ _).mp hc
  obtain ⟨nm, hnm, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
  obtain ⟨f2, hf2, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
  have e1 := Result.ok_injective hf1
  simp only [Prod.mk.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  obtain ⟨k1, hk1, hc⟩ := (bind_eq_ok _ _ _).mp hc
  have vk1 := uadd_val hk1
  cases Result.ok_injective hc
  try dsimp only at h
  rw [loop] at h
  obtain ⟨c2, hc2, h⟩ := (bind_eq_ok _ _ _).mp h
  have hlt1 : k1 < alloc.vec.Vec.len v := by
    show k1.val < v.val.length; simp [hv] at vk1 ⊢; omega
  have hix1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice encode.aarch64.RelocReq)
      v k1 = ok (.SymLo12 4#u32 sym) := vec_index_at v _ _ (by simp at vk1; simp [hv, vk1])
  simp only [encode.verify.a64.expect_step_loop3.body, hlt1, ite_true, hix1, bind_ok] at hc2
  obtain ⟨⟨f3, o2⟩, hf3, hc2⟩ := (bind_eq_ok _ _ _).mp hc2
  obtain ⟨nm2, hnm2, hf3⟩ := (bind_eq_ok _ _ _).mp hf3
  rw [hnm] at hnm2
  cases Result.ok_injective hnm2
  obtain ⟨f4, hf4, hf3⟩ := (bind_eq_ok _ _ _).mp hf3
  have e2 := Result.ok_injective hf3
  simp only [Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  obtain ⟨k2, hk2, hc2⟩ := (bind_eq_ok _ _ _).mp hc2
  have vk2 := uadd_val hk2
  cases Result.ok_injective hc2
  try dsimp only at h
  rw [loop] at h
  have hge : ¬ (k2 < alloc.vec.Vec.len v) := by
    intro hh; have : k2.val < v.val.length := hh; simp [hv] at this vk1 vk2; omega
  simp only [encode.verify.a64.expect_step_loop3.body, hge, ite_false, bind_ok] at h
  have e3 := Result.ok_injective h
  simp only [Prod.mk.injEq] at e3
  obtain ⟨rfl, rfl⟩ := e3
  refine ⟨nm, hnm, ?_, rfl⟩
  unfold alloc.vec.Vec.push at hf2 hf4
  dsimp only at hf2 hf4
  split at hf2
  · split at hf4
    · cases Result.ok_injective hf2; cases Result.ok_injective hf4
      simp [alloc.vec.Vec.from_val, hfl]
    · simp at hf4
  · simp at hf2

open VerifyA64 in
set_option maxHeartbeats 800000 in
/-- **`expect_step` on a kind-0 `LeaSym` step**: `adrp dst, #0; add dst, dst, #0` with the two
relocation fields at 0 and 4, no safepoint. -/
theorem expect_a64_leaSym {prog : mach.PhysMachProgram} {f : mach.PhysMachFunction}
    {s : encode.verify.Step} {state state' : encode.verify.a64.State}
    {ex : encode.verify.a64.Expect} {d : Std.U8} {sym : mach.SymRef}
    (hk : s.kind = encode.verify.STEP_OP) (hc : s.count = 1#u32)
    (hop : f.ops.val[s.first.val]? = some (.LeaSym d sym))
    (h : encode.verify.a64.expect_step prog f s state = ok (.Ok ex, state')) :
    ∃ (w1 w2 : Std.U32) (nm : String), encode.sym_ref_name prog sym = ok nm ∧
      ex.bytes.val = ([w1.bv, w2.bv].map le32).flatten ∧
      decodeA64 w1.bv = some (.adr true (d.bv.setWidth 5) 0 0) ∧
      decodeA64 w2.bv = some (.addSubImm false false false (d.bv.setWidth 5) (d.bv.setWidth 5) 0) ∧
      ex.fields.val = [.Reloc 0#u32 nm .AArch64AdrpPage21 0#i64, .Reloc 4#u32 nm .AArch64AddLo12 0#i64] ∧
      ex.sps.val = [] := by
  have hmax := usize_max_ge
  have hE : EnvEffectOp (.LeaSym d sym) := trivial
  have hcnt : UScalar.cast .Usize s.count = 1#usize := UScalar.eq_of_val_eq (by rw [hc]; simp)
  have hop' : (alloc.vec.Vec.deref f.ops).val[(UScalar.cast .Usize s.first).val]? =
      some (.LeaSym d sym) := by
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
  rw [VerifyEnvKind0.label_only_env (by simpa [alloc.vec.Vec.deref] using hop) hE] at hb
  cases Result.ok_injective hb
  rw [if_neg (by simp)] at h
  obtain ⟨v, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, em, state1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨w1, w2, rfl, hbuf, hd1, hd2, hrel, hfp, hff, hbad, hrl, hpf, htbz, hfl⟩ :=
    a64_rule_leaSym hk hc hop (by simp [alloc.vec.Vec.new]) (by simp [alloc.vec.Vec.new]) hr
  branch_ok 1#usize
  rw [if_neg (by simp)] at h
  vsplit
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  vsplit
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [label_inside_one _ _ _ (by simp)] at hb1
  cases Result.ok_injective hb1
  rw [if_neg (by simp)] at h
  obtain ⟨fl0, hfl0, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [step_loop0_nil _ _ _ (by rw [hfp]; rfl)] at hfl0
  cases Result.ok_injective hfl0
  obtain ⟨fl1, hfl1, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [step_loop1_nil _ (by rw [htbz]; rfl)] at hfl1
  cases Result.ok_injective hfl1
  obtain ⟨fl2, hfl2, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [step_loop2_nil _ (by rw [hff]; rfl)] at hfl2
  cases Result.ok_injective hfl2
  obtain ⟨⟨fl3, ok1⟩, hfl3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨nm, hnm, vfl3, rfl⟩ := step_loop3_lea hrel
    (by rw [hfl]; rfl) hfl3
  first
    | (dsimp only at h; rw [if_pos rfl] at h)
    | rw [if_pos rfl] at h
    | simp only [↓reduceIte] at h
    | skip
  obtain ⟨fl4, hfl4, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [step_loop4_nil _ _ (by rw [hpf]; rfl)] at hfl4
  cases Result.ok_injective hfl4
  obtain ⟨fl5, hfl5, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [step_loop5_nil _ (by rw [hrl]; rfl)] at hfl5
  cases Result.ok_injective hfl5
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨isc, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨sv, hsps, hsv⟩ := VerifyEnvKind0.step_sps_env (c := 1#usize) _ isc (by simp) hop' hE
  rw [hsps] at hr1
  cases Result.ok_injective hr1
  branch_ok sv
  have e4 := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e4
  obtain ⟨rfl, _⟩ := e4
  exact ⟨w1, w2, nm, hnm, hbuf, hd1, hd2, vfl3, hsv⟩

/-! ## `check_step` with the two relocation fields -/

theorem field_index_lea {fields : Slice encode.verify.a64.Field} {nm : String}
    (hf : fields.val = [.Reloc 0#u32 nm .AArch64AdrpPage21 0#i64,
      .Reloc 4#u32 nm .AArch64AddLo12 0#i64]) :
    encode.verify.a64.field_index fields 0#u32 = ok 0#usize ∧
      encode.verify.a64.field_index fields 4#u32 = ok 1#usize := by
  have hmax := usize_max_ge
  have hix0 : Slice.index_usize fields 0#usize = ok (.Reloc 0#u32 nm .AArch64AdrpPage21 0#i64) :=
    slice_index_ok' fields _ _ (by simp [hf])
  have hix1 : Slice.index_usize fields 1#usize = ok (.Reloc 4#u32 nm .AArch64AddLo12 0#i64) :=
    slice_index_ok' fields _ _ (by simp [hf])
  obtain ⟨k1, hk1, vk1⟩ := uadd_ok (0#usize : Std.Usize) 1#usize (by simp; omega)
  have e1 : k1 = 1#usize := UScalar.eq_of_val_eq (by simp at vk1 ⊢; omega)
  subst e1
  obtain ⟨k2, hk2, vk2⟩ := uadd_ok (1#usize : Std.Usize) 1#usize (by simp; omega)
  have hlen : (Slice.len fields).val = 2 := by simp [hf]
  have h0 : (0#usize : Std.Usize) < Slice.len fields := by
    show (0#usize : Std.Usize).val < _; rw [hlen]; simp
  have h1 : (1#usize : Std.Usize) < Slice.len fields := by
    show (1#usize : Std.Usize).val < _; rw [hlen]; simp
  have h2 : ¬ (k2 < Slice.len fields) := by
    intro hh; have : k2.val < _ := hh; rw [hlen] at this; simp at vk2; omega
  have n40 : ¬ ((4#u32 : Std.U32) = 0#u32) := by decide
  have n04 : ¬ ((0#u32 : Std.U32) = 4#u32) := by decide
  constructor
  · unfold encode.verify.a64.field_index encode.verify.a64.field_index_loop
    rw [loop]
    simp only [encode.verify.a64.field_index_loop.body, h0, ite_true, hix0, bind_ok,
      encode.verify.a64.field_pos, hk1]
    rw [loop]
    simp only [encode.verify.a64.field_index_loop.body, h1, ite_true, hix1, bind_ok,
      encode.verify.a64.field_pos, n40, ite_false, hk2]
    rw [loop]
    simp only [encode.verify.a64.field_index_loop.body, h2, ite_false, bind_ok]
  · unfold encode.verify.a64.field_index encode.verify.a64.field_index_loop
    rw [loop]
    simp only [encode.verify.a64.field_index_loop.body, h0, ite_true, hix0, bind_ok,
      encode.verify.a64.field_pos, n04, ite_false, hk1]
    rw [loop]
    simp only [encode.verify.a64.field_index_loop.body, h1, ite_true, hix1, bind_ok,
      encode.verify.a64.field_pos, hk2]
    rw [loop]
    simp only [encode.verify.a64.field_index_loop.body, h2, ite_false, bind_ok]

/-- **`field_reloc`**: accepting, the word is the expected one and the relocation is there. -/
theorem field_reloc_spec {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {here want got q : Std.U32} {sym : String} {k : encode.RelocKind} {a : Std.I64} {v : Std.U32}
    (h : encode.verify.a64.field_reloc prog out prims w fi here want got (.Reloc q sym k a) =
      ok (.Ok v, w')) :
    got = want ∧ v = 4#u32 ∧ ∃ r ∈ out.relocs.val, r.offset = here ∧ r.symbol = sym ∧
      r.kind = k ∧ r.addend = a := by
  unfold encode.verify.a64.field_reloc at h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  rename_i hne
  have hg : got = want := UScalar.eq_of_val_eq (by simpa using hne)
  obtain ⟨w1, _, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  obtain ⟨s1, hs1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, w2⟩, hcr, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Err e => branch_err e
  | Ok u =>
  branch_ok u
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  cases u
  obtain ⟨rr, hrm, hoff, hsym, hk, ha⟩ := claim_reloc_spec hcr
  exact ⟨hg, rfl, rr, hrm, hoff, utf8Bytes_inj (by rw [hsym, as_str_val hs1]), hk, ha⟩

/-- **`check_word` at a relocation field**: the word at `pc + p` is the expected one, with the
field's relocation at it. -/
theorem check_word_reloc {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {pc p : Std.U32} {ex : encode.verify.a64.Expect} {kk : Std.Usize} {wp : BitVec 32}
    {q : Std.U32} {sym : String} {k : encode.RelocKind} {a : Std.I64} {t : Std.U32 × Std.U32 × Bool}
    (hbytes : ∀ j < 4, ex.bytes.val[p.val + j]? = (le32 wp)[j]?)
    (hfi : encode.verify.a64.field_index (alloc.vec.Vec.deref ex.fields) p = ok kk)
    (hkk : ex.fields.val[kk.val]? = some (.Reloc q sym k a))
    (h : encode.verify.a64.check_word prog out prims w fi pc ex p 0#u32 = ok (.Ok t, w')) :
    t = (4#u32, 0#u32, true) ∧ pc.val + p.val + 4 ≤ out.text.val.length ∧
      (∀ j < 4, out.text.val[pc.val + p.val + j]? = (le32 wp)[j]?) ∧
      ∃ r ∈ out.relocs.val, r.offset.val = pc.val + p.val ∧ r.symbol = sym ∧ r.kind = k ∧
        r.addend = a := by
  have hmax := usize_max_ge
  unfold encode.verify.a64.check_word at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none =>
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  | some v =>
  obtain ⟨_, hkv⟩ := rd32_spec ho
  have hcp : (UScalar.cast .Usize p).val = p.val := VerifyStepAddr.cast_usize_u32 p
  rw [hcp] at hkv
  have hv : v.bv = wp := by
    apply le32_inj; intro j hj
    rw [← hkv j hj, ← hbytes j hj]
    simp [alloc.vec.Vec.deref]
  dsimp only at h
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  have vi1 := uadd_val hi1
  simp only [u32_add_zero, bind_ok] at h
  try simp only [lift, bind_ok] at h
  obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o1 with
  | none =>
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  | some g =>
  obtain ⟨hlg, hkg⟩ := rd32_spec ho1
  have hci : (UScalar.cast .Usize i1).val = pc.val + p.val := by
    rw [VerifyStepAddr.cast_usize_u32, vi1]
  rw [hci] at hlg hkg
  dsimp only at h
  obtain ⟨fk, hfk, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hfi] at hfk
  cases Result.ok_injective hfk
  have hlt : kk.val < ex.fields.val.length := (List.getElem?_eq_some_iff.mp hkk).1
  rw [if_neg (by intro h0; have := congrArg UScalar.val h0; simp [alloc.vec.Vec.len] at this; omega)] at h
  obtain ⟨fd, hfd, h⟩ := (bind_eq_ok _ _ _).mp h
  have hfd' : fd = .Reloc q sym k a := by
    obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hfd; rw [List.getElem?_eq_getElem hlt] at hkk; simpa using hkk
  subst hfd'
  obtain ⟨⟨r, w1⟩, hfr, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [encode.verify.a64.check_field] at hfr
  cases r with
  | Err e => branch_err e
  | Ok val =>
  branch_ok val
  obtain ⟨hgw, hv4, rr, hrm, hoff, hsym, hk', ha⟩ := field_reloc_spec hfr
  subst hv4
  try dsimp only at h
  obtain ⟨⟨wq, adv⟩, hadv, h⟩ := (bind_eq_ok _ _ _).mp h
  have eadv := Result.ok_injective hadv
  simp only [Prod.mk.injEq] at eadv
  obtain ⟨rfl, rfl⟩ := eadv
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨z, hz, vz⟩ := usub_ok (4#u32 : Std.U32) 4#u32 (by simp)
  rw [hz] at hi4
  have ez := Result.ok_injective hi4
  subst ez
  have : z = 0#u32 := UScalar.eq_of_val_eq (by simp at vz ⊢; omega)
  subst this
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  subst hgw
  refine ⟨rfl, by simpa [alloc.vec.Vec.deref] using hlg, fun j hj => ?_, rr, hrm,
    by rw [hoff, vi1], hsym, hk', ha⟩
  rw [← hv]
  simpa [alloc.vec.Vec.deref] using hkg j hj

set_option maxHeartbeats 1600000 in
/-- **`check_step` on a `LeaSym` expectation**: both words are the emitted ones, each with its
relocation. -/
theorem check_step_lea {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {pc : Std.U32} {ex : encode.verify.a64.Expect} {w1 w2 : BitVec 32} {nm : String} {n : Std.U32}
    (hb : ex.bytes.val = ([w1, w2].map le32).flatten)
    (hf : ex.fields.val = [.Reloc 0#u32 nm .AArch64AdrpPage21 0#i64,
      .Reloc 4#u32 nm .AArch64AddLo12 0#i64])
    (h : encode.verify.a64.check_step prog out prims w fi pc ex = ok (.Ok n, w')) :
    pc.val + 8 ≤ out.text.val.length ∧
      ([w1, w2].map le32).flatten <+: out.text.val.drop pc.val ∧
      RelocAtA64Page out.relocs.val pc.val nm ∧ RelocAtA64Lo12 out.relocs.val (pc.val + 4) nm := by
  have hmax := usize_max_ge
  have hbl : ex.bytes.val.length = 8 := by rw [hb]; simp [le32]
  have hfe : alloc.vec.Vec.is_empty ex.fields = ok false := by
    simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, hf]
  obtain ⟨hfi0, hfi4⟩ := field_index_lea (fields := alloc.vec.Vec.deref ex.fields) (nm := nm)
    (by simpa [alloc.vec.Vec.deref] using hf)
  have hnv : (UScalar.cast .U32 (alloc.vec.Vec.len ex.bytes)).val = 8 := by
    simp [alloc.vec.Vec.len, hbl]
  have hb0 : ∀ j < 4, ex.bytes.val[(0#u32 : Std.U32).val + j]? = (le32 w1)[j]? := by
    intro j hj; rw [hb]; simp only [List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil]
    rw [List.getElem?_append_left (by simp [le32]; omega)]; simp
  have hb4 : ∀ j < 4, ex.bytes.val[(4#u32 : Std.U32).val + j]? = (le32 w2)[j]? := by
    intro j hj; rw [hb]; simp only [List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil]
    rw [List.getElem?_append_right (by simp [le32])]; simp [le32]
  unfold encode.verify.a64.check_step at h
  simp only [lift, bind_ok, hfe, Bool.false_eq_true, ite_false] at h
  obtain ⟨re, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨wl, extra, hits, run_ok, s1, s2⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if run_ok = true then _ else _) = _ at h
  -- the first word
  unfold encode.verify.a64.check_step_loop1 at hl
  rw [loop] at hl
  obtain ⟨c, hc, hl⟩ := (bind_eq_ok _ _ _).mp hl
  try dsimp only at hc
  unfold encode.verify.a64.check_step_loop1.body at hc
  rw [if_pos (by show (0#u32 : Std.U32).val < _; rw [hnv]; simp), if_pos rfl] at hc
  obtain ⟨⟨r, wa⟩, hcw, hc⟩ := (bind_eq_ok _ _ _).mp hc
  cases r with
  | Err e =>
    have hc := Result.ok_injective hc
    subst hc
    try dsimp only at hl
    rw [loop] at hl
    obtain ⟨c2, hc2, hl⟩ := (bind_eq_ok _ _ _).mp hl
    try dsimp only at hc2
    unfold encode.verify.a64.check_step_loop1.body at hc2
    rw [if_pos (by show (0#u32 : Std.U32).val < _; rw [hnv]; simp)] at hc2
    simp only [Bool.false_eq_true, ite_false] at hc2
    cases Result.ok_injective hc2
    have hl := Result.ok_injective hl
    simp only [Prod.mk.injEq] at hl
    obtain ⟨-, -, -, rfl, -, -⟩ := hl
    simp at h
  | Ok t =>
  obtain ⟨ht, hle0, hk0, r0, hr0m, hr0o, hr0s, hr0k, hr0a⟩ := check_word_reloc (kk := 0#usize)
    (q := 0#u32) (sym := nm) (k := .AArch64AdrpPage21) (a := 0#i64) hb0 hfi0 (by simp [hf]) hcw
  subst ht
  try dsimp only at hc
  obtain ⟨p1, hp1, hc⟩ := (bind_eq_ok _ _ _).mp hc
  obtain ⟨e1, he1, hc⟩ := (bind_eq_ok _ _ _).mp hc
  rw [if_pos rfl] at hc
  obtain ⟨h1, hh1, hc⟩ := (bind_eq_ok _ _ _).mp hc
  cases Result.ok_injective hc
  have vp1 := uadd_val hp1
  have ve1 := uadd_val he1
  have vh1 := uadd_val hh1
  have ep1 : p1 = 4#u32 := UScalar.eq_of_val_eq (by simp at vp1 ⊢; omega)
  have ee1 : e1 = 0#u32 := UScalar.eq_of_val_eq (by simp at ve1 ⊢; omega)
  have eh1 : h1 = 1#usize := UScalar.eq_of_val_eq (by simp at vh1 ⊢; omega)
  subst ep1 ee1 eh1
  -- the second word
  try dsimp only at hl
  rw [loop] at hl
  obtain ⟨c2, hc2, hl⟩ := (bind_eq_ok _ _ _).mp hl
  try dsimp only at hc2
  unfold encode.verify.a64.check_step_loop1.body at hc2
  rw [if_pos (by show (4#u32 : Std.U32).val < _; rw [hnv]; simp), if_pos rfl] at hc2
  obtain ⟨⟨r', wb⟩, hcw2, hc2⟩ := (bind_eq_ok _ _ _).mp hc2
  cases r' with
  | Err e =>
    have hc2 := Result.ok_injective hc2
    subst hc2
    try dsimp only at hl
    rw [loop] at hl
    obtain ⟨c3, hc3, hl⟩ := (bind_eq_ok _ _ _).mp hl
    try dsimp only at hc3
    unfold encode.verify.a64.check_step_loop1.body at hc3
    rw [if_pos (by show (4#u32 : Std.U32).val < _; rw [hnv]; simp)] at hc3
    simp only [Bool.false_eq_true, ite_false] at hc3
    cases Result.ok_injective hc3
    have hl := Result.ok_injective hl
    simp only [Prod.mk.injEq] at hl
    obtain ⟨-, -, -, rfl, -, -⟩ := hl
    simp at h
  | Ok t2 =>
  obtain ⟨ht2, hle4, hk4, r4, hr4m, hr4o, hr4s, hr4k, hr4a⟩ := check_word_reloc (kk := 1#usize)
    (q := 4#u32) (sym := nm) (k := .AArch64AddLo12) (a := 0#i64) hb4 hfi4 (by simp [hf]) hcw2
  subst ht2
  try dsimp only at hc2
  obtain ⟨p2, hp2, hc2⟩ := (bind_eq_ok _ _ _).mp hc2
  obtain ⟨e2, he2, hc2⟩ := (bind_eq_ok _ _ _).mp hc2
  rw [if_pos rfl] at hc2
  obtain ⟨h2, hh2, hc2⟩ := (bind_eq_ok _ _ _).mp hc2
  cases Result.ok_injective hc2
  have vp2 := uadd_val hp2
  have ve2 := uadd_val he2
  have vh2 := uadd_val hh2
  have ep2 : p2 = 8#u32 := UScalar.eq_of_val_eq (by simp at vp2 ⊢; omega)
  have ee2 : e2 = 0#u32 := UScalar.eq_of_val_eq (by simp at ve2 ⊢; omega)
  have eh2 : h2 = 2#usize := UScalar.eq_of_val_eq (by simp at vh2 ⊢; omega)
  subst ep2 ee2 eh2
  -- the loop ends
  try dsimp only at hl
  rw [loop] at hl
  obtain ⟨c4, hc4, hl⟩ := (bind_eq_ok _ _ _).mp hl
  try dsimp only at hc4
  unfold encode.verify.a64.check_step_loop1.body at hc4
  rw [if_neg (by intro hh; have : (8#u32 : Std.U32).val < _ := hh; rw [hnv] at this; simp at this)]
    at hc4
  cases Result.ok_injective hc4
  have hl := Result.ok_injective hl
  simp only [Prod.mk.injEq] at hl
  obtain ⟨rfl, rfl, rfl, rfl, -, -⟩ := hl
  -- the words
  simp only [(by decide : (0#u32 : Std.U32).val = 0), (by decide : (4#u32 : Std.U32).val = 4),
    Nat.add_zero] at hle0 hk0 hle4 hk4 hr0o hr4o
  refine ⟨by omega, prefix_of_getElem? (by simp [le32]; omega) fun q hq => ?_,
    ⟨r0, hr0m, hr0o, hr0s, hr0k, by rw [hr0a]; simp⟩,
    ⟨r4, hr4m, hr4o, hr4s, hr4k, by rw [hr4a]; simp⟩⟩
  simp [le32] at hq
  rw [List.getElem?_drop]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  by_cases hq4 : q < 4
  · rw [List.getElem?_append_left (by simp [le32]; omega)]
    have := hk0 q hq4
    simpa using this
  · obtain ⟨j, rfl⟩ : ∃ j, q = j + 4 := ⟨q - 4, by omega⟩
    rw [List.getElem?_append_right (by simp [le32])]
    have := hk4 j (by omega)
    rw [show pc.val + (j + 4) = pc.val + 4 + j by omega, this]
    simp [le32]

/-! ## At the step address -/

/-- **`LeaSym` on AArch64 at the validator's step address.** The words there are
`adrp dst, #0; add dst, dst, #0`, with the page relocation to the symbol (`symRefName`, the name
`sym_ref_name` gives) at the `adrp` and the low-12 one at the `add`, both addend 0: once the
linker resolves them to `env.syms sym` (`TCB-LINK`), `a64_leaSym_block` gives the op. -/
theorem verify_encoded_layout_leaSym_a64 {prog : mach.PhysMachProgram}
    {out : encode.CompiledProgram} {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = .LinuxAArch64 ∨ out.target = .MacOSAArch64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    {fi : Std.Usize} {f : mach.PhysMachFunction} {ss : alloc.vec.Vec encode.verify.Step}
    (hf : prog.functions.val[fi.val]? = some f) (hss : wit.steps.val[fi.val]? = some ss)
    {j : Nat} {st : encode.verify.Step} {d : Std.U8} {sym : mach.SymRef} (hst : ss.val[j]? = some st)
    (hk : st.kind = encode.verify.STEP_OP) (hc : st.count = 1#u32)
    (hop : f.ops.val[st.first.val]? = some (.LeaSym d sym)) :
    ∃ w1 w2 : BitVec 32, CodeAt out.text.val (EncodeVerify.stepAddr addrs fi.val j) [w1, w2] ∧
      decodeA64 w1 = some (.adr true (d.bv.setWidth 5) 0 0) ∧
      decodeA64 w2 = some (.addSubImm false false false (d.bv.setWidth 5) (d.bv.setWidth 5) 0) ∧
      RelocAtA64Page out.relocs.val (EncodeVerify.stepAddr addrs fi.val j) (symRefName prog sym) ∧
      RelocAtA64Lo12 out.relocs.val (EncodeVerify.stepAddr addrs fi.val j + 4)
        (symRefName prog sym) := by
  obtain ⟨pc, pre, hsa, hpx, hpl⟩ := VerifyEnvKind0.layout_placed_a64 ht h hf hss hst
  rw [hsa]
  obtain ⟨ex, hpre, _, _, hex⟩ := VerifyEnvKind0.prepare_env_a64 hf hpx
    (by simpa [alloc.vec.Vec.deref] using hst)
  obtain ⟨w1, w2, nm, hnm, hbs, hd1, hd2, hfs, _⟩ := expect_a64_leaSym hk hc hop hex
  obtain ⟨w0, n, wo, hcb⟩ := hpl ex hpre
  obtain ⟨hle, hpfx, hpage, hlo⟩ := check_step_lea hbs hfs hcb
  rw [symRefName_eq hnm]
  exact ⟨w1.bv, w2.bv, codeAt_of_prefix hpfx (by omega), hd1, hd2, hpage, hlo⟩

end BeamcProofs.Sim.VerifyEnvSymA64
