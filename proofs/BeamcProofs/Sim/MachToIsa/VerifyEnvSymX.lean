/-
`ENCODE-ENV-XSYM` (Front B): x86-64 `LeaSym` of an x-entry at the validator's step addresses.
`emit_op` writes `lea dst, [rip + 0]` and a symbol fixup for the displacement; `expect_x86` turns it
into a `Sym` field, and `check_bytes`'s `field_sym` requires the displacement to name the
function's x-entry (`CompiledFunc::xentry`, non-zero), with no relocation on it. `field_sym`
rejects `XRet` (lowering never materializes `beamc_xret`), so a non-literal `LeaSym` the
validator accepts is an x-entry.
-/
import BeamcProofs.Sim.MachToIsa.VerifyLocalEnvX86
import BeamcProofs.Sim.MachToIsa.VerifySiteFuncX86
import BeamcProofs.Top.NativeEncodedIn

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyEnvSymX

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err label_inside_one expect_loop0_len
  expect_loop1_nil expect_loop2_nil expect_loop4_nil expect_loop5_nil
  expect_loop6_nil expect_loop7_nil expect_loop8_copy)
open BeamcProofs.Sim.VerifyEnvKind0 (label_only_env step_sps_env)
open BeamcProofs.Sim.VerifyEnvField (fieldPos check_bytes_fields)
open BeamcProofs.Sim.VerifyEnvPrim (rd32_spec prefix_of_getElem?)
open BeamcProofs.Sim.VerifyEnvSym (lea_rip_pos x86_rule_emit_st)

/-- The `LeaSym` arm of `emit_op` on a non-literal symbol: `lea dst, [rip + 0]` and one symbol
fixup for the displacement field. -/
theorem x86_emit_leaSym_x (e : Em) (st : encode.x86_64.OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb : Std.U32) (d : Std.U8) (sym : mach.SymRef) (hx : ∀ n, sym ≠ .Literal n)
    (hop : ops.val[i.val]? = some (.LeaSym d sym)) (h : e.buf.val.length + 7 ≤ U32.max)
    (hr : st.sym_fixups.val.length + 1 ≤ U32.max) :
    ∃ (e' : Em) (st' : encode.x86_64.OpsState) (p : Std.U32),
      encode.x86_64.emit_op e st ops i pb = ok (1#usize, e', st') ∧
      e'.buf.val = e.buf.val ++ leaRipBytes d 0 ∧ p.val = e.buf.val.length + 3 ∧
      st'.sym_fixups.val = st.sym_fixups.val ++ [(p, sym)] ∧ st'.relocs = st.relocs ∧
      st'.func_fixups = st.func_fixups ∧ st'.fix_pos = st.fix_pos ∧ st'.bad = st.bad := by
  obtain ⟨p, e', he, hb, hp⟩ := lea_rip_pos e d (by omega)
  have hpc : (UScalar.cast .U32 p).val = p.val := by
    have : p.val ≤ U32.max := by omega
    simp; scalar_tac
  refine ⟨e', { st with sym_fixups := alloc.vec.Vec.from (st.sym_fixups.val ++
      [(UScalar.cast .U32 p, sym)]) (vec_len_ok _ (by simpa using hr)) },
    UScalar.cast .U32 p, ?_, hb, by rw [hpc, hp], by simp [alloc.vec.Vec.from_val], rfl, rfl, rfl, rfl⟩
  unfold encode.x86_64.emit_op
  rw [slice_index_ok' ops i _ hop, bind_ok]
  cases sym with
  | Literal n => exact absurd rfl (hx n)
  | XEntry g =>
    simp only [he, bind_ok, lift, push_ok _ _ hr]
    rfl
  | XRet =>
    simp only [he, bind_ok, lift, push_ok _ _ hr]
    rfl

/-- `x86_rule` on a kind-0 non-literal `LeaSym`. -/
theorem x86_rule_leaX {f : mach.PhysMachFunction} {s : encode.verify.Step}
    {em em' : encode.verify.X86Em} {sites sites' : encode.native.cold_copies.Sites}
    {rel rel' : alloc.vec.Vec encode.Relocation} {r : core.result.Result Std.Usize BeamcCore.Opt.CompileError}
    {d : Std.U8} {sym : mach.SymRef} (hx : ∀ n, sym ≠ .Literal n)
    (hk : s.kind = encode.verify.STEP_OP)
    (hop : f.ops.val[s.first.val]? = some (.LeaSym d sym))
    (hl : em.e.buf.val.length + 7 ≤ U32.max) (hrl : em.st.sym_fixups.val.length + 1 ≤ U32.max)
    (hr : encode.verify.x86_rule f s em sites rel false = ok (r, em', sites', rel')) :
    r = .Ok 1#usize ∧ em'.e.buf.val = em.e.buf.val ++ leaRipBytes d 0 ∧
      ∃ p : Std.U32, p.val = em.e.buf.val.length + 3 ∧
        em'.st.sym_fixups.val = em.st.sym_fixups.val ++ [(p, sym)] ∧
        em'.st.func_fixups = em.st.func_fixups ∧ em'.st.relocs = em.st.relocs ∧
        em'.st.fix_pos = em.st.fix_pos ∧ em'.st.bad = em.st.bad ∧
        em'.prim_fixups = em.prim_fixups ∧ em'.table_fields = em.table_fields ∧ rel' = rel := by
  have hop' : (alloc.vec.Vec.deref f.ops).val[(UScalar.cast .Usize s.first).val]? =
      some (.LeaSym d sym) := by
    simpa [alloc.vec.Vec.deref] using hop
  obtain ⟨e', st', q, hem, hbuf, hq, hsf, hrel, hff, hfp, hbad⟩ := x86_emit_leaSym_x em.e em.st
    (alloc.vec.Vec.deref f.ops) (UScalar.cast .Usize s.first) 0#u32 d sym hx hop' hl hrl
  obtain ⟨hr1, hst, he, hpf, htf, hrel'⟩ := x86_rule_emit_st hk hem hr
  rw [hst, he]
  exact ⟨hr1, hbuf, q, hq, hsf, hff, hrel, hfp, hbad, hpf, htf, hrel'⟩

/-- `expect_x86`'s symbol-fixup loop on one fixup: one `Sym` field. -/
theorem expect_loop3_one {base q : Std.U32} {sym : mach.SymRef}
    {v : alloc.vec.Vec (Std.U32 × mach.SymRef)} (hv : v.val = [(q, sym)]) (hq : base.val ≤ q.val)
    {fields fl : alloc.vec.Vec encode.verify.Field}
    (h : encode.verify.expect_x86_loop3 0#usize base v fields = ok fl) :
    ∃ r : Std.U32, fl.val = fields.val ++ [.Sym r sym] ∧ r.val = q.val - base.val := by
  have hmax := usize_max_ge
  have hix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 × mach.SymRef))
      v 0#usize = ok (q, sym) := vec_index_at v _ _ (by simp [hv])
  have hlt : (0#usize : Std.Usize) < alloc.vec.Vec.len v := by
    show (0#usize : Std.Usize).val < v.val.length; simp [hv]
  unfold encode.verify.expect_x86_loop3 at h
  rw [loop] at h
  obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [encode.verify.expect_x86_loop3.body, hlt, ite_true, hix, bind_ok] at hc
  obtain ⟨r, hr, hc⟩ := (bind_eq_ok _ _ _).mp hc
  obtain ⟨fields1, hf1, hc⟩ := (bind_eq_ok _ _ _).mp hc
  obtain ⟨k1, hk1, hc⟩ := (bind_eq_ok _ _ _).mp hc
  have vk1 := uadd_val hk1
  cases Result.ok_injective hc
  dsimp only at h
  rw [loop] at h
  have hge : ¬ (k1 < alloc.vec.Vec.len v) := by
    intro hh; have : k1.val < v.val.length := hh; simp [hv] at this vk1; omega
  simp only [encode.verify.expect_x86_loop3.body, hge, ite_false, bind_ok] at h
  cases Result.ok_injective h
  have vr : r.val = q.val - base.val := by
    have := UScalar.sub_equiv q base; rw [hr] at this; simp at this; omega
  refine ⟨r, ?_, vr⟩
  unfold alloc.vec.Vec.push at hf1
  dsimp only at hf1
  split at hf1
  · cases Result.ok_injective hf1; simp [alloc.vec.Vec.from_val]
  · simp at hf1

set_option maxHeartbeats 800000 in
/-- **`expect_x86` on a non-literal `LeaSym` step** (no stack shift): `leaRipBytes dst 0` with one
`Sym` field at byte 3. -/
theorem expect_x86_leaX {prog : mach.PhysMachProgram} {f : mach.PhysMachFunction}
    {s : encode.verify.Step} {sites sites' : encode.native.cold_copies.Sites}
    {relocs relocs' : alloc.vec.Vec encode.Relocation} {ex : encode.verify.Expect}
    {d : Std.U8} {sym : mach.SymRef} (hx : ∀ n, sym ≠ .Literal n)
    (hk : s.kind = encode.verify.STEP_OP) (hc : s.count = 1#u32)
    (hop : f.ops.val[s.first.val]? = some (.LeaSym d sym))
    (h : encode.verify.expect_x86 prog f s sites relocs false = ok (.Ok ex, sites', relocs')) :
    ∃ r : Std.U32, ex.bytes.val = leaRipBytes d 0 ∧ ex.fields.val = [.Sym r sym] ∧
      r.val = 3 ∧ ex.sps.val = [] := by
  have hmax := usize_max_ge
  have hE : EnvEffectOp (.LeaSym d sym) := trivial
  have hcnt : UScalar.cast .Usize s.count = 1#usize := UScalar.eq_of_val_eq (by rw [hc]; simp)
  have hop' : (alloc.vec.Vec.deref f.ops).val[(UScalar.cast .Usize s.first).val]? =
      some (.LeaSym d sym) := by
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
  -- the rule is `emit_op`
  obtain ⟨⟨r, em, sites1, scr2⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hr1, hbuf, q, hq, hsf, hff, hrel, hfp, hbad, hpf, htf, hrel'⟩ := x86_rule_leaX hx hk hop
    (show e1.buf.val.length + 7 ≤ U32.max by clear h hr; simp only [U32.max_eq]; omega)
    (by simp [alloc.vec.Vec.new, U32.max_eq]) hr
  subst hr1 hrel'
  dsimp only at hbuf hq hrel hff hsf hfp hbad hpf htf
  branch_ok 1#usize
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [if_neg (by simp)] at h
  rw [if_neg (by rw [hbad]; simp)] at h
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [label_inside_one _ _ _ (by simp)] at hb1
  cases Result.ok_injective hb1
  rw [if_neg (by simp)] at h
  -- one field
  obtain ⟨fl1, hfl1, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [expect_loop1_nil _ _ (by rw [hff]; rfl)] at hfl1
  cases Result.ok_injective hfl1
  obtain ⟨⟨fl2, ok1⟩, hfl2, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [expect_loop2_nil _ _ _ (by rw [hrel]; rfl)] at hfl2
  have e2 := Result.ok_injective hfl2
  simp only [Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  simp only [↓reduceIte] at h
  obtain ⟨fl3, hfl3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rr, vfl2, vrr⟩ := expect_loop3_one (by rw [hsf]; rfl) (by rw [hq, hbv]; omega) hfl3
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
  rw [show alloc.vec.Vec.is_empty em.st.fix_pos = ok true by rw [hfp]; rfl] at hb3
  cases Result.ok_injective hb3
  rw [if_pos rfl] at h
  have e3 := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e3
  obtain ⟨rfl, _, _⟩ := e3
  refine ⟨rr, ?_, by simpa [alloc.vec.Vec.new] using vfl2, by rw [vrr, hq, hbv]; omega, hv⟩
  show bytes1.val = _
  rw [vby, hbuf]
  have hkv : (UScalar.cast .Usize (UScalar.cast .U32 (alloc.vec.Vec.len e1.buf))).val =
      e1.buf.val.length := by
    clear h; simp; scalar_tac
  simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, hkv]


/-- **`check_field` on a `Sym` field**: the symbol is an x-entry `g` of a compiled function whose
`xentry` is non-zero, and the `rel32` at `pc + pos` targets it. -/
theorem check_field_sym {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {pc p : Std.U32} {sym : mach.SymRef}
    (h : encode.verify.check_field prog out prims w fi pc (.Sym p sym) = ok (.Ok (), w')) :
    ∃ (g : Std.U32) (cf : encode.CompiledFunc) (q : Std.U32), sym = .XEntry g ∧
      out.funcs.val[g.val]? = some cf ∧ cf.xentry.val ≠ 0 ∧ q.val = pc.val + p.val ∧
      encode.verify.x86_target (alloc.vec.Vec.deref out.text) q = ok (some cf.xentry) := by
  unfold encode.verify.check_field encode.verify.field_sym at h
  simp only [bind_ok] at h
  obtain ⟨q, hq, h⟩ := (bind_eq_ok _ _ _).mp h
  have vq := uadd_val hq
  cases sym with
  | Literal n =>
    simp only [bind_ok] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  | XRet =>
    simp only [bind_ok] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  | XEntry g =>
    simp only [bind_ok, lift] at h
    obtain ⟨⟨out1, t⟩, ht, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i1, hi1, ht⟩ := (bind_eq_ok _ _ _).mp ht
    cases Result.ok_injective ht
    try dsimp only at h
    have hg : (UScalar.cast .Usize g).val = g.val := by simp
    split at hi1
    · rename_i hlt
      have hlt' : g.val < out.funcs.val.length := by
        have : (UScalar.cast .Usize g).val < (alloc.vec.Vec.len out.funcs).val := hlt
        simpa [hg] using this
      have hcf : out.funcs.val[g.val]? = some out.funcs.val[g.val] := List.getElem?_eq_getElem hlt'
      rw [vec_index_at _ _ _ (by rw [hg]; exact hcf), bind_ok] at hi1
      split at hi1
      · rename_i hne
        cases Result.ok_injective hi1
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        split at h
        · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
        · obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
          cases b
          · have ho' := VerifyLocalX86.opt_u32_ne_false hb
            subst ho'
            refine ⟨g, out.funcs.val[g.val], q, rfl, hcf, ?_, vq, ho⟩
            intro h0
            have h00 : out.funcs.val[g.val].xentry = 0#u32 := UScalar.eq_of_val_eq (by simpa using h0)
            simp [h00] at hne
          · simp only [↓reduceIte] at h
            obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
      · cases Result.ok_injective hi1
        simp only [Aeneas.Std.uncurry_apply_pair] at h; rw [if_pos trivial] at h
        obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
    · cases Result.ok_injective hi1
      simp only [Aeneas.Std.uncurry_apply_pair] at h; rw [if_pos trivial] at h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h

/-- **A non-literal `LeaSym` on x86-64 at the validator's step address**: an x-entry `g`; the
bytes there are `lea dst, [rip + disp]` and `disp` targets `g`'s `xentry`. -/
theorem verify_encoded_layout_leaX {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    {fi : Std.Usize} {f : mach.PhysMachFunction} {ss : alloc.vec.Vec encode.verify.Step}
    (hf : prog.functions.val[fi.val]? = some f) (hss : wit.steps.val[fi.val]? = some ss)
    {j : Nat} {st : encode.verify.Step} {d : Std.U8} {sym : mach.SymRef} (hst : ss.val[j]? = some st)
    (hk : st.kind = encode.verify.STEP_OP) (hc : st.count = 1#u32)
    (hout1 : st.out ≠ encode.verify.OUT_CALL_FIRST) (hout2 : st.out ≠ encode.verify.OUT_CALL_NEXT)
    (hx : ∀ n, sym ≠ .Literal n) (hop : f.ops.val[st.first.val]? = some (.LeaSym d sym)) :
    ∃ (disp : BitVec 32) (g : Std.U32) (cf : encode.CompiledFunc), sym = .XEntry g ∧
      out.funcs.val[g.val]? = some cf ∧
      X86BytesAt out.text.val (EncodeVerify.stepAddr addrs fi.val j) (leaRipBytes d disp) ∧
      x86Target (EncodeVerify.stepAddr addrs fi.val j) 7 disp = some cf.xentry.val := by
  obtain ⟨pc, pre, hsa, hpx, hpl⟩ := VerifyEnvKind0.layout_placed_x86 ht h hf hss hst
  rw [hsa]
  obtain ⟨ex, hpre, _, _, _, _, hex⟩ := VerifyEnvKind0.prepare_env (op := .LeaSym d sym)
    hf hpx (by simpa [alloc.vec.Vec.deref] using hst) hop trivial hout1 hout2
  obtain ⟨r, hbs, hfs, hr3, _⟩ := expect_x86_leaX hx hk hc hop hex
  obtain ⟨w0, n', w1, hcb⟩ := hpl ex hpre
  obtain ⟨hle, hout, hfld⟩ := check_bytes_fields (by rw [hfs]; simp)
    (by rw [hbs, leaRipBytes_length]; simp only [U32.max_eq]; omega) hcb
  obtain ⟨w2, w3, hcf⟩ := hfld (.Sym r sym) (by rw [hfs]; simp)
  obtain ⟨g, cf, q, rfl, hcf', -, hq, htg⟩ := check_field_sym hcf
  obtain ⟨dd, hq4, hbytes, htv⟩ :=
    VerifyBranchLayoutX86.x86_target_val (text := alloc.vec.Vec.deref out.text)
      (by simpa [alloc.vec.Vec.deref] using VerifyLocalX86.layout_text_len h) htg
  rw [hbs, leaRipBytes_length] at hle
  refine ⟨dd.bv, g, cf, rfl, hcf', x86BytesAt_of_prefix (prefix_of_getElem? ?_ fun q' hq' => ?_)
    (by omega), ?_⟩
  · simp only [List.length_drop, leaRipBytes_length]; omega
  · rw [leaRipBytes_length] at hq'
    by_cases hq1 : q' < 3
    · rw [List.getElem?_drop]
      have := hout q' (by rw [hbs, leaRipBytes_length]; omega)
        (by rw [hfs]; simp [fieldPos]; omega)
      rw [this, hbs]
      simp only [leaRipBytes]
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
    · obtain ⟨k, rfl⟩ : ∃ k, q' = k + 3 := ⟨q' - 3, by omega⟩
      have hk4 : k < 4 := by omega
      rw [List.getElem?_drop, show pc.val + (k + 3) = q.val + k by omega,
        show out.text.val[q.val + k]? = (le32 dd.bv)[k]? by
          simpa [alloc.vec.Vec.deref] using hbytes k hk4]
      simp only [leaRipBytes]
      rw [List.getElem?_append_right (by simp)]
      simp
  · unfold x86Target
    have e : ((pc.val : Nat) : Int) + ((7 : Nat) : Int) + dd.bv.toInt = (cf.xentry.val : Int) := by
      have := htv; push_cast at this ⊢; omega
    rw [e]
    simp

end BeamcProofs.Sim.VerifyEnvSymX

namespace BeamcProofs.Sim.VerifyLocalX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyCursorX86

/-- **`LeaSym` of an x-entry in the env layout** (x86-64, narrow build): `lea dst, [rip + disp]`
at `encAddr k`, `disp` targeting the x-entry (`x86XSymAddr`), the next op 7 bytes on. -/
theorem local_env_leaX {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit)
    (hkind : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (op : mach.MachOp), prog.functions.val[i]? = some f →
      wit.steps.val[i]? = some v → v.val[j]? = some st → f.ops.val[st.first.val]? = some op →
      (∀ d l, op ≠ .PrimDesc d l) → EnvEffectOp op → st.kind = encode.verify.STEP_OP) :
    ∀ i, i < prog.functions.val.length → ∀ k d x,
      (BeamcProofs.Sim.fnOps prog i)[k]? = some (.LeaSym d x) → (∀ n, x ≠ .Literal n) →
      ∃ disp, X86BytesAt out.text.val (encAddr out addrs i k) (leaRipBytes d disp) ∧
        x86Target (encAddr out addrs i k) 7 disp = some (x86XSymAddr out x) ∧
        encAddr out addrs i (k + 1) = encAddr out addrs i k + 7 := by
  obtain ⟨pre, Ws, Cs, H⟩ := layout_ops ht h hw
  intro i hi k d x hop hx
  obtain ⟨fi, rfl⟩ := fn_usize hi
  have hf : prog.functions.val[fi.val]? = some prog.functions.val[fi.val] :=
    List.getElem?_eq_getElem hi
  rw [fnOps_of hf] at hop
  have hk : k < (prog.functions.val[fi.val]).ops.val.length := (List.getElem?_eq_some_iff.mp hop).1
  obtain ⟨-, henc, hops⟩ := H fi _ hf
  obtain ⟨v, st, pf, e, len, hv, hst, hfirst, hc, -, hprep, hej, hl, hcb, -⟩ := hops k _ hop
  have hkv : k < v.val.length := (List.getElem?_eq_some_iff.mp hst).1
  rw [ht] at hprep
  obtain ⟨o, s0, r0, s0', r0', ho, hstep⟩ := prep_step hf hprep hv hst
  rw [hej, Option.some.injEq] at ho
  subst ho
  have hop' : (prog.functions.val[fi.val]).ops.val[st.first.val]? = some (.LeaSym d x) := by
    rw [hfirst]; exact hop
  have hout := hw.out_none _ v k st hv hst
  have hout1 : st.out ≠ encode.verify.OUT_CALL_FIRST := by
    rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_FIRST]
  have hout2 : st.out ≠ encode.verify.OUT_CALL_NEXT := by
    rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_NEXT]
  have hkd := hkind _ _ v k st _ hf hv hst hop' (fun _ _ he => by cases he) trivial
  obtain ⟨disp, g, cf, rfl, hcf, hbytes, htgt⟩ :=
    VerifyEnvSymX.verify_encoded_layout_leaX ht h hf hv hst hkd hc hout1 hout2 hx hop'
  obtain ⟨ex, sites1, rfl, hex⟩ := VerifyEnvKind0.prepare_step_env hop' trivial hout1 hout2 hstep
  obtain ⟨r, hbs, hfs, -, -⟩ := VerifyEnvSymX.expect_x86_leaX hx hkd hc hop' hex
  obtain ⟨w0, w1, hcb'⟩ := hcb ex rfl
  have hn := check_bytes_n_fields (by rw [hfs]; simp) hcb'
  have hlen7 : len.val = 7 := by
    rw [hn, cast_len_small _ (by rw [hbs, leaRipBytes_length]; omega), hbs, leaRipBytes_length]
  have hxs : x86XSymAddr out (.XEntry g) = cf.xentry.val := by
    simp [x86XSymAddr, hcf]
  rw [encAddr_eq_stepAddr h hv hkv, hxs]
  refine ⟨disp, hbytes, htgt, ?_⟩
  rw [henc (k + 1) (by omega), ← encAddr_eq_stepAddr h hv hkv, henc k (by omega), hl, hlen7]

end BeamcProofs.Sim.VerifyLocalX86
