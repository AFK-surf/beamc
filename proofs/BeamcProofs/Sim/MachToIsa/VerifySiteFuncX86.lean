/-
Workflow E, E3-In (x86-64): the site clause for the direct calls and tail jumps (`CallFunc`,
`TailJmpFunc`): the bytes at `encAddr` are the op's `emit_op` bytes outside the `rel32` field, and
the field resolves as `field_func` checked: a native thunk's `X86PcRel32` relocation, or a `rel32`
that reaches the callee's text offset.
-/
import BeamcProofs.Sim.MachToIsa.VerifySiteCallX86
import BeamcProofs.Sim.MachToIsa.VerifyKindX86

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyLocalX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err label_inside_one expect_loop0_len
  expect_loop1_nil expect_loop2_nil expect_loop3_nil expect_loop4_nil expect_loop5_nil
  expect_loop6_nil expect_loop7_nil expect_loop8_copy)
open BeamcProofs.Sim.VerifyEnvField (fieldPos check_bytes_fields)

/-- `expect_x86`'s function-fixup loop on one fixup: one `Func` field. -/
theorem expect_loop1_one {base q g : Std.U32} {v : alloc.vec.Vec encode.FuncFixup}
    (hv : v.val = [⟨q, g⟩]) (hq : base.val ≤ q.val)
    {fields fl : alloc.vec.Vec encode.verify.Field}
    (h : encode.verify.expect_x86_loop1 0#usize base v fields = ok fl) :
    ∃ r : Std.U32, fl.val = fields.val ++ [.Func r g] ∧ r.val = q.val - base.val := by
  have hmax := usize_max_ge
  have hix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice encode.FuncFixup)
      v 0#usize = ok ⟨q, g⟩ := vec_index_at v _ _ (by simp [hv])
  have hlt : (0#usize : Std.Usize) < alloc.vec.Vec.len v := by
    show (0#usize : Std.Usize).val < v.val.length; simp [hv]
  unfold encode.verify.expect_x86_loop1 at h
  rw [loop] at h
  obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [encode.verify.expect_x86_loop1.body, hlt, ite_true, hix, bind_ok] at hc
  obtain ⟨r, hr, hc⟩ := (bind_eq_ok _ _ _).mp hc
  obtain ⟨fields2, hf2, hc⟩ := (bind_eq_ok _ _ _).mp hc
  obtain ⟨k1, hk1, hc⟩ := (bind_eq_ok _ _ _).mp hc
  have vk1 := uadd_val hk1
  cases Result.ok_injective hc
  dsimp only at h
  rw [loop] at h
  have hge : ¬ (k1 < alloc.vec.Vec.len v) := by
    intro hh; have : k1.val < v.val.length := hh; simp [hv] at this vk1; omega
  simp only [encode.verify.expect_x86_loop1.body, hge, ite_false, bind_ok] at h
  cases Result.ok_injective h
  have vr : r.val = q.val - base.val := by
    have := UScalar.sub_equiv q base; rw [hr] at this; simp at this; omega
  refine ⟨r, ?_, vr⟩
  unfold alloc.vec.Vec.push at hf2
  dsimp only at hf2
  split at hf2
  · cases Result.ok_injective hf2; simp [alloc.vec.Vec.from_val]
  · simp at hf2

/-- `x86_rule` on a kind-0 step whose `emit_op` appends `bs` with `Q bs` and records one function
fixup, one byte into the step. -/
theorem x86_rule_emit_func {f : mach.PhysMachFunction} {s : encode.verify.Step}
    {em em' : encode.verify.X86Em} {sites sites' : encode.native.cold_copies.Sites}
    {rel rel' : alloc.vec.Vec encode.Relocation} {r : core.result.Result Std.Usize BeamcCore.Opt.CompileError}
    (hk : s.kind = encode.verify.STEP_OP) {Q : List Std.U8 → Prop} {g : Std.U32}
    (hemit : ∃ e' bs st' p, encode.x86_64.emit_op em.e em.st (alloc.vec.Vec.deref f.ops)
      (UScalar.cast .Usize s.first) 0#u32 = ok (1#usize, e', st') ∧
      e'.buf.val = em.e.buf.val ++ bs ∧ Q bs ∧
      p.val = em.e.buf.val.length + 1 ∧ st'.func_fixups.val = em.st.func_fixups.val ++ [⟨p, g⟩] ∧
      st'.relocs = em.st.relocs ∧
      st'.sym_fixups = em.st.sym_fixups ∧ st'.fix_pos = em.st.fix_pos ∧ st'.bad = em.st.bad)
    (hr : encode.verify.x86_rule f s em sites rel false = ok (r, em', sites', rel')) :
    r = .Ok 1#usize ∧ em'.prim_fixups = em.prim_fixups ∧ em'.table_fields = em.table_fields ∧
      rel' = rel ∧ ∃ p : Std.U32, p.val = em.e.buf.val.length + 1 ∧
      em'.st.func_fixups.val = em.st.func_fixups.val ++ [⟨p, g⟩] ∧ em'.st.relocs = em.st.relocs ∧
      em'.st.sym_fixups = em.st.sym_fixups ∧ em'.st.fix_pos = em.st.fix_pos ∧
      em'.st.bad = em.st.bad ∧ ∃ bs, em'.e.buf.val = em.e.buf.val ++ bs ∧ Q bs := by
  obtain ⟨e', bs, st', p, hem, hb, hq, hp, h1, h2, h3, h4, h5⟩ := hemit
  obtain ⟨hr1, hst, he, hpf, htf, hrel⟩ := VerifyEnvSym.x86_rule_emit_st hk hem hr
  rw [hst, he]
  exact ⟨hr1, hpf, htf, hrel, p, hp, h1, h2, h3, h4, h5, bs, hb, hq⟩

set_option maxHeartbeats 800000 in
/-- `expect_x86` on a one-op step whose `emit_op` records one function fixup, one byte in (a
`call` / `jmp` `rel32`): the expected bytes are the op's, with one `Func` field at byte 1. -/
theorem expect_x86_func {prog : mach.PhysMachProgram} {f : mach.PhysMachFunction}
    {s : encode.verify.Step} {sites sites' : encode.native.cold_copies.Sites}
    {relocs relocs' : alloc.vec.Vec encode.Relocation} {ex : encode.verify.Expect}
    {op : mach.MachOp}
    (hk : s.kind = encode.verify.STEP_OP) (hc : s.count = 1#u32)
    (hop : f.ops.val[s.first.val]? = some op) (hnl : ∀ l, op ≠ .Label l)
    {Q : List Std.U8 → Prop} {g : Std.U32}
    (hemit : ∀ (e : encode.x86_64.X86Emitter) (st : encode.x86_64.OpsState),
      st.saved_csr_mask = f.saved_csr_mask → st.func_fixups.val = [] →
      e.buf.val.length + 21 ≤ U32.max → ∃ e' bs st' p,
        encode.x86_64.emit_op e st (alloc.vec.Vec.deref f.ops) (UScalar.cast .Usize s.first) 0#u32 =
          ok (1#usize, e', st') ∧ e'.buf.val = e.buf.val ++ bs ∧ Q bs ∧
        p.val = e.buf.val.length + 1 ∧ st'.func_fixups.val = st.func_fixups.val ++ [⟨p, g⟩] ∧
        st'.relocs = st.relocs ∧
        st'.sym_fixups = st.sym_fixups ∧ st'.fix_pos = st.fix_pos ∧ st'.bad = st.bad)
    (h : encode.verify.expect_x86 prog f s sites relocs false = ok (.Ok ex, sites', relocs')) :
    ∃ (bs : List Std.U8) (r : Std.U32), ex.bytes.val = bs ∧ ex.fields.val = [.Func r g] ∧ r.val = 1 ∧ Q bs := by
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
  have hbv : (UScalar.cast .U32 (alloc.vec.Vec.len e1.buf)).val = e1.buf.val.length := by
    clear h; simp; scalar_tac
  -- not a label, not a table
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [label_only_nonLabel (by simpa [alloc.vec.Vec.deref] using hop) hnl] at hb
  cases Result.ok_injective hb
  rw [if_neg (by simp)] at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨scr1, hscr1, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective (hscr1 : ok (alloc.vec.Vec.new encode.Relocation) = ok scr1)
  -- the rule is `emit_op`
  obtain ⟨⟨r, em, sites1, scr2⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hr1, hpf, htf, hrel, p, hp, hff, hrl, hsf, hfp, hbad, bs, hbuf, hblk⟩ :=
    x86_rule_emit_func hk (hemit _ _ rfl rfl (show e1.buf.val.length + 21 ≤ U32.max by
      clear h hr
      have := hph; simp only [U32.max_eq]; omega)) hr
  subst hr1 hrel
  dsimp only at hp hff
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
  obtain ⟨rr, vfl1, vrr⟩ := expect_loop1_one (by rw [hff]; rfl) (by rw [hp, hbv]; omega) hfl1
  obtain ⟨⟨fl2, ok1⟩, hfl2, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [expect_loop2_nil _ _ _ (by rw [hrl]; rfl)] at hfl2
  have e2 := Result.ok_injective hfl2
  simp only [Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  simp only [↓reduceIte] at h
  obtain ⟨fl3, hfl3, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [expect_loop3_nil _ _ (by rw [hsf]; rfl)] at hfl3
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
  rcases r1 with v | e
  rotate_left
  · branch_err e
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
  refine ⟨bs, rr, ?_, by simpa [alloc.vec.Vec.new] using vfl1, by rw [vrr, hp, hbv]; omega, hblk⟩
  show bytes1.val = bs
  rw [vby, hbuf]
  have hkv : (UScalar.cast .Usize (UScalar.cast .U32 (alloc.vec.Vec.len e1.buf))).val =
      e1.buf.val.length := by
    clear h; simp; scalar_tac
  simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, hkv]

/-! ## `field_func` -/

open BeamcCore.LowerRt in
theorem opt_u32_ne_false {o : Option Std.U32} {x : Std.U32}
    (h : core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU32) o (some x) = ok false) :
    o = some x := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  have hbt : b = true := by cases b <;> simp_all
  subst hbt
  cases o with
  | none =>
    simp only [core.option.Option.Insts.CoreCmpPartialEqOption,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq] at hb
    have := Result.ok_injective hb
    revert this
    first | decide | simp [read_discriminant] | rfl
  | some y =>
    simp only [core.option.Option.Insts.CoreCmpPartialEqOption,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq] at hb
    simp [core.cmp.PartialEqU32, liftFun2] at hb
    rw [hb]

/-- **An accepted `Func` field** (x86-64): at `q = at + pos`, a native thunk's fixup is its
`X86PcRel32` relocation (addend −4); any other fixup's `rel32` reaches the callee's text offset. -/
theorem check_field_func {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {pc p g : Std.U32}
    (h : encode.verify.check_field prog out prims w fi pc (.Func p g) = ok (.Ok (), w')) :
    ∃ q : Std.U32, q.val = pc.val + p.val ∧
      (∀ S, abi_names.native_thunk.thunk_symbol g = ok (some S) →
        ∃ r ∈ out.relocs.val, r.offset.val = q.val ∧ r.symbol = S ∧
          r.kind = .X86PcRel32 ∧ r.addend = (-4)#i64) ∧
      (abi_names.native_thunk.thunk_symbol g = ok none →
        ∃ cf, out.funcs.val[g.val]? = some cf ∧
          encode.verify.x86_target (alloc.vec.Vec.deref out.text) q = ok (some cf.text_offset)) := by
  unfold encode.verify.check_field encode.verify.field_func at h
  simp only [bind_ok] at h
  obtain ⟨q, hq, h⟩ := (bind_eq_ok _ _ _).mp h
  have vq := uadd_val hq
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  refine ⟨q, vq, fun S hS => ?_, fun hN => ?_⟩
  · rw [hS] at ho
    cases Result.ok_injective ho
    simp only [bind_ok] at h
    obtain ⟨s1, hs1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨r, hrm, hoff, hsym, hk, ha⟩ := VerifyEnvSym.claim_reloc_spec h
    exact ⟨r, hrm, by rw [hoff], VerifyEnvSym.utf8Bytes_inj (by rw [hsym, VerifyEnvSym.as_str_val hs1]),
      hk, ha⟩
  · rw [hN] at ho
    cases Result.ok_injective ho
    obtain ⟨⟨th, nm⟩, hth, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨s0, -, hth⟩ := (bind_eq_ok _ _ _).mp hth
    have e := Result.ok_injective hth
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simp only [lift, bind_ok] at h
    split at h
    · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
    rename_i hlt
    obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b with
    | true => simp only [ite_true] at h; obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
    | false =>
      have ho1' := opt_u32_ne_false hb
      subst ho1'
      obtain ⟨hl, rfl⟩ := vidx_ok _ _ _ hcf
      refine ⟨_, ?_, ho1⟩
      rw [← List.getElem?_eq_getElem hl]
      congr 1
      exact (VerifyStepAddr.cast_usize_u32 g).symm

/-! ## `CallFunc` / `TailJmpFunc` -/

/-- Function `g`'s text offset in the image (K2's `x86FuncAddr`). -/
def siteFuncAddr (out : encode.CompiledProgram) (g : Nat) : Nat :=
  ((out.funcs.val[g]?).map (fun cf => cf.text_offset.val)).getD 0

/-- The direct calls and tail jumps: one `rel32` function fixup. -/
def FuncSite : mach.MachOp → Prop
  | .CallFunc _ _ | .TailJmpFunc _ => True
  | _ => False

/-- The callee of a direct call or tail jump. -/
def funcSiteCallee : mach.MachOp → Std.U32
  | .CallFunc g _ => g
  | .TailJmpFunc g => g
  | _ => 0#u32

/-- The bytes `emit_op` appends for a direct call or tail jump (`rel32` zero). -/
def funcSiteBytes : mach.MachOp → List Std.U8
  | .CallFunc _ _ => call32Bytes 0
  | .TailJmpFunc _ => jmp32Bytes 0
  | _ => []

theorem funcSiteBytes_length {op : mach.MachOp} (hp : FuncSite op) : (funcSiteBytes op).length = 5 := by
  cases op <;> first | exact hp.elim | simp [funcSiteBytes, call32Bytes, jmp32Bytes, le32]

theorem emit_funcSite (e : Em) (st : encode.x86_64.OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb : Std.U32) {op : mach.MachOp} (hop : ops.val[i.val]? = some op)
    (hp : FuncSite op) (h : e.buf.val.length + 5 ≤ U32.max)
    (hf : st.func_fixups.val.length + 1 ≤ U32.max) :
    ∃ (e' : Em) (st' : encode.x86_64.OpsState) (p : Std.U32), encode.x86_64.emit_op e st ops i pb = ok (1#usize, e', st') ∧
      e'.buf.val = e.buf.val ++ funcSiteBytes op ∧ p.val = e.buf.val.length + 1 ∧
      st'.func_fixups.val = st.func_fixups.val ++ [⟨p, funcSiteCallee op⟩] ∧
      st'.relocs = st.relocs ∧ st'.sym_fixups = st.sym_fixups ∧ st'.fix_pos = st.fix_pos ∧
      st'.bad = st.bad := by
  cases op with
  | CallFunc g sp =>
    obtain ⟨e', pos, after, ff, sps, h1, h2, hpos, hff, -, -⟩ :=
      x86_emit_callFunc e st ops i pb g sp hop h hf
    exact ⟨e', _, pos, h1, h2, hpos, hff, rfl, rfl, rfl, rfl⟩
  | TailJmpFunc g =>
    obtain ⟨e', pos, ff, h1, h2, hpos, hff⟩ := x86_emit_tailJmpFunc e st ops i pb g hop h hf
    exact ⟨e', _, pos, h1, h2, hpos, hff, rfl, rfl, rfl, rfl⟩
  | _ => exact hp.elim

/-- **A direct call or tail jump at its step** (x86-64, narrow build): the bytes at `encAddr k`
are `emit_op`'s for the op alone from an empty emitter under the function's saved-CSR mask outside
the `rel32` field (bytes 1–4), the next op follows them, and the field resolves as `field_func`
checked: a native thunk is an `X86PcRel32` relocation to the thunk's symbol at `encAddr k + 1`,
any other callee's `rel32` reaches its text offset. -/
theorem site_func {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit) (htext : out.text.val.length ≤ U32.max)
    (hkind : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (op : mach.MachOp),
      prog.functions.val[i]? = some f →
      wit.steps.val[i]? = some v → v.val[j]? = some st →
      f.ops.val[st.first.val]? = some op → FuncSite op → st.kind = encode.verify.STEP_OP) :
    ∀ i, i < prog.functions.val.length → ∀ k op,
      (BeamcProofs.Sim.fnOps prog i)[k]? = some op → FuncSite op →
      ∃ e' st', encode.x86_64.emit_op ⟨alloc.vec.Vec.new _⟩
          (x86StMask (((prog.functions.val[i]?).map (·.saved_csr_mask)).getD 0#u8))
          (oneOp op) 0#usize 0#u32 = ok (1#usize, e', st') ∧
        e'.buf.val = funcSiteBytes op ∧
        encAddr out addrs i k + e'.buf.val.length ≤ out.text.val.length ∧
        (∀ q < e'.buf.val.length, ¬ (1 ≤ q ∧ q < 5) →
          out.text.val[encAddr out addrs i k + q]? = e'.buf.val[q]?) ∧
        encAddr out addrs i (k + 1) = encAddr out addrs i k + e'.buf.val.length ∧
        (∀ S, abi_names.native_thunk.thunk_symbol (funcSiteCallee op) = ok (some S) →
          RelocAtX86 out.relocs.val (encAddr out addrs i k + 1) S) ∧
        (abi_names.native_thunk.thunk_symbol (funcSiteCallee op) = ok none →
          ∃ d : BitVec 32, X86BytesAt out.text.val (encAddr out addrs i k + 1) (le32 d) ∧
            x86Target (encAddr out addrs i k + 1) 4 d =
              some (siteFuncAddr out (funcSiteCallee op).val)) ∧
        ∃ (fi : Std.Usize) (pf : encode.verify.PreparedFunc) (ex : encode.verify.Expect), fi.val = i ∧
          encode.verify.prepare_function prog wit out.target fi = ok (.Ok pf) ∧
          pf.x86.val[k]? = some (some ex) ∧ ex.bytes.val = e'.buf.val ∧ (∀ fl ∈ ex.fields.val, ∃ x ∈ st'.func_fixups.val, x.pos.val = (VerifyEnvField.fieldPos fl).val) ∧
          ∃ r : Std.U32, r.val = 1 ∧ ex.fields.val = [.Func r (funcSiteCallee op)] := by
  obtain ⟨pre, Ws, Cs, H⟩ := layout_ops ht h hw
  intro i hi k op hop hp
  obtain ⟨fi, rfl⟩ := fn_usize hi
  have hf : prog.functions.val[fi.val]? = some prog.functions.val[fi.val] :=
    List.getElem?_eq_getElem hi
  rw [fnOps_of hf] at hop
  set f := prog.functions.val[fi.val] with hfdef
  have hk : k < f.ops.val.length := (List.getElem?_eq_some_iff.mp hop).1
  obtain ⟨-, henc, hops⟩ := H fi _ hf
  obtain ⟨v, st, pf, e, len, hv, hst, hfirst, hc, -, hprep, hej, hl, hcb, -⟩ := hops k _ hop
  have hprep0 := hprep
  rw [ht] at hprep
  obtain ⟨o, s0, r0, s0', r0', ho, hstep⟩ := prep_step hf hprep hv hst
  rw [hej, Option.some.injEq] at ho
  subst ho
  have hop' : f.ops.val[st.first.val]? = some op := by rw [hfirst]; exact hop
  have hout := hw.out_none _ v k st hv hst
  have hkd := hkind _ _ v k st op hf hv hst hop' hp
  have hnb : encode.verify.op_is_branch op = ok false := by
    cases op <;> first | exact hp.elim | simp [encode.verify.op_is_branch]
  have hnl : ∀ l, op ≠ .Label l := by intro l he; subst he; exact hp
  obtain ⟨ex, sites1, rfl, hex⟩ := prepare_step_gen hop' hnb
    (by rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_FIRST])
    (by rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_NEXT]) hstep
  obtain ⟨bs, r, hbs, hfs, hr1, rfl⟩ := expect_x86_func (g := funcSiteCallee op)
    (Q := (· = funcSiteBytes op)) hkd hc hop' hnl (fun e0 st0 _ hff0 hl0 => by
      obtain ⟨e', st', p, h1, h2, hp1, hff, hrl, hsf, hfp, hbad⟩ := emit_funcSite e0 st0
        (alloc.vec.Vec.deref f.ops) (UScalar.cast .Usize st.first) 0#u32
        (by simpa [alloc.vec.Vec.deref] using hop') hp (by omega)
        (by rw [hff0]; simp [U32.max_eq])
      exact ⟨e', _, st', p, h1, h2, rfl, hp1, hff, hrl, hsf, hfp, hbad⟩) hex
  obtain ⟨w0, w1, hcb'⟩ := hcb ex rfl
  have hb5 := funcSiteBytes_length hp
  have hbl : ex.bytes.val.length ≤ U32.max := by rw [hbs, hb5]; simp [U32.max_eq]
  obtain ⟨hle, hout', hfld⟩ := check_bytes_fields (by rw [hfs]; simp) hbl hcb'
  have hn := check_bytes_n_fields (by rw [hfs]; simp) hcb'
  have hnv : len.val = ex.bytes.val.length := by
    rw [hn]; simp; scalar_tac
  obtain ⟨w2, w3, hcf⟩ := hfld (.Func r (funcSiteCallee op)) (by rw [hfs]; simp)
  obtain ⟨q, hq, hth, hnth⟩ := check_field_func hcf
  obtain ⟨e', st', p, h1, h2, hp1, hff, -, -, -, -⟩ := emit_funcSite ⟨alloc.vec.Vec.new _⟩
    (x86StMask (((prog.functions.val[fi.val]?).map (·.saved_csr_mask)).getD 0#u8))
    (oneOp op) 0#usize 0#u32 (oneOp_get _) hp (by simp [alloc.vec.Vec.new, U32.max_eq])
    (by simp [x86StMask, x86OpsState0, alloc.vec.Vec.new, U32.max_eq])
  have hb : e'.buf.val = funcSiteBytes op := by rw [h2]; simp [alloc.vec.Vec.new]
  have hA : encAddr out addrs fi.val k = (Cs fi.val k).cur.val := henc k (by omega)
  have hqv : q.val = encAddr out addrs fi.val k + 1 := by rw [hq, hr1, hA]
  refine ⟨e', st', h1, hb, ?_, fun x hx hx1 => ?_, ?_, fun S hS => ?_, fun hN => ?_,
    fi, pf, ex, rfl, hprep0, hej, by rw [hbs, hb], fun fl hfl => ?_,
    r, by first | exact hr1 | simp [hr1] | omega, hfs⟩
  · rw [hb, hA, ← hbs]; exact hle
  · rw [hb, hA, ← hbs]
    rw [hb] at hx
    refine hout' x (by rw [hbs]; exact hx) (fun fl hfl => ?_)
    rw [hfs] at hfl
    simp only [List.mem_singleton] at hfl
    subst hfl
    simp only [fieldPos, hr1]
    omega
  · rw [hb, henc (k + 1) (by omega), hA, hl, hnv, hbs]
  · obtain ⟨rl, hrm, hoff, hsym, hkk, ha⟩ := hth S hS
    exact ⟨rl, hrm, by rw [hoff, hqv], hsym, hkk, by rw [ha]; first | rfl | simp | decide⟩
  · obtain ⟨cf, hcfg, htg⟩ := hnth hN
    obtain ⟨d, hle4, hbyt, htv⟩ := VerifyBranchLayoutX86.x86_target_val
      (by simpa [alloc.vec.Vec.deref] using htext) htg
    simp only [alloc.vec.Vec.deref, Slice.from_val] at hle4 hbyt
    refine ⟨d.bv, x86BytesAt_of_prefix (VerifyEnvPrim.prefix_of_getElem? ?_ fun x hx => ?_)
      (by omega), ?_⟩
    · simp [le32]; omega
    · rw [List.getElem?_drop, ← hqv]
      exact hbyt x (by simpa [le32] using hx)
    · unfold x86Target
      have hx : siteFuncAddr out (funcSiteCallee op).val = cf.text_offset.val := by
        simp [siteFuncAddr, hcfg]
      rw [hx, ← hqv]
      have h0 : (0 : Int) ≤ (q.val : Int) + (4 : Nat) + d.bv.toInt := by
        have := htv; push_cast; omega
      simp only [h0, ite_true, Option.some.injEq]
      push_cast
      omega
  · rw [hfs] at hfl
    simp only [List.mem_singleton] at hfl
    subst hfl
    refine ⟨⟨p, funcSiteCallee op⟩, by rw [hff]; simp [x86StMask, x86OpsState0, alloc.vec.Vec.new], ?_⟩
    simp only [VerifyEnvField.fieldPos]
    rw [hr1]; simpa [alloc.vec.Vec.new] using hp1

end BeamcProofs.Sim.VerifyLocalX86
