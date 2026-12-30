/-
Workflow E, E4 (x86-64, narrow build): the runtime-call steps (`STEP_RT`, `CallRt`). The verifier's
`x86_rule_rt` lowers `CallRt sym` to `CallFunc (thunk sym)` (`thunk_calls::runtime_call`) and emits
it alone: `call rel32` whose field is the thunk's fixup, which `field_func` checks as the thunk's
`X86PcRel32` relocation.
-/
import BeamcProofs.Sim.MachToIsa.VerifyRetAddrX86

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyLocalX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err label_inside_one expect_loop0_len
  expect_loop1_nil expect_loop2_nil expect_loop3_nil expect_loop4_nil expect_loop5_nil
  expect_loop6_nil expect_loop7_nil expect_loop8_copy)
open BeamcProofs.Sim.VerifyEnvField (fieldPos check_bytes_fields)

set_option maxHeartbeats 800000 in
/-- `expect_x86` on a one-op step whose rule records one function fixup, `o ≤ 16` bytes into
what it appends: the expected bytes are the rule's, with one `Func` field at byte `o`. -/
theorem expect_x86_ruleAt {prog : mach.PhysMachProgram} {f : mach.PhysMachFunction}
    {s : encode.verify.Step} {sites sites' : encode.native.cold_copies.Sites}
    {relocs relocs' : alloc.vec.Vec encode.Relocation} {ex : encode.verify.Expect}
    {op : mach.MachOp}
    (hc : s.count = 1#u32)
    (hop : f.ops.val[s.first.val]? = some op) (hnl : ∀ l, op ≠ .Label l)
    {Q : List Std.U8 → Nat → Prop} {P : Std.U32 → Prop}
    (hrule : ∀ {em em' : encode.verify.X86Em} {sites0 sites1 : encode.native.cold_copies.Sites}
      {rel rel' : alloc.vec.Vec encode.Relocation}
      {r : core.result.Result Std.Usize BeamcCore.Opt.CompileError},
      em.st.saved_csr_mask = f.saved_csr_mask → em.st.func_fixups.val = [] →
      em.e.buf.val.length + 21 ≤ U32.max →
      encode.verify.x86_rule f s em sites0 rel false = ok (r, em', sites1, rel') →
      ∃ g, P g ∧ r = .Ok 1#usize ∧ em'.prim_fixups = em.prim_fixups ∧
        em'.table_fields = em.table_fields ∧ rel' = rel ∧ ∃ (p : Std.U32) (o : Nat),
        o ≤ 16 ∧ p.val = em.e.buf.val.length + o ∧
        em'.st.func_fixups.val = em.st.func_fixups.val ++ [⟨p, g⟩] ∧ em'.st.relocs = em.st.relocs ∧
        em'.st.sym_fixups = em.st.sym_fixups ∧ em'.st.fix_pos = em.st.fix_pos ∧
        em'.st.bad = em.st.bad ∧ ∃ bs, em'.e.buf.val = em.e.buf.val ++ bs ∧ Q bs o)
    (h : encode.verify.expect_x86 prog f s sites relocs false = ok (.Ok ex, sites', relocs')) :
    ∃ (g : Std.U32) (bs : List Std.U8) (r : Std.U32), P g ∧ ex.bytes.val = bs ∧
      ex.fields.val = [.Func r g] ∧ Q bs r.val := by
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
  obtain ⟨g, hPg, hr1, hpf, htf, hrel, p, o, ho, hp, hff, hrl, hsf, hfp, hbad, bs, hbuf, hblk⟩ :=
    hrule rfl rfl (show e1.buf.val.length + 21 ≤ U32.max by
      clear h hr
      have := hph; simp only [U32.max_eq]; omega) hr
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
  have hro : rr.val = o := by rw [vrr, hp, hbv]; omega
  refine ⟨g, bs, rr, hPg, ?_, by simpa [alloc.vec.Vec.new] using vfl1, by rw [hro]; exact hblk⟩
  show bytes1.val = bs
  rw [vby, hbuf]
  have hkv : (UScalar.cast .Usize (UScalar.cast .U32 (alloc.vec.Vec.len e1.buf))).val =
      e1.buf.val.length := by
    clear h; simp; scalar_tac
  simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, hkv]

/-- `expect_x86_ruleAt` with the fixup one byte in (a `call` / `jmp` `rel32`). -/
theorem expect_x86_rule1 {prog : mach.PhysMachProgram} {f : mach.PhysMachFunction}
    {s : encode.verify.Step} {sites sites' : encode.native.cold_copies.Sites}
    {relocs relocs' : alloc.vec.Vec encode.Relocation} {ex : encode.verify.Expect}
    {op : mach.MachOp}
    (hc : s.count = 1#u32)
    (hop : f.ops.val[s.first.val]? = some op) (hnl : ∀ l, op ≠ .Label l)
    {Q : List Std.U8 → Prop} {P : Std.U32 → Prop}
    (hrule : ∀ {em em' : encode.verify.X86Em} {sites0 sites1 : encode.native.cold_copies.Sites}
      {rel rel' : alloc.vec.Vec encode.Relocation}
      {r : core.result.Result Std.Usize BeamcCore.Opt.CompileError},
      em.st.saved_csr_mask = f.saved_csr_mask → em.st.func_fixups.val = [] →
      em.e.buf.val.length + 21 ≤ U32.max →
      encode.verify.x86_rule f s em sites0 rel false = ok (r, em', sites1, rel') →
      ∃ g, P g ∧ r = .Ok 1#usize ∧ em'.prim_fixups = em.prim_fixups ∧
        em'.table_fields = em.table_fields ∧ rel' = rel ∧ ∃ p : Std.U32,
        p.val = em.e.buf.val.length + 1 ∧
        em'.st.func_fixups.val = em.st.func_fixups.val ++ [⟨p, g⟩] ∧ em'.st.relocs = em.st.relocs ∧
        em'.st.sym_fixups = em.st.sym_fixups ∧ em'.st.fix_pos = em.st.fix_pos ∧
        em'.st.bad = em.st.bad ∧ ∃ bs, em'.e.buf.val = em.e.buf.val ++ bs ∧ Q bs)
    (h : encode.verify.expect_x86 prog f s sites relocs false = ok (.Ok ex, sites', relocs')) :
    ∃ (g : Std.U32) (bs : List Std.U8) (r : Std.U32), P g ∧ ex.bytes.val = bs ∧
      ex.fields.val = [.Func r g] ∧ r.val = 1 ∧ Q bs := by
  obtain ⟨g, bs, r, hP, hb, hf, hq, hr⟩ := expect_x86_ruleAt (Q := fun bs o => Q bs ∧ o = 1) hc hop hnl
    (fun hm hf0 hl hr => by
      obtain ⟨g, hP, h1, h2, h3, h4, p, hp, h5, h6, h7, h8, h9, bs, h10, hq⟩ := hrule hm hf0 hl hr
      exact ⟨g, hP, h1, h2, h3, h4, p, 1, by omega, hp, h5, h6, h7, h8, h9, bs, h10, hq, rfl⟩) h
  exact ⟨g, bs, r, hP, hb, hf, hr, hq⟩

/-- `x86_rule` on an `RT` step over `CallRt sym sp`: the lowering `CallFunc g sp` (`g` the thunk of
`sym`) emitted alone, `call32Bytes 0` with one function fixup one byte in. -/
theorem x86_rule_rt_func {f : mach.PhysMachFunction} {s : encode.verify.Step}
    {em em' : encode.verify.X86Em} {sites sites' : encode.native.cold_copies.Sites}
    {rel rel' : alloc.vec.Vec encode.Relocation} {r : core.result.Result Std.Usize BeamcCore.Opt.CompileError}
    {sym : mach.RtSym} {sp : Std.U32}
    (hrt : s.kind = encode.verify.STEP_RT) (hop : f.ops.val[s.first.val]? = some (.CallRt sym sp))
    (hl : em.e.buf.val.length + 5 ≤ U32.max) (hff : em.st.func_fixups.val.length + 1 ≤ U32.max)
    (hr : encode.verify.x86_rule f s em sites rel false = ok (r, em', sites', rel')) :
    ∃ g, encode.thunk_calls.runtime_call sym sp = ok (.CallFunc g sp) ∧ r = .Ok 1#usize ∧
      em'.prim_fixups = em.prim_fixups ∧ em'.table_fields = em.table_fields ∧ rel' = rel ∧
      ∃ p : Std.U32, p.val = em.e.buf.val.length + 1 ∧
        em'.st.func_fixups.val = em.st.func_fixups.val ++ [⟨p, g⟩] ∧ em'.st.relocs = em.st.relocs ∧
        em'.st.sym_fixups = em.st.sym_fixups ∧ em'.st.fix_pos = em.st.fix_pos ∧
        em'.st.bad = em.st.bad ∧ ∃ bs, em'.e.buf.val = em.e.buf.val ++ bs ∧ bs = call32Bytes 0 := by
  have hix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.MachOp) f.ops
      (UScalar.cast .Usize s.first) = ok (.CallRt sym sp) := vec_index_at f.ops _ _ (by simpa using hop)
  unfold encode.verify.x86_rule at hr
  rw [if_neg (by rw [hrt]; simp [encode.verify.STEP_RT, encode.verify.STEP_OP]),
    if_neg (by rw [hrt]; simp [encode.verify.STEP_RT, encode.verify.STEP_GROW_CALL]),
    if_neg (by rw [hrt]; simp [encode.verify.STEP_RT, encode.verify.STEP_SITES]),
    if_neg (by rw [hrt]; simp [encode.verify.STEP_RT, encode.verify.STEP_PRIM]),
    if_pos hrt] at hr
  unfold encode.verify.x86_rule_rt at hr
  simp only [lift, bind_ok, hix] at hr
  obtain ⟨mo, hmo, hr⟩ := (bind_eq_ok _ _ _).mp hr
  have hmo' := hmo
  unfold encode.thunk_calls.runtime_call encode.thunk_calls.thunk_call at hmo'
  obtain ⟨nt, -, hmo'⟩ := (bind_eq_ok _ _ _).mp hmo'
  obtain ⟨g, -, hmo'⟩ := (bind_eq_ok _ _ _).mp hmo'
  cases Result.ok_injective hmo'
  refine ⟨g, hmo, ?_⟩
  obtain ⟨e', pos, after, ff, sps, hem', hb, hpos, hffv, -, -⟩ :=
    x86_emit_callFunc em.e em.st (Array.to_slice (Array.make 1#usize [.CallFunc g sp]))
      0#usize 0#u32 g sp (by simp [Array.to_slice, Array.make]) hl hff
  rw [hem', bind_ok] at hr
  have hr' := Result.ok_injective hr
  simp only [Prod.mk.injEq] at hr'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hr'
  exact ⟨rfl, rfl, rfl, rfl, pos, hpos, hffv, rfl, rfl, rfl, rfl, _, hb, rfl⟩

/-- **`claim_reloc` with a zero field**: accepting, the four `.text` bytes at `pos` are zero
(`reloc_is` reads them with `rd32`). -/
theorem claim_reloc_zero {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk}
    {pos : Std.U32} {s1 : Str} {k : encode.RelocKind} {a : Std.I64}
    (h : encode.verify.claim_reloc prog out prims w pos s1 k a true = ok (.Ok (), w')) :
    ∀ q < 4, out.text.val[pos.val + q]? = some 0#u8 := by
  unfold encode.verify.claim_reloc at h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none =>
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  | some ri =>
  obtain ⟨r, hr, hoff⟩ := VerifyEnvSym.find_reloc_spec ho
  dsimp only at h
  obtain ⟨b, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  rename_i hb1t
  subst hb1t
  unfold encode.verify.reloc_is at hb1
  have hix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice encode.Relocation)
      out.relocs ri = ok r := vec_index_at _ _ _ hr
  rw [hix, bind_ok] at hb1
  obtain ⟨s2, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
  obtain ⟨ne, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
  split at hb1
  · simp at hb1
  split at hb1
  · simp at hb1
  obtain ⟨sk, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
  split at hb1
  swap
  · simp at hb1
  simp only [ite_true, lift, bind_ok] at hb1
  obtain ⟨o2, ho2, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
  obtain ⟨b2, hb2, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
  cases b2 with
  | true => simp at hb1
  | false =>
  have ho0 := opt_u32_ne_false hb2
  subst ho0
  obtain ⟨-, hbytes⟩ := VerifyEnvPrim.rd32_spec ho2
  intro q hq
  have hc : (UScalar.cast .Usize r.offset).val = pos.val := by
    rw [VerifyStepAddr.cast_usize_u32, hoff]
  have := hbytes q hq
  rw [hc] at this
  simp only [alloc.vec.Vec.deref, Slice.from_val] at this
  rw [this]
  have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl

/-- **An accepted thunk `Func` field is zero** (the linker writes the whole `rel32`). -/
theorem check_field_func_zero {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {pc p g : Std.U32}
    (h : encode.verify.check_field prog out prims w fi pc (.Func p g) = ok (.Ok (), w'))
    {S : String} (hS : abi_names.native_thunk.thunk_symbol g = ok (some S)) :
    ∀ q < 4, out.text.val[pc.val + p.val + q]? = some 0#u8 := by
  unfold encode.verify.check_field encode.verify.field_func at h
  simp only [bind_ok] at h
  obtain ⟨q, hq, h⟩ := (bind_eq_ok _ _ _).mp h
  have vq := uadd_val hq
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hS] at ho
  cases Result.ok_injective ho
  simp only [bind_ok] at h
  obtain ⟨s1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  intro x hx
  rw [← vq]
  exact claim_reloc_zero h x hx

/-- **A runtime call at its step** (`X86RtCallAt`, x86-64, narrow build, `RT` step): `CallRt sym`
lowers to `CallFunc g` (`g` the thunk of `sym`); the bytes at `encAddr k` are `call32Bytes 0`
outside the `rel32` field, the next op is 5 bytes on, and the field is the thunk's `X86PcRel32`
relocation (or, were `g` no thunk, a `rel32` reaching its text offset). -/
theorem site_rt {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit) (htext : out.text.val.length ≤ U32.max)
    (hkind : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (sym : mach.RtSym) (sp : Std.U32),
      prog.functions.val[i]? = some f →
      wit.steps.val[i]? = some v → v.val[j]? = some st →
      f.ops.val[st.first.val]? = some (.CallRt sym sp) → st.kind = encode.verify.STEP_RT) :
    ∀ i, i < prog.functions.val.length → ∀ k sym sp,
      (BeamcProofs.Sim.fnOps prog i)[k]? = some (.CallRt sym sp) →
      ∃ g, encode.thunk_calls.runtime_call sym sp = ok (.CallFunc g sp) ∧
        let op : mach.MachOp := .CallFunc g sp
        ∃ e' : Em, e'.buf.val = funcSiteBytes op ∧
        encAddr out addrs i k + e'.buf.val.length ≤ out.text.val.length ∧
        (∀ q < e'.buf.val.length, ¬ (1 ≤ q ∧ q < 5) →
          out.text.val[encAddr out addrs i k + q]? = e'.buf.val[q]?) ∧
        encAddr out addrs i (k + 1) = encAddr out addrs i k + e'.buf.val.length ∧
        (∀ S, abi_names.native_thunk.thunk_symbol (funcSiteCallee op) = ok (some S) →
          RelocAtX86 out.relocs.val (encAddr out addrs i k + 1) S ∧
            ∀ q < 4, out.text.val[encAddr out addrs i k + 1 + q]? = some 0#u8) ∧
        (abi_names.native_thunk.thunk_symbol (funcSiteCallee op) = ok none →
          ∃ d : BitVec 32, X86BytesAt out.text.val (encAddr out addrs i k + 1) (le32 d) ∧
            x86Target (encAddr out addrs i k + 1) 4 d =
              some (siteFuncAddr out (funcSiteCallee op).val)) := by
  obtain ⟨pre, Ws, Cs, H⟩ := layout_ops ht h hw
  intro i hi k sym sp hop
  obtain ⟨fi, rfl⟩ := fn_usize hi
  have hf : prog.functions.val[fi.val]? = some prog.functions.val[fi.val] :=
    List.getElem?_eq_getElem hi
  rw [fnOps_of hf] at hop
  set f := prog.functions.val[fi.val] with hfdef
  have hk : k < f.ops.val.length := (List.getElem?_eq_some_iff.mp hop).1
  obtain ⟨-, henc, hops⟩ := H fi _ hf
  obtain ⟨v, st, pf, e, len, hv, hst, hfirst, hc, -, hprep, hej, hl, hcb, -⟩ := hops k _ hop
  rw [ht] at hprep
  obtain ⟨o, s0, r0, s0', r0', ho, hstep⟩ := prep_step hf hprep hv hst
  rw [hej, Option.some.injEq] at ho
  subst ho
  have hop' : f.ops.val[st.first.val]? = some (.CallRt sym sp) := by rw [hfirst]; exact hop
  have hout := hw.out_none _ v k st hv hst
  have hkd := hkind _ _ v k st sym sp hf hv hst hop'
  have hnb : encode.verify.op_is_branch (.CallRt sym sp) = ok false := by
    simp [encode.verify.op_is_branch]
  obtain ⟨ex, sites1, rfl, hex⟩ := prepare_step_gen hop' hnb
    (by rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_FIRST])
    (by rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_NEXT]) hstep
  obtain ⟨g, bs, r, hrc, hbs, hfs, hr1, rfl⟩ := expect_x86_rule1
    (P := fun g => encode.thunk_calls.runtime_call sym sp = ok (.CallFunc g sp))
    (Q := (· = call32Bytes 0)) hc hop' (by intro l he; cases he) (fun _ hff0 hl0 hr => by
      obtain ⟨g, hg, rest⟩ := x86_rule_rt_func hkd hop' (by omega) (by rw [hff0]; simp [U32.max_eq]) hr
      exact ⟨g, hg, rest⟩) hex
  refine ⟨g, hrc, ?_⟩
  set op : mach.MachOp := .CallFunc g sp with hopdef
  have hp : FuncSite op := trivial
  have hbs0 : funcSiteBytes op = call32Bytes 0 := rfl
  rw [← hbs0] at hbs
  obtain ⟨w0, w1, hcb'⟩ := hcb ex rfl
  have hb5 := funcSiteBytes_length hp
  have hbl : ex.bytes.val.length ≤ U32.max := by rw [hbs, hb5]; simp [U32.max_eq]
  obtain ⟨hle, hout', hfld⟩ := check_bytes_fields (by rw [hfs]; simp) hbl hcb'
  have hn := check_bytes_n_fields (by rw [hfs]; simp) hcb'
  have hnv : len.val = ex.bytes.val.length := by
    rw [hn]; simp; scalar_tac
  have hcal : funcSiteCallee op = g := by rw [hopdef]; rfl
  obtain ⟨w2, w3, hcf⟩ := hfld (.Func r (funcSiteCallee op)) (by rw [hfs, hcal]; simp)
  obtain ⟨q, hq, hth, hnth⟩ := check_field_func hcf
  obtain ⟨e', st', p, h1, h2, -, -, -, -, -, -⟩ := emit_funcSite ⟨alloc.vec.Vec.new _⟩
    (x86StMask (((prog.functions.val[fi.val]?).map (·.saved_csr_mask)).getD 0#u8))
    (oneOp op) 0#usize 0#u32 (oneOp_get _) hp (by simp [alloc.vec.Vec.new, U32.max_eq])
    (by simp [x86StMask, x86OpsState0, alloc.vec.Vec.new, U32.max_eq])
  have hb : e'.buf.val = funcSiteBytes op := by rw [h2]; simp [alloc.vec.Vec.new]
  have hA : encAddr out addrs fi.val k = (Cs fi.val k).cur.val := henc k (by omega)
  have hqv : q.val = encAddr out addrs fi.val k + 1 := by rw [hq, hr1, hA]
  refine ⟨e', hb, ?_, fun x hx hx1 => ?_, ?_, fun S hS => ?_, fun hN => ?_⟩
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
    refine ⟨⟨rl, hrm, by rw [hoff, hqv], hsym, hkk, by rw [ha]; first | rfl | simp | decide⟩,
      fun x hx => ?_⟩
    have hz := check_field_func_zero hcf hS x hx
    rw [← hq, hqv] at hz
    exact hz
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

/-! ## The runtime thunks' symbols -/

theorem rt_u32_add (x y : Std.U32) : x + y = UScalar.add x y := rfl
theorem rt_u32_sub (x y : Std.U32) : x - y = UScalar.sub x y := rfl

/-- The first reserved native-thunk function id: `u32::MAX - (|ALL| - 1)`. -/
theorem thunk_first_func_id : abi_names.native_thunk.NativeThunk.FIRST_FUNC_ID = ok 4294967271#u32 := by
  unfold abi_names.native_thunk.NativeThunk.FIRST_FUNC_ID
  have h25 : (UScalar.cast .U32 (Slice.len abi_names.native_thunk.NativeThunk.ALL) : Std.U32) = 25#u32 := by
    apply UScalar.eq_of_val_eq
    simp [UScalar.cast_val_eq, abi_names.native_thunk.NativeThunk.ALL, Array.to_slice, Slice.len]
  simp only [lift, h25, bind_ok]
  simp [rt_u32_sub, UScalar.sub, core.num.U32.MAX, U32.rMax]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- **Every runtime call's thunk has a symbol**: `runtime_call` lowers `CallRt s` to a call of
`NativeThunk::from_rt s`'s reserved id, which `thunk_symbol` names. -/
theorem rt_thunk_some (s : mach.RtSym) (sp : Std.U32) {g sp' : Std.U32}
    (h : encode.thunk_calls.runtime_call s sp = ok (.CallFunc g sp')) :
    ∃ S, abi_names.native_thunk.thunk_symbol g = ok (some S) := by
  unfold encode.thunk_calls.runtime_call encode.thunk_calls.thunk_call
    abi_names.native_thunk.NativeThunk.func_id at h
  rw [thunk_first_func_id] at h
  unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol
  rw [thunk_first_func_id]
  cases s <;>
  simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.from_rt,
    read_discriminant, abi_names.native_thunk.NativeThunk.read_discriminant, rt_u32_add, UScalar.add, UScalar.tryMk,
    UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption, lift, IScalar.hcast_val_eq] at h <;>
  obtain ⟨rfl, rfl⟩ := h <;>
  simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub, UScalar.tryMk,
    UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption] <;>
  simp [alloc.string.String.Insts.CoreConvertFromShared0Str.from]

/-- **`X86RtCallAt`** (E4, x86-64, narrow build): a `CallRt s` op on an `RT` step is
`call rel32` with a zero field at `encAddr`, the field carries an `X86PcRel32` relocation to the
symbol of `s`'s thunk, and the next op is 5 bytes on. -/
theorem layout_rtCall {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit)
    (hkind : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (sym : mach.RtSym) (sp : Std.U32),
      prog.functions.val[i]? = some f →
      wit.steps.val[i]? = some v → v.val[j]? = some st →
      f.ops.val[st.first.val]? = some (.CallRt sym sp) → st.kind = encode.verify.STEP_RT) :
    ∀ i, i < prog.functions.val.length → ∀ k sym sp,
      (BeamcProofs.Sim.fnOps prog i)[k]? = some (.CallRt sym sp) →
      ∃ g S, encode.thunk_calls.runtime_call sym sp = ok (.CallFunc g sp) ∧
        abi_names.native_thunk.thunk_symbol g = ok (some S) ∧
        X86BytesAt out.text.val (encAddr out addrs i k) (call32Bytes 0) ∧
        RelocAtX86 out.relocs.val (encAddr out addrs i k + 1) S ∧
        encAddr out addrs i (k + 1) = encAddr out addrs i k + 5 := by
  have htext := layout_text_len h
  intro i hi k sym sp hop
  obtain ⟨g, hrc, e', hb, hlen, hget, hnx, hth, -⟩ := site_rt ht h hw htext hkind i hi k sym sp hop
  obtain ⟨S, hS⟩ := rt_thunk_some sym sp hrc
  obtain ⟨hrel, hz⟩ := hth S hS
  have hb' : e'.buf.val = call32Bytes 0 := hb
  have hb5 : (call32Bytes 0).length = 5 := by simp [call32Bytes, le32]
  rw [hb'] at hlen hget hnx
  refine ⟨g, S, hrc, hS, x86BytesAt_of_prefix (VerifyEnvPrim.prefix_of_getElem? ?_ fun x hx => ?_)
    (by omega), hrel, by rw [hnx, hb5]⟩
  · simp only [List.length_drop]; omega
  · rw [List.getElem?_drop]
    by_cases hx1 : 1 ≤ x ∧ x < 5
    · have hzx := hz (x - 1) (by omega)
      rw [show encAddr out addrs i k + 1 + (x - 1) = encAddr out addrs i k + x by omega] at hzx
      rw [hzx]
      have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    · exact hget x hx hx1

end BeamcProofs.Sim.VerifyLocalX86
