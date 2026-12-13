/-
Workflow E, E5 (first part): kind-0 steps of the env-reading data ops without fields (`DivRem`,
`FloatNeg`). When `verify_encoded_layout` accepts, such a step's bytes at `stepAddr step_addrs i j`
are the ones `emit_op` appends, and they implement the op under the target configuration the
block lemma reads from `MState.env` (`env.div`, `env.fneg`).
-/
import BeamcProofs.Sim.MachToIsa.VerifyStepAddr
import BeamcProofs.Sim.MachToIsa.X86BlockDivRem
import BeamcProofs.Sim.MachToIsa.X86BlockFloatNeg
import BeamcProofs.Sim.MachToIsa.A64BlockSym
import BeamcProofs.Sim.MachToIsa.A64BlockFloatNeg

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyEnvKind0

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err label_inside_one expect_loop0_len
  expect_loop1_nil expect_loop2_nil expect_loop3_nil expect_loop4_nil expect_loop5_nil
  expect_loop6_nil expect_loop7_nil expect_loop8_copy check_bytes_plain prepare_loop_all
  prepare_function_x86)
open BeamcProofs.Sim.VerifyStepAddr

/-! ## x86-64 -/

theorem label_only_env {s : encode.verify.Step} {ops : Slice mach.MachOp} {op : mach.MachOp}
    (hop : ops.val[s.first.val]? = some op) (hE : EnvEffectOp op) :
    encode.verify.label_only s ops = ok false := by
  have hix : Slice.index_usize ops (UScalar.cast .Usize s.first) = ok op :=
    slice_index_ok' ops _ op (by simpa using hop)
  unfold encode.verify.label_only
  simp only [lift, bind_ok]
  split_ifs <;> first
    | rfl
    | (simp only [hix, bind_ok]; cases op <;> simp_all [EnvEffectOp])

theorem op_safepoint_env {op : mach.MachOp} (hE : EnvEffectOp op) :
    encode.verify.op_safepoint op = ok core.num.U32.MAX := by
  cases op <;> simp_all [EnvEffectOp, encode.verify.op_safepoint]

theorem step_sps_env {ops : Slice mach.MachOp} {first c : Std.Usize} {op : mach.MachOp}
    (len : Std.U32) (b : Bool) (hc : c.val = 1) (hop : ops.val[first.val]? = some op)
    (hE : EnvEffectOp op) :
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
    op_safepoint_env hE, bne_self_eq_false, Bool.false_eq_true, ite_false, hk1]
  rw [loop]
  simp only [encode.verify.step_sps_loop.body, hge, ite_false, bind_ok]
  have h1 : ¬ (alloc.vec.Vec.len (alloc.vec.Vec.new (Std.U32 × Std.U32)) > 1#usize) := by
    intro h; have : (1#usize : Std.Usize).val < (alloc.vec.Vec.len (alloc.vec.Vec.new (Std.U32 × Std.U32))).val := h
    simp at this
  have h2 : ¬ (alloc.vec.Vec.len (alloc.vec.Vec.new (Std.U32 × Std.U32)) = 1#usize) := by
    intro h; have := congrArg UScalar.val h; simp at this
  simp only [h1, h2, ite_false]

/-- `x86_rule` on a kind-0 step whose `emit_op` appends `bs` with `Q bs`. -/
theorem x86_rule_emit {f : mach.PhysMachFunction} {s : encode.verify.Step}
    {em em' : encode.verify.X86Em} {sites sites' : encode.native.cold_copies.Sites}
    {rel rel' : alloc.vec.Vec encode.Relocation} {r : core.result.Result Std.Usize BeamcCore.Opt.CompileError}
    (hk : s.kind = encode.verify.STEP_OP)
    {Q : List Std.U8 → Prop}
    (hemit : ∃ e' bs, encode.x86_64.emit_op em.e em.st (alloc.vec.Vec.deref f.ops)
      (UScalar.cast .Usize s.first) 0#u32 = ok (1#usize, e', em.st) ∧
      e'.buf.val = em.e.buf.val ++ bs ∧ Q bs)
    (hr : encode.verify.x86_rule f s em sites rel false = ok (r, em', sites', rel')) :
    r = .Ok 1#usize ∧ em'.st = em.st ∧ em'.prim_fixups = em.prim_fixups ∧
      em'.table_fields = em.table_fields ∧ rel' = rel ∧
      ∃ bs, em'.e.buf.val = em.e.buf.val ++ bs ∧ Q bs := by
  obtain ⟨e', bs, run, buf, blk⟩ := hemit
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

set_option maxHeartbeats 800000 in
/-- **`expect_x86` on a kind-0 effect step** (no stack shift): the expectation is the bytes
`emit_op` appends for the op, a block of it, with no field and no safepoint. -/
theorem expect_x86_emit {prog : mach.PhysMachProgram} {f : mach.PhysMachFunction}
    {s : encode.verify.Step} {sites sites' : encode.native.cold_copies.Sites}
    {relocs relocs' : alloc.vec.Vec encode.Relocation} {ex : encode.verify.Expect}
    {op : mach.MachOp}
    (hk : s.kind = encode.verify.STEP_OP) (hc : s.count = 1#u32)
    (hop : f.ops.val[s.first.val]? = some op) (hE : EnvEffectOp op) {Q : List Std.U8 → Prop}
    (hemit : ∀ (e : encode.x86_64.X86Emitter) (st : encode.x86_64.OpsState),
      e.buf.val.length + 21 ≤ U32.max → ∃ e' bs,
        encode.x86_64.emit_op e st (alloc.vec.Vec.deref f.ops) (UScalar.cast .Usize s.first) 0#u32 =
          ok (1#usize, e', st) ∧ e'.buf.val = e.buf.val ++ bs ∧ Q bs)
    (h : encode.verify.expect_x86 prog f s sites relocs false = ok (.Ok ex, sites', relocs')) :
    ∃ bs, ex.bytes.val = bs ∧ ex.fields.val = [] ∧ ex.sps.val = [] ∧ Q bs := by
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
  rw [label_only_env (by simpa [alloc.vec.Vec.deref] using hop) hE] at hb
  cases Result.ok_injective hb
  rw [if_neg (by simp)] at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨scr1, hscr1, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective (hscr1 : ok (alloc.vec.Vec.new encode.Relocation) = ok scr1)
  -- the rule is `emit_op`
  obtain ⟨⟨r, em, sites1, scr2⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hr1, hst, hpf, htf, hrel, bs, hbuf, hblk⟩ := x86_rule_emit hk (hemit _ _
    (show e1.buf.val.length + 21 ≤ U32.max by
      clear h hr
      have := hph; simp only [U32.max_eq]; omega)) hr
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
  refine ⟨bs, ?_, rfl, hv, hblk⟩
  show bytes1.val = bs
  rw [vby, hbuf]
  have hkv : (UScalar.cast .Usize (UScalar.cast .U32 (alloc.vec.Vec.len e1.buf))).val =
      e1.buf.val.length := by
    clear h; simp; scalar_tac
  simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, hkv]

theorem op_is_branch_env {op : mach.MachOp} (hE : EnvEffectOp op) :
    encode.verify.op_is_branch op = ok false := by
  cases op <;> simp_all [EnvEffectOp, encode.verify.op_is_branch]

/-- `prepare_x86_step` on a kind-0 effect step outside a call stub gives the expectation
`expect_x86` computes without the stack shift. -/
theorem prepare_step_env {prog : mach.PhysMachProgram} {prims : encode.prim_table.PrimTable}
    {f : mach.PhysMachFunction} {s : encode.verify.Step}
    {sites sites' : encode.native.cold_copies.Sites} {relocs relocs' : alloc.vec.Vec encode.Relocation}
    {o : Option encode.verify.Expect} {op : mach.MachOp}
    (hk : s.kind = encode.verify.STEP_OP) (hop : f.ops.val[s.first.val]? = some op)
    (hE : EnvEffectOp op) (hout1 : s.out ≠ encode.verify.OUT_CALL_FIRST)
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
  simp only [hix, bind_ok, op_is_branch_env hE, Bool.and_false, Bool.false_eq_true,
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

/-- `prepare_x86` gives a kind-0 env step outside a call stub its `expect_x86` expectation. -/
theorem prepare_env {prog : mach.PhysMachProgram} {prims : encode.prim_table.PrimTable}
    {fi : Std.Usize} {f : mach.PhysMachFunction} {steps : Slice encode.verify.Step}
    {pre : alloc.vec.Vec (Option encode.verify.Expect)}
    (hf : prog.functions.val[fi.val]? = some f)
    (hp : encode.verify.prepare_x86 prog prims fi steps = ok (.Ok pre))
    {j : Nat} {st : encode.verify.Step} {op : mach.MachOp} (hst : steps.val[j]? = some st)
    (hk : st.kind = encode.verify.STEP_OP) (hop : f.ops.val[st.first.val]? = some op)
    (hE : EnvEffectOp op)
    (hout1 : st.out ≠ encode.verify.OUT_CALL_FIRST) (hout2 : st.out ≠ encode.verify.OUT_CALL_NEXT) :
    ∃ ex, (alloc.vec.Vec.deref pre).val[j]? = some (some ex) ∧ ∃ sites1 sites' relocs relocs',
      encode.verify.expect_x86 prog f st sites1 relocs false = ok (.Ok ex, sites', relocs') := by
  have hfx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.PhysMachFunction)
      prog.functions fi = ok f := vec_index_at _ _ _ hf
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
  obtain ⟨ex, sites3, rfl, hex⟩ := prepare_step_env hk hop hE hout1 hout2 hstep
  exact ⟨ex, by simpa [alloc.vec.Vec.deref] using hpre, _, _, _, _, hex⟩

open VerifyX86 in
/-- **Where `verify_encoded_layout` placed a step (x86-64)**: the address `stepAddr step_addrs fi j`
and the function's prepared expectations, with the walk's comparison at that address. -/
theorem layout_placed_x86 {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    {fi : Std.Usize} {f : mach.PhysMachFunction} {ss : alloc.vec.Vec encode.verify.Step}
    (hf : prog.functions.val[fi.val]? = some f) (hss : wit.steps.val[fi.val]? = some ss)
    {j : Nat} {st : encode.verify.Step} (hst : ss.val[j]? = some st) :
    ∃ (pc : Std.U32) (pre : alloc.vec.Vec (Option encode.verify.Expect)),
      EncodeVerify.stepAddr addrs fi.val j = pc.val ∧
      encode.verify.prepare_x86 prog wit.prims fi (alloc.vec.Vec.deref ss) = ok (.Ok pre) ∧
      PlacedX86 prog out wit.prims fi (alloc.vec.Vec.deref pre) j pc := by
  have hfl : fi.val < prog.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  unfold encode.verify.verify_encoded_layout at h
  obtain ⟨all, _, ⟨val, chunks, t, hwc, hch, hfin, hp⟩, hall⟩ :=
    layout_loop_ok prog out wit _ 0#usize _ rfl (by simp [alloc.vec.Vec.with_capacity]) h
  have hgood := walk_chunk_good ht rfl hwc
  obtain ⟨sa, hsa, hsbf⟩ := finish_sbf
    (GoodX86 prog out wit.prims (alloc.vec.Vec.deref all) (alloc.vec.Vec.deref wit.steps))
    (by intro c hcm e he; rw [hch] at hcm; simp at hcm; subst hcm; exact hgood e he) hfin
  have haddr : t.2.2.2.1 = addrs := by
    simp only [Prod.mk.injEq] at hp; exact hp.2.1.symm
  rw [haddr] at hsbf
  obtain ⟨hinc, hspec⟩ := sbf_spec hsbf
  obtain ⟨e, hemem, hkey, hae⟩ :=
    hspec fi.val ss j st (by simpa [alloc.vec.Vec.deref] using hss) hst
  obtain ⟨fi', pf', v', j', st', pc, hpf', hv', hst', rfl, hpl⟩ := hsa e hemem
  rw [keyOf_cast] at hkey
  have hv'' : wit.steps.val[fi'.val]? = some v' := by simpa [alloc.vec.Vec.deref] using hv'
  obtain ⟨hii, hjj⟩ := key_unique (L := wit.steps.val) (by simpa [alloc.vec.Vec.deref] using hinc) hv'' hst' hss hst hkey
  have hfi : fi' = fi := UScalar.eq_of_val_eq hii
  subst hfi hjj
  rw [hss, Option.some.injEq] at hv''
  subst hv''
  rw [hst', Option.some.injEq] at hst
  subst hst
  -- the address
  have hsa' : EncodeVerify.stepAddr addrs fi'.val j' = pc.val := by
    obtain ⟨row, hrow, hpcj⟩ := Option.bind_eq_some_iff.mp hae
    simp [EncodeVerify.stepAddr, hrow, hpcj]
  -- the expectation of step `j'`
  obtain ⟨pf, hpf, hprep⟩ := hall fi' (by simp) hfl
  have hpfe : pf' = pf := by
    have : (alloc.vec.Vec.deref all).val[fi'.val]? = some pf := by
      simpa [alloc.vec.Vec.deref] using hpf
    rw [hpf'] at this; exact Option.some.inj this
  subst hpfe
  rw [ht] at hprep
  obtain ⟨v, hv, hpx⟩ := prepare_function_x86 hprep
  rw [hss, Option.some.injEq] at hv
  subst hv
  exact ⟨pc, pf'.x86, hsa', hpx, hpl⟩


/-- **`DivRem` on x86-64 at the validator's step address.** -/
theorem verify_encoded_layout_divrem {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    {fi : Std.Usize} {f : mach.PhysMachFunction} {ss : alloc.vec.Vec encode.verify.Step}
    (hf : prog.functions.val[fi.val]? = some f) (hss : wit.steps.val[fi.val]? = some ss)
    {j : Nat} {st : encode.verify.Step} {rem : Bool} (hst : ss.val[j]? = some st)
    (hk : st.kind = encode.verify.STEP_OP) (hc : st.count = 1#u32)
    (hout1 : st.out ≠ encode.verify.OUT_CALL_FIRST) (hout2 : st.out ≠ encode.verify.OUT_CALL_NEXT)
    (hop : f.ops.val[st.first.val]? = some (.DivRem rem)) :
    ∃ bs, X86BytesAt out.text.val (EncodeVerify.stepAddr addrs fi.val j) bs ∧
      BlockX86 bs (effOp (.DivRem rem))
        (fun m => EffPre (.DivRem rem) m ∧ m.env.div = some ⟨10, 11, true⟩) := by
  obtain ⟨pc, pre, hsa, hpx, hpl⟩ := layout_placed_x86 ht h hf hss hst
  rw [hsa]
  obtain ⟨ex, hpre, _, _, _, _, hex⟩ := prepare_env (op := .DivRem rem) hf hpx
    (by simpa [alloc.vec.Vec.deref] using hst) hk hop trivial hout1 hout2
  obtain ⟨bs, hbs, hfields, hsps, rfl⟩ := expect_x86_emit (Q := (· = divRemBytes rem))
    (op := .DivRem rem) hk hc hop
    trivial (fun e s hl => by
      obtain ⟨e', h1, h2⟩ := x86_emit_divrem e s (alloc.vec.Vec.deref f.ops)
        (UScalar.cast .Usize st.first) 0#u32 rem
        (by simpa [alloc.vec.Vec.deref] using hop) (by omega)
      exact ⟨e', _, h1, h2, rfl⟩) hex
  obtain ⟨w0, n, w1, hcb⟩ := hpl ex hpre
  obtain ⟨hle, hpfx⟩ := check_bytes_plain hfields hsps hcb
  exact ⟨_, x86BytesAt_of_prefix (hbs ▸ hpfx) (by omega), x86_divrem_block rem⟩

/-- **`FloatNeg` on x86-64 at the validator's step address.** -/
theorem verify_encoded_layout_floatNeg {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    {fi : Std.Usize} {f : mach.PhysMachFunction} {ss : alloc.vec.Vec encode.verify.Step}
    (hf : prog.functions.val[fi.val]? = some f) (hss : wit.steps.val[fi.val]? = some ss)
    {j : Nat} {st : encode.verify.Step} {d s : Std.U8} (hst : ss.val[j]? = some st)
    (hk : st.kind = encode.verify.STEP_OP) (hc : st.count = 1#u32)
    (hout1 : st.out ≠ encode.verify.OUT_CALL_FIRST) (hout2 : st.out ≠ encode.verify.OUT_CALL_NEXT)
    (hop : f.ops.val[st.first.val]? = some (.FloatNeg d s)) (hd : X86Fpr d.val) (hs : X86Fpr s.val) :
    ∃ bs, X86BytesAt out.text.val (EncodeVerify.stepAddr addrs fi.val j) bs ∧
      BlockX86 bs (effOp (.FloatNeg d s))
        (fun m => EffPre (.FloatNeg d s) m ∧ m.env.fneg = some ⟨some 47⟩) := by
  obtain ⟨pc, pre, hsa, hpx, hpl⟩ := layout_placed_x86 ht h hf hss hst
  rw [hsa]
  obtain ⟨ex, hpre, _, _, _, _, hex⟩ := prepare_env (op := .FloatNeg d s) hf hpx
    (by simpa [alloc.vec.Vec.deref] using hst) hk hop trivial hout1 hout2
  obtain ⟨bs, hbs, hfields, hsps, hblk⟩ := expect_x86_emit (op := .FloatNeg d s)
    (Q := fun bs => BlockX86 bs (effOp (.FloatNeg d s))
      (fun m => EffPre (.FloatNeg d s) m ∧ m.env.fneg = some ⟨some 47⟩)) hk hc hop
    trivial (fun e st' hl => by
      obtain ⟨e', bs, h1, h2, -, h3⟩ := x86_emit_floatNeg e st' (alloc.vec.Vec.deref f.ops)
        (UScalar.cast .Usize st.first) 0#u32 d s
        (by simpa [alloc.vec.Vec.deref] using hop) hd hs (by omega)
      exact ⟨e', bs, h1, h2, h3⟩) hex
  obtain ⟨w0, n, w1, hcb⟩ := hpl ex hpre
  obtain ⟨hle, hpfx⟩ := check_bytes_plain hfields hsps hcb
  exact ⟨_, x86BytesAt_of_prefix (hbs ▸ hpfx) (by omega), hblk⟩

/-! ## AArch64 -/

open VerifyA64 in
/-- `a64_rule` on a kind-0 step whose `emit_op` appends `ws` with `Q ws`. -/
theorem a64_rule_emit {f : mach.PhysMachFunction} {s : encode.verify.Step}
    {em em' : encode.verify.a64.A64Em} {state state' : encode.verify.a64.State} {wide : Bool}
    {r : core.result.Result Std.Usize BeamcCore.Opt.CompileError}
    (hk : s.kind = encode.verify.STEP_OP) (hc : s.count = 1#u32) {op : mach.MachOp}
    (hop : f.ops.val[s.first.val]? = some op)
    {Q : List (BitVec 32) → Prop}
    (hemit : ∃ e' ws, encode.aarch64.emit_op em.e em.st (slice1 op) 0#usize 0#u32 =
      ok (1#usize, e', em.st) ∧
      e'.buf.val = em.e.buf.val ++ (ws.map le32).flatten ∧ Q ws)
    (hr : encode.verify.a64.a64_rule f s em state wide = ok (r, em', state'))
    (h1 : r = .Ok 1#usize) :
    em'.st = em.st ∧ em'.relocs = em.relocs ∧ em'.prim_fixups = em.prim_fixups ∧
      em'.tbz = em.tbz ∧ em'.fields = em.fields ∧
      ∃ ws, em'.e.buf.val = em.e.buf.val ++ (ws.map le32).flatten ∧ Q ws := by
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
  have hs1 : sub = slice1 op := range_one hsub (by rw [ven, hc]; simp) (by simpa using hop)
  subst hs1
  obtain ⟨⟨n, ae, os⟩, hrun, hr⟩ := (bind_eq_ok _ _ _).mp hr
  have hr' := Result.ok_injective hr
  simp only [Prod.mk.injEq] at hr'
  obtain ⟨hr1, hr2, -⟩ := hr'
  subst hr2
  rw [h1] at hr1
  have hn : n = 1#usize := by injection hr1
  subst hn
  obtain ⟨e'', ws, run, buf, blk⟩ := hemit
  rw [run] at hrun
  have he := Result.ok_injective hrun
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl, rfl⟩ := he
  exact ⟨rfl, rfl, rfl, rfl, rfl, ws, buf, blk⟩

open VerifyA64 in
set_option maxHeartbeats 800000 in
/-- **`expect_step` on a kind-0 effect step**: the expectation is the words `emit_op` appends for
the op, a block of it, with no field and no safepoint. -/
theorem expect_a64_emit {prog : mach.PhysMachProgram} {f : mach.PhysMachFunction}
    {s : encode.verify.Step} {state state' : encode.verify.a64.State}
    {ex : encode.verify.a64.Expect} {op : mach.MachOp}
    (hk : s.kind = encode.verify.STEP_OP) (hc : s.count = 1#u32)
    (hop : f.ops.val[s.first.val]? = some op) (hE : EnvEffectOp op) {Q : List (BitVec 32) → Prop}
    (hemit : ∀ (e : encode.aarch64.A64Emitter) (st : encode.aarch64.OpsState),
      e.buf.val.length + 20 ≤ U32.max → ∃ e' ws,
        encode.aarch64.emit_op e st (slice1 op) 0#usize 0#u32 =
          ok (1#usize, e', st) ∧ e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ Q ws)
    (h : encode.verify.a64.expect_step prog f s state = ok (.Ok ex, state')) :
    ∃ ws, ex.bytes.val = (ws.map le32).flatten ∧ ex.fields.val = [] ∧ ex.sps.val = [] ∧
      Q ws := by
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
  rw [label_only_env (by simpa [alloc.vec.Vec.deref] using hop) hE] at hb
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
  obtain ⟨hst, hrel, hpf, htbz, hfl, ws, hbuf, hblk⟩ := a64_rule_emit hk hc hop
    (hemit _ _ (by simp [alloc.vec.Vec.new, U32.max_eq])) hr rfl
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
  obtain ⟨sv, hsps, hsv⟩ := step_sps_env (c := 1#usize) _ isc (by simp) hop' hE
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

/-- `a64::prepare` gives a kind-0 step its `expect_step` expectation. -/
theorem prepare_env_a64 {prog : mach.PhysMachProgram} {prims : encode.prim_table.PrimTable}
    {fi : Std.Usize} {f : mach.PhysMachFunction} {steps : Slice encode.verify.Step}
    {pre : alloc.vec.Vec (Option encode.verify.a64.Expect)}
    (hf : prog.functions.val[fi.val]? = some f)
    (hp : encode.verify.a64.prepare prog prims fi steps = ok (.Ok pre))
    {j : Nat} {st : encode.verify.Step} (hst : steps.val[j]? = some st) :
    ∃ ex, (alloc.vec.Vec.deref pre).val[j]? = some (some ex) ∧ ∃ state0 state0',
      encode.verify.a64.prepare_step prog prims f st state0 = ok (.Ok ex, state0') := by
  have hfx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.PhysMachFunction)
      prog.functions fi = ok f := vec_index_at _ _ _ hf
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
  obtain ⟨_, hall⟩ := VerifyA64.prepare_loop_all prog prims f steps _ 0#usize _ _ _ _ rfl
    (by simp [alloc.vec.Vec.new]) hloop
  obtain ⟨ex, state0, state0', hpre, hstep⟩ := hall j st (by simp) hst
  exact ⟨ex, by simpa [alloc.vec.Vec.deref] using hpre, _, _, hstep⟩

open VerifyA64 in
/-- **Where `verify_encoded_layout` placed a step (AArch64)**: the address `stepAddr step_addrs fi j`
and the function's prepared expectations, with the walk's comparison at that address. -/
theorem layout_placed_a64 {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = .LinuxAArch64 ∨ out.target = .MacOSAArch64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    {fi : Std.Usize} {f : mach.PhysMachFunction} {ss : alloc.vec.Vec encode.verify.Step}
    (hf : prog.functions.val[fi.val]? = some f) (hss : wit.steps.val[fi.val]? = some ss)
    {j : Nat} {st : encode.verify.Step} (hst : ss.val[j]? = some st) :
    ∃ (pc : Std.U32) (pre : alloc.vec.Vec (Option encode.verify.a64.Expect)),
      EncodeVerify.stepAddr addrs fi.val j = pc.val ∧
      encode.verify.a64.prepare prog wit.prims fi (alloc.vec.Vec.deref ss) = ok (.Ok pre) ∧
      PlacedA64 prog out wit.prims fi (alloc.vec.Vec.deref pre) j pc := by
  have hfl : fi.val < prog.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  unfold encode.verify.verify_encoded_layout at h
  obtain ⟨all, _, ⟨val, chunks, t, hwc, hch, hfin, hp⟩, hall⟩ :=
    layout_loop_ok prog out wit _ 0#usize _ rfl (by simp [alloc.vec.Vec.with_capacity]) h
  have hgood := walk_chunk_good_a64 ht rfl hwc
  obtain ⟨sa, hsa, hsbf⟩ := finish_sbf
    (GoodA64 prog out wit.prims (alloc.vec.Vec.deref all) (alloc.vec.Vec.deref wit.steps))
    (by intro c hcm e he; rw [hch] at hcm; simp at hcm; subst hcm; exact hgood e he) hfin
  have haddr : t.2.2.2.1 = addrs := by
    simp only [Prod.mk.injEq] at hp; exact hp.2.1.symm
  rw [haddr] at hsbf
  obtain ⟨hinc, hspec⟩ := sbf_spec hsbf
  obtain ⟨e, hemem, hkey, hae⟩ :=
    hspec fi.val ss j st (by simpa [alloc.vec.Vec.deref] using hss) hst
  obtain ⟨fi', pf', v', j', st', pc, hpf', hv', hst', rfl, hpl⟩ := hsa e hemem
  rw [keyOf_cast] at hkey
  have hv'' : wit.steps.val[fi'.val]? = some v' := by simpa [alloc.vec.Vec.deref] using hv'
  obtain ⟨hii, hjj⟩ := key_unique (L := wit.steps.val) (by simpa [alloc.vec.Vec.deref] using hinc) hv'' hst' hss hst hkey
  have hfi : fi' = fi := UScalar.eq_of_val_eq hii
  subst hfi hjj
  rw [hss, Option.some.injEq] at hv''
  subst hv''
  rw [hst', Option.some.injEq] at hst
  subst hst
  -- the address
  have hsa' : EncodeVerify.stepAddr addrs fi'.val j' = pc.val := by
    obtain ⟨row, hrow, hpcj⟩ := Option.bind_eq_some_iff.mp hae
    simp [EncodeVerify.stepAddr, hrow, hpcj]
  -- the expectation of step `j'`
  obtain ⟨pf, hpf, hprep⟩ := hall fi' (by simp) hfl
  have hpfe : pf' = pf := by
    have : (alloc.vec.Vec.deref all).val[fi'.val]? = some pf := by
      simpa [alloc.vec.Vec.deref] using hpf
    rw [hpf'] at this; exact Option.some.inj this
  subst hpfe
  obtain ⟨v, hv, hpx⟩ := prepare_function_a64 ht hprep
  rw [hss, Option.some.injEq] at hv
  subst hv
  exact ⟨pc, pf'.a64, hsa', hpx, hpl⟩


/-- **`DivRem` on AArch64 at the validator's step address.** -/
theorem verify_encoded_layout_divrem_a64 {prog : mach.PhysMachProgram}
    {out : encode.CompiledProgram} {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = .LinuxAArch64 ∨ out.target = .MacOSAArch64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    {fi : Std.Usize} {f : mach.PhysMachFunction} {ss : alloc.vec.Vec encode.verify.Step}
    (hf : prog.functions.val[fi.val]? = some f) (hss : wit.steps.val[fi.val]? = some ss)
    {j : Nat} {st : encode.verify.Step} {rem : Bool} (hst : ss.val[j]? = some st)
    (hk : st.kind = encode.verify.STEP_OP) (hc : st.count = 1#u32)
    (hop : f.ops.val[st.first.val]? = some (.DivRem rem)) :
    ∃ ws, CodeAt out.text.val (EncodeVerify.stepAddr addrs fi.val j) ws ∧
      BlockA64 ws (effOp (.DivRem rem))
        (fun m => EffPre (.DivRem rem) m ∧ m.env.div = some ⟨17, 15, false⟩) := by
  obtain ⟨pc, pre, hsa, hpx, hpl⟩ := layout_placed_a64 ht h hf hss hst
  rw [hsa]
  obtain ⟨ex, hpre, _, _, hex⟩ := prepare_env_a64 hf hpx (by simpa [alloc.vec.Vec.deref] using hst)
  obtain ⟨ws, hbs, hfields, hsps, hq⟩ := expect_a64_emit (op := .DivRem rem)
    (Q := fun ws => BlockA64 ws (effOp (.DivRem rem))
      (fun m => EffPre (.DivRem rem) m ∧ m.env.div = some ⟨17, 15, false⟩)) hk hc hop
    trivial (fun e s hl => by
      obtain ⟨e', w1, w2, h1, h2, d1, d2⟩ := a64_emit_divrem e s (VerifyA64.slice1 (mach.MachOp.DivRem rem))
        0#usize 0#u32 rem
        (by simp) (by omega)
      exact ⟨e', [w1, w2], h1, h2, a64_divrem_block rem d1 d2⟩) hex
  obtain ⟨w0, n, w1, hcb⟩ := hpl ex hpre
  obtain ⟨hle, hpfx⟩ := VerifyA64.check_step_plain hfields hsps hcb
  exact ⟨ws, codeAt_of_prefix (hbs ▸ hpfx) (by omega), hq⟩

/-- **`FloatNeg` on AArch64 at the validator's step address.** -/
theorem verify_encoded_layout_floatNeg_a64 {prog : mach.PhysMachProgram}
    {out : encode.CompiledProgram} {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = .LinuxAArch64 ∨ out.target = .MacOSAArch64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    {fi : Std.Usize} {f : mach.PhysMachFunction} {ss : alloc.vec.Vec encode.verify.Step}
    (hf : prog.functions.val[fi.val]? = some f) (hss : wit.steps.val[fi.val]? = some ss)
    {j : Nat} {st : encode.verify.Step} {d a : Std.U8} (hst : ss.val[j]? = some st)
    (hk : st.kind = encode.verify.STEP_OP) (hc : st.count = 1#u32)
    (hop : f.ops.val[st.first.val]? = some (.FloatNeg d a)) (hd : A64Fpr d.val) (ha : A64Fpr a.val) :
    ∃ ws, CodeAt out.text.val (EncodeVerify.stepAddr addrs fi.val j) ws ∧
      BlockA64 ws (effOp (.FloatNeg d a))
        (fun m => EffPre (.FloatNeg d a) m ∧ m.env.fneg = some ⟨none⟩) := by
  obtain ⟨pc, pre, hsa, hpx, hpl⟩ := layout_placed_a64 ht h hf hss hst
  rw [hsa]
  obtain ⟨ex, hpre, _, _, hex⟩ := prepare_env_a64 hf hpx (by simpa [alloc.vec.Vec.deref] using hst)
  obtain ⟨ws, hbs, hfields, hsps, hq⟩ := expect_a64_emit (op := .FloatNeg d a)
    (Q := fun ws => BlockA64 ws (effOp (.FloatNeg d a))
      (fun m => EffPre (.FloatNeg d a) m ∧ m.env.fneg = some ⟨none⟩)) hk hc hop
    trivial (fun e s hl => by
      obtain ⟨e', w, h1, h2, hb⟩ := a64_emit_floatNeg e s (VerifyA64.slice1 (mach.MachOp.FloatNeg d a))
        0#usize 0#u32 d a
        (by simp) hd ha (by omega)
      exact ⟨e', [w], h1, by rw [h2]; simp, hb⟩) hex
  obtain ⟨w0, n, w1, hcb⟩ := hpl ex hpre
  obtain ⟨hle, hpfx⟩ := VerifyA64.check_step_plain hfields hsps hcb
  exact ⟨ws, codeAt_of_prefix (hbs ▸ hpfx) (by omega), hq⟩

end BeamcProofs.Sim.VerifyEnvKind0
