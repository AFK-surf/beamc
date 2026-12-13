/-
Workflow E, E3-In (x86-64): the site clause for the call ops without a field (`CallInd`). The
emitter records the call's return address in `sp_pcs`, so the step's expectation carries a
safepoint and `check_bytes` takes its general path; with no field that path still compares
every byte.
-/
import BeamcProofs.Sim.MachToIsa.VerifySiteX86
import BeamcProofs.Sim.MachToIsa.VerifyEnvSym
import BeamcProofs.Sim.MachToIsa.X86CallEmit

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyLocalX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err label_inside_one expect_loop0_len
  expect_loop1_nil expect_loop2_nil expect_loop3_nil expect_loop4_nil expect_loop5_nil
  expect_loop6_nil expect_loop7_nil expect_loop8_copy)
open BeamcProofs.Sim.VerifyStepAddr (cast_usize_u32)
open BeamcProofs.Sim.VerifyEnvField (fieldPos field_at_spec)

/-! ## `check_bytes` with a safepoint and no field -/

theorem cb_loop0_false (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (prims : encode.prim_table.PrimTable) (w : encode.verify.Walk) («at» : Std.U32)
    (bytes : alloc.vec.Vec Std.U8) (fields : alloc.vec.Vec encode.verify.Field) (n p : Std.U32)
    {w' : encode.verify.Walk} {b : Bool}
    (h : encode.verify.check_bytes_loop0 prog out.target out.atom_table out.text out.relocs out.funcs out.rodata
      out.relro out.literal_bss_size out.relro_relocs out.symbols out.stack_maps out.pcln
      out.reflection_atoms out.reds_sites out.step_addrs out.safepoint_rets prims w «at» bytes fields n false p = ok (w', b)) :
    b = false := by
  unfold encode.verify.check_bytes_loop0 at h
  rw [loop] at h
  obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [encode.verify.check_bytes_loop0.body, Bool.false_eq_true, ite_false, ite_self] at hb
  cases Result.ok_injective hb
  dsimp only at h
  have h := Result.ok_injective h
  simp only [Prod.mk.injEq] at h
  exact h.2.symm

/-- The byte loop of `check_bytes`'s safepoint path (the copy Aeneas makes for an empty field
list): accepting, it compared every byte outside the field windows. -/
theorem cb_loop0_bytes (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (prims : encode.prim_table.PrimTable) («at» : Std.U32)
    (bytes : alloc.vec.Vec Std.U8) (fields : alloc.vec.Vec encode.verify.Field) (n : Std.U32) :
    ∀ m (w : encode.verify.Walk) (p : Std.U32) {w' : encode.verify.Walk}, n.val - p.val = m →
      encode.verify.check_bytes_loop0 prog out.target out.atom_table out.text out.relocs out.funcs out.rodata
      out.relro out.literal_bss_size out.relro_relocs out.symbols out.stack_maps out.pcln
      out.reflection_atoms out.reds_sites out.step_addrs out.safepoint_rets prims w «at» bytes fields n true p = ok (w', true) →
      ∀ q, p.val ≤ q → q < n.val →
        (∀ f ∈ fields.val, ¬ ((fieldPos f).val ≤ q ∧ q < (fieldPos f).val + 4)) →
        out.text.val[«at».val + q]? = bytes.val[q]? := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro w p w' hm h q hpq hqn hq
  have hlt : p < n := by show p.val < n.val; omega
  unfold encode.verify.check_bytes_loop0 at h
  rw [loop] at h
  obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [encode.verify.check_bytes_loop0.body, hlt, ite_true, lift, bind_ok] at hb
  obtain ⟨fw, hfw, hb⟩ := (bind_eq_ok _ _ _).mp hb
  rcases field_at_spec hfw with ⟨rfl, hnone⟩ | ⟨rfl, f, hf, hpf⟩
  · simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at hb
    obtain ⟨i1, hi1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨i3, hi3, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨i5, hi5, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨ok2, hok2, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨⟨_, _⟩, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨p1, hp1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have vi1 := uadd_val hi1
    have vp1 := uadd_val hp1
    cases Result.ok_injective hb
    dsimp only at h
    cases ok2 with
    | false =>
      exact absurd (cb_loop0_false prog out prims _ «at» bytes fields n p1 (by
        unfold encode.verify.check_bytes_loop0; exact h)) (by simp)
    | true =>
    rcases Nat.lt_or_ge p.val q with hpq' | hpq'
    · exact ih (n.val - p1.val) (by simp at vp1; omega) _ p1 rfl (by
        unfold encode.verify.check_bytes_loop0; exact h) q (by simp at vp1; omega) hqn hq
    · have : q = p.val := by omega
      subst this
      have heq : i3 = i5 := by
        split at hok2
        · cases Result.ok_injective hok2
        · rename_i hne
          first | exact UScalar.eq_of_val_eq (by simpa using hne) | simpa using hne
      obtain ⟨hl3, rfl⟩ := vidx_ok _ _ _ hi3
      obtain ⟨hl5, rfl⟩ := vidx_ok _ _ _ hi5
      have e1 : (UScalar.cast .Usize i1).val = «at».val + p.val := by
        rw [cast_usize_u32, vi1]
      have e2 : (UScalar.cast .Usize p).val = p.val := cast_usize_u32 _
      rw [← e1, ← e2, List.getElem?_eq_getElem hl3, List.getElem?_eq_getElem hl5, heq]
  · simp only [show ((4#u32 : Std.U32) != 0#u32) = true by decide, ite_true] at hb
    obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨⟨_, _⟩, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨ok2, hok2, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨p1, hp1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have vp1 := uadd_val hp1
    cases Result.ok_injective hb
    dsimp only at h
    cases ok2 with
    | false =>
      exact absurd (cb_loop0_false prog out prims _ «at» bytes fields n p1 (by
        unfold encode.verify.check_bytes_loop0; exact h)) (by simp)
    | true =>
    rcases Nat.lt_or_ge q (p.val + 4) with hq4 | hq4
    · exact absurd ⟨by rw [hpf]; omega, by rw [hpf]; omega⟩
        (hq f (by simpa [alloc.vec.Vec.deref] using hf))
    · exact ih (n.val - p1.val) (by simp at vp1; omega) _ p1 rfl (by
        unfold encode.verify.check_bytes_loop0; exact h) q (by simp at vp1; omega) hqn hq

set_option maxHeartbeats 800000 in
/-- **`check_bytes` with safepoints and no field**: accepting, it returned the expected byte
count, and the expected bytes are in `.text` at the cursor. -/
theorem check_bytes_sps_len {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {pc : Std.U32} {ex : encode.verify.Expect} {n : Std.U32}
    (hf : ex.fields.val = []) (hs : ex.sps.val ≠ []) (hbl : ex.bytes.val.length ≤ U32.max)
    (h : encode.verify.check_bytes prog out prims w fi pc ex = ok (.Ok n, w')) :
    n.val = ex.bytes.val.length ∧ pc.val + ex.bytes.val.length ≤ out.text.val.length ∧
      ex.bytes.val <+: out.text.val.drop pc.val := by
  have hnv : (UScalar.cast .U32 (alloc.vec.Vec.len ex.bytes)).val = ex.bytes.val.length := by
    simp; scalar_tac
  unfold encode.verify.check_bytes at h
  simp only [lift, bind_ok] at h
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  have vi3 := uadd_val hi3
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  rename_i hle
  have hfe : alloc.vec.Vec.is_empty ex.fields = ok true := by
    simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, hf]
  have hse : alloc.vec.Vec.is_empty ex.sps = ok false := by
    simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, hs]
  simp only [hfe, hse, bind_ok, Bool.false_eq_true, ite_true, ite_false] at h
  obtain ⟨⟨w1, ok1⟩, hl0, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if ok1 = true then _ else _) = _ at h
  split at h
  swap
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  rename_i hok1
  subst hok1
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨w2, run, s, s1⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if run = true then _ else _) = _ at h
  split at h
  swap
  · simp at h
  have hn := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hn
  obtain ⟨rfl, -⟩ := hn
  have hle' : pc.val + ex.bytes.val.length ≤ out.text.val.length := by
    by_contra hc
    have hb := hbl; rw [u32_max_eq] at hb
    exact hle (by show (alloc.vec.Vec.len out.text).val < i3.val; simp at vi3 ⊢; omega)
  have hpt : ∀ q, q < ex.bytes.val.length → out.text.val[pc.val + q]? = ex.bytes.val[q]? :=
    fun q hq => cb_loop0_bytes prog out prims pc ex.bytes ex.fields _ _ _ 0#u32 rfl hl0 q
      (Nat.zero_le _) (by rw [hnv]; exact hq) (by rw [hf]; simp)
  refine ⟨hnv, hle', ?_⟩
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem?
  intro q
  rcases Nat.lt_or_ge q ex.bytes.val.length with hq | hq
  · rw [List.getElem?_take_of_lt hq, List.getElem?_drop, hpt q hq]
  · rw [List.getElem?_eq_none hq, List.getElem?_eq_none (by simp; omega)]

/-- `x86_rule` on a kind-0 step whose `emit_op` appends `bs` with `Q bs` and records no field
(it may change other parts of the emitter state, such as `sp_pcs`). -/
theorem x86_rule_emit_nofield {f : mach.PhysMachFunction} {s : encode.verify.Step}
    {em em' : encode.verify.X86Em} {sites sites' : encode.native.cold_copies.Sites}
    {rel rel' : alloc.vec.Vec encode.Relocation} {r : core.result.Result Std.Usize BeamcCore.Opt.CompileError}
    (hk : s.kind = encode.verify.STEP_OP) {Q : List Std.U8 → Prop}
    (hemit : ∃ e' bs st', encode.x86_64.emit_op em.e em.st (alloc.vec.Vec.deref f.ops)
      (UScalar.cast .Usize s.first) 0#u32 = ok (1#usize, e', st') ∧
      e'.buf.val = em.e.buf.val ++ bs ∧ Q bs ∧
      st'.func_fixups = em.st.func_fixups ∧ st'.relocs = em.st.relocs ∧
      st'.sym_fixups = em.st.sym_fixups ∧ st'.fix_pos = em.st.fix_pos ∧ st'.bad = em.st.bad)
    (hr : encode.verify.x86_rule f s em sites rel false = ok (r, em', sites', rel')) :
    r = .Ok 1#usize ∧ em'.prim_fixups = em.prim_fixups ∧ em'.table_fields = em.table_fields ∧
      rel' = rel ∧ em'.st.func_fixups = em.st.func_fixups ∧ em'.st.relocs = em.st.relocs ∧
      em'.st.sym_fixups = em.st.sym_fixups ∧ em'.st.fix_pos = em.st.fix_pos ∧
      em'.st.bad = em.st.bad ∧ ∃ bs, em'.e.buf.val = em.e.buf.val ++ bs ∧ Q bs := by
  obtain ⟨e', bs, st', hem, hb, hq, h1, h2, h3, h4, h5⟩ := hemit
  obtain ⟨hr1, hst, he, hpf, htf, hrel⟩ := VerifyEnvSym.x86_rule_emit_st hk hem hr
  rw [hst, he]
  exact ⟨hr1, hpf, htf, hrel, h1, h2, h3, h4, h5, bs, hb, hq⟩

set_option maxHeartbeats 800000 in
/-- `expect_x86` on a one-op step whose `emit_op` records no field (it may record a safepoint's
return address): the expected bytes are the op's, with no field. -/
theorem expect_x86_nofield {prog : mach.PhysMachProgram} {f : mach.PhysMachFunction}
    {s : encode.verify.Step} {sites sites' : encode.native.cold_copies.Sites}
    {relocs relocs' : alloc.vec.Vec encode.Relocation} {ex : encode.verify.Expect}
    {op : mach.MachOp}
    (hk : s.kind = encode.verify.STEP_OP) (hc : s.count = 1#u32)
    (hop : f.ops.val[s.first.val]? = some op) (hnl : ∀ l, op ≠ .Label l)
    {Q : List Std.U8 → Prop}
    (hemit : ∀ (e : encode.x86_64.X86Emitter) (st : encode.x86_64.OpsState),
      st.saved_csr_mask = f.saved_csr_mask → e.buf.val.length + 21 ≤ U32.max → ∃ e' bs st',
        encode.x86_64.emit_op e st (alloc.vec.Vec.deref f.ops) (UScalar.cast .Usize s.first) 0#u32 =
          ok (1#usize, e', st') ∧ e'.buf.val = e.buf.val ++ bs ∧ Q bs ∧
        st'.func_fixups = st.func_fixups ∧ st'.relocs = st.relocs ∧
        st'.sym_fixups = st.sym_fixups ∧ st'.fix_pos = st.fix_pos ∧ st'.bad = st.bad)
    (h : encode.verify.expect_x86 prog f s sites relocs false = ok (.Ok ex, sites', relocs')) :
    ∃ bs, ex.bytes.val = bs ∧ ex.fields.val = [] ∧ Q bs := by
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
  rw [label_only_nonLabel (by simpa [alloc.vec.Vec.deref] using hop) hnl] at hb
  cases Result.ok_injective hb
  rw [if_neg (by simp)] at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨scr1, hscr1, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective (hscr1 : ok (alloc.vec.Vec.new encode.Relocation) = ok scr1)
  -- the rule is `emit_op`
  obtain ⟨⟨r, em, sites1, scr2⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hr1, hpf, htf, hrel, hff, hrl, hsf, hfp, hbad, bs, hbuf, hblk⟩ :=
    x86_rule_emit_nofield hk (hemit _ _ rfl (show e1.buf.val.length + 21 ≤ U32.max by
      clear h hr
      have := hph; simp only [U32.max_eq]; omega)) hr
  subst hr1 hrel
  branch_ok 1#usize
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [if_neg (by simp)] at h
  rw [if_neg (by rw [hbad]; simp)] at h
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [label_inside_one _ _ _ (by simp)] at hb1
  cases Result.ok_injective hb1
  rw [if_neg (by simp)] at h
  -- no field
  obtain ⟨fl1, hfl1, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [expect_loop1_nil _ _ (by rw [hff]; rfl)] at hfl1
  cases Result.ok_injective hfl1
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
  refine ⟨bs, ?_, rfl, hblk⟩
  show bytes1.val = bs
  rw [vby, hbuf]
  have hkv : (UScalar.cast .Usize (UScalar.cast .U32 (alloc.vec.Vec.len e1.buf))).val =
      e1.buf.val.length := by
    clear h; simp; scalar_tac
  simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, hkv]

/-! ## `CallInd` -/

/-- The bytes of `call r64` (`[REX.B] FF /2`). -/
def callIndBytes (r : Std.U8) : List Std.U8 :=
  rexBytes false 2#u8 0#u8 r false ++ ([255#u8] ++ [⟨modrmRR 2#u8 r⟩])

theorem callIndBytes_length (r : Std.U8) : (callIndBytes r).length ≤ 3 := by
  have hl := rexBytes_length false 2#u8 0#u8 r false
  simp [callIndBytes]; omega

/-- The `CallInd` arm of `emit_op`, with its bytes named: the emitter state changes only in
`sp_pcs`. -/
theorem emit_callInd_bytes (e : Em) (st : encode.x86_64.OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb : Std.U32) (r : Std.U8) (sp : Std.U32)
    (hop : ops.val[i.val]? = some (.CallInd r sp)) (h : e.buf.val.length + 3 ≤ U32.max) :
    ∃ (e' : Em) (sps : alloc.vec.Vec Std.U32),
      encode.x86_64.emit_op e st ops i pb = ok (1#usize, e', { st with sp_pcs := sps }) ∧
      e'.buf.val = e.buf.val ++ callIndBytes r := by
  obtain ⟨e1, h1, b1⟩ := op_rr1_emits e false 255#u8 2#u8 r false h
  unfold encode.x86_64.emit_op
  rw [slice_index_ok' ops i _ hop, bind_ok]
  simp only [h1, bind_ok, lift]
  split
  · rename_i hlt
    have hlt' : (UScalar.cast .Usize sp).val < st.sp_pcs.val.length := hlt
    simp only [vec_index_mut_ok _ _ hlt', bind_ok]
    exact ⟨e1, _, rfl, b1⟩
  · exact ⟨e1, st.sp_pcs, rfl, b1⟩

/-- **`call r64` at its step** (x86-64, narrow build): the bytes at `encAddr k` are the bytes
`emit_op` writes for the op alone from an empty emitter under the function's saved-CSR mask, and
the next op follows them. -/
theorem site_callInd {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit)
    (hkind : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (r : Std.U8) (sp : Std.U32),
      prog.functions.val[i]? = some f →
      wit.steps.val[i]? = some v → v.val[j]? = some st →
      f.ops.val[st.first.val]? = some (.CallInd r sp) → st.kind = encode.verify.STEP_OP) :
    ∀ i, i < prog.functions.val.length → ∀ k r sp,
      (BeamcProofs.Sim.fnOps prog i)[k]? = some (.CallInd r sp) →
      ∃ e' st', encode.x86_64.emit_op ⟨alloc.vec.Vec.new _⟩
          (x86StMask (((prog.functions.val[i]?).map (·.saved_csr_mask)).getD 0#u8))
          (oneOp (.CallInd r sp)) 0#usize 0#u32 = ok (1#usize, e', st') ∧
        X86BytesAt out.text.val (encAddr out addrs i k) e'.buf.val ∧
        encAddr out addrs i (k + 1) = encAddr out addrs i k + e'.buf.val.length ∧
        ∃ (fi : Std.Usize) (pf : encode.verify.PreparedFunc) (ex : encode.verify.Expect), fi.val = i ∧
          encode.verify.prepare_function prog wit out.target fi = ok (.Ok pf) ∧
          pf.x86.val[k]? = some (some ex) ∧ ex.bytes.val = e'.buf.val ∧ ex.fields.val = [] := by
  obtain ⟨pre, Ws, Cs, H⟩ := layout_ops ht h hw
  intro i hi k r sp hop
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
  have hop' : f.ops.val[st.first.val]? = some (.CallInd r sp) := by rw [hfirst]; exact hop
  have hout := hw.out_none _ v k st hv hst
  have hkd := hkind _ _ v k st r sp hf hv hst hop'
  obtain ⟨ex, sites1, rfl, hex⟩ := prepare_step_gen hop' (by simp [encode.verify.op_is_branch])
    (by rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_FIRST])
    (by rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_NEXT]) hstep
  obtain ⟨bs, hbs, hfl, rfl⟩ := expect_x86_nofield
    (Q := (· = callIndBytes r)) hkd hc hop' (by intro l hh; cases hh) (fun e0 st0 _ hl0 => by
      obtain ⟨e', sps, h1, h2⟩ := emit_callInd_bytes e0 st0 (alloc.vec.Vec.deref f.ops)
        (UScalar.cast .Usize st.first) 0#u32 r sp (by simpa [alloc.vec.Vec.deref] using hop')
        (by omega)
      exact ⟨e', _, _, h1, h2, rfl, rfl, rfl, rfl, rfl, rfl⟩) hex
  obtain ⟨w0, w1, hcb'⟩ := hcb ex rfl
  have hbl3 := callIndBytes_length r
  obtain ⟨hn, hle, hpfx⟩ := if hsps : ex.sps.val = [] then check_bytes_plain_len hfl hsps hcb'
    else check_bytes_sps_len hfl hsps (by rw [hbs]; simp only [U32.max_eq]; omega) hcb'
  obtain ⟨e', sps, h1, h2⟩ := emit_callInd_bytes ⟨alloc.vec.Vec.new _⟩
    (x86StMask (((prog.functions.val[fi.val]?).map (·.saved_csr_mask)).getD 0#u8))
    (oneOp (.CallInd r sp)) 0#usize 0#u32 r sp (oneOp_get _) (by simp [alloc.vec.Vec.new, U32.max_eq])
  have hb : e'.buf.val = callIndBytes r := by rw [h2]; simp [alloc.vec.Vec.new]
  refine ⟨e', _, h1, ?_, ?_, fi, pf, ex, rfl, hprep0, hej, by rw [hbs, hb], hfl⟩
  · rw [hb, henc k (by omega), ← hbs]
    exact x86BytesAt_of_prefix hpfx (by omega)
  · rw [hb, henc (k + 1) (by omega), henc k (by omega), hl, hn, hbs]

end BeamcProofs.Sim.VerifyLocalX86
