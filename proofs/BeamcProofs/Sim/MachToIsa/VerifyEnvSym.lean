/-
Workflow E, E5b: x86-64 `LeaSym` of a literal at the validator's step addresses. `emit_op` writes
`lea dst, [rip + 0]` and requests a `SymLit` relocation for the displacement; `expect_x86` turns it
into a `Reloc` field (`X86Pc32`, addend −4, the symbol `sym_ref_name` names) and `check_bytes`
claims exactly that relocation at the field, with the field left zero for the linker.

What the linker writes into the field (the symbol's address, `env.syms`) is the `TCB-LINK` premise
of the composition: here the image's bytes and its relocation are the conclusion.
-/
import BeamcProofs.Sim.MachToIsa.VerifyEnvPrim
import BeamcProofs.Top.EnvBlock

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyEnvSym

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err label_inside_one expect_loop0_len
  expect_loop1_nil expect_loop3_nil expect_loop4_nil expect_loop5_nil
  expect_loop6_nil expect_loop7_nil expect_loop8_copy)
open BeamcProofs.Sim.VerifyEnvKind0 (label_only_env step_sps_env)
open BeamcProofs.Sim.VerifyEnvField (fieldPos check_bytes_fields)
open BeamcProofs.Sim.VerifyEnvPrim (rd32_spec prefix_of_getElem?)

/-! ## Bytes and names -/

theorem le32_le32val (a b c d : Std.U8) :
    le32 (BeamcProofs.X86.le32val a.bv b.bv c.bv d.bv) = [a, b, c, d] := by
  rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩; rcases d with ⟨d⟩
  simp only [le32, BeamcProofs.X86.le32val, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1 <;> bitblast

theorem toList_loop (bs : ByteArray) :
    ∀ (fuel i : Nat) (r : List UInt8), bs.size - i = fuel → i ≤ bs.size →
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  intro fuel
  induction fuel with
  | zero =>
    intro i r hf hi
    rw [ByteArray.toList.loop]
    have : ¬ i < bs.size := by omega
    simp only [this, ↓reduceIte]
    have : bs.data.toList.drop i = [] := by
      apply List.drop_eq_nil_of_le
      have e : bs.data.toList.length = bs.size := Array.length_toList
      omega
    simp [this]
  | succ fuel ih =>
    intro i r hf hi
    rw [ByteArray.toList.loop]
    have lt : i < bs.size := by omega
    simp only [lt, ↓reduceIte]
    rw [ih (i + 1) _ (by omega) (by omega)]
    have hd : bs.data.toList.drop i = bs.get! i :: bs.data.toList.drop (i + 1) := by
      have lt' : i < bs.data.toList.length := by rw [Array.length_toList]; exact lt
      rw [List.drop_eq_getElem_cons lt']
      congr 1
      obtain ⟨data⟩ := bs
      show data.toList[i] = data[i]!
      rw [getElem!_pos data i (by simpa [ByteArray.size] using lt)]
      simp
    rw [hd]
    simp

theorem bytes_toList (bs : ByteArray) : bs.toList = bs.data.toList := by
  unfold ByteArray.toList
  rw [toList_loop bs _ 0 [] rfl (Nat.zero_le _)]
  simp

theorem utf8Bytes_inj {s t : String} (h : beamc_core.utf8Bytes s = beamc_core.utf8Bytes t) :
    s = t := by
  unfold beamc_core.utf8Bytes at h
  have inj : Function.Injective (fun b : UInt8 => (⟨BitVec.ofNat 8 b.toNat⟩ : U8)) := by
    intro x y e
    have := congrArg (fun u : U8 => u.val) e
    simp only at this
    apply UInt8.toNat_inj.mp
    have hx := x.toNat_lt
    have hy := y.toNat_lt
    simpa [UScalar.val, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using this
  have hl := (List.map_inj_right inj).mp h
  rw [bytes_toList, bytes_toList] at hl
  apply String.toByteArray_inj.mp
  simp only [String.toUTF8_eq_toByteArray] at hl
  cases hs : s.toByteArray
  cases ht : t.toByteArray
  rw [hs, ht] at hl
  simp only at hl
  congr 1
  exact Array.ext' hl

theorem as_str_val {s : String} {b : Str} (h : alloc.string.String.as_str s = ok b) :
    b.val = beamc_core.utf8Bytes s := by
  unfold alloc.string.String.as_str alloc.string.String.Insts.CoreOpsDerefDerefStr.deref at h
  split at h
  · cases Result.ok_injective h; exact Slice.from_val _ _
  · simp at h

/-! ## `find_reloc` -/

theorem udiv_val {ty} {x y z : UScalar ty} (hy : y.val ≠ 0) (h : x / y = ok z) :
    z.val = x.val / y.val := by
  obtain ⟨z', hz', v⟩ := UScalar.div_spec x hy
  rw [h] at hz'
  cases Result.ok_injective hz'
  exact v

theorem find_loop0_prog (prog : encode.CompiledProgram) (v : alloc.vec.Vec Std.U32)
    (offset : Std.U32) :
    ∀ m (lo hi : Std.Usize) {p' : encode.CompiledProgram} {lo' : Std.Usize}, hi.val - lo.val = m →
      encode.verify.find_reloc_loop0 prog v offset lo hi = ok (p', lo') → p' = prog := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro lo hi p' lo' hm h
  unfold encode.verify.find_reloc_loop0 at h
  rw [loop] at h
  obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at hc
  unfold encode.verify.find_reloc_loop0.body at hc
  split at hc
  · rename_i hlt
    have hlt' : lo.val < hi.val := hlt
    obtain ⟨i, hi', hc⟩ := (bind_eq_ok _ _ _).mp hc
    obtain ⟨i1, hi1, hc⟩ := (bind_eq_ok _ _ _).mp hc
    obtain ⟨mid, hmid, hc⟩ := (bind_eq_ok _ _ _).mp hc
    have vi : i.val = hi.val - lo.val := by
      have := UScalar.sub_equiv hi lo; rw [hi'] at this; simp at this; omega
    have vi1 := udiv_val (by simp) hi1
    have vmid := uadd_val hmid
    simp only [vi] at vi1
    obtain ⟨_, _, hc⟩ := (bind_eq_ok _ _ _).mp hc
    obtain ⟨_, _, hc⟩ := (bind_eq_ok _ _ _).mp hc
    obtain ⟨_, _, hc⟩ := (bind_eq_ok _ _ _).mp hc
    split at hc
    · obtain ⟨lo1, hlo1, hc⟩ := (bind_eq_ok _ _ _).mp hc
      have vlo1 := uadd_val hlo1
      cases Result.ok_injective hc
      exact ih (hi.val - lo1.val) (by simp at vi1 vlo1; omega) lo1 hi rfl
        (by unfold encode.verify.find_reloc_loop0; exact h)
    · cases Result.ok_injective hc
      exact ih (mid.val - lo.val) (by simp at vi1; omega) lo mid rfl
        (by unfold encode.verify.find_reloc_loop0; exact h)
  · cases Result.ok_injective hc
    simp at h
    try exact h.1.symm

theorem find_loop1_prog (prog : encode.CompiledProgram) (v : alloc.vec.Vec Std.U32)
    (offset : Std.U32) :
    ∀ m (lo hi : Std.Usize) {p' : encode.CompiledProgram} {lo' : Std.Usize}, hi.val - lo.val = m →
      encode.verify.find_reloc_loop1 prog v offset lo hi = ok (p', lo') → p' = prog := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro lo hi p' lo' hm h
  unfold encode.verify.find_reloc_loop1 at h
  rw [loop] at h
  obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at hc
  unfold encode.verify.find_reloc_loop1.body at hc
  split at hc
  · rename_i hlt
    have hlt' : lo.val < hi.val := hlt
    obtain ⟨i, hi', hc⟩ := (bind_eq_ok _ _ _).mp hc
    obtain ⟨i1, hi1, hc⟩ := (bind_eq_ok _ _ _).mp hc
    obtain ⟨mid, hmid, hc⟩ := (bind_eq_ok _ _ _).mp hc
    have vi : i.val = hi.val - lo.val := by
      have := UScalar.sub_equiv hi lo; rw [hi'] at this; simp at this; omega
    have vi1 := udiv_val (by simp) hi1
    have vmid := uadd_val hmid
    simp only [vi] at vi1
    obtain ⟨_, _, hc⟩ := (bind_eq_ok _ _ _).mp hc
    obtain ⟨_, _, hc⟩ := (bind_eq_ok _ _ _).mp hc
    obtain ⟨_, _, hc⟩ := (bind_eq_ok _ _ _).mp hc
    split at hc
    · obtain ⟨lo1, hlo1, hc⟩ := (bind_eq_ok _ _ _).mp hc
      have vlo1 := uadd_val hlo1
      cases Result.ok_injective hc
      exact ih (hi.val - lo1.val) (by simp at vi1 vlo1; omega) lo1 hi rfl
        (by unfold encode.verify.find_reloc_loop1; exact h)
    · cases Result.ok_injective hc
      exact ih (mid.val - lo.val) (by simp at vi1; omega) lo mid rfl
        (by unfold encode.verify.find_reloc_loop1; exact h)
  · cases Result.ok_injective hc
    simp at h
    try exact h.1.symm

/-- **`find_reloc`**: a relocation it finds sits at `offset`. -/
theorem find_reloc_spec {prog : encode.CompiledProgram} {ix : encode.verify.RelocIndex}
    {offset : Std.U32} {ri : Std.Usize}
    (h : encode.verify.find_reloc prog ix offset = ok (some ri)) :
    ∃ r, prog.relocs.val[ri.val]? = some r ∧ r.offset = offset := by
  unfold encode.verify.find_reloc at h
  try simp only [lift, bind_ok] at h
  split at h
  · obtain ⟨b, _, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨⟨prog1, lo⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
      have hp := find_loop0_prog prog _ offset _ _ _ rfl hl
      rw [hp] at h
      change (if lo < alloc.vec.Vec.len ix.order then _ else _) = _ at h
      split at h
      · obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
        try simp only [lift, bind_ok] at h
        obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨hl, rfl⟩ := vidx_ok _ _ _ hr
        split at h
        · rename_i hoff
          have hri : ri = UScalar.cast .Usize i2 := by
            obtain ⟨i4, _, h⟩ := (bind_eq_ok _ _ _).mp h
            split at h
            · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
              try simp only [lift, bind_ok] at h
              obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
              split at h
              · simp at h
              · simpa using h.symm
            · simpa using h.symm
          subst hri
          exact ⟨_, List.getElem?_eq_getElem hl, hoff⟩
        · simp at h
      · simp at h
    · simp at h
  · obtain ⟨⟨prog1, lo⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
    have hp := find_loop1_prog prog _ offset _ _ _ rfl hl
    rw [hp] at h
    change (if lo < alloc.vec.Vec.len ix.order then _ else _) = _ at h
    split at h
    · obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
      try simp only [lift, bind_ok] at h
      obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨hl, rfl⟩ := vidx_ok _ _ _ hr
      split at h
      · rename_i hoff
        have hri : ri = UScalar.cast .Usize i2 := by
          obtain ⟨i4, _, h⟩ := (bind_eq_ok _ _ _).mp h
          split at h
          · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
            try simp only [lift, bind_ok] at h
            obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
            split at h
            · simp at h
            · simpa using h.symm
          · simpa using h.symm
        subst hri
        exact ⟨_, List.getElem?_eq_getElem hl, hoff⟩
      · simp at h
    · simp at h

/-- **`claim_reloc`**: accepting, there is a relocation at `pos` with the symbol, kind and
addend asked for. -/
theorem claim_reloc_spec {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk}
    {pos : Std.U32} {s1 : Str} {k : encode.RelocKind} {a : Std.I64} {zf : Bool}
    (h : encode.verify.claim_reloc prog out prims w pos s1 k a zf = ok (.Ok (), w')) :
    ∃ r ∈ out.relocs.val, r.offset = pos ∧ beamc_core.utf8Bytes r.symbol = s1.val ∧
      r.kind = k ∧ r.addend = a := by
  unfold encode.verify.claim_reloc at h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none =>
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  | some ri =>
  obtain ⟨r, hr, hoff⟩ := find_reloc_spec ho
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
  -- `reloc_is`
  unfold encode.verify.reloc_is at hb1
  have hix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice encode.Relocation)
      out.relocs ri = ok r := vec_index_at _ _ _ hr
  rw [hix, bind_ok] at hb1
  obtain ⟨s2, hs2, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
  obtain ⟨ne, hne, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
  split at hb1
  · simp at hb1
  rename_i hne0
  split at hb1
  · simp at hb1
  rename_i hadd
  obtain ⟨sk, hsk, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
  split at hb1
  swap
  · simp at hb1
  rename_i hsk1
  have hsym : beamc_core.utf8Bytes r.symbol = s1.val := by
    have hv : s2.val = s1.val := by
      simp [core.cmp.impls.PartialEqShared.ne, Str.Insts.CoreCmpPartialEqStr,
        core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        Str.Insts.CoreCmpPartialEqStr.eq] at hne
      cases ne <;> simp_all
    rw [← as_str_val hs2, hv]
  have hkind : r.kind = k := by
    simp [encode.verify.same_kind, encode.RelocKind.Insts.CoreCmpPartialEqRelocKind.eq] at hsk
    subst hsk
    revert hsk1; cases r.kind <;> cases k <;> simp [encode.RelocKind.read_discriminant]
  have hadd' : r.addend = a := by
    first | exact IScalar.eq_of_val_eq (by simpa using hadd) | simpa using hadd
  exact ⟨r, List.mem_of_getElem? hr, hoff, hsym, hkind, hadd'⟩

/-- **`check_field` on a `Reloc` field**: there is a relocation at `at + pos` with the field's
symbol, kind and addend. -/
theorem check_field_reloc {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {pc p : Std.U32} {s : String} {k : encode.RelocKind} {a : Std.I64}
    (h : encode.verify.check_field prog out prims w fi pc (.Reloc p s k a) = ok (.Ok (), w')) :
    ∃ r ∈ out.relocs.val, r.offset.val = pc.val + p.val ∧ r.symbol = s ∧ r.kind = k ∧
      r.addend = a := by
  unfold encode.verify.check_field encode.verify.field_reloc at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have vi := uadd_val hi
  obtain ⟨s1, hs1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r, hrm, hoff, hsym, hk, ha⟩ := claim_reloc_spec h
  exact ⟨r, hrm, by rw [hoff, vi], utf8Bytes_inj (by rw [hsym, as_str_val hs1]), hk, ha⟩

/-! ## The expectation of a literal `LeaSym` (x86-64) -/

/-- `X86Emitter::lea_rip dst` appends `leaRipBytes dst 0` and returns the position of the
displacement field, three bytes in. -/
theorem lea_rip_pos (e : Em) (d : Std.U8) (h : e.buf.val.length + 7 ≤ U32.max) :
    ∃ p e', encode.x86_64.X86Emitter.lea_rip e d = ok (p, e') ∧
      e'.buf.val = e.buf.val ++ leaRipBytes d 0 ∧ p.val = e.buf.val.length + 3 := by
  unfold encode.x86_64.X86Emitter.lea_rip
  simp (disch := decide) only [ushl_lit, lift, bind_ok]
  obtain ⟨e1, he1, hb1⟩ := rex_emits e true d 0#u8 0#u8 false (by omega)
  rw [rexBytes_w] at hb1
  obtain ⟨e2, he2, hb2⟩ := b_emits e1 141#u8 (by rw [hb1]; simp; omega)
  obtain ⟨e3, he3, hb3⟩ := b_emits e2 (⟨(d &&& 7#u8).bv <<< 3⟩ ||| 5#u8)
    (by rw [hb2, hb1]; simp; omega)
  obtain ⟨v, hv, hbv⟩ := put_u32_ok e3.buf 0#u32 (by rw [hb3, hb2, hb1]; simp; omega)
  refine ⟨alloc.vec.Vec.len e3.buf, { buf := v }, by simp only [he1, he2, he3, hv, bind_ok], ?_, ?_⟩
  · change v.val = _
    rw [hbv, hb3, hb2, hb1]
    simp only [leaRipBytes, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  · simp [alloc.vec.Vec.len, hb3, hb2, hb1]

/-- The `LeaSym` arm of `emit_op` on a literal: `lea dst, [rip + 0]` and one `SymLit` request
for the displacement field. -/
theorem x86_emit_leaSym_lit (e : Em) (st : encode.x86_64.OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb : Std.U32) (d : Std.U8) (n : Std.U32)
    (hop : ops.val[i.val]? = some (.LeaSym d (.Literal n))) (h : e.buf.val.length + 7 ≤ U32.max)
    (hr : st.relocs.val.length + 1 ≤ U32.max) :
    ∃ (e' : Em) (st' : encode.x86_64.OpsState) (p : Std.U32),
      encode.x86_64.emit_op e st ops i pb = ok (1#usize, e', st') ∧
      e'.buf.val = e.buf.val ++ leaRipBytes d 0 ∧ p.val = e.buf.val.length + 3 ∧
      st'.relocs.val = st.relocs.val ++ [.SymLit p (.Literal n)] ∧
      st'.func_fixups = st.func_fixups ∧ st'.sym_fixups = st.sym_fixups ∧
      st'.fix_pos = st.fix_pos ∧ st'.bad = st.bad := by
  obtain ⟨p, e', he, hb, hp⟩ := lea_rip_pos e d (by omega)
  have hpc : (UScalar.cast .U32 p).val = p.val := by
    have : p.val ≤ U32.max := by omega
    simp; scalar_tac
  refine ⟨e', { st with relocs := alloc.vec.Vec.from (st.relocs.val ++
      [.SymLit (UScalar.cast .U32 p) (.Literal n)]) (vec_len_ok _ (by simpa using hr)) },
    UScalar.cast .U32 p, ?_, hb, by rw [hpc, hp], by simp [alloc.vec.Vec.from_val], rfl, rfl, rfl, rfl⟩
  unfold encode.x86_64.emit_op
  rw [slice_index_ok' ops i _ hop, bind_ok]
  simp only [he, bind_ok, lift, push_ok _ _ hr]
  rfl

/-- `x86_rule` on a kind-0 step: whatever `emit_op` returns. -/
theorem x86_rule_emit_st {f : mach.PhysMachFunction} {s : encode.verify.Step}
    {em em' : encode.verify.X86Em} {sites sites' : encode.native.cold_copies.Sites}
    {rel rel' : alloc.vec.Vec encode.Relocation} {r : core.result.Result Std.Usize BeamcCore.Opt.CompileError}
    (hk : s.kind = encode.verify.STEP_OP) {e' : Em} {st' : encode.x86_64.OpsState}
    (hemit : encode.x86_64.emit_op em.e em.st (alloc.vec.Vec.deref f.ops)
      (UScalar.cast .Usize s.first) 0#u32 = ok (1#usize, e', st'))
    (hr : encode.verify.x86_rule f s em sites rel false = ok (r, em', sites', rel')) :
    r = .Ok 1#usize ∧ em'.st = st' ∧ em'.e = e' ∧ em'.prim_fixups = em.prim_fixups ∧
      em'.table_fields = em.table_fields ∧ rel' = rel := by
  unfold encode.verify.x86_rule at hr
  rw [if_pos hk] at hr
  unfold encode.verify.x86_rule_op at hr
  simp only [lift, bind_ok, Bool.false_eq_true, ite_false] at hr
  rw [hemit, bind_ok] at hr
  have hr' := Result.ok_injective hr
  simp only [Prod.mk.injEq] at hr'
  obtain ⟨hr1, hr2, _, hr4⟩ := hr'
  subst hr1 hr2 hr4
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `x86_rule` on a kind-0 literal `LeaSym`. -/
theorem x86_rule_leaLit {f : mach.PhysMachFunction} {s : encode.verify.Step}
    {em em' : encode.verify.X86Em} {sites sites' : encode.native.cold_copies.Sites}
    {rel rel' : alloc.vec.Vec encode.Relocation} {r : core.result.Result Std.Usize BeamcCore.Opt.CompileError}
    {d : Std.U8} {n : Std.U32}
    (hk : s.kind = encode.verify.STEP_OP)
    (hop : f.ops.val[s.first.val]? = some (.LeaSym d (.Literal n)))
    (hl : em.e.buf.val.length + 7 ≤ U32.max) (hrl : em.st.relocs.val.length + 1 ≤ U32.max)
    (hr : encode.verify.x86_rule f s em sites rel false = ok (r, em', sites', rel')) :
    r = .Ok 1#usize ∧ em'.e.buf.val = em.e.buf.val ++ leaRipBytes d 0 ∧
      ∃ p : Std.U32, p.val = em.e.buf.val.length + 3 ∧
        em'.st.relocs.val = em.st.relocs.val ++ [.SymLit p (.Literal n)] ∧
        em'.st.func_fixups = em.st.func_fixups ∧ em'.st.sym_fixups = em.st.sym_fixups ∧
        em'.st.fix_pos = em.st.fix_pos ∧ em'.st.bad = em.st.bad ∧
        em'.prim_fixups = em.prim_fixups ∧ em'.table_fields = em.table_fields ∧ rel' = rel := by
  have hop' : (alloc.vec.Vec.deref f.ops).val[(UScalar.cast .Usize s.first).val]? =
      some (.LeaSym d (.Literal n)) := by
    simpa [alloc.vec.Vec.deref] using hop
  obtain ⟨e', st', q, hem, hbuf, hq, hrel, hff, hsf, hfp, hbad⟩ := x86_emit_leaSym_lit em.e em.st
    (alloc.vec.Vec.deref f.ops) (UScalar.cast .Usize s.first) 0#u32 d n hop' hl hrl
  obtain ⟨hr1, hst, he, hpf, htf, hrel'⟩ := x86_rule_emit_st hk hem hr
  rw [hst, he]
  exact ⟨hr1, hbuf, q, hq, hrel, hff, hsf, hfp, hbad, hpf, htf, hrel'⟩

/-- `expect_x86`'s relocation loop on one `SymLit`: one `Reloc` field named by `sym_ref_name`. -/
theorem expect_loop2_one {prog : mach.PhysMachProgram} {base q : Std.U32} {sym : mach.SymRef}
    {v : alloc.vec.Vec encode.x86_64.RelocReq} (hv : v.val = [.SymLit q sym]) (hq : base.val ≤ q.val)
    {fields fl : alloc.vec.Vec encode.verify.Field} {b ok1 : Bool}
    (h : encode.verify.expect_x86_loop2 prog 0#usize base v fields b = ok (fl, ok1)) :
    ∃ nm r, encode.sym_ref_name prog sym = ok nm ∧
      fl.val = fields.val ++ [.Reloc r nm .X86Pc32 (-4)#i64] ∧ r.val = q.val - base.val ∧
      ok1 = b := by
  have hmax := usize_max_ge
  have hix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice encode.x86_64.RelocReq)
      v 0#usize = ok (.SymLit q sym) := vec_index_at v _ _ (by simp [hv])
  have hlt : (0#usize : Std.Usize) < alloc.vec.Vec.len v := by
    show (0#usize : Std.Usize).val < v.val.length; simp [hv]
  unfold encode.verify.expect_x86_loop2 at h
  rw [loop] at h
  obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [encode.verify.expect_x86_loop2.body, hlt, ite_true, hix, bind_ok] at hc
  obtain ⟨⟨fields1, ok2⟩, hf1, hc⟩ := (bind_eq_ok _ _ _).mp hc
  obtain ⟨r, hr, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
  obtain ⟨nm, hname, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
  obtain ⟨fields2, hf2, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
  have e1 := Result.ok_injective hf1
  simp only [Prod.mk.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  obtain ⟨k1, hk1, hc⟩ := (bind_eq_ok _ _ _).mp hc
  have vk1 := uadd_val hk1
  cases Result.ok_injective hc
  dsimp only at h
  rw [loop] at h
  have hge : ¬ (k1 < alloc.vec.Vec.len v) := by
    intro hh; have : k1.val < v.val.length := hh; simp [hv] at this vk1; omega
  simp only [encode.verify.expect_x86_loop2.body, hge, ite_false, bind_ok] at h
  have e2 := Result.ok_injective h
  simp only [Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  have vr : r.val = q.val - base.val := by
    have := UScalar.sub_equiv q base; rw [hr] at this; simp at this; omega
  refine ⟨nm, r, hname, ?_, vr, rfl⟩
  unfold alloc.vec.Vec.push at hf2
  dsimp only at hf2
  split at hf2
  · cases Result.ok_injective hf2; simp [alloc.vec.Vec.from_val]
  · simp at hf2

set_option maxHeartbeats 800000 in
/-- **`expect_x86` on a literal `LeaSym` step** (no stack shift): `leaRipBytes dst 0` with one
`Reloc` field at byte 3 (`X86Pc32`, addend −4, the name `sym_ref_name` gives). -/
theorem expect_x86_leaLit {prog : mach.PhysMachProgram} {f : mach.PhysMachFunction}
    {s : encode.verify.Step} {sites sites' : encode.native.cold_copies.Sites}
    {relocs relocs' : alloc.vec.Vec encode.Relocation} {ex : encode.verify.Expect}
    {d : Std.U8} {n : Std.U32}
    (hk : s.kind = encode.verify.STEP_OP) (hc : s.count = 1#u32)
    (hop : f.ops.val[s.first.val]? = some (.LeaSym d (.Literal n)))
    (h : encode.verify.expect_x86 prog f s sites relocs false = ok (.Ok ex, sites', relocs')) :
    ∃ (nm : String) (r : Std.U32), encode.sym_ref_name prog (.Literal n) = ok nm ∧
      ex.bytes.val = leaRipBytes d 0 ∧ ex.fields.val = [.Reloc r nm .X86Pc32 (-4)#i64] ∧
      r.val = 3 ∧ ex.sps.val = [] := by
  have hmax := usize_max_ge
  have hE : EnvEffectOp (.LeaSym d (.Literal n)) := trivial
  have hcnt : UScalar.cast .Usize s.count = 1#usize := UScalar.eq_of_val_eq (by rw [hc]; simp)
  have hop' : (alloc.vec.Vec.deref f.ops).val[(UScalar.cast .Usize s.first).val]? =
      some (.LeaSym d (.Literal n)) := by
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
  obtain ⟨hr1, hbuf, q, hq, hrel, hff, hsf, hfp, hbad, hpf, htf, hrel'⟩ := x86_rule_leaLit hk hop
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
  obtain ⟨nm, rr, hname, vfl2, vrr, rfl⟩ := expect_loop2_one (by rw [hrel]; rfl)
    (by rw [hq, hbv]; omega) hfl2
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
  refine ⟨nm, rr, hname, ?_, by simpa [alloc.vec.Vec.new] using vfl2, by rw [vrr, hq, hbv]; omega, hv⟩
  show bytes1.val = _
  rw [vby, hbuf]
  have hkv : (UScalar.cast .Usize (UScalar.cast .U32 (alloc.vec.Vec.len e1.buf))).val =
      e1.buf.val.length := by
    clear h; simp; scalar_tac
  simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, hkv]

/-- **A literal `LeaSym` on x86-64 at the validator's step address.** The bytes there are
`lea dst, [rip + 0]`, and the displacement field (three bytes in) carries the `X86Pc32`
relocation to the literal's symbol (`symRefName`), addend −4: once the linker resolves it to
`env.syms sym` (`TCB-LINK`), `x86_leaSym_block` gives the op. -/
theorem verify_encoded_layout_leaSym {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    {fi : Std.Usize} {f : mach.PhysMachFunction} {ss : alloc.vec.Vec encode.verify.Step}
    (hf : prog.functions.val[fi.val]? = some f) (hss : wit.steps.val[fi.val]? = some ss)
    {j : Nat} {st : encode.verify.Step} {d : Std.U8} {n : Std.U32} (hst : ss.val[j]? = some st)
    (hk : st.kind = encode.verify.STEP_OP) (hc : st.count = 1#u32)
    (hout1 : st.out ≠ encode.verify.OUT_CALL_FIRST) (hout2 : st.out ≠ encode.verify.OUT_CALL_NEXT)
    (hop : f.ops.val[st.first.val]? = some (.LeaSym d (.Literal n))) :
    ∃ disp, X86BytesAt out.text.val (EncodeVerify.stepAddr addrs fi.val j) (leaRipBytes d disp) ∧
      RelocAtX86Pc32 out.relocs.val (EncodeVerify.stepAddr addrs fi.val j + 3)
        (symRefName prog (.Literal n)) := by
  obtain ⟨pc, pre, hsa, hpx, hpl⟩ := VerifyEnvKind0.layout_placed_x86 ht h hf hss hst
  rw [hsa]
  obtain ⟨ex, hpre, _, _, _, _, hex⟩ := VerifyEnvKind0.prepare_env (op := .LeaSym d (.Literal n))
    hf hpx (by simpa [alloc.vec.Vec.deref] using hst) hop trivial hout1 hout2
  obtain ⟨nm, r, hname, hbs, hfs, hr3, _⟩ := expect_x86_leaLit hk hc hop hex
  obtain ⟨w0, n', w1, hcb⟩ := hpl ex hpre
  obtain ⟨hle, hout, hfld⟩ := check_bytes_fields (by rw [hfs]; simp)
    (by rw [hbs, leaRipBytes_length]; simp only [U32.max_eq]; omega) hcb
  obtain ⟨w2, w3, hcf⟩ := hfld (.Reloc r nm .X86Pc32 (-4)#i64) (by rw [hfs]; simp)
  obtain ⟨rl, hrm, hroff, hrsym, hrk, hra⟩ := check_field_reloc hcf
  rw [hbs, leaRipBytes_length] at hle
  have hb : ∀ k < 4, pc.val + 3 + k < out.text.val.length := by intro k hk; omega
  let b : Fin 4 → Std.U8 := fun k => out.text.val[pc.val + 3 + k.val]'(hb k.val k.isLt)
  refine ⟨BeamcProofs.X86.le32val (b 0).bv (b 1).bv (b 2).bv (b 3).bv,
    x86BytesAt_of_prefix (prefix_of_getElem? ?_ fun q hq => ?_) (by omega),
    rl, hrm, by rw [hroff, hr3], by rw [hrsym, symRefName_eq hname], hrk, by rw [hra]; rfl⟩
  · simp only [List.length_drop, leaRipBytes_length]; omega
  · rw [leaRipBytes_length] at hq
    by_cases hq1 : q < 3
    · rw [List.getElem?_drop]
      have := hout q (by rw [hbs, leaRipBytes_length]; omega)
        (by rw [hfs]; simp [fieldPos]; omega)
      rw [this, hbs]
      simp only [leaRipBytes]
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
    · obtain ⟨k, rfl⟩ : ∃ k, q = k + 3 := ⟨q - 3, by omega⟩
      have hk : k < 4 := by omega
      rw [List.getElem?_drop, show pc.val + (k + 3) = pc.val + 3 + k by omega,
        List.getElem?_eq_getElem (hb k hk)]
      simp only [leaRipBytes]
      rw [List.getElem?_append_right (by simp), le32_le32val]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_sub_cancel]
      interval_cases k <;> rfl

end BeamcProofs.Sim.VerifyEnvSym
