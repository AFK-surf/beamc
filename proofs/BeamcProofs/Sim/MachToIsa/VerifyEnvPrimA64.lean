/-
Workflow E, E5b: AArch64 `PrimDesc` steps at the validator's step addresses. The step's
expectation is `emit_primitive_id`'s `movz dst, #0` (and `movk dst, #0, lsl 16` for wide ids)
with one `Prim` field at its start; `check_step` compares the words outside the immediates
(`field_prim`, mask `0xFFE0001F`), reads the id from them and checks it against the emitted
primitive table row (`check_prim`).
-/
import BeamcProofs.Sim.MachToIsa.VerifyEnvPrim
import BeamcProofs.Sim.MachToIsa.PrimIdEmit

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyEnvPrimA64

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err label_inside_one)
open BeamcProofs.Sim (slice_index_ok')
open BeamcProofs (uadd_ok usub_ok)
open BeamcProofs.Sim.VerifyEnvPrim (rd32_spec prefix_of_getElem?)

/-! ## The id words -/

theorem movz_bv (d : Std.U8) (imm : Std.U32) :
    ∃ w, encode.aarch64.movz d imm 0#u32 = ok w ∧
      w.bv = 0xD2800000#32 ||| ((imm.bv &&& 0xFFFF#32) <<< 5) ||| (d.bv.setWidth 32 &&& 31#32) := by
  unfold encode.aarch64.movz encode.aarch64.r
  simp (disch := decide) only [ushl_lit, lift, bind_ok, UScalar.cast]
  refine ⟨_, rfl, ?_⟩
  simp only [UScalar.bv_or, UScalar.bv_and, UScalar.ofNatCore_bv, U32.ofNat_bv, UScalarTy.U32_numBits_eq, UScalarTy.U8_numBits_eq]
  bitblast

theorem movk_bv (d : Std.U8) (imm : Std.U32) :
    ∃ w, encode.aarch64.movk d imm 1#u32 = ok w ∧
      w.bv = 0xF2A00000#32 ||| ((imm.bv &&& 0xFFFF#32) <<< 5) ||| (d.bv.setWidth 32 &&& 31#32) := by
  unfold encode.aarch64.movk encode.aarch64.r
  simp (disch := decide) only [ushl_lit, lift, bind_ok, UScalar.cast]
  refine ⟨_, rfl, ?_⟩
  simp only [UScalar.bv_or, UScalar.bv_and, UScalar.ofNatCore_bv, U32.ofNat_bv, UScalarTy.U32_numBits_eq, UScalarTy.U8_numBits_eq]
  bitblast

/-- A word that agrees with `movz dst, #0` outside the immediate is `movz dst, #imm16`. -/
theorem movz_patched (dd : BitVec 8) (g : BitVec 32)
    (hg : g &&& 0xFFE0001F#32 = (0xD2800000#32 ||| (dd.setWidth 32 &&& 31#32)) &&& 0xFFE0001F#32) :
    decodeA64 g = some (.movWide 2 (dd.setWidth 5) ((g >>> 5).setWidth 16) 0) := by
  have hgG : g = ((0xD2800000#32 ||| (dd.setWidth 32 &&& 31#32)) &&& 0xFFE0001F#32) |||
      (g &&& ~~~0xFFE0001F#32) := by
    (rw [← hg]) <;> bitblast
  have hM : g &&& 0xFF800000#32 = 0xD2800000#32 := by (rw [hgG]) <;> bitblast
  refine (decode_fixed (M := 0xFF800000#32) (P := 0xD2800000#32) (fun w hM => by
    unfold decodeA64; decode_with hM; rfl) hM).trans ?_
  simp only [Option.some.injEq, Inst.movWide.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ((rw [hgG]) <;> first | bitblast | (ext i hi; simp))

/-- A word that agrees with `movk dst, #0, lsl 16` outside the immediate is
`movk dst, #imm16, lsl 16`. -/
theorem movk_patched (dd : BitVec 8) (g : BitVec 32)
    (hg : g &&& 0xFFE0001F#32 = (0xF2A00000#32 ||| (dd.setWidth 32 &&& 31#32)) &&& 0xFFE0001F#32) :
    decodeA64 g = some (.movWide 3 (dd.setWidth 5) ((g >>> 5).setWidth 16) 1) := by
  have hgG : g = ((0xF2A00000#32 ||| (dd.setWidth 32 &&& 31#32)) &&& 0xFFE0001F#32) |||
      (g &&& ~~~0xFFE0001F#32) := by
    (rw [← hg]) <;> bitblast
  have hM : g &&& 0xFF800000#32 = 0xF2800000#32 := by (rw [hgG]) <;> bitblast
  refine (decode_fixed (M := 0xFF800000#32) (P := 0xF2800000#32) (fun w hM => by
    unfold decodeA64; decode_with hM; rfl) hM).trans ?_
  simp only [Option.some.injEq, Inst.movWide.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ((rw [hgG]) <;> first | bitblast | (ext i hi; simp))

theorem prim_id_lo (g : BitVec 32) :
    (((g >>> 5) &&& 0xFFFF#32).setWidth 64 : BitVec 64) = a64PrimId ((g >>> 5).setWidth 16) 0 false := by
  simp only [a64PrimId, Bool.false_eq_true, ite_false]
  bitblast

theorem prim_id_wide (g0 g1 : BitVec 32) :
    ((((g0 >>> 5) &&& 0xFFFF#32) ||| (((g1 >>> 5) &&& 0xFFFF#32) <<< 16)).setWidth 64 : BitVec 64) =
      a64PrimId ((g0 >>> 5).setWidth 16) ((g1 >>> 5).setWidth 16) true := by
  simp only [a64PrimId, ite_true]
  bitblast

/-! ## `field_prim` -/

/-- **`field_prim`**: accepting, the word at `here` agrees with `want` outside the immediate
(and, for wide ids, the next word with `movk dst, #0, lsl 16`), and the id they hold passed
`check_prim`. -/
theorem field_prim_spec {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {here want got p l : Std.U32} {wide : Bool} {v : Std.U32}
    (h : encode.verify.a64.field_prim prog out prims w fi here want got
      (.Prim p l wide) = ok (.Ok v, w')) :
    v = 4#u32 ∧ got.bv &&& 0xFFE0001F#32 = want.bv &&& 0xFFE0001F#32 ∧
      ∃ (id : Std.U32) (w0 : encode.verify.Walk),
        encode.verify.check_prim prog out prims w0 fi l id = ok (.Ok (), w') ∧
        (wide = false → id.bv = (got.bv >>> 5) &&& 0xFFFF#32) ∧
        (wide = true → ∃ g1 : Std.U32, here.val + 4 + 4 ≤ out.text.val.length ∧
          (∀ k < 4, out.text.val[here.val + 4 + k]? = (le32 g1.bv)[k]?) ∧
          g1.bv &&& 0xFFE0001F#32 = (0xF2A00000#32 ||| (want.bv &&& 31#32)) &&& 0xFFE0001F#32 ∧
          id.bv = ((got.bv >>> 5) &&& 0xFFFF#32) ||| (((g1.bv >>> 5) &&& 0xFFFF#32) <<< 16)) := by
  have hmax := usize_max_ge
  unfold encode.verify.a64.field_prim at h
  simp (disch := decide) only [bind_ok, lift, ushr_lit, ushl_lit] at h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  rename_i hm
  have hm' : got.bv &&& 0xFFE0001F#32 = want.bv &&& 0xFFE0001F#32 := by
    have : got &&& 4292870175#u32 = want &&& 4292870175#u32 :=
      UScalar.eq_of_val_eq (by simpa using hm)
    have := congrArg UScalar.bv this
    simp only [UScalar.bv_or, UScalar.bv_and, UScalar.ofNatCore_bv, U32.ofNat_bv, UScalarTy.U32_numBits_eq, UScalarTy.U8_numBits_eq] at this
    exact this
  obtain ⟨w1, _, h⟩ := (bind_eq_ok _ _ _).mp h
  cases wide with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨⟨r, w2⟩, hcp, h⟩ := (bind_eq_ok _ _ _).mp h
    cases r with
    | Err e => branch_err e
    | Ok u =>
    branch_ok u
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    cases u
    exact ⟨rfl, hm', _, w1, hcp, fun _ => by (simp only [UScalar.bv_or, UScalar.bv_and, UScalar.ofNatCore_bv, U32.ofNat_bv, UScalarTy.U32_numBits_eq, UScalarTy.U8_numBits_eq]) <;> (first | rfl | bitblast), fun h => by simp at h⟩
  | true =>
    simp only [ite_true] at h
    obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
    have vi4 := uadd_val hi4
    obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
    cases o with
    | none =>
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      simp at h
    | some g1 =>
    dsimp only at h
    obtain ⟨mk, hmk, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      simp at h
    rename_i hm2
    obtain ⟨i12, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨w2, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨r, w3⟩, hcp, h⟩ := (bind_eq_ok _ _ _).mp h
    cases r with
    | Err e => branch_err e
    | Ok u =>
    branch_ok u
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    cases u
    obtain ⟨mw, hmw, vmw⟩ := movk_bv (UScalar.cast .U8 (want &&& 31#u32)) 0#u32
    rw [hmw] at hmk
    have emk := Result.ok_injective hmk
    subst emk
    obtain ⟨hle, hk⟩ := rd32_spec ho
    have hc : (UScalar.cast .Usize here).val = here.val := VerifyStepAddr.cast_usize_u32 here
    rw [vi4, hc] at hle hk
    refine ⟨rfl, hm', _, w2, hcp, fun h => by simp at h, fun _ => ⟨g1, ?_, ?_, ?_, ?_⟩⟩
    · simpa [alloc.vec.Vec.deref] using hle
    · intro k hk4; simpa [alloc.vec.Vec.deref] using hk k hk4
    · have : g1 &&& 4292870175#u32 = mw &&& 4292870175#u32 :=
        UScalar.eq_of_val_eq (by simpa using hm2)
      have key : g1.bv &&& 0xFFE0001F#32 = mw.bv &&& 0xFFE0001F#32 := by
        have := congrArg UScalar.bv this
        simpa only [UScalar.bv_or, UScalar.bv_and, UScalar.ofNatCore_bv, U32.ofNat_bv, UScalarTy.U32_numBits_eq, UScalarTy.U8_numBits_eq] using this
      rw [vmw] at key
      rw [key]
      simp only [UScalar.cast, UScalar.bv_or, UScalar.bv_and, UScalar.ofNatCore_bv, U32.ofNat_bv, UScalarTy.U32_numBits_eq, UScalarTy.U8_numBits_eq]
      bitblast
    · (simp only [UScalar.bv_or, UScalar.bv_and, UScalar.ofNatCore_bv, U32.ofNat_bv, UScalarTy.U32_numBits_eq, UScalarTy.U8_numBits_eq]) <;> (first | rfl | bitblast)

/-! ## The expectation -/

/-- The id words of `emit_primitive_id dst _ wide` with zero immediates. -/
def primWords (d : Std.U8) (wide : Bool) : List (BitVec 32) :=
  (0xD2800000#32 ||| (d.bv.setWidth 32 &&& 31#32)) ::
    if wide then [0xF2A00000#32 ||| (d.bv.setWidth 32 &&& 31#32)] else []

/-- `emit_primitive_id` on an empty buffer writes `primWords` and records one id field at 0. -/
theorem a64_emit_prim_fix (e : encode.aarch64.A64Emitter)
    (fixups : alloc.vec.Vec encode.prim_table.PrimFixup) (d : Std.U8) (l : Std.U32) (wide : Bool)
    (he : e.buf.val = []) (hf : fixups.val = []) :
    ∃ e' fixups', encode.aarch64.emit_primitive_id e fixups d l wide = ok (e', fixups') ∧
      e'.buf.val = ((primWords d wide).map le32).flatten ∧
      fixups'.val = [{ pos := 0#u32, «local» := l }] := by
  have hpos : encode.aarch64.A64Emitter.pos e = ok 0#u32 := by
    unfold encode.aarch64.A64Emitter.pos
    show ok (UScalar.cast .U32 (alloc.vec.Vec.len e.buf)) = ok 0#u32
    congr 1
    apply UScalar.eq_of_val_eq
    simp [alloc.vec.Vec.len, he]
  obtain ⟨a, ha, va⟩ := movz_bv d 0#u32
  obtain ⟨e1, he1, hb1⟩ := w_spec e a (by rw [he]; simp [U32.max_eq])
  have va' : a.bv = 0xD2800000#32 ||| (d.bv.setWidth 32 &&& 31#32) := by
    rw [va]; (simp only [UScalar.bv_or, UScalar.bv_and, UScalar.ofNatCore_bv, U32.ofNat_bv]) <;>
      (first | rfl | simp | bitblast)
  unfold encode.aarch64.emit_primitive_id
  rw [hpos, bind_ok, push_ok _ _ (by rw [hf]; simp [U32.max_eq])]
  cases wide with
  | false =>
    refine ⟨e1, _, by simp only [ha, he1, bind_ok, Bool.false_eq_true, ite_false]; try rfl, ?_,
      by simp [alloc.vec.Vec.from_val, hf]⟩
    rw [hb1, he, va']
    simp [primWords]
  | true =>
    obtain ⟨b, hb, vb⟩ := movk_bv d 0#u32
    obtain ⟨e2, he2, hb2⟩ := w_spec e1 b (by rw [hb1, he]; simp [le32, U32.max_eq])
    have vb' : b.bv = 0xF2A00000#32 ||| (d.bv.setWidth 32 &&& 31#32) := by
      rw [vb]; (simp only [UScalar.bv_or, UScalar.bv_and, UScalar.ofNatCore_bv, U32.ofNat_bv]) <;>
        (first | rfl | simp | bitblast)
    refine ⟨e2, _, by simp only [ha, he1, hb, he2, bind_ok, ite_true]; try rfl, ?_,
      by simp [alloc.vec.Vec.from_val, hf]⟩
    rw [hb2, hb1, he, va', vb']
    simp [primWords]

/-- `a64_rule` on a `PrimDesc` step: `emit_primitive_id`, nothing else touched. -/
theorem a64_rule_prim_emit {f : mach.PhysMachFunction} {s : encode.verify.Step}
    {em em' : encode.verify.a64.A64Em} {state state' : encode.verify.a64.State} {wide : Bool}
    {r : core.result.Result Std.Usize BeamcCore.Opt.CompileError} {d : Std.U8} {l : Std.U32}
    (hk : s.kind = encode.verify.STEP_PRIM) (hop : f.ops.val[s.first.val]? = some (.PrimDesc d l))
    (he : em.e.buf.val = []) (hpf : em.prim_fixups.val = [])
    (hr : encode.verify.a64.a64_rule f s em state wide = ok (r, em', state')) :
    r = .Ok 1#usize ∧ em'.st = em.st ∧ em'.relocs = em.relocs ∧ em'.tbz = em.tbz ∧
      em'.fields = em.fields ∧ em'.e.buf.val = ((primWords d wide).map le32).flatten ∧
      em'.prim_fixups.val = [{ pos := 0#u32, «local» := l }] := by
  have hix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.MachOp) f.ops
      (UScalar.cast .Usize s.first) = ok (.PrimDesc d l) := vec_index_at f.ops _ _ (by simpa using hop)
  unfold encode.verify.a64.a64_rule at hr
  rw [if_neg (by rw [hk]; unfold encode.verify.STEP_PRIM encode.verify.STEP_GROW; decide),
    if_neg (by rw [hk]; unfold encode.verify.STEP_PRIM encode.verify.STEP_GROW_CALL; decide),
    if_neg (by rw [hk]; unfold encode.verify.STEP_PRIM encode.verify.STEP_A64_PRIM_SITE; decide),
    if_pos hk] at hr
  unfold encode.verify.a64.rule_prim at hr
  simp only [lift, bind_ok, hix] at hr
  obtain ⟨e', fx', hem, hbuf, hfx⟩ := a64_emit_prim_fix em.e em.prim_fixups d l wide he hpf
  rw [hem, bind_ok] at hr
  have hr' := Result.ok_injective hr
  simp only [Prod.mk.injEq] at hr'
  obtain ⟨rfl, rfl, -⟩ := hr'
  exact ⟨rfl, rfl, rfl, rfl, rfl, hbuf, hfx⟩

theorem step_loop4_one (wide : Bool) (v : alloc.vec.Vec encode.prim_table.PrimFixup) (q l : Std.U32)
    (hv : v.val = [{ pos := q, «local» := l }]) (fields : alloc.vec.Vec encode.verify.a64.Field)
    (hfl : fields.val.length + 1 ≤ U32.max) :
    ∃ r, encode.verify.a64.expect_step_loop4 wide v fields 0#usize = ok r ∧
      r.val = fields.val ++ [.Prim q l wide] := by
  have hmax := usize_max_ge
  have hix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice encode.prim_table.PrimFixup)
      v 0#usize = ok { pos := q, «local» := l } := vec_index_at v _ _ (by simp [hv])
  obtain ⟨k1, hk1, vk1⟩ := uadd_ok (0#usize : Std.Usize) 1#usize (by simp; omega)
  have hlt : (0#usize : Std.Usize) < alloc.vec.Vec.len v := by
    show (0#usize : Std.Usize).val < v.val.length; simp [hv]
  have hge : ¬ (k1 < alloc.vec.Vec.len v) := by
    intro h; have : k1.val < v.val.length := h; simp [hv] at this vk1; omega
  unfold encode.verify.a64.expect_step_loop4
  rw [loop]
  simp only [encode.verify.a64.expect_step_loop4.body, hlt, ite_true, hix, bind_ok,
    push_ok _ _ hfl, hk1]
  rw [loop]
  simp only [encode.verify.a64.expect_step_loop4.body, hge, ite_false, bind_ok]
  exact ⟨_, rfl, by simp only [alloc.vec.Vec.from_val]⟩

open VerifyA64 in
set_option maxHeartbeats 800000 in
/-- **`expect_step` on a `PrimDesc` step**: `primWords` with one `Prim` field at 0, no safepoint;
`wide` is the step's `aux` bit 1. -/
theorem expect_a64_prim {prog : mach.PhysMachProgram} {f : mach.PhysMachFunction}
    {s : encode.verify.Step} {state state' : encode.verify.a64.State}
    {ex : encode.verify.a64.Expect} {d : Std.U8} {l : Std.U32}
    (hk : s.kind = encode.verify.STEP_PRIM) (hc : s.count = 1#u32)
    (hop : f.ops.val[s.first.val]? = some (.PrimDesc d l))
    (h : encode.verify.a64.expect_step prog f s state = ok (.Ok ex, state')) :
    ex.bytes.val = ((primWords d (s.aux &&& 2#u8 != 0#u8)).map le32).flatten ∧
      ex.fields.val = [.Prim 0#u32 l (s.aux &&& 2#u8 != 0#u8)] ∧ ex.sps.val = [] := by
  have hmax := usize_max_ge
  have hE : EnvEffectOp (.PrimDesc d l) := trivial
  have hcnt : UScalar.cast .Usize s.count = 1#usize := UScalar.eq_of_val_eq (by rw [hc]; simp)
  have hop' : (alloc.vec.Vec.deref f.ops).val[(UScalar.cast .Usize s.first).val]? =
      some (.PrimDesc d l) := by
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
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective (hi2 : ok (s.aux &&& 2#u8) = ok i2)
  obtain ⟨e0, he0, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective (he0 : ok { buf := alloc.vec.Vec.new Std.U8 } = ok e0)
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [VerifyEnvKind0.label_only_env (by simpa [alloc.vec.Vec.deref] using hop) hE] at hb
  cases Result.ok_injective hb
  rw [if_neg (by simp)] at h
  obtain ⟨v, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, em, state1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rfl, hst, hrel, htbz, hfl, hbuf, hpf⟩ := a64_rule_prim_emit hk hop
    (by simp [alloc.vec.Vec.new]) (by simp [alloc.vec.Vec.new]) hr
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
  obtain ⟨r4, hr4, vr4⟩ := step_loop4_one (s.aux &&& 2#u8 != 0#u8) _ 0#u32 l hpf em.fields
    (by rw [hfl]; simp [alloc.vec.Vec.new, U32.max_eq])
  rw [hr4] at hfl4
  cases Result.ok_injective hfl4
  obtain ⟨fl5, hfl5, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [step_loop5_nil _ (by rw [hrel]; rfl)] at hfl5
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
  refine ⟨hbuf, ?_, hsv⟩
  simp only [vr4, hfl]
  simp [alloc.vec.Vec.new]

/-! ## `check_step` with the id field -/

theorem le32_inj {a b : BitVec 32} (h : ∀ k < 4, (le32 a)[k]? = (le32 b)[k]?) : a = b := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  simp only [le32, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
    UScalar.mk.injEq] at h0 h1 h2 h3
  rw [← BeamcProofs.X86.le32val_le32 a, ← BeamcProofs.X86.le32val_le32 b, h0, h1, h2, h3]

theorem u32_add_zero (x : Std.U32) : x + 0#u32 = ok x := by
  obtain ⟨z, hz, vz⟩ := uadd_ok x 0#u32 (by scalar_tac)
  rw [hz]
  congr 1
  exact UScalar.eq_of_val_eq (by simp at vz; omega)

theorem field_index_prim0 {fields : Slice encode.verify.a64.Field} {l : Std.U32} {wide : Bool}
    (hf : fields.val = [.Prim 0#u32 l wide]) :
    encode.verify.a64.field_index fields 0#u32 = ok 0#usize := by
  have hmax := usize_max_ge
  have hix : Slice.index_usize fields 0#usize = ok (.Prim 0#u32 l wide) :=
    slice_index_ok' fields _ _ (by simp [hf])
  obtain ⟨k1, hk1, vk1⟩ := uadd_ok (0#usize : Std.Usize) 1#usize (by simp; omega)
  have hlt : (0#usize : Std.Usize) < Slice.len fields := by
    show (0#usize : Std.Usize).val < fields.val.length; simp [hf]
  have hge : ¬ (k1 < Slice.len fields) := by
    intro h; have : k1.val < fields.val.length := h; simp [hf] at this vk1; omega
  unfold encode.verify.a64.field_index encode.verify.a64.field_index_loop
  rw [loop]
  simp only [encode.verify.a64.field_index_loop.body, hlt, ite_true, hix, bind_ok,
    encode.verify.a64.field_pos, ite_true, hk1]
  rw [loop]
  simp only [encode.verify.a64.field_index_loop.body, hge, ite_false, bind_ok]

/-- **`check_word` at the id field**: the word at `pc` is read and handed to `field_prim`. -/
theorem check_word_prim {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {pc : Std.U32} {ex : encode.verify.a64.Expect} {w0 : BitVec 32} {rest : List Std.U8}
    {l : Std.U32} {wide : Bool} {t : Std.U32 × Std.U32 × Bool}
    (hb : ex.bytes.val = le32 w0 ++ rest) (hf : ex.fields.val = [.Prim 0#u32 l wide])
    (h : encode.verify.a64.check_word prog out prims w fi pc ex 0#u32 0#u32 = ok (.Ok t, w')) :
    t = ((if wide then 8#u32 else 4#u32), 0#u32, true) ∧ ∃ want got : Std.U32,
      want.bv = w0 ∧ pc.val + 4 ≤ out.text.val.length ∧
      (∀ k < 4, out.text.val[pc.val + k]? = (le32 got.bv)[k]?) ∧
      encode.verify.a64.field_prim prog out prims w fi pc want got (.Prim 0#u32 l wide) =
        ok (.Ok 4#u32, w') := by
  have hmax := usize_max_ge
  unfold encode.verify.a64.check_word at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none =>
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  | some v =>
  obtain ⟨hlv, hkv⟩ := rd32_spec ho
  have hv : v.bv = w0 := by
    apply le32_inj; intro k hk
    have := hkv k hk
    simp only [alloc.vec.Vec.deref, Slice.from_val] at this
    rw [hb] at this
    have e0 : (UScalar.cast .Usize (0#u32 : Std.U32)).val + k = k := by simp
    rw [e0, List.getElem?_append_left (by simp [le32]; omega)] at this
    exact this.symm
  dsimp only at h
  simp only [lift, bind_ok, u32_add_zero] at h
  obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o1 with
  | none =>
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  | some g =>
  obtain ⟨hlg, hkg⟩ := rd32_spec ho1
  have hc : (UScalar.cast .Usize pc).val = pc.val := VerifyStepAddr.cast_usize_u32 pc
  rw [hc] at hlg hkg
  dsimp only at h
  obtain ⟨fk, hfk, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [field_index_prim0 (by simpa [alloc.vec.Vec.deref] using hf)] at hfk
  cases Result.ok_injective hfk
  rw [if_neg (by intro h0; have := congrArg UScalar.val h0; simp [alloc.vec.Vec.len, hf] at this)] at h
  obtain ⟨fd, hfd, h⟩ := (bind_eq_ok _ _ _).mp h
  have hfd' : fd = .Prim 0#u32 l wide := by
    obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hfd; simp [hf]
  subst hfd'
  obtain ⟨⟨r, w1⟩, hfpr, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [encode.verify.a64.check_field] at hfpr
  cases r with
  | Err e => branch_err e
  | Ok val =>
  branch_ok val
  obtain ⟨hval, -⟩ := field_prim_spec hfpr
  subst hval
  cases wide <;>
  · simp (disch := decide) only [Bool.false_eq_true, ite_false, ite_true, bind_ok] at h
    obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨z, hz, vz⟩ := usub_ok (4#u32 : Std.U32) 4#u32 (by simp)
    rw [hz] at hi4
    have ez := Result.ok_injective hi4
    subst ez
    have : z = 0#u32 := UScalar.eq_of_val_eq (by simp at vz ⊢; omega)
    subst this
    exact ⟨rfl, v, g, hv, by simpa [alloc.vec.Vec.deref] using hlg,
      fun k hk => by simpa [alloc.vec.Vec.deref] using hkg k hk, hfpr⟩


theorem primWords_bytes (d : Std.U8) (wide : Bool) :
    ((primWords d wide).map le32).flatten =
      le32 (0xD2800000#32 ||| (d.bv.setWidth 32 &&& 31#32)) ++
        (if wide then le32 (0xF2A00000#32 ||| (d.bv.setWidth 32 &&& 31#32)) else []) := by
  cases wide <;> simp [primWords]

theorem primWords_len (d : Std.U8) (wide : Bool) :
    ((primWords d wide).map le32).flatten.length = if wide then 8 else 4 := by
  cases wide <;> simp [primWords, le32]

set_option maxHeartbeats 800000 in
/-- **`check_step` on a `PrimDesc` expectation**: one `check_word` at the id field, handed to
`field_prim`, whose walk is the step's result. -/
theorem check_step_prim {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {pc : Std.U32} {ex : encode.verify.a64.Expect} {d : Std.U8} {l : Std.U32} {wide : Bool}
    {n : Std.U32}
    (hb : ex.bytes.val = ((primWords d wide).map le32).flatten)
    (hf : ex.fields.val = [.Prim 0#u32 l wide])
    (h : encode.verify.a64.check_step prog out prims w fi pc ex = ok (.Ok n, w')) :
    ∃ want got : Std.U32, want.bv = 0xD2800000#32 ||| (d.bv.setWidth 32 &&& 31#32) ∧
      pc.val + 4 ≤ out.text.val.length ∧
      (∀ k < 4, out.text.val[pc.val + k]? = (le32 got.bv)[k]?) ∧
      ∃ w0, encode.verify.a64.field_prim prog out prims w0 fi pc want got (.Prim 0#u32 l wide) =
        ok (.Ok 4#u32, w') := by
  have hmax := usize_max_ge
  have hbl := primWords_len d wide
  rw [← hb] at hbl
  have hfe : alloc.vec.Vec.is_empty ex.fields = ok false := by
    simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, hf]
  unfold encode.verify.a64.check_step at h
  simp only [lift, bind_ok, hfe, Bool.false_eq_true, ite_false] at h
  obtain ⟨re, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨w1, extra, hits, run_ok, s1, s2⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if run_ok = true then _ else _) = _ at h
  have hnv : (UScalar.cast .U32 (alloc.vec.Vec.len ex.bytes)).val = if wide then 8 else 4 := by
    rw [← hbl]; simp; cases wide <;> simp at hbl ⊢ <;> omega
  have hpos : (0#u32 : Std.U32) < UScalar.cast .U32 (alloc.vec.Vec.len ex.bytes) := by
    show (0#u32 : Std.U32).val < _; rw [hnv]; cases wide <;> simp
  -- the first word
  unfold encode.verify.a64.check_step_loop1 at hl
  rw [loop] at hl
  obtain ⟨c, hc, hl⟩ := (bind_eq_ok _ _ _).mp hl
  try dsimp only at hc
  unfold encode.verify.a64.check_step_loop1.body at hc
  rw [if_pos hpos, if_pos rfl] at hc
  obtain ⟨⟨r, wa⟩, hcw, hc⟩ := (bind_eq_ok _ _ _).mp hc
  cases r with
  | Err e =>
    -- the loop stops with `run_ok = false`, and `check_step` fails
    have hc := Result.ok_injective hc
    subst hc
    try dsimp only at hl
    rw [loop] at hl
    obtain ⟨c2, hc2, hl⟩ := (bind_eq_ok _ _ _).mp hl
    try dsimp only at hc2
    unfold encode.verify.a64.check_step_loop1.body at hc2
    rw [if_pos hpos] at hc2
    simp only [Bool.false_eq_true, ite_false] at hc2
    cases Result.ok_injective hc2
    have hl := Result.ok_injective hl
    simp only [Prod.mk.injEq] at hl
    obtain ⟨-, -, -, rfl, -, -⟩ := hl
    simp at h
  | Ok t =>
  have hw0 : ex.bytes.val = le32 (0xD2800000#32 ||| (d.bv.setWidth 32 &&& 31#32)) ++
      (if wide then le32 (0xF2A00000#32 ||| (d.bv.setWidth 32 &&& 31#32)) else []) := by
    rw [hb, primWords_bytes]
  obtain ⟨ht, want, got, hwant, hle, hk, hfp⟩ := check_word_prim (ex := ex) hw0 hf hcw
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
  -- the loop ends
  try dsimp only at hl
  rw [loop] at hl
  obtain ⟨c2, hc2, hl⟩ := (bind_eq_ok _ _ _).mp hl
  try dsimp only at hc2
  unfold encode.verify.a64.check_step_loop1.body at hc2
  have hge : ¬ (p1 < UScalar.cast .U32 (alloc.vec.Vec.len ex.bytes)) := by
    intro hh; have : p1.val < _ := hh; rw [hnv, vp1] at this; cases wide <;> simp at this
  rw [if_neg hge] at hc2
  cases Result.ok_injective hc2
  have hl := Result.ok_injective hl
  simp only [Prod.mk.injEq] at hl
  obtain ⟨rfl, rfl, rfl, rfl, -, -⟩ := hl
  -- `check_step`'s tail
  have hits1 : h1 = 1#usize := UScalar.eq_of_val_eq (by simp at vh1 ⊢; omega)
  have hextra : e1 = 0#u32 := UScalar.eq_of_val_eq (by simp at ve1 ⊢; omega)
  subst hits1 hextra
  rw [if_pos rfl] at h
  rw [if_neg (by simp [alloc.vec.Vec.len, hf])] at h
  rw [if_neg (by simp)] at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  exact ⟨want, got, hwant, hle, hk, w, hfp⟩

/-! ## At the step address -/

/-- **`PrimDesc` on AArch64 at the validator's step address.** The words there are
`movz dst, #lo` (and `movk dst, #hi, lsl 16` when the step's `aux` marks a wide id), with
`lo` / `hi` the id fields `verify_encoded` checked against the primitive table row of the
function's descriptor `l` (`check_prim`); under `env.prims l` equal to that id they implement
the op. -/
theorem verify_encoded_layout_primDesc_a64 {prog : mach.PhysMachProgram}
    {out : encode.CompiledProgram} {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = .LinuxAArch64 ∨ out.target = .MacOSAArch64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    {fi : Std.Usize} {f : mach.PhysMachFunction} {ss : alloc.vec.Vec encode.verify.Step}
    (hf : prog.functions.val[fi.val]? = some f) (hss : wit.steps.val[fi.val]? = some ss)
    {j : Nat} {st : encode.verify.Step} {d : Std.U8} {l : Std.U32} (hst : ss.val[j]? = some st)
    (hk : st.kind = encode.verify.STEP_PRIM) (hc : st.count = 1#u32)
    (hop : f.ops.val[st.first.val]? = some (.PrimDesc d l)) (hd : A64Reg d.val) :
    ∃ (lo hi : BitVec 16) (ws : List (BitVec 32)),
      CodeAt out.text.val (EncodeVerify.stepAddr addrs fi.val j) ws ∧
      ws.map decodeA64 =
        (a64PrimInsts (d.bv.setWidth 5) lo hi (st.aux &&& 2#u8 != 0#u8)).map some ∧
      BlockA64 ws (effOp (.PrimDesc d l))
        (fun m => EffPre (.PrimDesc d l) m ∧
          m.env.prims l = a64PrimId lo hi (st.aux &&& 2#u8 != 0#u8)) ∧
      ∃ (id : Std.U32) (w0 w1 : encode.verify.Walk),
        encode.verify.check_prim prog out wit.prims w0 fi l id = ok (.Ok (), w1) ∧
        id.bv.setWidth 64 = a64PrimId lo hi (st.aux &&& 2#u8 != 0#u8) := by
  obtain ⟨pc, pre, hsa, hpx, hpl⟩ := VerifyEnvKind0.layout_placed_a64 ht h hf hss hst
  rw [hsa]
  obtain ⟨ex, hpre, _, _, hex⟩ := VerifyEnvKind0.prepare_env_a64 hf hpx
    (by simpa [alloc.vec.Vec.deref] using hst)
  obtain ⟨hbs, hfs, _⟩ := expect_a64_prim hk hc hop hex
  obtain ⟨w0, n, w1, hcb⟩ := hpl ex hpre
  obtain ⟨want, got, hwant, hle, hkg, wf, hfp⟩ := check_step_prim hbs hfs hcb
  obtain ⟨-, hm, id, wp, hcp, hlo, hwide⟩ := field_prim_spec hfp
  have hz : decodeA64 got.bv = some (.movWide 2 (d.bv.setWidth 5) ((got.bv >>> 5).setWidth 16) 0) :=
    movz_patched d.bv got.bv (by rw [hm, hwant])
  generalize hw : (st.aux &&& 2#u8 != 0#u8) = wide at *
  cases wide with
  | false =>
    refine ⟨(got.bv >>> 5).setWidth 16, 0, [got.bv], ?_, by simp [a64PrimInsts, hz],
      a64_primDesc_block d l _ _ false hd (by simp [a64PrimInsts, hz]),
      id, wp, w1, hcp, by rw [hlo rfl, prim_id_lo]⟩
    refine codeAt_of_prefix (prefix_of_getElem? ?_ fun q hq => ?_) (by omega)
    · simp [le32]; omega
    · simp [le32] at hq
      rw [List.getElem?_drop]
      have := hkg q (by omega)
      rw [this]; simp
  | true =>
    obtain ⟨g1, hle1, hk1, hm1, hid⟩ := hwide rfl
    have hz1 : decodeA64 g1.bv =
        some (.movWide 3 (d.bv.setWidth 5) ((g1.bv >>> 5).setWidth 16) 1) :=
      movk_patched d.bv g1.bv (by
        rw [hm1, hwant]
        bitblast)
    refine ⟨(got.bv >>> 5).setWidth 16, (g1.bv >>> 5).setWidth 16, [got.bv, g1.bv], ?_,
      by simp [a64PrimInsts, hz, hz1],
      a64_primDesc_block d l _ _ true hd (by simp [a64PrimInsts, hz, hz1]),
      id, wp, w1, hcp, by rw [hid, prim_id_wide]⟩
    refine codeAt_of_prefix (prefix_of_getElem? ?_ fun q hq => ?_) (by omega)
    · simp [le32]; omega
    · simp [le32] at hq
      rw [List.getElem?_drop]
      by_cases hq4 : q < 4
      · rw [hkg q hq4]
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil]
        rw [List.getElem?_append_left (by simp [le32]; omega)]
      · obtain ⟨k, rfl⟩ : ∃ k, q = k + 4 := ⟨q - 4, by omega⟩
        have := hk1 k (by omega)
        rw [show pc.val + (k + 4) = pc.val + 4 + k by omega, this]
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil]
        rw [List.getElem?_append_right (by simp [le32])]
        simp [le32]

end BeamcProofs.Sim.VerifyEnvPrimA64
