/-
Workflow E, E4 (x86-64, narrow build): the stack-growth steps (`STEP_GROW_CALL`, `GrowStack`). The
verifier's `x86_rule_grow_call` emits `thunk_calls::x86_grow_stack fr`, `MovRI r10 fr` then
`CallFunc (GrowStack thunk)`, each with `emit_op`: `mov r10, fr` then `call rel32` whose field is
the thunk's fixup, which `field_func` checks as the thunk's `X86PcRel32` relocation.
-/
import BeamcProofs.Sim.MachToIsa.VerifyRtX86
import BeamcProofs.Sim.MachToIsa.X86EmitOpIn

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyLocalX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyEnvField (fieldPos check_bytes_fields)

/-- The bytes of a grow step: `mov r10, v` (`v = fr`) then `call rel32` with a zero field, the
field `o` bytes in. -/
def GrowBytes (fr : Std.U32) (bs : List Std.U8) (o : Nat) : Prop :=
  ∃ (mv : List Std.U8) (v : Std.U64), bs = mv ++ call32Bytes 0 ∧ o = mv.length + 1 ∧
    0 < mv.length ∧ mv.length ≤ 10 ∧ v.val = fr.val ∧
    BlockInX86 mv (effOp (.MovRI 10#u8 v)) (EffPre (.MovRI 10#u8 v)) ∧
    ∃ b2 b3 b4 b5 : Std.U8, mv = [65#u8, 186#u8, b2, b3, b4, b5]

/-- `mov r10, imm` with `imm < 2^32` is `mov r10d, imm32`: `41 BA` and the 4 immediate bytes. -/
theorem mov_ri_r10_emits (e : Em) (imm : Std.U64) (h : e.buf.val.length + 10 ≤ U32.max)
    (ha : imm.val ≤ 4294967295) :
    ∃ b2 b3 b4 b5 : Std.U8,
      Emits (encode.x86_64.X86Emitter.mov_ri e 10#u8 imm) e [65#u8, 186#u8, b2, b3, b4, b5] := by
  have c1 : (1#i64 <<< 31#i32 : Result Std.I64) = ok 2147483648#i64 := by
    change IScalar.shiftLeft_IScalar (1#i64 : Std.I64) (31#i32 : Std.I32) = _
    simp only [IScalar.shiftLeft_IScalar, IScalar.shiftLeft,
      show (31#i32 : Std.I32).val = 31 by decide, show (31#i32 : Std.I32).toNat = 31 by decide,
      IScalarTy.I64_numBits_eq, Nat.reduceLT, ite_true]
    congr 1
  have c2 : (-. (2147483648#i64) : Result Std.I64) = ok (-2147483648)#i64 := by
    obtain ⟨z, hz, hv⟩ := ineg_ok (2147483648#i64 : Std.I64) (by decide)
    have hval : z.val = ((-2147483648)#i64 : Std.I64).val := hv.trans (by decide)
    rw [hz, IScalar.eq_of_val_eq hval]
  obtain ⟨x, hx, hx186⟩ : ∃ x : Std.U8, (184#u8 + (10#u8 &&& 7#u8) : Result Std.U8) = ok x ∧
      x = 186#u8 := ⟨_, add_b8 10#u8, by first | rfl | decide⟩
  have hr : rexBytes false 0#u8 0#u8 10#u8 false = [65#u8] := by
    unfold rexBytes rexByte; decide
  unfold encode.x86_64.X86Emitter.mov_ri
  simp (disch := decide) only [lift, bind_ok, hx, c1, c2]
  have hle : imm ≤ 4294967295#u64 := by
    show imm.val ≤ (4294967295#u64 : Std.U64).val; simpa using ha
  simp only [hle, ite_true]
  obtain ⟨a, b, c, d, hl4⟩ : ∃ a b c d : Std.U8,
      le32 (UScalar.cast .U32 imm : Std.U32).bv = [a, b, c, d] := ⟨_, _, _, _, rfl⟩
  refine ⟨a, b, c, d, emits_congr (emits_bind (rex_emits e false 0#u8 0#u8 10#u8 false (by omega))
    (fun e1 he1 => emits_bind (b_emits e1 x (by rw [he1, hr]; simp; omega)) (fun e2 he2 =>
      put_u32_emits e2 (UScalar.cast .U32 imm) (by rw [he2, he1, hr]; simp; omega)))) ?_⟩
  rw [hr, hx186, hl4]
  rfl

/-- `x86_rule` on a `GROW_CALL` step over `GrowStack fr`: `mov r10, fr` then the grow thunk's
`call rel32`, with one function fixup at the call's field. -/
theorem x86_rule_grow_func {f : mach.PhysMachFunction} {s : encode.verify.Step}
    {em em' : encode.verify.X86Em} {sites sites' : encode.native.cold_copies.Sites}
    {rel rel' : alloc.vec.Vec encode.Relocation}
    {r : core.result.Result Std.Usize BeamcCore.Opt.CompileError} {fr : Std.U32}
    (hgk : s.kind = encode.verify.STEP_GROW_CALL)
    (hop : f.ops.val[s.first.val]? = some (.GrowStack fr))
    (hl : em.e.buf.val.length + 21 ≤ U32.max) (hff : em.st.func_fixups.val.length + 1 ≤ U32.max)
    (hr : encode.verify.x86_rule f s em sites rel false = ok (r, em', sites', rel')) :
    ∃ g, abi_names.native_thunk.NativeThunk.func_id .GrowStack = ok g ∧ r = .Ok 1#usize ∧
      em'.prim_fixups = em.prim_fixups ∧ em'.table_fields = em.table_fields ∧ rel' = rel ∧
      ∃ (p : Std.U32) (o : Nat), o ≤ 16 ∧ p.val = em.e.buf.val.length + o ∧
        em'.st.func_fixups.val = em.st.func_fixups.val ++ [⟨p, g⟩] ∧ em'.st.relocs = em.st.relocs ∧
        em'.st.sym_fixups = em.st.sym_fixups ∧ em'.st.fix_pos = em.st.fix_pos ∧
        em'.st.bad = em.st.bad ∧ ∃ bs, em'.e.buf.val = em.e.buf.val ++ bs ∧ GrowBytes fr bs o := by
  have hix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.MachOp) f.ops
      (UScalar.cast .Usize s.first) = ok (.GrowStack fr) :=
    vec_index_at f.ops _ _ (by simpa using hop)
  unfold encode.verify.x86_rule at hr
  rw [if_neg (by rw [hgk]; simp [encode.verify.STEP_GROW_CALL, encode.verify.STEP_OP]),
    if_pos hgk] at hr
  obtain ⟨⟨r0, em1⟩, hg, hr⟩ := (bind_eq_ok _ _ _).mp hr
  have hr' := Result.ok_injective hr
  simp only [Prod.mk.injEq] at hr'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hr'
  unfold encode.verify.x86_rule_grow_call at hg
  simp only [lift, bind_ok, hix] at hg
  obtain ⟨arr, harr, hg⟩ := (bind_eq_ok _ _ _).mp hg
  unfold encode.thunk_calls.x86_grow_stack encode.thunk_calls.thunk_call at harr
  simp only [lift, bind_ok] at harr
  obtain ⟨mo, hmo, harr⟩ := (bind_eq_ok _ _ _).mp harr
  cases Result.ok_injective harr
  obtain ⟨g, hgid, hmo⟩ := (bind_eq_ok _ _ _).mp hmo
  cases Result.ok_injective hmo
  try simp only [lift, bind_ok] at hg
  set v : Std.U64 := core.convert.num.FromU64U32.from fr with hv
  set sl : Slice mach.MachOp := Array.to_slice (Array.make 2#usize
    [mach.MachOp.MovRI abi_names.native_thunk.X86_GROW_FRAME v, mach.MachOp.CallFunc g mach.NO_SAFEPOINT])
    with hsl
  have h10 : abi_names.native_thunk.X86_GROW_FRAME = 10#u8 := by
    simp [abi_names.native_thunk.X86_GROW_FRAME]
  obtain ⟨e1, mv, run1, buf1, len1, blk⟩ := x86_emit_op_straightIn em.e em.st sl 0#usize 0#u32
    (.MovRI 10#u8 v) (by simp [hsl, h10, Array.to_slice, Array.make]) trivial
    (by show (10#u8 : Std.U8).val < 16; decide) (by omega)
  -- `mov r10, v` writes at least one byte
  have hmv0 : 0 < mv.length := by
    obtain ⟨bs', ix, ⟨e', he', hb'⟩, -, hd', -, -⟩ := mov_ri_spec em.e 10#u8 v (by omega)
    have hrun' : encode.x86_64.emit_op em.e em.st sl 0#usize 0#u32 = ok (1#usize, e', em.st) := by
      unfold encode.x86_64.emit_op
      rw [slice_index_ok' sl 0#usize (.MovRI 10#u8 v) (by simp [hsl, h10, Array.to_slice, Array.make])]
      simp only [bind_ok, he']
    rw [run1] at hrun'
    have e1e := Result.ok_injective hrun'
    simp only [Prod.mk.injEq] at e1e
    obtain ⟨-, rfl, -⟩ := e1e
    have hmb : mv = bs' := by
      have := buf1.symm.trans hb'
      exact List.append_cancel_left this
    subst hmb
    rcases mv with _ | ⟨b0, rest⟩
    · simp [decodeX86] at hd'
    · simp
  -- `fr < 2^32`: `mov r10d, imm32`
  have hmvb : ∃ b2 b3 b4 b5 : Std.U8, mv = [65#u8, 186#u8, b2, b3, b4, b5] := by
    obtain ⟨b2, b3, b4, b5, e', he', hb'⟩ := mov_ri_r10_emits em.e v (by omega)
      (by rw [hv, core.convert.num.FromU64U32.from_val_eq fr]; have := fr.hBounds; scalar_tac)
    have hrun' : encode.x86_64.emit_op em.e em.st sl 0#usize 0#u32 = ok (1#usize, e', em.st) := by
      unfold encode.x86_64.emit_op
      rw [slice_index_ok' sl 0#usize (.MovRI 10#u8 v) (by simp [hsl, h10, Array.to_slice, Array.make])]
      simp only [bind_ok, he']
    rw [run1] at hrun'
    have e1e := Result.ok_injective hrun'
    simp only [Prod.mk.injEq] at e1e
    obtain ⟨-, rfl, -⟩ := e1e
    exact ⟨b2, b3, b4, b5, List.append_cancel_left (buf1.symm.trans hb')⟩
  obtain ⟨⟨a1, xe1, os1⟩, ha1, hg⟩ := (bind_eq_ok _ _ _).mp hg
  rw [run1] at ha1
  have ha1' := Result.ok_injective ha1
  simp only [Prod.mk.injEq] at ha1'
  obtain ⟨rfl, rfl, rfl⟩ := ha1'
  obtain ⟨e2, pos, after, ff, sps, run2, buf2, hpos, hffv, -, -⟩ :=
    x86_emit_callFunc e1 em.st sl 1#usize 0#u32 g mach.NO_SAFEPOINT
      (by simp [hsl, Array.to_slice, Array.make]) (by rw [buf1, List.length_append]; omega) hff
  obtain ⟨⟨a2, xe2, os2⟩, ha2, hg⟩ := (bind_eq_ok _ _ _).mp hg
  rw [run2] at ha2
  have ha2' := Result.ok_injective ha2
  simp only [Prod.mk.injEq] at ha2'
  obtain ⟨rfl, rfl, rfl⟩ := ha2'
  simp [encode.verify.sel_usize1] at hg
  obtain ⟨rfl, rfl⟩ := hg
  refine ⟨g, hgid, rfl, rfl, rfl, rfl, pos, mv.length + 1, by omega,
    by rw [hpos, buf1, List.length_append]; omega, hffv, rfl, rfl, rfl, rfl, mv ++ call32Bytes 0,
    by show e2.buf.val = _; rw [buf2, buf1]; simp, mv, v, rfl, rfl, hmv0, len1,
    by rw [hv]; exact core.convert.num.FromU64U32.from_val_eq fr, blk, hmvb⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- **The grow thunk has a symbol**. -/
theorem grow_thunk_some {g : Std.U32}
    (h : abi_names.native_thunk.NativeThunk.func_id .GrowStack = ok g) :
    ∃ S, abi_names.native_thunk.thunk_symbol g = ok (some S) := by
  unfold abi_names.native_thunk.NativeThunk.func_id at h
  rw [thunk_first_func_id] at h
  unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol
  rw [thunk_first_func_id]
  simp (config := { decide := true }) [read_discriminant,
    abi_names.native_thunk.NativeThunk.read_discriminant, rt_u32_add, UScalar.add, UScalar.tryMk,
    UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption, lift, IScalar.hcast_val_eq] at h
  subst h
  simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
    UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption]
  simp [alloc.string.String.Insts.CoreConvertFromShared0Str.from]

/-- **`X86GrowCallAt`** (E4, x86-64, narrow build): a `GrowStack fr` op on a `GROW_CALL` step is
`mov r10, fr` (`mv`) then `call rel32` with a zero field at `encAddr`; the field carries an
`X86PcRel32` relocation to the grow thunk's symbol, and the next op is `|mv| + 5` bytes on. -/
theorem layout_growCall {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit)
    (hkind : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (fr : Std.U32),
      prog.functions.val[i]? = some f →
      wit.steps.val[i]? = some v → v.val[j]? = some st →
      f.ops.val[st.first.val]? = some (.GrowStack fr) → st.kind = encode.verify.STEP_GROW_CALL) :
    ∀ i, i < prog.functions.val.length → ∀ k fr,
      (BeamcProofs.Sim.fnOps prog i)[k]? = some (.GrowStack fr) →
      ∃ (g : Std.U32) (S : String) (mv : List Std.U8) (v : Std.U64),
        abi_names.native_thunk.NativeThunk.func_id .GrowStack = ok g ∧
        abi_names.native_thunk.thunk_symbol g = ok (some S) ∧
        0 < mv.length ∧ mv.length ≤ 10 ∧ v.val = fr.val ∧
        BlockInX86 mv (effOp (.MovRI 10#u8 v)) (EffPre (.MovRI 10#u8 v)) ∧
        X86BytesAt out.text.val (encAddr out addrs i k) (mv ++ call32Bytes 0) ∧
        RelocAtX86 out.relocs.val (encAddr out addrs i k + mv.length + 1) S ∧
        encAddr out addrs i (k + 1) = encAddr out addrs i k + mv.length + 5 := by
  obtain ⟨pre, Ws, Cs, H⟩ := layout_ops ht h hw
  intro i hi k fr hop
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
  have hop' : f.ops.val[st.first.val]? = some (.GrowStack fr) := by rw [hfirst]; exact hop
  have hout := hw.out_none _ v k st hv hst
  have hkd := hkind _ _ v k st fr hf hv hst hop'
  have hnb : encode.verify.op_is_branch (.GrowStack fr) = ok false := by
    simp [encode.verify.op_is_branch]
  obtain ⟨ex, sites1, rfl, hex⟩ := prepare_step_gen hop' hnb
    (by rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_FIRST])
    (by rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_NEXT]) hstep
  obtain ⟨g, bs, r, hgid, hbs, hfs, mv, vv, hbsv, hro, hmv0, hmvl, hvv, hblk, -⟩ := expect_x86_ruleAt
    (P := fun g => abi_names.native_thunk.NativeThunk.func_id .GrowStack = ok g)
    (Q := GrowBytes fr) hc hop' (by intro l he; cases he) (fun _ hff0 hl0 hr =>
      x86_rule_grow_func hkd hop' hl0 (by rw [hff0]; simp [U32.max_eq]) hr) hex
  obtain ⟨S, hS⟩ := grow_thunk_some hgid
  obtain ⟨w0, w1, hcb'⟩ := hcb ex rfl
  have hbl' : bs.length = mv.length + 5 := by
    rw [hbsv, List.length_append]; simp [call32Bytes, le32]
  have hbl : ex.bytes.val.length ≤ U32.max := by rw [hbs, hbl']; simp [U32.max_eq]; omega
  obtain ⟨hle, hout', hfld⟩ := check_bytes_fields (by rw [hfs]; simp) hbl hcb'
  have hn := check_bytes_n_fields (by rw [hfs]; simp) hcb'
  have hnv : len.val = ex.bytes.val.length := by
    rw [hn]; simp; scalar_tac
  obtain ⟨w2, w3, hcf⟩ := hfld (.Func r g) (by rw [hfs]; simp)
  obtain ⟨q, hq, hth, -⟩ := check_field_func hcf
  have hA : encAddr out addrs fi.val k = (Cs fi.val k).cur.val := henc k (by omega)
  have hqv : q.val = encAddr out addrs fi.val k + mv.length + 1 := by rw [hq, hro, hA]; omega
  obtain ⟨rl, hrm, hoff, hsym, hkk, ha⟩ := hth S hS
  have hz := check_field_func_zero hcf hS
  refine ⟨g, S, mv, vv, hgid, hS, hmv0, hmvl, hvv, hblk, ?_,
    ⟨rl, hrm, by rw [hoff, hqv], hsym, hkk, by rw [ha]; rfl⟩, ?_⟩
  · refine x86BytesAt_of_prefix (VerifyEnvPrim.prefix_of_getElem? ?_ fun x hx => ?_) (by omega)
    · rw [List.length_drop, ← hbsv, hbl']; rw [hbs, hbl'] at hle; have := hA; omega
    · rw [List.getElem?_drop]
      by_cases hx1 : mv.length + 1 ≤ x ∧ x < mv.length + 5
      · have hzx := hz (x - (mv.length + 1)) (by omega)
        rw [show (Cs fi.val k).cur.val + r.val + (x - (mv.length + 1)) = encAddr out addrs fi.val k + x by
          rw [hro, hA]; omega] at hzx
        rw [hzx, List.getElem?_append_right (by omega)]
        have : x - mv.length = 1 ∨ x - mv.length = 2 ∨ x - mv.length = 3 ∨ x - mv.length = 4 := by
          omega
        rcases this with h1 | h1 | h1 | h1 <;> rw [h1] <;> rfl
      · have hx' : x < ex.bytes.val.length := by rw [hbs, hbsv]; exact hx
        have := hout' x hx' (fun fl hfl => by
          rw [hfs] at hfl
          simp only [List.mem_singleton] at hfl
          subst hfl
          simp only [fieldPos, hro]
          omega)
        rw [hA, this, hbs, hbsv]
  · rw [henc (k + 1) (by omega), hA, hl, hnv, hbs, hbl']; omega

end BeamcProofs.Sim.VerifyLocalX86
