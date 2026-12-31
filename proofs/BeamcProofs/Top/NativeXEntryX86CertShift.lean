import BeamcProofs.Top.NativeXEntryX86Cert
import BeamcProofs.Sim.MachToIsa.VerifyEntryX86Shift

/-!
# The x-entry stubs past the argument registers from the certified validator (x86-64)

`x86_entry_stub_len_shift`: when `verify_encoded_layout` accepts and function `g` has
`6 ≤ nparams ≤ 256`, its x-entry stub at `xentry` is the six argument loads, the shift loop's
blocks (`shiftOps x86Cfg`, `expected_xentry_shift`), then `jmp rel32` to the function's text
offset; the same placement argument as `x86_entry_stub_len`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyLocalX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err)

theorem x86_entry_stub_bytes {B : List Std.U8} {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {exp : Slice Std.U32} {si si' : Std.Usize} {en en' : encode.verify.Entries}
    {f : mach.PhysMachFunction} {cf : encode.CompiledFunc}
    (h : encode.verify.x86_entry prog out prims w fi exp si en = ok (.Ok (), w', si', en'))
    (hf : prog.functions.val[fi.val]? = some f) (hcf : out.funcs.val[fi.val]? = some cf)
    (hxe : cf.xentry ≠ 0#u32) (hfi : fi.val ≤ U32.max)
    (htext : out.text.val.length ≤ U32.max)
    (hstub : ∀ b fx, encode.x86_64.expected_entry fi f 1#u8 = ok (b, fx) →
      ∃ p : Std.U32, b.val = B ++ jmp32Bytes 0 ∧ p.val = B.length + 1 ∧
        fx.val = [⟨p, UScalar.cast .U32 fi⟩]) :
    ∃ de : BitVec 32,
      X86BytesAt out.text.val cf.xentry.val (B ++ jmp32Bytes de) ∧
      x86Target (cf.xentry.val + B.length) 5 de = some cf.text_offset.val ∧
      ∀ b' fx', encode.x86_64.expected_entry fi f 1#u8 = ok (b', fx') →
        b'.val.length = B.length + 5 := by
  obtain ⟨b, fx, w0, w1, hex, hceb⟩ := x86_entry_xentry h hf hcf hxe
  obtain ⟨p, hb, hp, hfx⟩ := hstub _ _ hex
  obtain ⟨hle, hbytes, hflds⟩ := check_entry_bytes_spec hceb
  simp only [alloc.vec.Vec.deref, Slice.from_val] at hle hbytes hflds
  set L := B.length with hL
  have hfv : (UScalar.cast .U32 fi).val = fi.val := by
    rw [UScalar.cast_val_eq]; simp; rw [U32.max_eq] at hfi; omega
  obtain ⟨q, cf', hq, hcf', htg⟩ := hflds ⟨p, UScalar.cast .U32 fi⟩ (by rw [hfx]; simp)
  simp only [hfv] at hcf'
  rw [hcf, Option.some.injEq] at hcf'
  subst hcf'
  obtain ⟨d, hle4, hbyt, htv⟩ := VerifyBranchLayoutX86.x86_target_val
    (by simpa [alloc.vec.Vec.deref] using htext) htg
  simp only [alloc.vec.Vec.deref, Slice.from_val] at hle4 hbyt
  have hbl : b.val.length = L + 5 := by rw [hb]; simp [jmp32Bytes, le32, hL]
  have hqv : q.val = cf.xentry.val + L + 1 := by simp only at hq; rw [hq, hp]; omega
  refine ⟨d.bv, x86BytesAt_of_prefix (VerifyEnvPrim.prefix_of_getElem? ?_ fun x hx => ?_)
    (by omega), ?_, fun b' fx' hex' => ?_⟩
  · simp [jmp32Bytes, le32, ← hL]; omega
  · rw [List.getElem?_drop]
    have hxl : x < L + 5 := by simpa [jmp32Bytes, le32, ← hL] using hx
    by_cases hfld : L + 1 ≤ x
    · have hk : x - (L + 1) < 4 := by omega
      have := hbyt (x - (L + 1)) hk
      rw [show q.val + (x - (L + 1)) = cf.xentry.val + x by omega] at this
      rw [this]
      simp only [List.getElem?_append_right (by omega : L ≤ x), jmp32Bytes, ← hL]
      rw [show x - L = (x - (L + 1)) + 1 by omega]
      simp
    · have hnf : ¬ InFixup fx.val x := by
        rintro ⟨ff, hm, h1, h2⟩
        rw [hfx] at hm; simp at hm; subst hm; rw [hp] at h1; omega
      rw [hbytes x (by omega) hnf, hb]
      by_cases hxL : x < L
      · rw [List.getElem?_append_left hxL, List.getElem?_append_left hxL]
      · have : x = L := by omega
        subst this
        rw [List.getElem?_append_right (le_refl _), List.getElem?_append_right (le_refl _)]
        simp [jmp32Bytes]
  · unfold x86Target
    have hv : ((cf.xentry.val + L : Nat) : Int) + ((5 : Nat) : Int) + d.bv.toInt =
        (cf.text_offset.val : Int) := by push_cast; omega
    dsimp only
    rw [hv]
    simp
  · rw [hex] at hex'
    have e := Result.ok_injective hex'
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    exact hbl


/-- **The x-entry stub of a function with `6 ≤ nparams ≤ 256`**, placed by the validator: the
six argument loads, the shift loop's blocks (`shiftOps x86Cfg`), then `jmp rel32` to its text. -/
theorem x86_entry_stub_len_shift {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {exp : Slice Std.U32} {si si' : Std.Usize} {en en' : encode.verify.Entries}
    {f : mach.PhysMachFunction} {cf : encode.CompiledFunc}
    (h : encode.verify.x86_entry prog out prims w fi exp si en = ok (.Ok (), w', si', en'))
    (hf : prog.functions.val[fi.val]? = some f) (hcf : out.funcs.val[fi.val]? = some cf)
    (hxe : cf.xentry ≠ 0#u32) (h6 : 6 ≤ f.nparams.val) (hn : f.nparams.val ≤ 256)
    (hfi : fi.val ≤ U32.max) (htext : out.text.val.length ≤ U32.max) :
    ∃ (bss : Nat → List Std.U8) (sb : List (List Std.U8 × mach.MachOp)) (de : BitVec 32),
      (∀ k < 6, XEntryLoad k (bss k)) ∧ (∀ e ∈ sb, BlockInX86 e.1 (effOp e.2)) ∧
      sb.map (·.2) = MachEv.shiftOps x86Cfg 15#u8 10#u8 11#u8 (f.nparams.val - 6) ∧
      X86BytesAt out.text.val cf.xentry.val
        ((List.range 6).flatMap bss ++ sb.flatMap (·.1) ++ jmp32Bytes de) ∧
      x86Target (cf.xentry.val + ((List.range 6).flatMap bss ++ sb.flatMap (·.1)).length) 5 de =
        some cf.text_offset.val ∧
      ∀ b' fx', encode.x86_64.expected_entry fi f 1#u8 = ok (b', fx') →
        b'.val.length = ((List.range 6).flatMap bss ++ sb.flatMap (·.1)).length + 5 := by
  obtain ⟨b0, fx0, -, -, hex0, -⟩ := x86_entry_xentry h hf hcf hxe
  obtain ⟨bss, sb, p0, hloads, hblk, hops, hb0, hp0, hfx0⟩ := expected_xentry_shift h6 hn hex0
  obtain ⟨de, hbytes, htgt, hlen⟩ := x86_entry_stub_bytes
    (B := (List.range 6).flatMap bss ++ sb.flatMap (·.1)) h hf hcf hxe hfi htext
    (fun b fx hex => by
      rw [hex0] at hex
      have e := Result.ok_injective hex
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨p0, hb0, hp0, hfx0⟩)
  exact ⟨bss, sb, de, hloads, hblk, hops, hbytes, htgt, hlen⟩

end BeamcProofs.Sim.VerifyLocalX86

namespace BeamcProofs.Top.XEntryX86Cert

open Aeneas Aeneas.Std Result
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.VerifyLocalX86 (NarrowWit x86Cfg)

/-- The encoder lemmas' shift configuration is `MachEv`'s. -/
theorem x86Cfg_eq : x86Cfg = MachEv.x86ShiftCfg := rfl

open VerifyLocalX86 VerifyStepAddr VerifyCursorX86 in
/-- **Function `fi`'s x-entry stub past the argument registers** (x86-64, narrow witness,
`6 ≤ nparams ≤ 256`): the six loads, the shift loop's blocks and `jmp rel32` to `text_offset` at
`xentry`, and no relocation over its bytes (as `layout_xentry_stub`). -/
theorem layout_xentry_stub_shift {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit) :
    ∀ (i : Nat) (f : mach.PhysMachFunction) (cf : encode.CompiledFunc),
      prog.functions.val[i]? = some f → out.funcs.val[i]? = some cf → cf.xentry ≠ 0#u32 →
      6 ≤ f.nparams.val → f.nparams.val ≤ 256 →
      ∃ (bss : Nat → List Std.U8) (sb : List (List Std.U8 × mach.MachOp)) (de : BitVec 32),
        (∀ k < 6, XEntryLoad k (bss k)) ∧ (∀ e ∈ sb, BlockInX86 e.1 (effOp e.2)) ∧
        sb.map (·.2) = MachEv.shiftOps x86Cfg 15#u8 10#u8 11#u8 (f.nparams.val - 6) ∧
        X86BytesAt out.text.val cf.xentry.val
          ((List.range 6).flatMap bss ++ sb.flatMap (·.1) ++ jmp32Bytes de) ∧
        x86Target (cf.xentry.val + ((List.range 6).flatMap bss ++ sb.flatMap (·.1)).length) 5 de =
          some cf.text_offset.val ∧
        NoRelocIn out.relocs.val cf.xentry.val
          (((List.range 6).flatMap bss ++ sb.flatMap (·.1)).length + 5) ∧
        ∃ fi : Std.Usize, ∃ b fx, fi.val = i ∧ encode.x86_64.expected_entry fi f 1#u8 = ok (b, fx) ∧
          b.val.length = ((List.range 6).flatMap bss ++ sb.flatMap (·.1)).length + 5 := by
  intro i f cf hf hcf hxe h6 hn
  have hnfn := layout_fn_count h
  have hi : i < prog.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  obtain ⟨fi, rfl⟩ := fn_usize hi
  obtain ⟨all, Ws, Cs, wEnd, w1, wv, mx, r, xr, -, -, -, hn0, hEnd, hent, -, -, -, -, hno, hck⟩ :=
    layout_code_ctx ht h hw
  have htext := layout_text_len h
  have hlE : wEnd.cov.val.length = out.text.val.length := by
    rw [hEnd]
    exact (hck _ _ (by omega) le_rfl).2
  obtain ⟨exp, hx⟩ := check_x86_entries_ck hent
  obtain ⟨w0, en0, si0, w2, si2, en2, hxe', hk0, hk2⟩ := hx fi (Nat.zero_le _) (by simpa using hi)
  obtain ⟨b', fx', hex', hm⟩ := x86_entry_marks (by rw [hk0.1]; exact hlE) htext hxe' hf hcf hxe
  obtain ⟨bss, sb, de, hloads, hblk, hops, hbytes, htgt, hlen⟩ :=
    x86_entry_stub_len_shift hxe' hf hcf hxe h6 hn (by omega) htext
  have hbl := hlen b' fx' hex'
  refine ⟨bss, sb, de, hloads, hblk, hops, hbytes, htgt,
    noRelocIn_of_bytes (by omega) fun q hq => ?_, fi, b', fx', rfl, hex', hbl⟩
  exact hno _ (hk2.2 _ (hm q (by omega)))

open VerifyLocalX86 VerifyStepAddr VerifyCursorX86 in
/-- **`XEntryStub` at function `i`'s x-entry** (x86-64, narrow witness, up to `CTX_X_MAX_ARGS`
parameters): for any `MachEv.Prog` `P` whose parameter count of `i` is `f`'s and whose op 0 of `i`
is at `text_offset`, given that no byte of the stub's `L` bytes is a reduction site. At most six
parameters: `xentryStub_of_layout_le`; more: the six loads, the shift loop's blocks
(`layout_xentry_stub_shift`), then the `jmp`. -/
theorem xentryStub_of_layout {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets} {P : Prog} {costs : Nat → Option Nat}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit)
    {i : Nat} {f : mach.PhysMachFunction} {cf : encode.CompiledFunc}
    (hf : prog.functions.val[i]? = some f) (hcf : out.funcs.val[i]? = some cf)
    (hxe : cf.xentry ≠ 0#u32) (hn : f.nparams.val ≤ 256)
    (hnp : P.nparams i = f.nparams.val) (hop0 : opAddrOf P i 0 = cf.text_offset.val) :
    ∃ L, cf.xentry.val + L ≤ out.text.val.length ∧
      (∃ fi : Std.Usize, ∃ b fx, fi.val = i ∧ encode.x86_64.expected_entry fi f 1#u8 = ok (b, fx) ∧
        b.val.length = L) ∧
      ((∀ p, cf.xentry.val ≤ p → p < cf.xentry.val + L → costs p = none) →
        XEntryStub out.text.val out.relocs.val costs F0.AbiWitness.abiReal P cf.xentry.val i) := by
  by_cases h6 : f.nparams.val ≤ 6
  · exact xentryStub_of_layout_le ht h hw hf hcf hxe h6 hnp hop0
  obtain ⟨bss, sb, de, hloads, hblk, hops, hbytes, htgt, hnr, hexp⟩ :=
    layout_xentry_stub_shift ht h hw i f cf hf hcf hxe (by omega) hn
  have hLL : ((List.range 6).flatMap bss ++ sb.flatMap (·.1)).length =
      ((List.range 6).flatMap bss).length + (sb.flatMap (·.1)).length := List.length_append
  have hlen : cf.xentry.val + (((List.range 6).flatMap bss ++ sb.flatMap (·.1)).length + 5) ≤
      out.text.val.length := by
    obtain ⟨pre, post, he, hp⟩ := hbytes
    have := congrArg List.length he
    simp only [List.length_append, jmp32Bytes_length] at this
    omega
  refine ⟨_, hlen, hexp, fun noSite => ?_⟩
  unfold VerifyLocalX86.XEntryLoad at hloads
  choose regOf off hr hd hpos hdec using hloads
  unfold XEntryStub
  rw [hnp, Nat.min_eq_right (by omega : 6 ≤ f.nparams.val)]
  refine ⟨by simp [F0.AbiWitness.abiReal],
    fun k => if hk : k < 6 then regOf k hk else 0#u8,
    fun k => if hk : k < 6 then off k hk else 0#i32, bss, sb, de,
    fun k hk => ?_, hblk, by rw [hops, x86Cfg_eq], hbytes, ?_, ?_⟩
  · simp only [hk, _root_.dite_true]
    refine ⟨x86_args_cArgs k _ (hr k hk), ?_, hpos k hk, hdec k hk⟩
    rw [i32_sext_small _ (104 + 8 * k) (by omega) (hd k hk)]
    simp [F0.AbiWitness.abiReal]
  · rw [hop0, Nat.add_assoc, ← hLL]; exact htgt
  · refine plainZone_of_noRelocIn (by omega) (by omega) (noRelocIn_sub hnr le_rfl (by omega)) ?_
      (fun p h1 h2 => noSite p h1 (by omega))
    intro bs ins hb hdc
    have hfirst : (List.range 6).flatMap bss =
        bss 0 ++ (List.range 5).flatMap (fun k => bss (k + 1)) := by
      rw [List.range_succ_eq_map]
      simp [List.flatMap_cons, List.flatMap_map]
    have hb0 : X86BytesAt out.text.val cf.xentry.val (bss 0) := by
      obtain ⟨pre, post, he, hp⟩ := hbytes
      refine ⟨pre, (List.range 5).flatMap (fun k => bss (k + 1)) ++ sb.flatMap (·.1) ++
        jmp32Bytes de ++ post, ?_, hp⟩
      rw [he, hfirst]
      simp [List.append_assoc]
    obtain ⟨rfl, -⟩ := x86_decode_boundary hb hdc hb0 (hdec 0 (by omega))
    have : (bss 0).length ≤ ((List.range 6).flatMap bss).length := by
      rw [hfirst]; simp
    omega

end BeamcProofs.Top.XEntryX86Cert
