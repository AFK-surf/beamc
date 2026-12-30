import BeamcProofs.Top.NativeXRetX86Cert

/-!
# The x-entry stubs from the certified validator (Front B, K2's `X86OpFacts.funcEntry`)

When `verify_encoded_layout` accepts on x86-64 (narrow witness), function `g`'s x-entry stub at
`xentry` is `encode_xentry`'s argument loads then `jmp rel32` to the function's text offset
(`x86_entry_stub_len`), and no relocation touches any of its bytes: `check_entry_bytes` marks all
of them code (the rel32 field too, since a coverage kind only grows), and `check_reloc_cover`
refuses a relocation over a code byte.
-/

namespace BeamcProofs.Sim.VerifyLocalX86

open Aeneas Aeneas.Std Result ControlFlow
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err)

/-- `x86_entry_stub` with the stub's length: the emitter's bytes are the loads and the `jmp`. -/
theorem x86_entry_stub_len {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {exp : Slice Std.U32} {si si' : Std.Usize} {en en' : encode.verify.Entries}
    {f : mach.PhysMachFunction} {cf : encode.CompiledFunc}
    (h : encode.verify.x86_entry prog out prims w fi exp si en = ok (.Ok (), w', si', en'))
    (hf : prog.functions.val[fi.val]? = some f) (hcf : out.funcs.val[fi.val]? = some cf)
    (hxe : cf.xentry ≠ 0#u32) (hn : f.nparams.val ≤ 6) (hfi : fi.val ≤ U32.max)
    (htext : out.text.val.length ≤ U32.max) :
    ∃ (bss : Nat → List Std.U8) (de : BitVec 32),
      (∀ k < f.nparams.val, XEntryLoad k (bss k)) ∧
      X86BytesAt out.text.val cf.xentry.val ((List.range f.nparams.val).flatMap bss ++ jmp32Bytes de) ∧
      x86Target (cf.xentry.val + ((List.range f.nparams.val).flatMap bss).length) 5 de =
        some cf.text_offset.val ∧
      ∀ b' fx', encode.x86_64.expected_entry fi f 1#u8 = ok (b', fx') →
        b'.val.length = ((List.range f.nparams.val).flatMap bss).length + 5 := by
  obtain ⟨b, fx, w0, w1, hex, hceb⟩ := x86_entry_xentry h hf hcf hxe
  obtain ⟨bss, p, hloads, hb, hp, hfx⟩ := expected_xentry hn hex
  obtain ⟨hle, hbytes, hflds⟩ := check_entry_bytes_spec hceb
  simp only [alloc.vec.Vec.deref, Slice.from_val] at hle hbytes hflds
  set L := ((List.range f.nparams.val).flatMap bss).length with hL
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
  refine ⟨bss, d.bv, hloads, x86BytesAt_of_prefix (VerifyEnvPrim.prefix_of_getElem? ?_ fun x hx => ?_)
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

end BeamcProofs.Sim.VerifyLocalX86

namespace BeamcProofs.Top.XEntryX86Cert

open Aeneas Aeneas.Std Result
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.VerifyLocalX86 (NarrowWit)

/-- A window whose every byte no relocation touches. -/
theorem noRelocIn_of_bytes {relocs : List encode.Relocation} {a L : Nat} (hL : 0 < L)
    (h : ∀ q < L, VerifyLocalX86.NoRelocAt relocs (a + q)) : NoRelocIn relocs a L := by
  intro rr hr
  by_contra hc
  simp only [not_or, not_le] at hc
  obtain ⟨h1, h2⟩ := hc
  have hw : 0 < relocWidth rr.kind := by cases rr.kind <;> simp [relocWidth]
  by_cases hle : rr.offset.val ≤ a
  · exact h 0 (by omega) rr hr ⟨by omega, by simp only [VerifyLocalX86.relocWidth]; omega⟩
  · exact h (rr.offset.val - a) (by omega) rr hr ⟨by omega, by
      simp only [VerifyLocalX86.relocWidth]; omega⟩

theorem noRelocIn_sub {relocs : List Reloc} {a n b m : Nat} (h : NoRelocIn relocs a n)
    (hab : a ≤ b) (hend : b + m ≤ a + n) : NoRelocIn relocs b m := by
  intro r hr
  rcases h r hr with h1 | h1
  · left; omega
  · right; omega

/-- **A relocation-free window is a plain zone** once its sites are excluded: every decode at its
start ends inside it (`first`), and no byte of it is a reduction site (`noSite`). -/
theorem plainZone_of_noRelocIn {code : List Std.U8} {relocs : List Reloc} {costs : Nat → Option Nat}
    {lo hi : Nat} (hlen : hi ≤ code.length) (h2 : lo + 2 ≤ hi)
    (hnr : NoRelocIn relocs lo (hi - lo))
    (first : ∀ bs i, X86BytesAt code lo bs → decodeX86 (bs.map (·.bv)) = some i → lo + bs.length ≤ hi)
    (noSite : ∀ p, lo ≤ p → p < hi → costs p = none) :
    X86PlainZone code relocs costs lo hi := by
  refine ⟨hlen, ⟨not_x86ExternAt_of_noReloc (len := 2) (noRelocIn_sub hnr le_rfl (by omega)) le_rfl,
    fun bs i hb hd => noRelocIn_sub hnr le_rfl (by have := first bs i hb hd; omega)⟩,
    fun p hlo hhi => ⟨noSite p hlo hhi, fun h5 => not_x86ExternAt_of_noReloc (len := 2)
      (noRelocIn_sub hnr hlo (by omega)) le_rfl, fun bs i hb hd hend => noRelocIn_sub hnr hlo
      (by omega)⟩⟩

open VerifyLocalX86 VerifyStepAddr VerifyCursorX86 in
/-- **Function `fi`'s x-entry stub** (x86-64, narrow witness, at most 6 parameters): its loads and
`jmp rel32` to `text_offset` at `xentry`, and no relocation over its `L + 5` bytes. -/
theorem layout_xentry_stub {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit) :
    ∀ (i : Nat) (f : mach.PhysMachFunction) (cf : encode.CompiledFunc),
      prog.functions.val[i]? = some f → out.funcs.val[i]? = some cf → cf.xentry ≠ 0#u32 →
      f.nparams.val ≤ 6 →
      ∃ (bss : Nat → List Std.U8) (de : BitVec 32),
        (∀ k < f.nparams.val, XEntryLoad k (bss k)) ∧
        X86BytesAt out.text.val cf.xentry.val
          ((List.range f.nparams.val).flatMap bss ++ jmp32Bytes de) ∧
        x86Target (cf.xentry.val + ((List.range f.nparams.val).flatMap bss).length) 5 de =
          some cf.text_offset.val ∧
        NoRelocIn out.relocs.val cf.xentry.val (((List.range f.nparams.val).flatMap bss).length + 5) ∧
        ∃ fi : Std.Usize, ∃ b fx, fi.val = i ∧ encode.x86_64.expected_entry fi f 1#u8 = ok (b, fx) ∧
          b.val.length = ((List.range f.nparams.val).flatMap bss).length + 5 := by
  intro i f cf hf hcf hxe hn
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
  obtain ⟨bss, de, hloads, hbytes, htgt, hlen⟩ :=
    x86_entry_stub_len hxe' hf hcf hxe hn (by omega) htext
  have hbl := hlen b' fx' hex'
  refine ⟨bss, de, hloads, hbytes, htgt, noRelocIn_of_bytes (by omega) fun q hq => ?_,
    fi, b', fx', rfl, hex', hbl⟩
  exact hno _ (hk2.2 _ (hm q (by omega)))

/-- A small non-negative `i32` displacement sign-extends to its value. -/
theorem i32_sext_small (d : Std.I32) (n : Nat) (hn : n < 2 ^ 31) (hd : d.val = n) :
    d.bv.signExtend 64 = BitVec.ofNat 64 n := by
  have hb : d.bv = BitVec.ofNat 32 n := by
    have hv : d.bv.toInt = (n : Int) := hd
    rw [BitVec.toInt_eq_toNat_cond] at hv
    have hlt := d.bv.isLt
    apply BitVec.eq_of_toNat_eq
    split at hv
    · simp; omega
    · omega
  rw [hb]
  exact sext_ofNat_small n hn

theorem x86_args_cArgs (k : Nat) (r : Std.U8) (hk : encode.X86_ARGS.val[k]? = some r) :
    r.val = Arch.x86.cArgs.getD k 0 := by
  rcases k with _ | _ | _ | _ | _ | _ | k <;>
    simp [encode.X86_ARGS, Array.make, Arch.x86] at hk ⊢ <;> (try subst hk) <;> (try rfl)

/-- **`XEntryStub` at function `i`'s x-entry, at most six parameters** (x86-64, narrow witness): for
any `MachEv.Prog` `P` whose parameter count of `i` is `f`'s (at most 6) and whose op 0 of `i` is at
`text_offset`, given that no byte of the stub's `L` bytes is a reduction site; the stub has no shift
blocks. `xentryStub_of_layout` (`NativeXEntryX86CertShift`) covers up to `CTX_X_MAX_ARGS`. -/
theorem xentryStub_of_layout_le {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets} {P : Prog} {costs : Nat → Option Nat}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit)
    {i : Nat} {f : mach.PhysMachFunction} {cf : encode.CompiledFunc}
    (hf : prog.functions.val[i]? = some f) (hcf : out.funcs.val[i]? = some cf)
    (hxe : cf.xentry ≠ 0#u32) (hn : f.nparams.val ≤ 6)
    (hnp : P.nparams i = f.nparams.val) (hop0 : opAddrOf P i 0 = cf.text_offset.val) :
    ∃ L, cf.xentry.val + L ≤ out.text.val.length ∧
      (∃ fi : Std.Usize, ∃ b fx, fi.val = i ∧ encode.x86_64.expected_entry fi f 1#u8 = ok (b, fx) ∧
        b.val.length = L) ∧
      ((∀ p, cf.xentry.val ≤ p → p < cf.xentry.val + L → costs p = none) →
        XEntryStub out.text.val out.relocs.val costs F0.AbiWitness.abiReal P cf.xentry.val i) := by
  obtain ⟨bss, de, hloads, hbytes, htgt, hnr, hexp⟩ := layout_xentry_stub ht h hw i f cf hf hcf hxe hn
  set L := ((List.range f.nparams.val).flatMap bss).length with hL
  have hlen : cf.xentry.val + (L + 5) ≤ out.text.val.length := by
    obtain ⟨pre, post, he, hp⟩ := hbytes
    have := congrArg List.length he
    simp [jmp32Bytes, le32, ← hL] at this
    omega
  refine ⟨L + 5, hlen, hexp, fun noSite => ?_⟩
  unfold VerifyLocalX86.XEntryLoad at hloads
  choose regOf off hr hd hpos hdec using hloads
  unfold XEntryStub
  rw [hnp, Nat.min_eq_left hn, Nat.sub_eq_zero_of_le hn]
  refine ⟨by simp [F0.AbiWitness.abiReal]; omega,
    fun k => if hk : k < f.nparams.val then regOf k hk else 0#u8,
    fun k => if hk : k < f.nparams.val then off k hk else 0#i32, bss, [], de,
    fun k hk => ?_, by simp, by simp [MachEv.shiftOps],
    by simpa only [List.flatMap_nil, List.append_nil] using hbytes, ?_, ?_⟩
  · simp only [hk, _root_.dite_true]
    refine ⟨x86_args_cArgs k _ (hr k hk), ?_, hpos k hk, hdec k hk⟩
    rw [i32_sext_small _ (104 + 8 * k) (by omega) (hd k hk)]
    simp [F0.AbiWitness.abiReal]
  · simp only [List.flatMap_nil, List.length_nil, Nat.add_zero]
    rw [hop0]; exact htgt
  · simp only [List.flatMap_nil, List.length_nil, Nat.add_zero]
    refine plainZone_of_noRelocIn (by omega) (by omega) (noRelocIn_sub hnr le_rfl (by omega)) ?_
      (fun p h1 h2 => noSite p h1 (by omega))
    intro bs ins hb hdc
    rcases Nat.eq_zero_or_pos f.nparams.val with h0 | h0
    · have hjb : X86BytesAt out.text.val cf.xentry.val (jmp32Bytes de) := by
        have : (List.range f.nparams.val).flatMap bss = [] := by rw [h0]; rfl
        simpa [this] using hbytes
      obtain ⟨rfl, -⟩ := x86_decode_boundary hb hdc hjb (decode_jmp32 de)
      simp only [jmp32Bytes_length]
      omega
    · obtain ⟨m, hm⟩ : ∃ m, f.nparams.val = m + 1 := ⟨f.nparams.val - 1, by omega⟩
      have hfirst : (List.range f.nparams.val).flatMap bss =
          bss 0 ++ (List.range m).flatMap (fun k => bss (k + 1)) := by
        rw [hm, List.range_succ_eq_map]
        simp [List.flatMap_cons, List.flatMap_map]
      have hb0 : X86BytesAt out.text.val cf.xentry.val (bss 0) := by
        obtain ⟨pre, post, he, hp⟩ := hbytes
        refine ⟨pre, (List.range m).flatMap (fun k => bss (k + 1)) ++ jmp32Bytes de ++ post, ?_, hp⟩
        rw [he, hfirst]
        simp [List.append_assoc]
      obtain ⟨rfl, -⟩ := x86_decode_boundary hb hdc hb0 (hdec 0 (by omega))
      have : (bss 0).length ≤ L := by
        rw [hL, hfirst]; simp
      omega


end BeamcProofs.Top.XEntryX86Cert
