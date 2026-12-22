import BeamcProofs.Top.NativeOpFactsInstX86
import BeamcProofs.Sim.MachToIsa.VerifyRedsSites

/-!
# The reduction-check costs at `instX86` (E7, owner L1)

Three premises of `x86OpFacts_instX86` (K2's `nativeMachEv_x86`'s `F` input) from the certified validator, with
`costs := siteCost reds` (`reds` the validator's `reds_sites`): there is no reduction-check site
at a `CallRt` op (`costsRt`), at a `CallFunc` to a native thunk (`costsThunk`) or at a `ud2`
(`trapNoSite`). Each address starts with a byte that is not a `REX.W` prefix (`E8`, `E8`, `0F`),
so `costs_none_of_not_debit` applies.
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcCore.Mach BeamcCore.Verify BeamcProofs.EncodeVerify
open BeamcProofs.Top.OpFactsX86Cert
open BeamcProofs.Sim.VerifyRedsSites (siteCost costs_none_of_not_debit)

/-- The byte at `p` of a run of bytes starting at `p`. -/
theorem bytesAt_head {code : List Std.U8} {p : Nat} {a b : Std.U8} {bs : List Std.U8}
    (h : X86BytesAt code p (a :: bs)) (hb : X86BytesAt code p [b]) : b = a := by
  have h1 := get_of_bytesAt h 0 (by simp)
  have h2 := get_of_bytesAt hb 0 (by simp)
  rw [h1] at h2
  simpa using h2.symm

/-- No site where the byte at `p` is `a`, not a `REX.W` prefix. -/
theorem siteCost_none_of_byte {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified prog out w = ok (.Ok (reds, addrs, rets)))
    {p : Nat} {a : Std.U8} (ha : out.text.val[p]? = some a) (hna : a.bv &&& 0xF8#8 ≠ 0x48#8) :
    siteCost reds p = none :=
  costs_none_of_not_debit ht h fun b hb => by
    have h2 := get_of_bytesAt hb 0 (by simp)
    rw [Nat.add_zero, ha] at h2
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h2
    rw [← h2]; exact hna

theorem instX86_opAddr_enc {st img out w addrs bootRet literals bifOfKey dataAddr} (g k : Nat) :
    opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog g k =
      encAddr out addrs g k := by
  rw [instX86_opAddr, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (encAddr_lt out addrs g k)

/-- **`trapNoSite`** at the certified run: no site at a `ud2`. -/
theorem trapNoSite_certified {mp : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified mp out w = ok (.Ok (reds, addrs, rets))) :
    ∀ p, X86BytesAt out.text.val p [15#u8, 11#u8] → siteCost reds p = none := by
  intro p hb
  have h1 := get_of_bytesAt hb 0 (by simp)
  rw [Nat.add_zero] at h1
  exact siteCost_none_of_byte ht h h1 (by decide)

/-- **`costsRt`** at `instX86`: no site at a `CallRt` op (its bytes are `call rel32`, `E8`). -/
theorem costsRt_instX86 {st : Stages} {img : Image} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {addrs : alloc.vec.Vec (alloc.vec.Vec Std.U32)} {bootRet : BitVec 64}
    {literals : ConstArea} {bifOfKey : Nat → Option (Nat × Nat × Nat)} {dataAddr : String → Option (BitVec 64)} {reds rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified st.mach out w = ok (.Ok (reds, addrs, rets))) :
    ∀ f k s n,
      (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.opAt f k = some (.CallRt s n) →
      siteCost reds (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f k) =
        none := by
  intro f k s n hop
  obtain ⟨hlt, hop'⟩ := opAt_mach rfl hop
  obtain ⟨g, S, -, -, hb, -, -⟩ := EncInX86.layout_rtCall_certified ht h f hlt k s n hop'
  rw [instX86_opAddr_enc]
  have h1 := get_of_bytesAt hb 0 (by simp [call32Bytes])
  rw [Nat.add_zero] at h1
  exact siteCost_none_of_byte ht h (a := 232#u8) (by simpa [call32Bytes] using h1) (by decide)

/-- **`costsThunk`** at `instX86`: no site at a `CallFunc` to a native thunk (its bytes are
`call rel32`, `E8`). The register-class and frame premises are `x86OpFacts_instX86`'s own. -/
theorem costsThunk_instX86 {st : Stages} {img : Image} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {addrs : alloc.vec.Vec (alloc.vec.Vec Std.U32)} {bootRet : BitVec 64}
    {literals : ConstArea} {bifOfKey : Nat → Option (Nat × Nat × Nat)} {dataAddr : String → Option (BitVec 64)} {reds rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified st.mach out w = ok (.Ok (reds, addrs, rets)))
    (hreg : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (op : mach.MachOp),
      st.mach.functions.val[i]? = some f → f.ops.val[k]? = some op → EffectOp op → EncodedX86 op)
    (hfreg : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (d s : Std.U8),
      st.mach.functions.val[i]? = some f → f.ops.val[k]? = some (.FloatNeg d s) →
      X86Fpr d.val ∧ X86Fpr s.val)
    (hpreg : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (d : Std.U8) (l : Std.U32),
      st.mach.functions.val[i]? = some f → f.ops.val[k]? = some (.PrimDesc d l) → d.val < 16)
    (hmask : ∀ (i : Nat) (f : mach.PhysMachFunction), st.mach.functions.val[i]? = some f →
      f.saved_csr_mask.val < 8)
    (hfr : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (fr : Std.U32),
      st.mach.functions.val[i]? = some f →
      (f.ops.val[k]? = some (.FrameEnter fr) ∨ f.ops.val[k]? = some (.FrameExit fr)) →
      fr.val < 2 ^ 31) :
    ∀ f k g n kk,
      (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.opAt f k = some (.CallFunc g n) →
      reservedThunk g.val = some kk →
      siteCost reds (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f k) =
        none := by
  have E := EncInX86.encodedInX86_of_certified ht h hreg hfreg hpreg hmask hfr
  intro f k g n kk hop _
  obtain ⟨hlt, hop'⟩ := opAt_mach rfl hop
  obtain ⟨r, hr', hlen, hb, hfix, -, -⟩ := (E f hlt).2.1 k (.CallFunc g n) hop' trivial
  obtain ⟨e', pos, -, ff, sps, emit, buf, hpos, hff, -, -⟩ := x86_emit_callFunc
    ⟨alloc.vec.Vec.new _⟩ (x86OpsStateMask (fnMask st.mach f)) (oneOp (.CallFunc g n)) 0#usize 0#u32
    g n (oneOp_get _) (by show 0 + 5 ≤ U32.max; scalar_tac) (by show 0 + 1 ≤ U32.max; scalar_tac)
  rw [emit] at hr'
  cases Result.ok_injective hr'
  have hp1 : pos.val = 1 := by simpa using hpos
  simp only [buf] at hlen hb
  have hl5 : ((alloc.vec.Vec.new Std.U8).val ++ call32Bytes 0).length = 5 := by
    simp [alloc.vec.Vec.new, call32Bytes, le32]
  have h0 := hb 0 (by rw [hl5]; omega) (by simp [X86InField, hff, hp1, x86OpsStateMask, x86OpsState0])
  have h0' : out.text.val[encAddr out addrs f k]? = some 232#u8 := by
    simpa [alloc.vec.Vec.new, call32Bytes] using h0
  rw [instX86_opAddr_enc]
  exact siteCost_none_of_byte ht h h0' (by decide)

end BeamcProofs.Top
