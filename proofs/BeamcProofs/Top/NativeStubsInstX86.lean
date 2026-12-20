import BeamcProofs.Top.NativeXEntryX86CertShift
import BeamcProofs.Top.NativeExportsX86Cert
import BeamcProofs.Top.NativeRedsInstX86
import BeamcProofs.Top.NativeRedsOpsX86
import BeamcProofs.Sim.MachToIsa.VerifyRedsStep

/-!
# The x-entry and `beamc_xret` stubs at `instX86` (B3, for K2's `nativeMachEv_x86`'s `funcEntry` input / `xretStub`)

At a certified x86-64 run, with the reduction-site table `siteCost reds` as the costs:

* `funcEntry_instX86`: every function `instX86`'s `funcAt` names has its `XEntryStub` at that
  address (Front B's `xentryStub_of_layout`). The stub's bytes hold no reduction site: a site lies in
  some function's text range (`site_in_func`, from L1's `site_step`), and no function's text range
  meets an x-entry stub (`XEntryOutsideFuncs`, a named input: #1438's `layout_ranges_of_layout` with
  the walk's x-entry records).
* `xretStub_instX86`: `beamc_xret`'s load / `ret` and its plain zone (Front B's
  `xretStub_of_layout`), whose two site facts are the certified table's own (`site_debit`,
  `siteCost_none_of_byte`); no named input.
-/

namespace BeamcProofs.Top.StubsInstX86

open Aeneas Aeneas.Std Result
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcCore.Mach BeamcCore.Verify BeamcProofs.EncodeVerify
open BeamcProofs.Sim.VerifyRedsSites (siteCost)
open BeamcProofs.Top.OpFactsX86Cert (layout_funcs_len)
open BeamcProofs.Top.GrowZoneX86 (encAddr_range)

/-- **Named input: no function's text range meets an x-entry stub.** For every function `i` with an
x-entry, the stub's bytes `[xentry, xentry + |expected_entry i f 1|)` lie outside every function's
text range. Source: #1438's `layout_ranges_of_layout` (the function ranges and the x-entry ranges
are pairwise disjoint) once the walk's x-entry records are `(i, xentry, |expected_entry i f 1|)`
(`x86_entry`'s push). -/
def XEntryOutsideFuncs (mp : mach.PhysMachProgram) (out : encode.CompiledProgram) : Prop :=
  ∀ (fi : Std.Usize) (f : mach.PhysMachFunction) (cf : encode.CompiledFunc), ∀ b fx,
    mp.functions.val[fi.val]? = some f → out.funcs.val[fi.val]? = some cf → cf.xentry ≠ 0#u32 →
    encode.x86_64.expected_entry fi f 1#u8 = ok (b, fx) →
    ∀ x, cf.xentry.val ≤ x → x < cf.xentry.val + b.val.length →
      ∀ j (hj : j < out.funcs.val.length),
        ¬ (out.funcs.val[j].text_offset.val ≤ x ∧
          x < out.funcs.val[j].text_offset.val + out.funcs.val[j].text_len.val)

/-- **A reduction site lies in a function's text range** (x86-64, certified build): L1's `site_step`
places it at op `j` of function `i` with bytes, between `encAddr i 0` (the text offset) and
`encAddr i |ops|` (the text end). -/
theorem site_in_func {mp : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified mp out w = ok (.Ok (reds, addrs, rets)))
    {p c : Nat} (hc : siteCost reds p = some c) :
    ∃ j, ∃ hj : j < out.funcs.val.length, out.funcs.val[j].text_offset.val ≤ p ∧
      p < out.funcs.val[j].text_offset.val + out.funcs.val[j].text_len.val := by
  obtain ⟨-, hN⟩ := EncodeVerify.Certified.verify_certified_narrowKinds mp out w _ h
  have hw := EncInX86.narrowWit_of_certified h
  have hfl := layout_funcs_len hN
  have hmono := VerifyLocalX86.encAddr_mono ht hN hw
  obtain ⟨i', f', v, j', st, imm, l, hf', hv, hstv, -, hsa, -, -, -, hopj1, -, -, hsa1⟩ :=
    VerifyRedsSites.site_step ht h hc
  have hil : i' < mp.functions.val.length := (List.getElem?_eq_some_iff.mp hf').1
  obtain ⟨pre, Ws, Cs, H⟩ := VerifyLocalX86.layout_ops ht hN hw
  have hcnt : ∀ (j : Nat) (st : encode.verify.Step), v.val[j]? = some st → st.count.val = 1 := by
    intro j st hst; rw [hw.count_one _ v j st hv hst]; rfl
  obtain ⟨fi', hfi'⟩ := VerifyLocalX86.fn_usize hil
  subst hfi'
  obtain ⟨hrun, -, -⟩ := H fi' f' hf'
  obtain ⟨-, -, hlen⟩ := hrun.first_eq (by simpa [alloc.vec.Vec.deref] using hv) hcnt
  have hvl := hlen f' hf'
  have hjl : j' < v.val.length := (List.getElem?_eq_some_iff.mp hstv).1
  have hj1 : j' + 1 < f'.ops.val.length := (List.getElem?_eq_some_iff.mp hopj1).1
  have hp : VerifyLocalX86.encAddr out addrs fi'.val j' = p := by
    rw [← hsa]; exact VerifyLocalX86.encAddr_eq_stepAddr hN hv hjl
  have hp1 : p < VerifyLocalX86.encAddr out addrs fi'.val (j' + 1) := by
    rw [VerifyLocalX86.encAddr_eq_stepAddr hN hv (by omega)]; exact hsa1
  obtain ⟨hs2, he2⟩ := encAddr_range ht hN hw hf' (by omega)
  refine ⟨fi'.val, by omega, ?_, ?_⟩
  · have := hmono _ _ hf' 0 j' (by omega) (by omega); omega
  · have := hmono _ _ hf' (j' + 1) _ (by omega) (le_refl _); omega

/-- **`nativeMachEv_x86`'s `funcEntry` input at `instX86`** (x86-64, certified build): the function `funcAt a` names has
its x-entry stub at `a`, with no reduction site on its bytes. `hparams` is the parameter bound
`encode_xentry`'s stub is proved for (`CTX_X_MAX_ARGS`, 256; the strict check's
`CertBridge.nparams_le_cArgs_of_strict` gives `≤ cArgs`, below it). -/
theorem funcEntry_instX86 {st : Stages} {img : Image} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets} {bootRet : BitVec 64} {literals : Mem}
    {bifOfKey : Nat → Option (Nat × Nat × Nat)} {dataAddr : String → Option (BitVec 64)}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified st.mach out w = ok (.Ok (reds, addrs, rets)))
    (hparams : ∀ (g : Nat) (fn : mach.PhysMachFunction), st.mach.functions.val[g]? = some fn →
      fn.nparams.val ≤ 256)
    (hout : XEntryOutsideFuncs st.mach out) :
    ∀ a f, (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.funcAt a = some f →
      XEntryStub out.text.val out.relocs.val (siteCost reds) Sim.F0.AbiWitness.abiReal
        (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog a.toNat f := by
  intro a g hfa
  obtain ⟨-, hN⟩ := EncodeVerify.Certified.verify_certified_narrowKinds st.mach out w _ h
  have hw := EncInX86.narrowWit_of_certified h
  have hfl := layout_funcs_len hN
  obtain ⟨hg, rfl⟩ := x86FuncAt_some hfa
  have hgo : g < out.funcs.val.length := by omega
  have hf : st.mach.functions.val[g]? = some st.mach.functions.val[g] := List.getElem?_eq_getElem hg
  have hcf : out.funcs.val[g]? = some out.funcs.val[g] := List.getElem?_eq_getElem hgo
  have hxe : out.funcs.val[g].xentry ≠ 0#u32 := by
    have := ExportsX86Cert.xentry_ne_zero_of_certified h g hg
    intro hz; apply this; simp [x86XEntryOf, hcf, hz]
  have hn : st.mach.functions.val[g].nparams.val ≤ 256 := hparams g _ hf
  have hnp : (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.nparams g =
      st.mach.functions.val[g].nparams.val := by
    simp [instX86, hf]
  have hop0 : opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog g 0 =
      out.funcs.val[g].text_offset.val := by
    rw [instX86_opAddr_enc]; exact (encAddr_range ht hN hw hf hgo).1
  have hat : (BitVec.ofNat 64 (x86XEntryOf out g)).toNat = out.funcs.val[g].xentry.val := by
    have hx : x86XEntryOf out g = out.funcs.val[g].xentry.val := by simp [x86XEntryOf, hcf]
    have := out.funcs.val[g].xentry.hmax
    rw [BitVec.toNat_ofNat, hx]
    exact Nat.mod_eq_of_lt (by simp at this; omega)
  rw [hat]
  obtain ⟨L, -, ⟨fi, b, fx, hfi, hex, hbl⟩, hstub⟩ :=
    XEntryX86Cert.xentryStub_of_layout (costs := siteCost reds) ht hN hw hf hcf hxe hn hnp hop0
  apply hstub
  intro p h1 h2
  cases hc : siteCost reds p with
  | none => rfl
  | some c =>
    exfalso
    obtain ⟨j, hj, hj1, hj2⟩ := site_in_func ht h hc
    subst hfi
    exact hout fi _ _ b fx hf hcf hxe hex p h1 (by omega) j hj ⟨hj1, hj2⟩

set_option maxRecDepth 8192 in
/-- A byte outside `0x48..0x4F` has no `REX.W` high bits (`&&& 0xF8 ≠ 0x48`). -/
theorem not_rexw_of_range (b : Std.U8) (h : ¬ (0x48 ≤ b.val ∧ b.val ≤ 0x4F)) :
    b.bv &&& 0xF8#8 ≠ 0x48#8 := by
  have key : ∀ x, x < 256 → x &&& 248 = 72 → 72 ≤ x ∧ x ≤ 79 := by decide
  intro he
  have he' := congrArg BitVec.toNat he
  simp only [BitVec.toNat_and] at he'
  have hv : b.val = b.bv.toNat := rfl
  obtain ⟨h1, h2⟩ := key _ b.bv.isLt (by simpa using he')
  exact h ⟨by omega, by omega⟩

/-- **`nativeMachEv_x86`'s `xretStub` input at `instX86`** (x86-64, certified build): `beamc_xret`'s load and `ret` at
`prog.xret`, a plain zone over its five bytes, and `xReg 0` at `ctx + 104`. -/
theorem xretStub_instX86 {st : Stages} {img : Image} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets} {bootRet : BitVec 64} {literals : Mem}
    {bifOfKey : Nat → Option (Nat × Nat × Nat)} {dataAddr : String → Option (BitVec 64)}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified st.mach out w = ok (.Ok (reds, addrs, rets))) :
    X86BytesAt out.text.val (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.xret.toNat
      xretLoadBytes ∧
    X86BytesAt out.text.val
      ((instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.xret.toNat + 4) retBytes ∧
    X86PlainZone out.text.val out.relocs.val (siteCost reds)
      (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.xret.toNat
      ((instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.xret.toNat + 5) ∧
    Sim.F0.AbiWitness.abiReal.ctxOff (.xReg 0) = 104 := by
  obtain ⟨-, hN⟩ := EncodeVerify.Certified.verify_certified_narrowKinds st.mach out w _ h
  have hw := EncInX86.narrowWit_of_certified h
  have hx : (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.xret.toNat = x86XRetAddr out := by
    obtain ⟨hlen, -, -⟩ := XRetX86Cert.layout_xret_bytes ht hN hw
    have htl := VerifyLocalX86.layout_text_len hN
    show (BitVec.ofNat 64 (x86XRetAddr out)).toNat = _
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by simp [U32.max, U32.numBits] at htl; omega)
  rw [hx]
  refine XRetX86Cert.xretStub_of_layout ht hN hw (fun p c hc => ?_) (fun p b hb hnb => ?_)
  · obtain ⟨imm, bs, hat, -, -, hdec⟩ := VerifyRedsSites.site_debit ht h hc
    refine ⟨bs, _, hat, hdec, ?_⟩
    simp only [immForm]
    split <;> simp
  · exact siteCost_none_of_byte ht h hb (not_rexw_of_range b hnb)

end BeamcProofs.Top.StubsInstX86
