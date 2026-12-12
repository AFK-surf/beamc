/-
Workflow E, E5b: `ENCODE-ENV` from the validator. When `verify_encoded_layout` accepts, every
env-reading data op of a certified-shape step (one op, kind `STEP_PRIM` for `PrimDesc` and
`STEP_OP` otherwise, outside a call stub) has at its step address what `Top.x86EnvBlock` /
`Top.a64EnvBlock` say, given the op's register classes (`X86EnvRegs` / `A64EnvRegs`: the
register-class premise row, which `verify_selection`'s class check is to discharge).
-/
import BeamcProofs.Sim.MachToIsa.VerifyEnvSymA64

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim.VerifyEnvBlock

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.A64 BeamcProofs.Spec.Mach BeamcProofs.Top
  BeamcProofs.Sim
open BeamcCore.Mach BeamcCore.Verify

/-- The step kind the certified encoding gives an env-reading op. -/
def envKind : mach.MachOp → Std.U8
  | .PrimDesc .. => encode.verify.STEP_PRIM
  | _ => encode.verify.STEP_OP

/-- Register classes the x86-64 env blocks need. -/
def X86EnvRegs : mach.MachOp → Prop
  | .PrimDesc d _ => d.val < 16
  | .FloatNeg d s => X86Fpr d.val ∧ X86Fpr s.val
  | _ => True

/-- Register classes the AArch64 env blocks need. -/
def A64EnvRegs : mach.MachOp → Prop
  | .PrimDesc d _ => A64Reg d.val
  | .FloatNeg d s => A64Fpr d.val ∧ A64Fpr s.val
  | _ => True

/-- **`ENCODE-ENV` on x86-64 from `verify_encoded_layout`.** -/
theorem x86EnvBlock_of_layout {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    {fi : Std.Usize} {f : mach.PhysMachFunction} {ss : alloc.vec.Vec encode.verify.Step}
    (hf : prog.functions.val[fi.val]? = some f) (hss : wit.steps.val[fi.val]? = some ss)
    {j : Nat} {st : encode.verify.Step} {op : mach.MachOp} (hst : ss.val[j]? = some st)
    (hop : f.ops.val[st.first.val]? = some op) (hE : EnvEffectOp op)
    (hk : st.kind = envKind op) (hc : st.count = 1#u32)
    (hout1 : st.out ≠ encode.verify.OUT_CALL_FIRST) (hout2 : st.out ≠ encode.verify.OUT_CALL_NEXT)
    (hreg : X86EnvRegs op) :
    x86EnvBlock prog out.text.val out.relocs.val (EncodeVerify.stepAddr addrs fi.val j) op := by
  cases op with
  | DivRem rem =>
    exact VerifyEnvKind0.verify_encoded_layout_divrem ht h hf hss hst hk hc hout1 hout2 hop
  | FloatNeg d s =>
    exact VerifyEnvKind0.verify_encoded_layout_floatNeg ht h hf hss hst hk hc hout1 hout2 hop
      hreg.1 hreg.2
  | PrimDesc d l =>
    obtain ⟨id, hb, hblk, -⟩ :=
      VerifyEnvPrim.verify_encoded_layout_primDesc ht h hf hss hst hk hc hout1 hout2 hop hreg
    exact ⟨id.bv, hb, hblk⟩
  | LeaSym d sym =>
    cases sym with
    | Literal n =>
      exact VerifyEnvSym.verify_encoded_layout_leaSym ht h hf hss hst hk hc hout1 hout2 hop
    | XEntry g => trivial
    | XRet => trivial
  | _ => exact absurd hE (by simp [EnvEffectOp])

/-- **`ENCODE-ENV` on AArch64 from `verify_encoded_layout`.** -/
theorem a64EnvBlock_of_layout {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = .LinuxAArch64 ∨ out.target = .MacOSAArch64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    {fi : Std.Usize} {f : mach.PhysMachFunction} {ss : alloc.vec.Vec encode.verify.Step}
    (hf : prog.functions.val[fi.val]? = some f) (hss : wit.steps.val[fi.val]? = some ss)
    {j : Nat} {st : encode.verify.Step} {op : mach.MachOp} (hst : ss.val[j]? = some st)
    (hop : f.ops.val[st.first.val]? = some op) (hE : EnvEffectOp op)
    (hk : st.kind = envKind op) (hc : st.count = 1#u32) (hreg : A64EnvRegs op) :
    a64EnvBlock prog out.text.val out.relocs.val (EncodeVerify.stepAddr addrs fi.val j) op := by
  cases op with
  | DivRem rem =>
    exact VerifyEnvKind0.verify_encoded_layout_divrem_a64 ht h hf hss hst hk hc hop
  | FloatNeg d s =>
    exact VerifyEnvKind0.verify_encoded_layout_floatNeg_a64 ht h hf hss hst hk hc hop hreg.1 hreg.2
  | PrimDesc d l =>
    obtain ⟨lo, hi, ws, hcode, hdec, hblk, -⟩ :=
      VerifyEnvPrimA64.verify_encoded_layout_primDesc_a64 ht h hf hss hst hk hc hop hreg
    exact ⟨lo, hi, _, ws, hcode, hdec, hblk⟩
  | LeaSym d sym =>
    obtain ⟨w1, w2, hcode, hd1, hd2, hpage, hlo⟩ :=
      VerifyEnvSymA64.verify_encoded_layout_leaSym_a64 ht h hf hss hst hk hc hop
    exact ⟨0, 0, 0, w1, w2, hcode, hd1, hd2, hpage, hlo⟩
  | _ => exact absurd hE (by simp [EnvEffectOp])

end BeamcProofs.Sim.VerifyEnvBlock
