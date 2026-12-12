import BeamcProofs.Top.NativeEncodedInX86
import BeamcProofs.EncodeVerifyCertified

/-!
# `ENC-IN-X86` from the certified validator (Front B, E3-In x86)

`encodedInX86_of_certified`: `encodedInX86_of_layout` with three of its named premises discharged
by the certified validator (`verify_encoded_layout_certified`, V1b's `verify_certified_narrowKinds`
and `verify_certified_opKinds`):
- `NarrowKinds`: every step is `OP`, `PRIM`, `RT` or `GROW_CALL` (`CertifiedStep`);
- `NarrowWit`: `out = OUT_NONE` and `count = 1` (`CertifiedStep`), a `Label` sits on an `OP` step
  (conjunct 1 of `verify_certified_opKinds`);
- `hpk`: a `PrimDesc` sits on a `PRIM` step (conjunct 2).
-/

namespace BeamcProofs.Top.EncInX86

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Mach BeamcCore.Verify
open BeamcProofs BeamcProofs.X86 BeamcProofs.Sim BeamcProofs.EncodeVerify
open BeamcProofs.Top (encAddr fnMask x86OpsStateMask X86SiteAt SiteOp NarrowKinds X86EnvOk
  x86XSymAddr x86FuncAddr)
open BeamcProofs.Sim.VerifyLocalX86 (NarrowWit)
open BeamcProofs.EncodeVerify.Certified (CertifiedStep verify_certified_narrowKinds
  verify_certified_opKinds)

/-- Certified steps are `NarrowKinds`. -/
theorem narrowKinds_of_certified {w : encode.EncodeWitness}
    (hcs : ∀ row ∈ w.steps.val, ∀ s ∈ row.val, CertifiedStep s) : NarrowKinds w := by
  intro i j st hst
  unfold fnSteps at hst
  cases hv : w.steps.val[i]? with
  | none => simp [hv] at hst
  | some v =>
    simp only [List.getElem?_map, hv, Option.map_some, Option.getD_some] at hst
    have hm := hcs v (List.mem_of_getElem? hv) st (List.mem_of_getElem? hst)
    rcases hm.1 with h | h | h | h <;> rw [h]
    · left; simp [encode.verify.STEP_OP]
    · right; left; simp [encode.verify.STEP_PRIM]
    · right; right; left; simp [encode.verify.STEP_RT]
    · right; right; right; simp [encode.verify.STEP_GROW_CALL]

/-- **`ENC-IN-X86` on the certified build**: `encodedInX86_of_layout` from an accepted
`verify_encoded_layout_certified`, without the `NarrowKinds`, `NarrowWit` and `PrimDesc`-kind
premises. -/
theorem encodedInX86_of_certified {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified prog out w = ok (.Ok (reds, addrs, rets)))
    (hreg : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (op : mach.MachOp),
      prog.functions.val[i]? = some f → f.ops.val[k]? = some op → EffectOp op → EncodedX86 op)
    (hfreg : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (d s : Std.U8),
      prog.functions.val[i]? = some f → f.ops.val[k]? = some (.FloatNeg d s) →
      X86Fpr d.val ∧ X86Fpr s.val)
    (hpreg : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (d : Std.U8) (l : Std.U32),
      prog.functions.val[i]? = some f → f.ops.val[k]? = some (.PrimDesc d l) → d.val < 16)
    (hmask : ∀ (i : Nat) (f : mach.PhysMachFunction), prog.functions.val[i]? = some f →
      f.saved_csr_mask.val < 8)
    (hfr : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (fr : Std.U32),
      prog.functions.val[i]? = some f →
      (f.ops.val[k]? = some (.FrameEnter fr) ∨ f.ops.val[k]? = some (.FrameExit fr)) →
      fr.val < 2 ^ 31)
    (hnr : SiteNoReloc prog out addrs) (hx : LeaSymXAt prog out addrs) :
    ∀ i < prog.functions.val.length,
      X86LocalLayout (fnOps prog i) out.text.val (encAddr out addrs i) (NotEnvAt (fnOps prog i)) ∧
      (∀ k op, (fnOps prog i)[k]? = some op → SiteOp op →
        X86SiteAt prog out.text.val out.relocs.val (x86FuncAddr out) (encAddr out addrs i k) op
          (fnMask prog i)) ∧
      (∀ k op r, (fnOps prog i)[k]? = some op → SiteOp op →
        encode.x86_64.emit_op ⟨alloc.vec.Vec.new _⟩ (x86OpsStateMask (fnMask prog i)) (oneOp op)
          0#usize 0#u32 = .ok r →
        encAddr out addrs i (k + 1) = encAddr out addrs i k + r.2.1.buf.val.length) ∧
      X86EnvLayout (fnOps prog i) out.text.val out.relocs.val (encAddr out addrs i)
        (X86EnvOk prog out w i) (x86SymLitName prog) (x86XSymAddr out) := by
  obtain ⟨hcs, hl⟩ := verify_certified_narrowKinds prog out w _ h
  have hok := verify_certified_opKinds prog out w _ h
  have hw : NarrowWit prog w :=
    ⟨fun _ v _ st hv hst => (hcs v (List.mem_of_getElem? hv) st (List.mem_of_getElem? hst)).2.2.1,
      fun _ v _ st hv hst => (hcs v (List.mem_of_getElem? hv) st (List.mem_of_getElem? hst)).2.1,
      hok.1⟩
  exact encodedInX86_of_layout ht (narrowKinds_of_certified hcs) hl hw hreg hfreg hpreg hmask hfr
    hok.2.1 hnr hx

end BeamcProofs.Top.EncInX86
