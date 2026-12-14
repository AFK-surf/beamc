import BeamcProofs.Top.NativeEncodedInX86
import BeamcProofs.EncodeVerifyCertified
import BeamcProofs.Sim.MachToIsa.VerifyGrowX86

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

/-- The certified validator gives `NarrowWit`. -/
theorem narrowWit_of_certified {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {x}
    (h : encode.verify.verify_encoded_layout_certified prog out w = ok (.Ok x)) :
    NarrowWit prog w := by
  obtain ⟨hcs, -⟩ := verify_certified_narrowKinds prog out w _ h
  exact ⟨fun _ v _ st hv hst => (hcs v (List.mem_of_getElem? hv) st (List.mem_of_getElem? hst)).2.2.1,
    fun _ v _ st hv hst => (hcs v (List.mem_of_getElem? hv) st (List.mem_of_getElem? hst)).2.1,
    (verify_certified_opKinds prog out w _ h).1⟩

/-- **E4 RT on the certified build** (`layout_rtCall` without its step-kind premise). -/
theorem layout_rtCall_certified {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified prog out w = ok (.Ok (reds, addrs, rets))) :
    ∀ i, i < prog.functions.val.length → ∀ k sym sp,
      (fnOps prog i)[k]? = some (.CallRt sym sp) →
      ∃ g S, encode.thunk_calls.runtime_call sym sp = ok (.CallFunc g sp) ∧
        abi_names.native_thunk.thunk_symbol g = ok (some S) ∧
        X86BytesAt out.text.val (encAddr out addrs i k) (call32Bytes 0) ∧
        RelocAtX86 out.relocs.val (encAddr out addrs i k + 1) S ∧
        encAddr out addrs i (k + 1) = encAddr out addrs i k + 5 :=
  VerifyLocalX86.layout_rtCall ht (verify_certified_narrowKinds prog out w _ h).2
    (narrowWit_of_certified h) (verify_certified_opKinds prog out w _ h).2.2.1

/-- **E4 GROW_CALL on the certified build** (`layout_growCall` without its step-kind premise). -/
theorem layout_growCall_certified {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified prog out w = ok (.Ok (reds, addrs, rets))) :
    ∀ i, i < prog.functions.val.length → ∀ k fr,
      (fnOps prog i)[k]? = some (.GrowStack fr) →
      ∃ (g : Std.U32) (S : String) (mv : List Std.U8) (v : Std.U64),
        abi_names.native_thunk.NativeThunk.func_id .GrowStack = ok g ∧
        abi_names.native_thunk.thunk_symbol g = ok (some S) ∧
        0 < mv.length ∧ mv.length ≤ 10 ∧ v.val = fr.val ∧
        BlockInX86 mv (effOp (.MovRI 10#u8 v)) (EffPre (.MovRI 10#u8 v)) ∧
        X86BytesAt out.text.val (encAddr out addrs i k) (mv ++ call32Bytes 0) ∧
        RelocAtX86 out.relocs.val (encAddr out addrs i k + mv.length + 1) S ∧
        encAddr out addrs i (k + 1) = encAddr out addrs i k + mv.length + 5 :=
  VerifyLocalX86.layout_growCall ht (verify_certified_narrowKinds prog out w _ h).2
    (narrowWit_of_certified h) (verify_certified_opKinds prog out w _ h).2.2.2.2.2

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
      fr.val < 2 ^ 31) :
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
    hok.2.1

/-- **`ENCODE` on x86-64 from the certified validator** (`BackendParts.encodedOps` at
`block := x86Block`, `opAddr := encAddr out addrs`): every effect op `k` of function `i` is, at
its validated address, a block of `effOp op` under `EffPre op` (the body of `Top.x86Block`).
The register classes are `hreg` (the certified build's check 66: `CertBridge.hreg_of_strict`). -/
theorem encodedOps_x86_of_certified {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified prog out w = ok (.Ok (reds, addrs, rets)))
    (hreg : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (op : mach.MachOp),
      prog.functions.val[i]? = some f → f.ops.val[k]? = some op → EffectOp op → EncodedX86 op) :
    ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (op : mach.MachOp),
      prog.functions.val[i]? = some f → f.ops.val[k]? = some op → EffectOp op →
      ∃ bs, X86BytesAt out.text.val (encAddr out addrs i k) bs ∧
        BlockX86 bs (effOp op) (EffPre op) := by
  obtain ⟨hcs, hl⟩ := verify_certified_narrowKinds prog out w _ h
  have hok := verify_certified_opKinds prog out w _ h
  have hw : NarrowWit prog w :=
    ⟨fun _ v _ st hv hst => (hcs v (List.mem_of_getElem? hv) st (List.mem_of_getElem? hst)).2.2.1,
      fun _ v _ st hv hst => (hcs v (List.mem_of_getElem? hv) st (List.mem_of_getElem? hst)).2.1,
      hok.1⟩
  have hnk := narrowKinds_of_certified hcs
  have hnk' : ∀ (i : Nat) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (st : encode.verify.Step), w.steps.val[i]? = some v → v.val[j]? = some st →
      VerifyLocalX86.NarrowKind st := by
    intro i v j st hv hst
    have := hnk i j st (by simp [fnSteps, hv, hst])
    simpa [VerifyLocalX86.NarrowKind] using this
  have hkop := VerifyLocalX86.layout_kind_op ht hl hw hnk'
  have hkE : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (op : mach.MachOp), prog.functions.val[i]? = some f →
      w.steps.val[i]? = some v → v.val[j]? = some st → f.ops.val[st.first.val]? = some op →
      EffectOp op → st.kind = encode.verify.STEP_OP := by
    intro i f v j st op hf hv hst hop he
    exact hkop i f v j st op hf hv hst hop (effectOp_rule he).1 (effectOp_rule he).2
  intro i f k op hf hop hE
  have hi : i < prog.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  have hop' : (fnOps prog i)[k]? = some op := by rw [VerifyLocalX86.fnOps_of hf]; exact hop
  obtain ⟨bs, hb, -, hblk, -⟩ := VerifyLocalX86.local_effect ht hl hw hkE hreg i hi k op hop' hE
  exact ⟨bs, hb, hblk.block⟩

end BeamcProofs.Top.EncInX86
