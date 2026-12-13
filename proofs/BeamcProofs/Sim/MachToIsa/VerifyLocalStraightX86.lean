/-
Workflow E, E3-In (x86-64): `X86LocalLayout.straight` from `verify_encoded_layout`: every owned
local straight op is a block at `encAddr`, run inside its bytes, the next op right after it,
with the pinned debit's exact encoding.
-/
import BeamcProofs.Sim.MachToIsa.VerifyStraightX86

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyLocalX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyCursorX86

/-- A local straight op that reads no function constant is an `EffectOp`. -/
theorem effectOp_of_localStraight {op : mach.MachOp} (hl : LocalStraight op)
    (hn : ¬ EnvEffectOp op) : EffectOp op := by
  cases op <;> simp only [EffectOp] <;> first
    | exact (not_localStraight_of_nonLocal rfl hl).elim
    | exact (hn trivial).elim
    | exact (by simpa [Straight] using hl.1)

/-- **An effect op at its validated address** (x86-64, narrow build): an `EffectOp` `k` of
function `i` is the block `bs` at `encAddr k`, run inside its bytes, with
`encAddr (k + 1) = encAddr k + |bs|` and the debit's exact encoding. The register classes of
the encoded ops (`EncodedX86`) are the premise `hreg` (row `ENCODE-ENV-REGCLASS`). -/
theorem local_effect {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit)
    (hkind : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (op : mach.MachOp), prog.functions.val[i]? = some f →
      wit.steps.val[i]? = some v → v.val[j]? = some st → f.ops.val[st.first.val]? = some op →
      EffectOp op → st.kind = encode.verify.STEP_OP)
    (hreg : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (op : mach.MachOp),
      prog.functions.val[i]? = some f → f.ops.val[k]? = some op → EffectOp op → EncodedX86 op) :
    ∀ i, i < prog.functions.val.length → ∀ k op,
      (BeamcProofs.Sim.fnOps prog i)[k]? = some op → EffectOp op →
      ∃ bs, X86BytesAt out.text.val (encAddr out addrs i k) bs ∧
        encAddr out addrs i (k + 1) = encAddr out addrs i k + bs.length ∧
        BlockInX86 bs (effOp op) (EffPre op) ∧ X86DebitEncoding op bs := by
  obtain ⟨pre, Ws, Cs, H⟩ := layout_ops ht h hw
  intro i hi k op hop hE
  obtain ⟨fi, rfl⟩ := fn_usize hi
  have hf : prog.functions.val[fi.val]? = some prog.functions.val[fi.val] :=
    List.getElem?_eq_getElem hi
  rw [fnOps_of hf] at hop
  have hk : k < (prog.functions.val[fi.val]).ops.val.length := (List.getElem?_eq_some_iff.mp hop).1
  obtain ⟨-, henc, hops⟩ := H fi _ hf
  obtain ⟨v, st, pf, e, len, hv, hst, hfirst, hc, -, hprep, hej, hl, hcb, -⟩ := hops k _ hop
  rw [ht] at hprep
  obtain ⟨o, s0, r0, s0', r0', ho, hstep⟩ := prep_step hf hprep hv hst
  rw [hej, Option.some.injEq] at ho
  subst ho
  have hop' : (prog.functions.val[fi.val]).ops.val[st.first.val]? = some op := by
    rw [hfirst]; exact hop
  have hout := hw.out_none _ v k st hv hst
  have hkd := hkind _ _ v k st op hf hv hst hop' hE
  obtain ⟨ex, sites1, rfl, hex⟩ := VerifyX86.prepare_step_kind0 hkd hop' hE
    (by rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_FIRST])
    (by rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_NEXT]) hstep
  obtain ⟨bs, hbs, hfl, hsp, hblk, hdeb⟩ :=
    VerifyX86.expect_x86_kind0In hkd hc hop' hE (hreg _ _ k op hf hop hE) hex
  obtain ⟨w0, w1, hcb'⟩ := hcb ex rfl
  obtain ⟨hn, hle, hpfx⟩ := check_bytes_plain_len hfl hsp hcb'
  refine ⟨bs, ?_, ?_, hblk, hdeb⟩
  · rw [henc k (by omega), ← hbs]
    exact x86BytesAt_of_prefix hpfx (by omega)
  · rw [henc (k + 1) (by omega), henc k (by omega), hl, hn, hbs]

/-- **`X86LocalLayout.straight`** (x86-64, narrow build): an owned (not env-reading) local
straight op `k` of function `i` is the block `bs` at `encAddr k`, run inside its bytes, with
`encAddr (k + 1) = encAddr k + |bs|` and the debit's exact encoding. The register classes of
the encoded ops (`EncodedX86`) are the premise `hreg` (row `ENCODE-ENV-REGCLASS`). -/
theorem local_straight {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit)
    (hkind : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (op : mach.MachOp), prog.functions.val[i]? = some f →
      wit.steps.val[i]? = some v → v.val[j]? = some st → f.ops.val[st.first.val]? = some op →
      EffectOp op → st.kind = encode.verify.STEP_OP)
    (hreg : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (op : mach.MachOp),
      prog.functions.val[i]? = some f → f.ops.val[k]? = some op → EffectOp op → EncodedX86 op) :
    ∀ i, i < prog.functions.val.length → ∀ k op,
      ¬ EnvEffectOp op → (BeamcProofs.Sim.fnOps prog i)[k]? = some op → LocalStraight op →
      ∃ bs, X86BytesAt out.text.val (encAddr out addrs i k) bs ∧
        encAddr out addrs i (k + 1) = encAddr out addrs i k + bs.length ∧
        BlockInX86 bs (effOp op) (EffPre op) ∧ X86DebitEncoding op bs := by
  intro i hi k op hne hop hls
  exact local_effect ht h hw hkind hreg i hi k op hop (effectOp_of_localStraight hls hne)

end BeamcProofs.Sim.VerifyLocalX86
