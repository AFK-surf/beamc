/-
Workflow E, E3-In (x86-64): `X86EnvLayout.block` for `DivRem` and `FloatNeg` from
`verify_encoded_layout`: the expansion's bytes at `encAddr`, run inside them under the
function's x86-64 constant configuration, the next op right after them.
-/
import BeamcProofs.Sim.MachToIsa.VerifyLocalStraightX86
import BeamcProofs.Sim.MachToIsa.X86BlockInEnv
import BeamcProofs.Sim.MachToIsa.VerifyEnvKind0
import BeamcProofs.Sim.MachToIsa.VerifyEnvBlock

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyLocalX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyCursorX86

/-- **`DivRem` / `FloatNeg` in the env layout** (x86-64, narrow build): op `k` of function `i`
is its expansion `bs` at `encAddr k`, run inside its bytes under the x86-64 `div` / `fneg`
configuration, with `encAddr (k + 1) = encAddr k + |bs|`. `FloatNeg`'s register classes are
the premise `hfreg` (row `ENCODE-ENV-REGCLASS`). -/
theorem local_env_divNeg {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit)
    (hkind : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (op : mach.MachOp), prog.functions.val[i]? = some f →
      wit.steps.val[i]? = some v → v.val[j]? = some st → f.ops.val[st.first.val]? = some op →
      (∀ d l, op ≠ .PrimDesc d l) → EnvEffectOp op → st.kind = encode.verify.STEP_OP)
    (hfreg : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (d s : Std.U8),
      prog.functions.val[i]? = some f → f.ops.val[k]? = some (.FloatNeg d s) →
      X86Fpr d.val ∧ X86Fpr s.val) :
    ∀ i, i < prog.functions.val.length → ∀ k op,
      (BeamcProofs.Sim.fnOps prog i)[k]? = some op → (∃ rem, op = .DivRem rem) ∨
        (∃ d s, op = .FloatNeg d s) →
      ∃ bs, X86BytesAt out.text.val (encAddr out addrs i k) bs ∧
        encAddr out addrs i (k + 1) = encAddr out addrs i k + bs.length ∧
        BlockInX86 bs (effOp op) (fun m => EffPre op m ∧ m.env.div = some ⟨10, 11, true⟩ ∧
          m.env.fneg = some ⟨some 47⟩) := by
  obtain ⟨pre, Ws, Cs, H⟩ := layout_ops ht h hw
  intro i hi k op hop hdn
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
  have hE : EnvEffectOp op := by
    rcases hdn with ⟨rem, rfl⟩ | ⟨d, s, rfl⟩ <;> trivial
  have hnp : ∀ d l, op ≠ .PrimDesc d l := by
    intro d l he; subst he; rcases hdn with ⟨_, h1⟩ | ⟨_, _, h1⟩ <;> cases h1
  have hout := hw.out_none _ v k st hv hst
  have hkd := hkind _ _ v k st op hf hv hst hop' hnp hE
  obtain ⟨ex, sites1, rfl, hex⟩ := VerifyEnvKind0.prepare_step_env hop' hE
    (by rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_FIRST])
    (by rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_NEXT]) hstep
  obtain ⟨w0, w1, hcb'⟩ := hcb ex rfl
  rcases hdn with ⟨rem, rfl⟩ | ⟨d, s, rfl⟩
  · obtain ⟨bs, hbs, hfl, hsp, rfl⟩ := VerifyEnvKind0.expect_x86_emit (Q := (· = divRemBytes rem))
      (op := .DivRem rem) hkd hc hop' trivial (fun e s' hl' => by
        obtain ⟨e', h1, h2⟩ := x86_emit_divrem e s' (alloc.vec.Vec.deref _)
          (UScalar.cast .Usize st.first) 0#u32 rem
          (by simpa [alloc.vec.Vec.deref] using hop') (by omega)
        exact ⟨e', _, h1, h2, rfl⟩) hex
    obtain ⟨hn, hle, hpfx⟩ := check_bytes_plain_len hfl hsp hcb'
    refine ⟨divRemBytes rem, ?_, ?_, ?_⟩
    · rw [henc k (by omega), ← hbs]
      exact x86BytesAt_of_prefix hpfx (by omega)
    · rw [henc (k + 1) (by omega), henc k (by omega), hl, hn, hbs]
    · exact (x86_divrem_blockIn rem).mono (fun m hm => ⟨hm.1, hm.2.1⟩)
  · obtain ⟨hd, hs⟩ := hfreg _ _ k d s hf hop
    obtain ⟨bs, hbs, hfl, hsp, hblk⟩ := VerifyEnvKind0.expect_x86_emit (op := .FloatNeg d s)
      (Q := fun bs => BlockInX86 bs (effOp (.FloatNeg d s))
        (fun m => EffPre (.FloatNeg d s) m ∧ m.env.fneg = some ⟨some 47⟩)) hkd hc hop'
      trivial (fun e st' hl' => by
        obtain ⟨e', bs, h1, h2, -, h3⟩ := x86_emit_floatNegIn e st' (alloc.vec.Vec.deref _)
          (UScalar.cast .Usize st.first) 0#u32 d s
          (by simpa [alloc.vec.Vec.deref] using hop') hd hs (by omega)
        exact ⟨e', bs, h1, h2, h3⟩) hex
    obtain ⟨hn, hle, hpfx⟩ := check_bytes_plain_len hfl hsp hcb'
    refine ⟨bs, ?_, ?_, ?_⟩
    · rw [henc k (by omega), ← hbs]
      exact x86BytesAt_of_prefix hpfx (by omega)
    · rw [henc (k + 1) (by omega), henc k (by omega), hl, hn, hbs]
    · exact hblk.mono (fun m hm => ⟨hm.1, hm.2.2⟩)

/-- At an op index of the function's steps, `encAddr` is the validator's step address. -/
theorem encAddr_eq_stepAddr {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    {i : Nat} {v : alloc.vec.Vec encode.verify.Step} (hv : wit.steps.val[i]? = some v)
    {k : Nat} (hk : k < v.val.length) :
    encAddr out addrs i k = EncodeVerify.stepAddr addrs i k := by
  have hi : i < wit.steps.val.length := (List.getElem?_eq_some_iff.mp hv).1
  obtain ⟨r, hr', hrl⟩ := layout_rows h i hi
  have hvv : wit.steps.val[i] = v := by
    rw [List.getElem?_eq_getElem hi] at hv; exact Option.some.inj hv
  rw [hvv] at hrl
  unfold encAddr
  rw [if_pos (by simp [hr', hrl, hk])]

/-- **`LeaSym` of a literal in the env layout** (x86-64, narrow build): `lea dst, [rip + disp]`
at `encAddr k` with its `X86Pc32` relocation (addend −4) to `symRefName` at `+3`, the next op
7 bytes on. -/
theorem local_env_leaLit {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit)
    (hkind : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (op : mach.MachOp), prog.functions.val[i]? = some f →
      wit.steps.val[i]? = some v → v.val[j]? = some st → f.ops.val[st.first.val]? = some op →
      (∀ d l, op ≠ .PrimDesc d l) → EnvEffectOp op → st.kind = encode.verify.STEP_OP) :
    ∀ i, i < prog.functions.val.length → ∀ k d n,
      (BeamcProofs.Sim.fnOps prog i)[k]? = some (.LeaSym d (.Literal n)) →
      ∃ disp, X86BytesAt out.text.val (encAddr out addrs i k) (leaRipBytes d disp) ∧
        RelocAtX86Pc32 out.relocs.val (encAddr out addrs i k + 3) (symRefName prog (.Literal n)) ∧
        encAddr out addrs i (k + 1) = encAddr out addrs i k + 7 := by
  obtain ⟨pre, Ws, Cs, H⟩ := layout_ops ht h hw
  intro i hi k d n hop
  obtain ⟨fi, rfl⟩ := fn_usize hi
  have hf : prog.functions.val[fi.val]? = some prog.functions.val[fi.val] :=
    List.getElem?_eq_getElem hi
  rw [fnOps_of hf] at hop
  have hk : k < (prog.functions.val[fi.val]).ops.val.length := (List.getElem?_eq_some_iff.mp hop).1
  obtain ⟨-, henc, hops⟩ := H fi _ hf
  obtain ⟨v, st, pf, e, len, hv, hst, hfirst, hc, -, hprep, hej, hl, hcb, -⟩ := hops k _ hop
  have hkv : k < v.val.length := (List.getElem?_eq_some_iff.mp hst).1
  rw [ht] at hprep
  obtain ⟨o, s0, r0, s0', r0', ho, hstep⟩ := prep_step hf hprep hv hst
  rw [hej, Option.some.injEq] at ho
  subst ho
  have hop' : (prog.functions.val[fi.val]).ops.val[st.first.val]? = some (.LeaSym d (.Literal n)) := by
    rw [hfirst]; exact hop
  have hout := hw.out_none _ v k st hv hst
  have hout1 : st.out ≠ encode.verify.OUT_CALL_FIRST := by
    rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_FIRST]
  have hout2 : st.out ≠ encode.verify.OUT_CALL_NEXT := by
    rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_NEXT]
  have hkd := hkind _ _ v k st _ hf hv hst hop' (fun _ _ he => by cases he) trivial
  obtain ⟨disp, hbytes, hrel⟩ :=
    VerifyEnvSym.verify_encoded_layout_leaSym ht h hf hv hst hkd hc hout1 hout2 hop'
  obtain ⟨ex, sites1, rfl, hex⟩ := VerifyEnvKind0.prepare_step_env hop' trivial hout1 hout2 hstep
  obtain ⟨nm, r, -, hbs, hfs, -, -⟩ := VerifyEnvSym.expect_x86_leaLit hkd hc hop' hex
  obtain ⟨w0, w1, hcb'⟩ := hcb ex rfl
  have hn := check_bytes_n_fields (by rw [hfs]; simp) hcb'
  have hlen7 : len.val = 7 := by
    rw [hn, cast_len_small _ (by rw [hbs, leaRipBytes_length]; omega), hbs, leaRipBytes_length]
  rw [encAddr_eq_stepAddr h hv hkv]
  refine ⟨disp, hbytes, hrel, ?_⟩
  rw [henc (k + 1) (by omega), ← encAddr_eq_stepAddr h hv hkv, henc k (by omega), hl, hlen7]

end BeamcProofs.Sim.VerifyLocalX86
