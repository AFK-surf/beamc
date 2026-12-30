/-
Workflow E, E3-In (x86-64): `X86EnvLayout.block` for `PrimDesc` from `verify_encoded_layout`:
`mov dst32, id` at `encAddr`, run inside its bytes under `env.prims l` equal to the witness table's
id of the function's local descriptor `l` (`X86EnvOk`), the next op right after it.
-/
import BeamcProofs.Sim.MachToIsa.VerifyLocalEnvX86
import BeamcProofs.EncodeVerifyPrimId

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyLocalX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyCursorX86

/-- **`PrimDesc` in the env layout** (x86-64, narrow build, `PRIM` step): op `k` of function `i`
is `mov dst32, id` at `encAddr k`, run inside its bytes under `env.prims l` equal to the witness
table's id of `i`'s local descriptor `l` (`ids[starts[i] + l]`, the row `PrimTable::patch` writes;
`check_prim` checks the site against it), with `encAddr (k + 1) = encAddr k + |bs|`. -/
theorem local_env_primDesc {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit)
    (hkind : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (d : Std.U8) (l : Std.U32),
      prog.functions.val[i]? = some f → wit.steps.val[i]? = some v → v.val[j]? = some st →
      f.ops.val[st.first.val]? = some (.PrimDesc d l) → st.kind = encode.verify.STEP_PRIM)
    (hreg : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (d : Std.U8) (l : Std.U32),
      prog.functions.val[i]? = some f → f.ops.val[k]? = some (.PrimDesc d l) → d.val < 16) :
    ∀ i, i < prog.functions.val.length → ∀ k d l,
      (BeamcProofs.Sim.fnOps prog i)[k]? = some (.PrimDesc d l) →
      ∃ bs, X86BytesAt out.text.val (encAddr out addrs i k) bs ∧
        encAddr out addrs i (k + 1) = encAddr out addrs i k + bs.length ∧
        BlockInX86 bs (effOp (.PrimDesc d l)) (fun m => EffPre (.PrimDesc d l) m ∧
          m.env.prims l = (((wit.prims.ids.val[((wit.prims.starts.val[i]?).map (·.val)).getD 0 +
            l.val]?).map (·.bv.setWidth 64)).getD 0)) ∧
        l.val < (((prog.functions.val[i]?).map (·.prims.val.length)).getD 0) := by
  obtain ⟨pre, Ws, Cs, H⟩ := layout_ops ht h hw
  intro i hi k d l hop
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
  have hop' : (prog.functions.val[fi.val]).ops.val[st.first.val]? = some (.PrimDesc d l) := by
    rw [hfirst]; exact hop
  have hout := hw.out_none _ v k st hv hst
  have hout1 : st.out ≠ encode.verify.OUT_CALL_FIRST := by
    rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_FIRST]
  have hout2 : st.out ≠ encode.verify.OUT_CALL_NEXT := by
    rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_NEXT]
  have hkd := hkind _ _ v k st d l hf hv hst hop'
  have hd := hreg _ _ k d l hf hop
  obtain ⟨id, hbytes, -, w0, w1, hcp⟩ :=
    VerifyEnvPrim.verify_encoded_layout_primDesc ht h hf hv hst hkd hc hout1 hout2 hop' hd
  obtain ⟨s0, hs0, hid⟩ := BeamcProofs.EncodeVerify.PrimId.check_prim_id hcp
  obtain ⟨_, hlr⟩ := BeamcProofs.EncodeVerify.PrimId.check_prim_range hcp
  obtain ⟨ex, sites1, rfl, hex⟩ := VerifyEnvKind0.prepare_step_env hop' trivial hout1 hout2 hstep
  obtain ⟨p, hbs, hfs, -, -⟩ := VerifyEnvPrim.expect_x86_prim hkd hc hop' hex
  obtain ⟨w2, w3, hcb'⟩ := hcb ex rfl
  have hn := check_bytes_n_fields (by rw [hfs]; simp) hcb'
  have hpl : (primIdBytes d id.bv).length = (primIdBytes d 0).length := by
    simp [primIdBytes, le32]
  have hpl6 : (primIdBytes d 0).length ≤ 6 := by
    have := rexBytes_length false 0#u8 0#u8 d false
    simp [primIdBytes, le32]; omega
  have hlen : len.val = (primIdBytes d id.bv).length := by
    rw [hn, cast_len_small _ (by rw [hbs]; omega), hbs, hpl]
  rw [encAddr_eq_stepAddr h hv hkv]
  refine ⟨primIdBytes d id.bv, hbytes, ?_, ?_, by simpa [hf] using hlr⟩
  · rw [henc (k + 1) (by omega), ← encAddr_eq_stepAddr h hv hkv, henc k (by omega), hl, hlen]
  · refine (x86_primDesc_blockIn d l id.bv hd).mono (fun m hm => ⟨hm.1, ?_⟩)
    rw [hm.2, hs0]
    simp only [Option.map_some, Option.getD_some]
    rw [hid]
    rfl
