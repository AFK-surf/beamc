/-
Workflow E, E4 (x86-64, narrow build): the plain zone of a stack-growth step (`growZone`). The
step's bytes are `mov r10d, fr` (`41 BA` and 4 immediate bytes: `fr < 2^32`) then the thunk's
`call rel32`; no relocation window holds a byte of the `mov` (LV's clause 5,
`layout_code_noreloc`: the only field of the step is the call's).
-/
import BeamcProofs.Sim.MachToIsa.VerifyGrowX86
import BeamcProofs.Sim.MachToIsa.VerifyNoRelocX86

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyLocalX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyEnvField (fieldPos check_bytes_fields)

set_option maxHeartbeats 800000 in
/-- **The grow step's zone facts** (x86-64, narrow build): `mov r10d, fr` then `call rel32` at
`encAddr k`, the next op 11 bytes on, and no relocation window on the `mov`'s 6 bytes. -/
theorem layout_growCall_zone {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit)
    (hkind : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (fr : Std.U32),
      prog.functions.val[i]? = some f →
      wit.steps.val[i]? = some v → v.val[j]? = some st →
      f.ops.val[st.first.val]? = some (.GrowStack fr) → st.kind = encode.verify.STEP_GROW_CALL) :
    ∀ i, i < prog.functions.val.length → ∀ k fr,
      (BeamcProofs.Sim.fnOps prog i)[k]? = some (.GrowStack fr) →
      ∃ b2 b3 b4 b5 : Std.U8,
        X86BytesAt out.text.val (encAddr out addrs i k)
          ([65#u8, 186#u8, b2, b3, b4, b5] ++ call32Bytes 0) ∧
        encAddr out addrs i (k + 1) = encAddr out addrs i k + 11 ∧
        ∀ q, q < 6 → NoRelocAt out.relocs.val (encAddr out addrs i k + q) := by
  obtain ⟨pre, Ws, Cs, H⟩ := layout_ops ht h hw
  intro i hi k fr hop
  obtain ⟨fi, rfl⟩ := fn_usize hi
  have hf : prog.functions.val[fi.val]? = some prog.functions.val[fi.val] :=
    List.getElem?_eq_getElem hi
  rw [fnOps_of hf] at hop
  set f := prog.functions.val[fi.val] with hfdef
  have hk : k < f.ops.val.length := (List.getElem?_eq_some_iff.mp hop).1
  obtain ⟨-, henc, hops⟩ := H fi _ hf
  obtain ⟨v, st, pf, e, len, hv, hst, hfirst, hc, -, hprep, hej, hl, hcb, -⟩ := hops k _ hop
  have hprep0 := hprep
  rw [ht] at hprep
  obtain ⟨o, s0, r0, s0', r0', ho, hstep⟩ := prep_step hf hprep hv hst
  rw [hej, Option.some.injEq] at ho
  subst ho
  have hop' : f.ops.val[st.first.val]? = some (.GrowStack fr) := by rw [hfirst]; exact hop
  have hout := hw.out_none _ v k st hv hst
  have hkd := hkind _ _ v k st fr hf hv hst hop'
  have hnb : encode.verify.op_is_branch (.GrowStack fr) = ok false := by
    simp [encode.verify.op_is_branch]
  obtain ⟨ex, sites1, rfl, hex⟩ := prepare_step_gen hop' hnb
    (by rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_FIRST])
    (by rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_NEXT]) hstep
  obtain ⟨g, bs, r, hgid, hbs, hfs, mv, vv, hbsv, hro, hmv0, hmvl, hvv, hblk, hmvb⟩ := expect_x86_ruleAt
    (P := fun g => abi_names.native_thunk.NativeThunk.func_id .GrowStack = ok g)
    (Q := GrowBytes fr) hc hop' (by intro l he; cases he) (fun _ hff0 hl0 hr =>
      x86_rule_grow_func hkd hop' hl0 (by rw [hff0]; simp [U32.max_eq]) hr) hex
  obtain ⟨S, hS⟩ := grow_thunk_some hgid
  obtain ⟨w0, w1, hcb'⟩ := hcb ex rfl
  have hbl' : bs.length = mv.length + 5 := by
    rw [hbsv, List.length_append]; simp [call32Bytes, le32]
  have hbl : ex.bytes.val.length ≤ U32.max := by rw [hbs, hbl']; simp [U32.max_eq]; omega
  obtain ⟨hle, hout', hfld⟩ := check_bytes_fields (by rw [hfs]; simp) hbl hcb'
  have hn := check_bytes_n_fields (by rw [hfs]; simp) hcb'
  have hnv : len.val = ex.bytes.val.length := by
    rw [hn]; simp; scalar_tac
  obtain ⟨w2, w3, hcf⟩ := hfld (.Func r g) (by rw [hfs]; simp)
  obtain ⟨q, hq, hth, -⟩ := check_field_func hcf
  have hA : encAddr out addrs fi.val k = (Cs fi.val k).cur.val := henc k (by omega)
  have hqv : q.val = encAddr out addrs fi.val k + mv.length + 1 := by rw [hq, hro, hA]; omega
  obtain ⟨rl, hrm, hoff, hsym, hkk, ha⟩ := hth S hS
  have hz := check_field_func_zero hcf hS
  obtain ⟨b2, b3, b4, b5, rfl⟩ := hmvb
  have hno := layout_code_noreloc ht h hw fi pf k ex hprep0 hej hbl
  refine ⟨b2, b3, b4, b5, ?_, ?_, fun q hq => ?_⟩
  · refine x86BytesAt_of_prefix (VerifyEnvPrim.prefix_of_getElem? ?_ fun x hx => ?_) (by omega)
    · rw [List.length_drop, ← hbsv, hbl']; rw [hbs, hbl'] at hle; have := hA; omega
    · rw [List.getElem?_drop]
      by_cases hx1 : 6 + 1 ≤ x ∧ x < 6 + 5
      · have hzx := hz (x - (6 + 1)) (by omega)
        rw [show (Cs fi.val k).cur.val + r.val + (x - (6 + 1)) = encAddr out addrs fi.val k + x by
          rw [hro, hA]; simp; omega] at hzx
        rw [hzx, List.getElem?_append_right (by simp; omega)]
        have : x - 6 = 1 ∨ x - 6 = 2 ∨ x - 6 = 3 ∨ x - 6 = 4 := by omega
        simp only [List.length_cons, List.length_nil]
        rcases this with h1 | h1 | h1 | h1 <;> rw [h1] <;> rfl
      · have hx' : x < ex.bytes.val.length := by rw [hbs, hbsv]; exact hx
        have := hout' x hx' (fun fl hfl => by
          rw [hfs] at hfl
          simp only [List.mem_singleton] at hfl
          subst hfl
          simp only [fieldPos, hro]
          simp; omega)
        rw [hA, this, hbs, hbsv]
  · rw [henc (k + 1) (by omega), hA, hl, hnv, hbs, hbl']; simp
  · refine hno q (by rw [hbs, hbl']; simp; omega) (fun fl hfl hin => ?_)
    rw [hfs] at hfl
    simp only [List.mem_singleton] at hfl
    subst hfl
    simp only [fieldPos, hro] at hin
    simp at hin; omega

end BeamcProofs.Sim.VerifyLocalX86
