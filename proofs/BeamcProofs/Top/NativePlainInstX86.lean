import BeamcProofs.Top.NativePlainX86
import BeamcProofs.Top.NativeLeaSymXZoneX86

/-!
# `nativeMachEv_x86`'s `plain` input at the certified run (LV)

`plain_of_layout` (`Top/NativePlainX86.lean`) with its two named inputs discharged:

* `fieldNoReloc`: a `PrimDesc`'s bytes are its expectation's, whose one field is a `Prim` field,
  which the validator covers as code (Front B's `layout_code_noreloc_fields` with `codeFieldPos`);
  a local branch's bytes, displacement included, are under no relocation (`branch_at`);
* `costsIn`: a site inside `[encAddr k, encAddr (k + 1))` past its start is the address of an op
  `j` with bytes (L1's `site_step`): in the same function `j < k` ends by `encAddr k` and `j > k`
  starts at `encAddr (k + 1)` or later; in another function the text ranges are disjoint (`hdisj`,
  #1438's `funcs_disjoint_of_layout`), as in B3's `leaSymXZone_of_certified`.

A `MachStep`'s op is a `PlainOp`, a `PrimDesc`, a `Jmp`, a `Jcc`, a `Label` or a `LeaSym`
(`MachStep`'s constructors); `nativeMachEv_x86`'s `plain` input excludes the last two.
-/

namespace BeamcProofs.Top.PlainX86

open Aeneas Aeneas.Std Result
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcCore.Mach BeamcCore.Verify BeamcProofs.EncodeVerify
open BeamcProofs.Sim.VerifyRedsSites (siteCost)
open BeamcProofs.Top.OpFactsX86Cert (opAt_mach layout_funcs_len)
open BeamcProofs.Top.GrowZoneX86 (encAddr_range)

/-- A `MachStep`'s op (its constructors). -/
theorem machStep_op {ops : List mach.MachOp} {m m' : MState} (h : MachStep ops m m') :
    ∃ op, ops[m.pc]? = some op ∧
      (PlainOp op ∨ (∃ d l, op = .PrimDesc d l) ∨ (∃ l, op = .Jmp l) ∨ (∃ c l, op = .Jcc c l) ∨
        (∃ l, op = .Label l) ∨ (∃ d s, op = .LeaSym d s)) := by
  cases h <;> refine ⟨_, ‹_›, ?_⟩ <;> simp [PlainOp]

/-- A `MachStep`'s op other than a `Label` or a `LeaSym` is one `plain_of_layout` takes. -/
theorem machStep_cls {ops : List mach.MachOp} {m m' : MState} (h : MachStep ops m m')
    (hnl : ∀ l, ops[m.pc]? ≠ some (.Label l)) (hns : ∀ d sym, ops[m.pc]? ≠ some (.LeaSym d sym)) :
    ∃ op, ops[m.pc]? = some op ∧
      (PlainOp op ∨ (∃ d l, op = .PrimDesc d l) ∨ (∃ l, op = .Jmp l) ∨ (∃ c l, op = .Jcc c l)) := by
  obtain ⟨op, hop, hc⟩ := machStep_op h
  refine ⟨op, hop, ?_⟩
  rcases hc with hc | hc | hc | hc | ⟨l, rfl⟩ | ⟨d, s, rfl⟩
  · exact Or.inl hc
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl hc))
  · exact Or.inr (Or.inr (Or.inr hc))
  · exact absurd hop (hnl l)
  · exact absurd hop (hns d s)

set_option maxHeartbeats 1600000 in
/-- **`nativeMachEv_x86`'s `plain` input** (x86-64, certified build), at a program whose ops are `mp`'s and whose op
addresses are ENC-IN's. -/
theorem plain_of_certified {mp : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets} {P : Prog}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified mp out w = ok (.Ok (reds, addrs, rets)))
    (hfuncs : P.funcs = mp.functions.val.map (·.ops.val))
    (haddr : ∀ g k, opAddrOf P g k = encAddr out addrs g k)
    (hmask : ∀ (i : Nat) (f : mach.PhysMachFunction), mp.functions.val[i]? = some f →
      f.saved_csr_mask.val < 8)
    (hfr : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (fr : Std.U32),
      mp.functions.val[i]? = some f →
      (f.ops.val[k]? = some (.FrameEnter fr) ∨ f.ops.val[k]? = some (.FrameExit fr)) →
      fr.val < 2 ^ 31)
    (hdisj : ∀ j k (hj : j < out.funcs.val.length) (hk : k < out.funcs.val.length), j ≠ k →
      ∀ x, (out.funcs.val[j].text_offset.val ≤ x ∧
          x < out.funcs.val[j].text_offset.val + out.funcs.val[j].text_len.val) →
        ¬ (out.funcs.val[k].text_offset.val ≤ x ∧
          x < out.funcs.val[k].text_offset.val + out.funcs.val[k].text_len.val)) :
    ∀ f ops (m m' : MState), P.funcs[f]? = some ops → MachStep ops m m' →
      (∀ l, ops[m.pc]? ≠ some (.Label l)) → (∀ d sym, ops[m.pc]? ≠ some (.LeaSym d sym)) →
      siteCost reds (opAddrOf P f m.pc) = none →
      X86PlainBody out.text.val out.relocs.val (siteCost reds) (opAddrOf P f m.pc)
        (localEnd (opAddrOf P f) m.pc) := by
  obtain ⟨hcs, hN⟩ := EncodeVerify.Certified.verify_certified_narrowKinds mp out w _ h
  have hok := EncodeVerify.Certified.verify_certified_opKinds mp out w _ h
  have hw := EncInX86.narrowWit_of_certified h
  have hk : ∀ (i : Nat) (v : alloc.vec.Vec encode.verify.Step) (j : Nat) (st : encode.verify.Step),
      w.steps.val[i]? = some v → v.val[j]? = some st →
      st.kind = encode.verify.STEP_OP ∨ st.kind = encode.verify.STEP_PRIM ∨
        st.kind = encode.verify.STEP_RT ∨ st.kind = encode.verify.STEP_GROW_CALL :=
    fun _ v _ st hv hst => (hcs v (List.mem_of_getElem? hv) st (List.mem_of_getElem? hst)).1
  have hnk := EncInX86.narrowKinds_of_certified hcs
  have hnk' : ∀ (i : Nat) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (st : encode.verify.Step), w.steps.val[i]? = some v → v.val[j]? = some st →
      VerifyLocalX86.NarrowKind st := by
    intro i v j st hv hst
    have := hnk i j st (by simp [fnSteps, hv, hst])
    simpa [VerifyLocalX86.NarrowKind] using this
  have hbk := VerifyLocalX86.branchKind_of_layout ht hN hw hnk'
  have hmono := VerifyLocalX86.encAddr_mono ht hN hw
  have hfl := layout_funcs_len hN
  obtain ⟨pre, Ws, Cs, H⟩ := VerifyLocalX86.layout_ops ht hN hw
  have htext := VerifyLocalX86.layout_text_len hN
  -- `fieldNoReloc`
  have hfield : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (op : mach.MachOp),
      mp.functions.val[i]? = some f → f.ops.val[k]? = some op →
      ((∃ d l, op = .PrimDesc d l) ∨ (∃ l, op = .Jmp l) ∨ (∃ c l, op = .Jcc c l)) →
      ∀ p, encAddr out addrs i k ≤ p → p < encAddr out addrs i (k + 1) →
        VerifyLocalX86.NoRelocAt out.relocs.val p := by
    intro i f k op hf hop hcls p hp1 hp2
    have hi : i < mp.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
    obtain ⟨fi, rfl⟩ := VerifyLocalX86.fn_usize hi
    rcases hcls with ⟨d, l, rfl⟩ | hbr
    · obtain ⟨-, henc, hops⟩ := H fi f hf
      obtain ⟨v, st, pf, e, len, hv, hst, hfirst, hc, -, hprep, hej, hl, hcb, -⟩ := hops k _ hop
      have hprep' := hprep
      rw [ht] at hprep'
      obtain ⟨o, s0, r0, s0', r0', ho, hstep⟩ := VerifyLocalX86.prep_step hf hprep' hv hst
      rw [hej, Option.some.injEq] at ho
      subst ho
      have hop' : f.ops.val[st.first.val]? = some (.PrimDesc d l) := by rw [hfirst]; exact hop
      have hout := hw.out_none _ v k st hv hst
      have hout1 : st.out ≠ encode.verify.OUT_CALL_FIRST := by
        rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_FIRST]
      have hout2 : st.out ≠ encode.verify.OUT_CALL_NEXT := by
        rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_NEXT]
      have hkd := hok.2.1 _ _ v k st d l hf hv hst hop'
      obtain ⟨ex, sites1, rfl, hex⟩ := VerifyEnvKind0.prepare_step_env hop' trivial hout1 hout2 hstep
      obtain ⟨q0, hbs, hfs, -, -⟩ := VerifyEnvPrim.expect_x86_prim hkd hc hop' hex
      obtain ⟨w0, w1, hcb'⟩ := hcb ex rfl
      have hn := MovesEncX86.check_bytes_len htext hcb'
      have hAk1 : encAddr out addrs fi.val (k + 1) = encAddr out addrs fi.val k + ex.bytes.val.length := by
        have hk' : k < f.ops.val.length := (List.getElem?_eq_some_iff.mp hop).1
        have e1 : encAddr out addrs fi.val (k + 1) = (Cs fi.val (k + 1)).cur.val := henc (k + 1) (by omega)
        have e2 : encAddr out addrs fi.val k = (Cs fi.val k).cur.val := henc k (by omega)
        rw [e1, e2, hl, hn.1]
      have hq := VerifyLocalX86.layout_code_noreloc_fields ht hN hw fi pf k ex hprep hej
        (by have := hn.2; omega) (p - encAddr out addrs fi.val k) (by omega)
        (by intro fl hfl _ _; rw [hfs] at hfl; simp at hfl; subst hfl; rfl)
      have hq' : VerifyLocalX86.NoRelocAt out.relocs.val
          (encAddr out addrs fi.val k + (p - encAddr out addrs fi.val k)) := hq
      rwa [show encAddr out addrs fi.val k + (p - encAddr out addrs fi.val k) = p by omega] at hq'
    · have hcl : ∃ cc l, VerifyBranchX86.condLabel op = some (cc, l) := by
        rcases hbr with ⟨l, rfl⟩ | ⟨c, l, rfl⟩
        · exact ⟨none, l, rfl⟩
        · exact ⟨some c, l, rfl⟩
      obtain ⟨cc, l, hcl⟩ := hcl
      obtain ⟨bs, disp, -, -, hnr, hend, -⟩ := VerifyBranchLayoutX86.branch_at ht hN hw hbk hf hop hcl
      have hend' : encAddr out addrs fi.val (k + 1) = encAddr out addrs fi.val k + bs.length := hend
      have hq := hnr (p - encAddr out addrs fi.val k) (by omega)
      have hq' : VerifyLocalX86.NoRelocAt out.relocs.val
          (encAddr out addrs fi.val k + (p - encAddr out addrs fi.val k)) := hq
      rwa [show encAddr out addrs fi.val k + (p - encAddr out addrs fi.val k) = p by omega] at hq'
  -- `costsIn`
  have hcost : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (op : mach.MachOp),
      mp.functions.val[i]? = some f → f.ops.val[k]? = some op →
      (PlainOp op ∨ (∃ d l, op = .PrimDesc d l) ∨ (∃ l, op = .Jmp l) ∨ (∃ c l, op = .Jcc c l)) →
      siteCost reds (encAddr out addrs i k) = none →
      ∀ p, encAddr out addrs i k ≤ p → p < encAddr out addrs i (k + 1) → siteCost reds p = none := by
    intro f fn k op hff hopk _ hns p hp1 hp2
    have hkl : k < fn.ops.val.length := (List.getElem?_eq_some_iff.mp hopk).1
    have hlt : f < mp.functions.val.length := (List.getElem?_eq_some_iff.mp hff).1
    rcases Nat.eq_or_lt_of_le hp1 with hpA | hpA
    · rw [← hpA]; exact hns
    cases hc : siteCost reds p with
    | none => rfl
    | some c =>
      exfalso
      obtain ⟨i', f', v, j', st, imm, l, hf', hv, hstv, -, hsa, -, -, hopj, hopj1, -, -, hsa1⟩ :=
        VerifyRedsSites.site_step ht h hc
      have hil : i' < mp.functions.val.length := (List.getElem?_eq_some_iff.mp hf').1
      obtain ⟨fi', rfl⟩ := VerifyLocalX86.fn_usize hil
      have hcnt : ∀ (j : Nat) (st : encode.verify.Step), v.val[j]? = some st →
          st.count.val = 1 := by
        intro j st hst; rw [hw.count_one _ v j st hv hst]; rfl
      obtain ⟨hrun, -, -⟩ := H fi' f' hf'
      obtain ⟨-, -, hlenv⟩ := hrun.first_eq (by simpa [alloc.vec.Vec.deref] using hv) hcnt
      have hvl := hlenv f' hf'
      have hjl : j' < v.val.length := (List.getElem?_eq_some_iff.mp hstv).1
      have hj1 : j' + 1 < f'.ops.val.length := (List.getElem?_eq_some_iff.mp hopj1).1
      have hp : VerifyLocalX86.encAddr out addrs fi'.val j' = p := by
        rw [← hsa]; exact VerifyLocalX86.encAddr_eq_stepAddr hN hv hjl
      have hp1 : p < VerifyLocalX86.encAddr out addrs fi'.val (j' + 1) := by
        rw [VerifyLocalX86.encAddr_eq_stepAddr hN hv (by omega)]; exact hsa1
      have hA1 : VerifyLocalX86.encAddr out addrs f k < p := hpA
      have hA2 : p < VerifyLocalX86.encAddr out addrs f (k + 1) := hp2
      by_cases hfe : fi'.val = f
      · subst hfe
        rw [hff, Option.some.injEq] at hf'
        subst hf'
        rcases Nat.lt_trichotomy j' k with hjk | hjk | hjk
        · have := hmono _ _ hff (j' + 1) k (by omega) (by omega)
          omega
        · subst hjk; omega
        · have := hmono _ _ hff (k + 1) j' (by omega) (by omega)
          omega
      · obtain ⟨hs1, he1⟩ := encAddr_range ht hN hw hff (by omega)
        obtain ⟨hs2, he2⟩ := encAddr_range ht hN hw hf' (by omega)
        refine hdisj f fi'.val (by omega) (by omega) (Ne.symm hfe) p ⟨?_, ?_⟩ ⟨?_, ?_⟩
        · have := hmono _ _ hff 0 k (by omega) (by omega); omega
        · have := hmono _ _ hff (k + 1) _ (by omega) (le_refl _); omega
        · have := hmono _ _ hf' 0 j' (by omega) (by omega); omega
        · have := hmono _ _ hf' (j' + 1) _ (by omega) (le_refl _); omega
  have Pl := plain_of_layout (costs := siteCost reds) ht hN hw hk hok.2.2.1 hok.2.2.2.2.2 hmask hfr
    hfield hcost
  intro g ops m m' hops hstep hnl hns hc0
  obtain ⟨op, hop, hcls⟩ := machStep_cls hstep hnl hns
  rw [hfuncs, List.getElem?_map] at hops
  cases hg : mp.functions.val[g]? with
  | none => rw [hg] at hops; cases hops
  | some fn =>
    rw [hg] at hops
    cases hops
    have hfun : opAddrOf P g = encAddr out addrs g := funext (haddr g)
    rw [hfun] at hc0 ⊢
    exact Pl g fn m.pc op hg hop hcls hc0

/-- **`nativeMachEv_x86`'s `plain` input at `instX86`**: the shape K2's statement reads. -/
theorem plain_instX86 {st : Stages} {img : Image} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets} {bootRet : BitVec 64} {literals : ConstArea}
    {bifOfKey : Nat → Option (Nat × Nat × Nat)} {dataAddr : String → Option (BitVec 64)}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified st.mach out w = ok (.Ok (reds, addrs, rets)))
    (hmask : ∀ (i : Nat) (f : mach.PhysMachFunction), st.mach.functions.val[i]? = some f →
      f.saved_csr_mask.val < 8)
    (hfr : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (fr : Std.U32),
      st.mach.functions.val[i]? = some f →
      (f.ops.val[k]? = some (.FrameEnter fr) ∨ f.ops.val[k]? = some (.FrameExit fr)) →
      fr.val < 2 ^ 31)
    (hdisj : ∀ j k (hj : j < out.funcs.val.length) (hk : k < out.funcs.val.length), j ≠ k →
      ∀ x, (out.funcs.val[j].text_offset.val ≤ x ∧
          x < out.funcs.val[j].text_offset.val + out.funcs.val[j].text_len.val) →
        ¬ (out.funcs.val[k].text_offset.val ≤ x ∧
          x < out.funcs.val[k].text_offset.val + out.funcs.val[k].text_len.val)) :
    ∀ f ops (m m' : MState), (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.funcs[f]? = some ops →
      MachStep ops m m' →
      (∀ l, ops[m.pc]? ≠ some (.Label l)) → (∀ d sym, ops[m.pc]? ≠ some (.LeaSym d sym)) →
      siteCost reds (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f m.pc) = none →
      X86PlainBody out.text.val out.relocs.val (siteCost reds)
        (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f m.pc)
        (localEnd (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f) m.pc) :=
  plain_of_certified ht h rfl (fun g k => instX86_opAddr_enc g k) hmask hfr hdisj

end BeamcProofs.Top.PlainX86
