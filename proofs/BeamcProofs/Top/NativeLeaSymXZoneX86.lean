import BeamcProofs.Top.NativeGrowZoneX86
import BeamcProofs.Top.NativeEncodedInX86Cert
import BeamcProofs.Sim.MachToIsa.VerifyNoRelocX86
import BeamcProofs.Sim.MachToIsa.VerifyEnvSymX
import BeamcProofs.Sim.MachToIsa.VerifyRedsStep
import BeamcProofs.Top.NativeRedsInstX86

/-!
# The plain zone of an x-entry's `LeaSym` (x86-64, certified build; B3 for LV's `leaSymXZone`)

A non-literal `LeaSym d x` at op `k` of function `f` is `lea dst, [rip + disp]`, seven bytes at
`A = encAddr f k`, and op `k + 1` is at `A + 7` (`local_env_leaX`). Its zone `[A, localEnd k)`
is plain:

* **no relocation** on any of its seven bytes: the validator marks every byte of the expectation
  code, the `Sym` displacement included (Front B's `layout_code_noreloc_fields` with
  `codeFieldPos`), so no external branch (it needs a relocation one byte on) and no relocated
  instruction starts in it;
* **no reduction site**: at `A` by hypothesis (`nosite`, the shape B fixed for `leaSymXZone`);
  inside, a site is the address of some op `j` with bytes (L1's `site_step`): in `f`, `j ≤ k` ends
  by `A` and `j > k` starts at `A + 7` or later; in another function the text ranges are disjoint
  (`hdisj`, `nativeMachEv_x86`'s `funcsDisj` input / #1438's `funcs_disjoint_of_layout`).
-/

namespace BeamcProofs.Top.LeaSymXZoneX86

open Aeneas Aeneas.Std Result
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcCore.Mach BeamcCore.Verify BeamcProofs.EncodeVerify
open BeamcProofs.Sim.VerifyRedsSites (siteCost)
open BeamcProofs.Top.OpFactsX86Cert (opAt_mach layout_funcs_len)
open BeamcProofs.Top.GrowZoneX86 (encAddr_range noRelocAt_off noRelocIn_of_at)

set_option maxHeartbeats 800000 in
/-- **`leaSymXZone`** (x86-64, certified build): the zone of a non-literal `LeaSym` with no site at
its address is plain. -/
theorem leaSymXZone_of_certified {mp : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets} {P : Prog}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified mp out w = ok (.Ok (reds, addrs, rets)))
    (hfuncs : P.funcs = mp.functions.val.map (·.ops.val))
    (haddr : ∀ g k, opAddrOf P g k = VerifyLocalX86.encAddr out addrs g k)
    (hdisj : ∀ j k (hj : j < out.funcs.val.length) (hk : k < out.funcs.val.length), j ≠ k →
      ∀ x, (out.funcs.val[j].text_offset.val ≤ x ∧
          x < out.funcs.val[j].text_offset.val + out.funcs.val[j].text_len.val) →
        ¬ (out.funcs.val[k].text_offset.val ≤ x ∧
          x < out.funcs.val[k].text_offset.val + out.funcs.val[k].text_len.val)) :
    ∀ f k d x, P.opAt f k = some (.LeaSym d x) → (∀ n, x ≠ .Literal n) →
      siteCost reds (opAddrOf P f k) = none →
      X86PlainZone out.text.val out.relocs.val (siteCost reds) (opAddrOf P f k)
        (localEnd (opAddrOf P f) k) := by
  obtain ⟨hcs, hN⟩ := EncodeVerify.Certified.verify_certified_narrowKinds mp out w _ h
  have hw := EncInX86.narrowWit_of_certified h
  -- the env ops' steps are `STEP_OP` (as `encodedInX86_of_layout`'s `hkEnv`)
  have hnk := EncInX86.narrowKinds_of_certified hcs
  have hnk' : ∀ (i : Nat) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (st : encode.verify.Step), w.steps.val[i]? = some v → v.val[j]? = some st →
      VerifyLocalX86.NarrowKind st := by
    intro i v j st hv hst
    have := hnk i j st (by simp [fnSteps, hv, hst])
    simpa [VerifyLocalX86.NarrowKind] using this
  have hkop := VerifyLocalX86.layout_kind_op ht hN hw hnk'
  have hkEnv : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (op : mach.MachOp), mp.functions.val[i]? = some f →
      w.steps.val[i]? = some v → v.val[j]? = some st → f.ops.val[st.first.val]? = some op →
      (∀ d l, op ≠ .PrimDesc d l) → EnvEffectOp op → st.kind = encode.verify.STEP_OP := by
    intro i f v j st op hf hv hst hop hnp he
    exact hkop i f v j st op hf hv hst hop (EncInX86.envOp_rule hnp he).1
      (EncInX86.envOp_rule hnp he).2
  have hfl := layout_funcs_len hN
  have hmono := VerifyLocalX86.encAddr_mono ht hN hw
  intro f k d x hop hx hns
  obtain ⟨hlt, hopF⟩ := opAt_mach hfuncs hop
  have hfun : opAddrOf P f = VerifyLocalX86.encAddr out addrs f := funext (haddr f)
  rw [hfun] at hns ⊢
  obtain ⟨disp, hbytes, -, hnext⟩ :=
    VerifyLocalX86.local_env_leaX ht hN hw hkEnv f hlt k d x hopF hx
  have hff : mp.functions.val[f]? = some mp.functions.val[f] := List.getElem?_eq_getElem hlt
  have hopk : mp.functions.val[f].ops.val[k]? = some (.LeaSym d x) := by
    rw [← VerifyLocalX86.fnOps_of hff]; exact hopF
  have hkl : k < mp.functions.val[f].ops.val.length := (List.getElem?_eq_some_iff.mp hopk).1
  set A := VerifyLocalX86.encAddr out addrs f k with hA
  have hend : localEnd (VerifyLocalX86.encAddr out addrs f) k = A + 7 := by unfold localEnd; omega
  rw [hend]
  -- every byte of the `lea` is code: no relocation window over it
  have hno7 : ∀ q < 7, VerifyLocalX86.NoRelocAt out.relocs.val (A + q) := by
    obtain ⟨fi, hfi⟩ := VerifyLocalX86.fn_usize hlt
    subst hfi
    obtain ⟨pre, Ws, Cs, H⟩ := VerifyLocalX86.layout_ops ht hN hw
    obtain ⟨-, -, hops⟩ := H fi _ hff
    obtain ⟨v, st, pf, e, len, hv, hst, hfirst, hc, -, hprep, hej, -, -, -⟩ := hops k _ hopk
    have hprep' := hprep
    rw [ht] at hprep'
    obtain ⟨o, s0, r0, s0', r0', ho, hstep⟩ := VerifyLocalX86.prep_step hff hprep' hv hst
    rw [hej, Option.some.injEq] at ho
    subst ho
    have hopS : mp.functions.val[fi.val].ops.val[st.first.val]? = some (.LeaSym d x) := by
      rw [hfirst]; exact hopk
    have hout := hw.out_none _ v k st hv hst
    have hout1 : st.out ≠ encode.verify.OUT_CALL_FIRST := by
      rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_FIRST]
    have hout2 : st.out ≠ encode.verify.OUT_CALL_NEXT := by
      rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_NEXT]
    have hkd := hkEnv _ _ v k st _ hff hv hst hopS (fun _ _ he => by cases he) trivial
    obtain ⟨ex, sites1, rfl, hex⟩ := VerifyEnvKind0.prepare_step_env hopS trivial hout1 hout2 hstep
    obtain ⟨r, hbs, hfs, -, -⟩ := VerifyEnvSymX.expect_x86_leaX hx hkd hc hopS hex
    intro q hq
    exact VerifyLocalX86.layout_code_noreloc_fields ht hN hw fi pf k ex hprep hej
      (by rw [hbs, leaRipBytes_length]; simp only [U32.max_eq]; omega) q
      (by rw [hbs, leaRipBytes_length]; exact hq)
      (by intro fl hfl _ _; rw [hfs] at hfl; simp at hfl; subst hfl; rfl)
  have hnoIn : ∀ q n, 0 < n → A ≤ q → q + n ≤ A + 7 → NoRelocIn out.relocs.val q n := by
    intro q n hn0 hq hn
    exact noRelocIn_of_at hn0 fun y hy1 hy2 => by
      have := hno7 (y - A) (by omega)
      rwa [show A + (y - A) = y by omega] at this
  -- no external branch at a byte `q` whose `q + 1` holds no relocation
  have hnoExt : ∀ q, VerifyLocalX86.NoRelocAt out.relocs.val (q + 1) →
      ¬ X86ExternAt out.text.val out.relocs.val q := by
    rintro q hq ⟨⟨S, r, hr, ho, -⟩, -⟩
    exact noRelocAt_off hq r hr ho
  have hlen : A + 7 ≤ out.text.val.length := by
    have := hbytes.end_le; rw [leaRipBytes_length] at this; exact this
  -- no reduction site in the `lea`
  have hcost : ∀ p, A ≤ p → p < A + 7 → siteCost reds p = none := by
    intro p hp1 hp2
    rcases Nat.eq_or_lt_of_le hp1 with hpA | hpA
    · rw [← hpA]; exact hns
    cases hc : siteCost reds p with
    | none => rfl
    | some c =>
      exfalso
      obtain ⟨i', f', v, j', st, imm, l, hf', hv, hstv, -, hsa, -, -, hopj, hopj1, -, -, hsa1⟩ :=
        VerifyRedsSites.site_step ht h hc
      have hil : i' < mp.functions.val.length := (List.getElem?_eq_some_iff.mp hf').1
      obtain ⟨pre, Ws, Cs, H⟩ := VerifyLocalX86.layout_ops ht hN hw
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
      by_cases hfe : fi'.val = f
      · -- this function: another op than `k`
        subst hfe
        rw [hff, Option.some.injEq] at hf'
        subst hf'
        rcases Nat.lt_trichotomy j' k with hjk | hjk | hjk
        · have := hmono _ _ hff (j' + 1) k (by omega) (by omega)
          omega
        · subst hjk; rw [hopk] at hopj; cases hopj
        · have := hmono _ _ hff (k + 1) j' (by omega) (by omega)
          omega
      · -- another function: disjoint text ranges
        obtain ⟨hs1, he1⟩ := encAddr_range ht hN hw hff (by omega)
        obtain ⟨hs2, he2⟩ := encAddr_range ht hN hw hf' (by omega)
        refine hdisj f fi'.val (by omega) (by omega) (Ne.symm hfe) p ⟨?_, ?_⟩ ⟨?_, ?_⟩
        · have := hmono _ _ hff 0 k (by omega) (by omega); omega
        · have := hmono _ _ hff (k + 1) _ (by omega) (le_refl _); omega
        · have := hmono _ _ hf' 0 j' (by omega) (by omega); omega
        · have := hmono _ _ hf' (j' + 1) _ (by omega) (le_refl _); omega
  refine ⟨hlen, ⟨hnoExt A (hno7 1 (by omega)), fun bs i hb hd => ?_⟩,
    fun p hp1 hp2 => ⟨hcost p hp1 hp2, fun h5 => ?_, fun bs i hb hd hle => ?_⟩⟩
  · -- the instruction at `A` is the whole `lea`
    obtain ⟨rfl, -⟩ := x86_decode_boundary hb hd hbytes (lea_rip_decode d disp)
    rw [leaRipBytes_length]
    exact hnoIn A 7 (by decide) (le_refl _) (le_refl _)
  · refine hnoExt p ?_
    have := hno7 (p + 1 - A) (by omega)
    rwa [show A + (p + 1 - A) = p + 1 by omega] at this
  · refine hnoIn p bs.length ?_ hp1 hle
    cases bs with
    | nil => simp [decodeX86] at hd
    | cons => simp

/-- **`leaSymXZone` at `instX86`**: the shape LV's `plain` assembly reads. -/
theorem leaSymXZone_instX86 {st : Stages} {img : Image} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets} {bootRet : BitVec 64} {literals : ConstArea}
    {bifOfKey : Nat → Option (Nat × Nat × Nat)} {dataAddr : String → Option (BitVec 64)}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified st.mach out w = ok (.Ok (reds, addrs, rets)))
    (hdisj : ∀ j k (hj : j < out.funcs.val.length) (hk : k < out.funcs.val.length), j ≠ k →
      ∀ x, (out.funcs.val[j].text_offset.val ≤ x ∧
          x < out.funcs.val[j].text_offset.val + out.funcs.val[j].text_len.val) →
        ¬ (out.funcs.val[k].text_offset.val ≤ x ∧
          x < out.funcs.val[k].text_offset.val + out.funcs.val[k].text_len.val)) :
    ∀ f k d x,
      (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.opAt f k = some (.LeaSym d x) →
      (∀ n, x ≠ .Literal n) →
      siteCost reds (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f k) = none →
      X86PlainZone out.text.val out.relocs.val (siteCost reds)
        (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f k)
        (localEnd (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f) k) :=
  leaSymXZone_of_certified ht h rfl (fun g k => (instX86_opAddr_enc g k).trans rfl) hdisj

end BeamcProofs.Top.LeaSymXZoneX86
