import BeamcProofs.Top.NativeLeaSymXZoneX86
import BeamcProofs.Top.NativeLeaSymLitX86
import BeamcProofs.Sim.MachToIsa.VerifyLocalEnvX86
import BeamcProofs.EncodeVerifyRelocs

/-!
# The zone of a literal's `LeaSym` (x86-64, certified build; `leaSym_instX86`'s `litZone`)

A literal `LeaSym d (Literal n)` at op `k` of function `f` is `lea dst, [rip + disp]`, seven bytes
at `A = encAddr f k` with its `X86Pc32` relocation (addend −4) to `symRefName (Literal n)` at
`A + 3`, and op `k + 1` is at `A + 7` (`local_env_leaLit`). Its zone (`X86DataLeaZone`):

* **no reduction site at `A`**: a site is the address of some op `j` whose bytes start there (L1's
  `site_step`); in `f`, `j < k` ends by `A`, `j = k` is not a reduction op and `j > k` starts at
  `A + 7` or later; in another function the text ranges are disjoint (`hdisj`);
* **no relocation on its seven bytes other than its own**: bytes `A .. A + 2` are expectation code
  outside every field window, so under no relocation (Front B's `layout_code_noreloc_fields`); the
  own relocation's window is `[A + 3, A + 7)`; and the certified validator's `relocs_disjoint`
  (`RelocsDisjoint`) makes every other relocation's window disjoint from it. A window that ends
  in `(A, A + 3]` would cover one of the first three bytes, so it ends by `A`.
-/

namespace BeamcProofs.Top.LeaSymLitZoneX86

open Aeneas Aeneas.Std Result
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcCore.Mach BeamcCore.Verify BeamcProofs.EncodeVerify
open BeamcProofs.Sim.VerifyRedsSites (siteCost)
open BeamcProofs.Top.OpFactsX86Cert (opAt_mach layout_funcs_len)
open BeamcProofs.Top.GrowZoneX86 (encAddr_range)

/-- Two distinct members of a list whose windows are in order and disjoint (`RelocsDisjoint`,
the certified validator's `relocs_disjoint`) have disjoint windows. -/
theorem relocsDisjoint_apart {rs : List encode.Relocation}
    (hrd : EncodeVerify.Relocs.RelocsDisjoint rs) {a b : encode.Relocation} (ha : a ∈ rs)
    (hb : b ∈ rs) (hne : a ≠ b) :
    a.offset.val + relocWidth a.kind ≤ b.offset.val ∨ b.offset.val + relocWidth b.kind ≤ a.offset.val := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have hij : i ≠ j := fun e => hne (by subst e; rfl)
  have w : ∀ r : encode.Relocation, EncodeVerify.Relocs.relocW r = relocWidth r.kind := by
    intro r; cases hk : r.kind <;> simp [EncodeVerify.Relocs.relocW, hk, relocWidth]
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · left; rw [← w]; exact hrd i j h hj
  · right; rw [← w]; exact hrd j i h hi

set_option maxHeartbeats 800000 in
/-- **`litZone`** (x86-64, certified build): the zone of a literal `LeaSym` holds no reduction site
and no relocation but its own. -/
theorem litZone_of_certified {mp : mach.PhysMachProgram} {out : encode.CompiledProgram}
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
    ∀ f k d n, P.opAt f k = some (.LeaSym d (.Literal n)) →
      X86DataLeaZone out.relocs.val (siteCost reds) (symRefName mp (.Literal n)) (opAddrOf P f k) := by
  obtain ⟨hcs, hN⟩ := EncodeVerify.Certified.verify_certified_narrowKinds mp out w _ h
  have hrd := EncodeVerify.Relocs.verify_certified_relocsDisjoint mp out w _ h
  have hw := EncInX86.narrowWit_of_certified h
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
  intro f k d n hop
  obtain ⟨hlt, hopF⟩ := opAt_mach hfuncs hop
  have hfun : opAddrOf P f = VerifyLocalX86.encAddr out addrs f := funext (haddr f)
  rw [hfun]
  obtain ⟨disp, hbytes, hrel, hnext⟩ :=
    VerifyLocalX86.local_env_leaLit ht hN hw hkEnv f hlt k d n hopF
  have hff : mp.functions.val[f]? = some mp.functions.val[f] := List.getElem?_eq_getElem hlt
  have hopk : mp.functions.val[f].ops.val[k]? = some (.LeaSym d (.Literal n)) := by
    rw [← VerifyLocalX86.fnOps_of hff]; exact hopF
  have hkl : k < mp.functions.val[f].ops.val.length := (List.getElem?_eq_some_iff.mp hopk).1
  set A := VerifyLocalX86.encAddr out addrs f k with hA
  -- the `lea`'s first three bytes (before its relocated field) are code: under no relocation
  have hno3 : ∀ q < 3, VerifyLocalX86.NoRelocAt out.relocs.val (A + q) := by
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
    have hopS : mp.functions.val[fi.val].ops.val[st.first.val]? = some (.LeaSym d (.Literal n)) := by
      rw [hfirst]; exact hopk
    have hout := hw.out_none _ v k st hv hst
    have hout1 : st.out ≠ encode.verify.OUT_CALL_FIRST := by
      rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_FIRST]
    have hout2 : st.out ≠ encode.verify.OUT_CALL_NEXT := by
      rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_NEXT]
    have hkd := hkEnv _ _ v k st _ hff hv hst hopS (fun _ _ he => by cases he) trivial
    obtain ⟨ex, sites1, rfl, hex⟩ := VerifyEnvKind0.prepare_step_env hopS trivial hout1 hout2 hstep
    obtain ⟨nm, r, -, hbs, hfs, hr3, -⟩ := VerifyEnvSym.expect_x86_leaLit hkd hc hopS hex
    intro q hq
    exact VerifyLocalX86.layout_code_noreloc_fields ht hN hw fi pf k ex hprep hej
      (by rw [hbs, leaRipBytes_length]; simp only [U32.max_eq]; omega) q
      (by rw [hbs, leaRipBytes_length]; omega)
      (by
        intro fl hfl hle _
        rw [hfs] at hfl; simp at hfl; subst hfl
        simp only [VerifyEnvField.fieldPos] at hle; omega)
  -- no reduction site at `A`
  have hcost : siteCost reds A = none := by
    cases hc : siteCost reds A with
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
      have hp : VerifyLocalX86.encAddr out addrs fi'.val j' = A := by
        rw [← hsa]; exact VerifyLocalX86.encAddr_eq_stepAddr hN hv hjl
      have hp1 : A < VerifyLocalX86.encAddr out addrs fi'.val (j' + 1) := by
        rw [VerifyLocalX86.encAddr_eq_stepAddr hN hv (by omega)]; exact hsa1
      by_cases hfe : fi'.val = f
      · subst hfe
        rw [hff, Option.some.injEq] at hf'
        subst hf'
        rcases Nat.lt_trichotomy j' k with hjk | hjk | hjk
        · have := hmono _ _ hff (j' + 1) k (by omega) (by omega)
          omega
        · subst hjk; rw [hopk] at hopj; cases hopj
        · have := hmono _ _ hff (k + 1) j' (by omega) (by omega)
          omega
      · obtain ⟨hs1, he1⟩ := encAddr_range ht hN hw hff (by omega)
        obtain ⟨hs2, he2⟩ := encAddr_range ht hN hw hf' (by omega)
        refine hdisj f fi'.val (by omega) (by omega) (Ne.symm hfe) A ⟨?_, ?_⟩ ⟨?_, ?_⟩
        · have := hmono _ _ hff 0 k (by omega) (by omega); omega
        · have := hmono _ _ hff (k + 1) _ (by omega) (le_refl _); omega
        · have := hmono _ _ hf' 0 j' (by omega) (by omega); omega
        · have := hmono _ _ hf' (j' + 1) _ (by omega) (le_refl _); omega
  refine ⟨hcost, fun rr hrr => ?_⟩
  obtain ⟨r, hr, hro, hrs, hrk, hra⟩ := hrel
  by_cases hsame : rr = r
  · subst hsame; exact .inl ⟨hro, hrs, hrk, hra⟩
  · right
    have hwr : relocWidth r.kind = 4 := by rw [hrk]; rfl
    have hww := relocWidth_pos rr.kind
    -- the two windows are disjoint (`relocs_disjoint`)
    rcases relocsDisjoint_apart hrd hrr hr hsame with hle | hle
    · -- `rr` ends by `A + 3`: then by `A` (it would cover one of the first three bytes)
      left
      by_contra hc
      have hb : rr.offset.val + relocWidth rr.kind - 1 - A < 3 := by omega
      have := hno3 _ hb rr hrr
      simp only [VerifyLocalX86.relocWidth] at this
      omega
    · omega

/-- **`litZone` at `instX86`**: the shape `leaSym_instX86`'s `litZone` reads. -/
theorem litZone_instX86 {st : Stages} {img : Image} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets} {bootRet : BitVec 64} {literals : ConstArea}
    {bifOfKey : Nat → Option (Nat × Nat × Nat)} {dataAddr : String → Option (BitVec 64)}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified st.mach out w = ok (.Ok (reds, addrs, rets)))
    (hdisj : ∀ j k (hj : j < out.funcs.val.length) (hk : k < out.funcs.val.length), j ≠ k →
      ∀ x, (out.funcs.val[j].text_offset.val ≤ x ∧
          x < out.funcs.val[j].text_offset.val + out.funcs.val[j].text_len.val) →
        ¬ (out.funcs.val[k].text_offset.val ≤ x ∧
          x < out.funcs.val[k].text_offset.val + out.funcs.val[k].text_len.val)) :
    ∀ f k d n,
      (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.opAt f k =
        some (.LeaSym d (.Literal n)) →
      X86DataLeaZone out.relocs.val (siteCost reds) (symRefName st.mach (.Literal n))
        (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f k) :=
  litZone_of_certified ht h rfl (fun g k => (instX86_opAddr_enc g k).trans rfl) hdisj

end BeamcProofs.Top.LeaSymLitZoneX86
