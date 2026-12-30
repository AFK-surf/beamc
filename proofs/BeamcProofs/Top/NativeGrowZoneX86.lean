import BeamcProofs.Top.NativeOpFactsX86Cert
import BeamcProofs.Sim.MachToIsa.VerifyGrowZoneX86

/-!
`nativeMachEv_x86`'s `F` input's `growZone` (x86-64, certified build): a `GrowStack fr` op's bytes before its
thunk call, `[A, A + 6)` with `A = opAddrOf f k`, are a plain zone, and the call at `A + 6` is no
reduction site.

The bytes are `mov r10d, fr` (`41 BA` + imm32, `layout_growCall_zone`) then `call rel32`.
* relocations / external branches: no relocation window holds a byte of the `mov` (LV's clause 5);
  an instruction decoded at `A` is the whole 6-byte `mov` (`decode_41BA_len`).
* reduction sites: a site is a step address whose op is `sub r14, imm` followed by `jle`
  (`hsite`, L1's `site_step`), at least one byte long. In this function it is another op than
  `k`, so it lies before `A` or at or past `A + 11` (`encAddr` is monotone); in another function
  it lies in that function's text range, disjoint from this one's (`hdisj`, #1438's
  `funcs_disjoint_of_layout`). `A` itself (`41`) and `A + 6` (`E8`) are not a debit's first byte
  (`hdebit`, L1's `costs_none_of_not_debit`).
-/

namespace BeamcProofs.Top.GrowZoneX86

open Aeneas Aeneas.Std Result
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcCore.Mach BeamcCore.Verify BeamcProofs.EncodeVerify
open BeamcProofs.Top (x86FuncAddr)
open BeamcProofs.Top.OpFactsX86Cert (opAt_mach funcAddr_encAddr layout_funcs_len layout_steps_len)

/-- An instruction that decodes from bytes starting `41 BA` (`mov r32d, imm32` on `r8`–`r15`)
is 6 bytes long. -/
theorem decode_41BA_len {bs : List Std.U8} {i : Inst} (h0 : bs[0]? = some 65#u8)
    (h1 : bs[1]? = some 186#u8) (hd : decodeX86 (bs.map (·.bv)) = some i) : bs.length = 6 := by
  match bs, h0, h1 with
  | b0 :: b1 :: rest, h0, h1 =>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h0 h1
    subst h0 h1
    cases rest with
    | nil => simp (config := { decide := true }) [decodeX86, kind] at hd
    | cons c r =>
      simp (config := { decide := true }) [decodeX86, kind] at hd
      simp only [List.length_cons]
      omega

/-- A byte under no relocation window is no relocation's offset (relocation windows are at
least one byte). -/
theorem noRelocAt_off {relocs : List encode.Relocation} {p : Nat}
    (h : VerifyLocalX86.NoRelocAt relocs p) : ∀ r ∈ relocs, r.offset.val ≠ p :=
  fun r hr he => h r hr ⟨by omega, by
    have := relocWidth_pos r.kind
    simp only [VerifyLocalX86.relocWidth]; omega⟩

/-- Bytes `[p, p + n)` each under no relocation window: no relocation patches them. -/
theorem noRelocIn_of_at {relocs : List encode.Relocation} {p n : Nat} (hn : 0 < n)
    (h : ∀ q, p ≤ q → q < p + n → VerifyLocalX86.NoRelocAt relocs q) : NoRelocIn relocs p n := by
  intro r hr
  by_contra hc
  simp only [not_or, Nat.not_le] at hc
  have hw := relocWidth_pos r.kind
  by_cases hle : p ≤ r.offset.val
  · exact h r.offset.val hle hc.2 r hr ⟨le_refl _, by simp only [VerifyLocalX86.relocWidth]; omega⟩
  · exact h p (le_refl _) (by omega) r hr ⟨by omega, by simp only [VerifyLocalX86.relocWidth]; omega⟩

/-- `encAddr g 0` is function `g`'s text offset, and past its last op its text end. -/
theorem encAddr_range {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out w = ok (.Ok (reds, addrs, rets)))
    (hw : VerifyLocalX86.NarrowWit prog w) {g : Nat} {f : mach.PhysMachFunction}
    (hf : prog.functions.val[g]? = some f) (hg : g < out.funcs.val.length) :
    VerifyLocalX86.encAddr out addrs g 0 = out.funcs.val[g].text_offset.val ∧
    VerifyLocalX86.encAddr out addrs g f.ops.val.length =
      out.funcs.val[g].text_offset.val + out.funcs.val[g].text_len.val := by
  have hgl : g < prog.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  refine ⟨?_, ?_⟩
  · have := funcAddr_encAddr ht h hw g hgl
    simp only [x86FuncAddr, List.getElem?_eq_getElem hg, Option.map_some, Option.getD_some] at this
    exact this.symm
  · -- `addrs[g]` is as long as the steps, one per op
    obtain ⟨pre, Ws, Cs, H⟩ := VerifyLocalX86.layout_ops ht h hw
    obtain ⟨fi, rfl⟩ := VerifyLocalX86.fn_usize hgl
    have hsl := layout_steps_len h
    obtain ⟨v, hv⟩ : ∃ v, w.steps.val[fi.val]? = some v :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hcnt : ∀ (j : Nat) (st : encode.verify.Step), v.val[j]? = some st → st.count.val = 1 := by
      intro j st hst; rw [hw.count_one _ v j st hv hst]; rfl
    obtain ⟨hrun, -, -⟩ := H fi f hf
    obtain ⟨-, -, hlen⟩ := hrun.first_eq (by simpa [alloc.vec.Vec.deref] using hv) hcnt
    have hvl := hlen f hf
    obtain ⟨r, hr, hrl⟩ := VerifyLocalX86.layout_rows h fi.val (by omega)
    have hvv : w.steps.val[fi.val] = v := by
      rw [List.getElem?_eq_getElem (by omega)] at hv; exact Option.some.inj hv
    rw [hvv] at hrl
    show VerifyLocalX86.encAddr out addrs fi.val f.ops.val.length = _
    unfold VerifyLocalX86.encAddr
    rw [if_neg (by simp [hr, hrl]; omega)]
    simp [List.getElem?_eq_getElem hg]

set_option maxHeartbeats 1600000 in
/-- **`growZone`** (x86-64, certified build). `costs` is the reduction-site table: each site is a
debit step's address (`hsite`, L1's `site_step`) and none sits at a byte that cannot start a debit
(`hdebit`, L1's `costs_none_of_not_debit`); the functions' text ranges are disjoint (`hdisj`,
#1438's `funcs_disjoint_of_layout`). -/
theorem growZone_of_certified {mp : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets} {P : Prog} {costs : Nat → Option Nat}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified mp out w = ok (.Ok (reds, addrs, rets)))
    (hfuncs : P.funcs = mp.functions.val.map (·.ops.val))
    (haddr : ∀ g k, opAddrOf P g k = VerifyLocalX86.encAddr out addrs g k)
    (hdisj : ∀ j k (hj : j < out.funcs.val.length) (hk : k < out.funcs.val.length), j ≠ k →
      ∀ x, (out.funcs.val[j].text_offset.val ≤ x ∧
          x < out.funcs.val[j].text_offset.val + out.funcs.val[j].text_len.val) →
        ¬ (out.funcs.val[k].text_offset.val ≤ x ∧
          x < out.funcs.val[k].text_offset.val + out.funcs.val[k].text_len.val))
    (hsite : ∀ p c, costs p = some c →
      ∃ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
        (st : encode.verify.Step) (imm : Std.I32) (l : Std.U32),
        mp.functions.val[i]? = some f ∧ w.steps.val[i]? = some v ∧ v.val[j]? = some st ∧
        st.first.val = j ∧ stepAddr addrs i j = p ∧
        st.kind = encode.verify.STEP_OP ∧ st.count = 1#u32 ∧
        f.ops.val[j]? = some (.AluRI .Sub 14#u8 imm) ∧ f.ops.val[j + 1]? = some (.Jcc .Le l) ∧
        0 < imm.val ∧ c = imm.val.toNat ∧ p < stepAddr addrs i (j + 1))
    (hdebit : ∀ p, (∀ b : Std.U8, X86BytesAt out.text.val p [b] → b.bv &&& 0xF8#8 ≠ 0x48#8) →
      costs p = none) :
    ∀ f k fr, P.opAt f k = some (.GrowStack fr) →
      X86PlainZone out.text.val out.relocs.val costs (opAddrOf P f k) (opAddrOf P f (k + 1) - 5) ∧
      costs (opAddrOf P f (k + 1) - 5) = none := by
  obtain ⟨hcs, hN⟩ := EncodeVerify.Certified.verify_certified_narrowKinds mp out w _ h
  have hw := EncInX86.narrowWit_of_certified h
  have hkind := (EncodeVerify.Certified.verify_certified_opKinds mp out w _ h).2.2.2.2.2
  intro f k fr hop
  unfold X86PlainZone X86NoRelocBelow
  obtain ⟨hlt, hop'⟩ := opAt_mach hfuncs hop
  obtain ⟨b2, b3, b4, b5, hb, hnx, hno⟩ :=
    VerifyLocalX86.layout_growCall_zone ht hN hw hkind f hlt k fr hop'
  simp only [haddr]
  rw [hnx, show VerifyLocalX86.encAddr out addrs f k + 11 - 5 = VerifyLocalX86.encAddr out addrs f k + 6 by omega]
  set A := VerifyLocalX86.encAddr out addrs f k with hA
  obtain ⟨hbl, hbg⟩ := EncInX86.bytesAt_get hb
  have hblen : ([65#u8, 186#u8, b2, b3, b4, b5] ++ call32Bytes 0).length = 11 := by
    simp [call32Bytes, le32]
  have hb0 : out.text.val[A]? = some 65#u8 := by
    have := hbg 0 (by omega); simpa using this
  have hb1 : out.text.val[A + 1]? = some 186#u8 := by
    have := hbg 1 (by omega); simpa using this
  have hb6 : out.text.val[A + 6]? = some 232#u8 := by
    have := hbg 6 (by omega); simpa [call32Bytes] using this
  -- a single byte at `q` is `code[q]`
  have hone : ∀ q (b : Std.U8), X86BytesAt out.text.val q [b] → out.text.val[q]? = some b := by
    intro q b hq
    have := (EncInX86.bytesAt_get hq).2 0 (by simp); simpa using this
  have hnotDebit : ∀ q (c : Std.U8), out.text.val[q]? = some c → c.bv &&& 0xF8#8 ≠ 0x48#8 →
      costs q = none := by
    intro q c hc hne
    refine hdebit q fun b hq => ?_
    rw [hone q b hq, Option.some.injEq] at hc
    subst hc; exact hne
  -- no external branch at a byte `q` whose `q + 1` holds no relocation
  have hnoExt : ∀ q, VerifyLocalX86.NoRelocAt out.relocs.val (q + 1) →
      ¬ X86ExternAt out.text.val out.relocs.val q := by
    rintro q hq ⟨⟨S, r, hr, ho, -⟩, -⟩
    exact noRelocAt_off hq r hr ho
  have hnoIn : ∀ q n, 0 < n → A ≤ q → q + n ≤ A + 6 → NoRelocIn out.relocs.val q n := by
    intro q n hn0 hq hn
    exact noRelocIn_of_at hn0 fun x hx1 hx2 => by
      have := hno (x - A) (by omega)
      rwa [show A + (x - A) = x by omega] at this
  refine ⟨⟨by omega, ⟨?_, ?_⟩, fun p hp1 hp2 => ⟨?_, fun h5 => ?_, fun bs i _ hd hle => ?_⟩⟩, ?_⟩
  · -- `41` is no `call` / `jmp`
    rintro ⟨-, -, hc⟩
    rw [hb0] at hc
    rcases hc with hc | hc <;> cases hc
  · -- the instruction at `A` is the whole `mov`
    intro bs i hbs hd
    obtain ⟨-, hbg'⟩ := EncInX86.bytesAt_get hbs
    have hl : bs.length = 6 := by
      have hlen2 : 2 ≤ bs.length := by
        rcases bs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
        · simp [decodeX86] at hd
        · have := hbg' 0 (by simp)
          simp only [Nat.add_zero, List.getElem?_cons_zero] at this
          rw [hb0, Option.some.injEq] at this
          subst this
          simp (config := { decide := true }) [decodeX86, kind] at hd
        · simp
      refine decode_41BA_len ?_ ?_ hd
      · rw [← hbg' 0 (by omega)]; simpa using hb0
      · rw [← hbg' 1 (by omega)]; exact hb1
    rw [hl]; exact hnoIn A 6 (by decide) (le_refl _) (le_refl _)
  · -- no reduction site in the `mov`
    rcases Nat.eq_or_lt_of_le hp1 with hpA | hpA
    · subst hpA; exact hnotDebit A 65#u8 hb0 (by decide)
    · cases hc : costs p with
      | none => rfl
      | some c =>
        exfalso
        obtain ⟨i', f', v, j', st, imm, l, hf', hv, hstv, -, hsa, -, -, hopj, hopj1, -, -, hsa1⟩ :=
          hsite p c hc
        have hil : i' < mp.functions.val.length := (List.getElem?_eq_some_iff.mp hf').1
        obtain ⟨pre, Ws, Cs, H⟩ := VerifyLocalX86.layout_ops ht hN hw
        obtain ⟨fi', rfl⟩ := VerifyLocalX86.fn_usize hil
        have hcnt : ∀ (j : Nat) (st : encode.verify.Step), v.val[j]? = some st →
            st.count.val = 1 := by
          intro j st hst; rw [hw.count_one _ v j st hv hst]; rfl
        obtain ⟨hrun, -, -⟩ := H fi' f' hf'
        obtain ⟨-, -, hlen⟩ := hrun.first_eq (by simpa [alloc.vec.Vec.deref] using hv) hcnt
        have hvl := hlen f' hf'
        have hjl : j' < v.val.length := (List.getElem?_eq_some_iff.mp hstv).1
        have hj1 : j' + 1 < f'.ops.val.length := (List.getElem?_eq_some_iff.mp hopj1).1
        have hp : VerifyLocalX86.encAddr out addrs fi'.val j' = p := by
          rw [← hsa]; exact VerifyLocalX86.encAddr_eq_stepAddr hN hv hjl
        have hp1 : p < VerifyLocalX86.encAddr out addrs fi'.val (j' + 1) := by
          rw [VerifyLocalX86.encAddr_eq_stepAddr hN hv (by omega)]; exact hsa1
        have hmono := VerifyLocalX86.encAddr_mono ht hN hw
        have hff : mp.functions.val[f]? = some mp.functions.val[f] := List.getElem?_eq_getElem hlt
        have hopk : mp.functions.val[f].ops.val[k]? = some (.GrowStack fr) := by
          rw [← VerifyLocalX86.fnOps_of hff]; exact hop'
        have hkl : k < mp.functions.val[f].ops.val.length := (List.getElem?_eq_some_iff.mp hopk).1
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
          have hfl := layout_funcs_len hN
          obtain ⟨hs1, he1⟩ := encAddr_range ht hN hw hff (by omega)
          obtain ⟨hs2, he2⟩ := encAddr_range ht hN hw hf' (by omega)
          refine hdisj f fi'.val (by omega) (by omega) (Ne.symm hfe) p ⟨?_, ?_⟩ ⟨?_, ?_⟩
          · have := hmono _ _ hff 0 k (by omega) (by omega); omega
          · have := hmono _ _ hff (k + 1) _ (by omega) (le_refl _); omega
          · have := hmono _ _ hf' 0 j' (by omega) (by omega); omega
          · have := hmono _ _ hf' (j' + 1) _ (by omega) (le_refl _); omega
  · -- an external branch needs a relocation at `p + 1`, inside the `mov`
    refine hnoExt p ?_
    have := hno (p + 1 - A) (by omega)
    rwa [show A + (p + 1 - A) = p + 1 by omega] at this
  · refine hnoIn p bs.length ?_ hp1 hle
    cases bs with
    | nil => simp [decodeX86] at hd
    | cons => simp
  · -- `E8` is no debit's first byte
    exact hnotDebit (A + 6) 232#u8 hb6 (by decide)

end BeamcProofs.Top.GrowZoneX86
