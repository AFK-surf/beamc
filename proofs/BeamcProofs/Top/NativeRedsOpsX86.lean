import BeamcProofs.Top.NativeGrowZoneX86

/-!
`redsOps` (x86-64, certified build): a reduction site at op `k`'s address, when op `k` has bytes,
is op `k` itself: `sub r14, imm` (`AluRI .Sub 14 imm`, `0 < imm < 2^31`, the cost) followed by
`jle` (op `k + 1`), inside `.text`.

A site is a debit step's address `stepAddr i j`, at least one byte long (`hsite`, L1's
`site_step`). In another function it lies in that function's text range, which is disjoint from
op `k`'s function's (`hdisj`, #1438's `funcs_disjoint_of_layout`); in this function a step other
than `k` starts before `k` and ends by `k`'s address, or starts at or past `k`'s end, which is
past `k`'s address since op `k` has bytes (`encAddr` is monotone).
-/

namespace BeamcProofs.Top.RedsOpsX86

open Aeneas Aeneas.Std Result
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcCore.Mach BeamcCore.Verify BeamcProofs.EncodeVerify
open BeamcProofs.Top.OpFactsX86Cert (layout_funcs_len layout_steps_len)
open BeamcProofs.Top.GrowZoneX86 (encAddr_range)

set_option maxHeartbeats 1600000 in
/-- **`redsOps`** (x86-64, certified build). `costs` is the reduction-site table: each site is a
debit step's address (`hsite`, L1's `site_step`); the functions' text ranges lie in `.text` and are
disjoint (`hin`, `hdisj`: #1438's `funcs_disjoint_of_layout`). -/
theorem redsAt_ops {mp : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets} {costs : Nat → Option Nat}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified mp out w = ok (.Ok (reds, addrs, rets)))
    (hin : ∀ j (hj : j < out.funcs.val.length),
      out.funcs.val[j].text_offset.val + out.funcs.val[j].text_len.val ≤ out.text.val.length)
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
    {f k c : Nat} (hf : f < mp.functions.val.length) (hk : k < (fnOps mp f).length)
    (hwide : VerifyLocalX86.encAddr out addrs f (k + 1) ≠ VerifyLocalX86.encAddr out addrs f k)
    (hc : costs (VerifyLocalX86.encAddr out addrs f k) = some c) :
    ∃ (imm : Std.I32) (l : Std.U32), (fnOps mp f)[k]? = some (.AluRI .Sub 14#u8 imm) ∧
      (fnOps mp f)[k + 1]? = some (.Jcc .Le l) ∧ c = imm.val.toNat ∧ 0 < c ∧ c < 2 ^ 31 ∧
      VerifyLocalX86.encAddr out addrs f k < out.text.val.length := by
  obtain ⟨-, hN⟩ := EncodeVerify.Certified.verify_certified_narrowKinds mp out w _ h
  have hw := EncInX86.narrowWit_of_certified h
  have hfl := layout_funcs_len hN
  have hmono := VerifyLocalX86.encAddr_mono ht hN hw
  set p := VerifyLocalX86.encAddr out addrs f k with hpdef
  obtain ⟨i', f', v, j', st, imm, l, hf', hv, hstv, -, hsa, -, -, hopj, hopj1, himm, hcimm, hsa1⟩ :=
    hsite p c hc
  have hil : i' < mp.functions.val.length := (List.getElem?_eq_some_iff.mp hf').1
  obtain ⟨pre, Ws, Cs, H⟩ := VerifyLocalX86.layout_ops ht hN hw
  have hcnt : ∀ (j : Nat) (st : encode.verify.Step), v.val[j]? = some st → st.count.val = 1 := by
    intro j st hst; rw [hw.count_one _ v j st hv hst]; rfl
  obtain ⟨fi', hfi'⟩ := VerifyLocalX86.fn_usize hil
  subst hfi'
  obtain ⟨hrun, -, -⟩ := H fi' f' hf'
  obtain ⟨-, -, hlen⟩ := hrun.first_eq (by simpa [alloc.vec.Vec.deref] using hv) hcnt
  have hvl := hlen f' hf'
  have hjl : j' < v.val.length := (List.getElem?_eq_some_iff.mp hstv).1
  have hj1 : j' + 1 < f'.ops.val.length := (List.getElem?_eq_some_iff.mp hopj1).1
  have hp : VerifyLocalX86.encAddr out addrs fi'.val j' = p := by
    rw [← hsa]; exact VerifyLocalX86.encAddr_eq_stepAddr hN hv hjl
  have hp1 : p < VerifyLocalX86.encAddr out addrs fi'.val (j' + 1) := by
    rw [VerifyLocalX86.encAddr_eq_stepAddr hN hv (by omega)]; exact hsa1
  have hff : mp.functions.val[f]? = some mp.functions.val[f] := List.getElem?_eq_getElem hf
  have hkl : k < mp.functions.val[f].ops.val.length := by
    rw [← VerifyLocalX86.fnOps_of hff]; exact hk
  -- op `k` has bytes: its address is below the next op's
  have hk1 : p < VerifyLocalX86.encAddr out addrs f (k + 1) := by
    have := hmono _ _ hff k (k + 1) (by omega) (by omega); omega
  have himm' : imm.val < 2 ^ 31 := by scalar_tac
  obtain ⟨hs1, he1⟩ := encAddr_range ht hN hw hff (by omega)
  have hend : VerifyLocalX86.encAddr out addrs f (k + 1) ≤ out.text.val.length := by
    have := hmono _ _ hff (k + 1) _ (by omega) (le_refl _)
    have := hin f (by omega); omega
  by_cases hfe : fi'.val = f
  · subst hfe
    rw [hff, Option.some.injEq] at hf'
    subst hf'
    rcases Nat.lt_trichotomy j' k with hjk | hjk | hjk
    · exfalso
      have := hmono _ _ hff (j' + 1) k (by omega) (by omega); omega
    · subst hjk
      refine ⟨imm, l, ?_, ?_, hcimm, by omega, by omega, by omega⟩
      · rw [VerifyLocalX86.fnOps_of hff]; exact hopj
      · rw [VerifyLocalX86.fnOps_of hff]; exact hopj1
    · exfalso
      have := hmono _ _ hff (k + 1) j' (by omega) (by omega); omega
  · exfalso
    obtain ⟨hs2, he2⟩ := encAddr_range ht hN hw hf' (by omega)
    refine hdisj f fi'.val (by omega) (by omega) (Ne.symm hfe) p ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · have := hmono _ _ hff 0 k (by omega) (by omega); omega
    · have := hmono _ _ hff (k + 1) _ (by omega) (le_refl _); omega
    · have := hmono _ _ hf' 0 j' (by omega) (by omega); omega
    · have := hmono _ _ hf' (j' + 1) _ (by omega) (le_refl _); omega

end BeamcProofs.Top.RedsOpsX86
