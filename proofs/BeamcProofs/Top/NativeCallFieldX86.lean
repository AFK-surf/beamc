import BeamcProofs.Top.NativeOpFactsInstX86
import BeamcProofs.Top.NativeOpFactsX86Cert
import BeamcProofs.Top.NativeEncodedInX86Cert

/-!
# `callField`: no relocation over a direct call's resolved `rel32` (x86-64, certified build)

A direct call or tail jump (`CallFunc` / `TailJmpFunc`) to a function `g` in range is the five
bytes `E8` / `E9` + `rel32` at `A = encAddr f k`; its expectation has the one field `Func 1 g`
(`site_func`). The certified validator refuses a program with a function id in the native
thunks' range (`func_ids_unreserved`), so `g` names no thunk (`thunk_symbol g = none`) and
`field_func` checks the `rel32` against `g`'s text offset, finds no relocation there and marks its
four bytes code (`cover … COV_CODE`). `layout_code_noreloc_fields` then puts no relocation window
on `A + 1 .. A + 4`: the named input `callField` of B3's `sitePlain_of_certified`.
-/

namespace BeamcProofs.Top.CallFieldX86

open Aeneas Aeneas.Std Result
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcCore.Mach BeamcCore.Verify BeamcProofs.EncodeVerify
open BeamcProofs.Top.OpFactsX86Cert (opAt_mach verify_certified_nfuncs)
open BeamcProofs.Sim.VerifyLocalX86 (FuncSite funcSiteCallee)

set_option maxHeartbeats 1600000 in
/-- **`callField`** (x86-64, certified build): no relocation over the `rel32` of a direct call or
tail jump whose callee is a function of the program. -/
theorem callField_of_certified {mp : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets} {P : Prog}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified mp out w = ok (.Ok (reds, addrs, rets)))
    (hfuncs : P.funcs = mp.functions.val.map (·.ops.val))
    (haddr : ∀ g k, opAddrOf P g k = VerifyLocalX86.encAddr out addrs g k) :
    ∀ f k op, P.opAt f k = some op → FuncSite op →
      (funcSiteCallee op).val < P.funcs.length →
      ∀ q < 4, VerifyLocalX86.NoRelocAt out.relocs.val (opAddrOf P f k + 1 + q) := by
  obtain ⟨hcs, hl⟩ := EncodeVerify.Certified.verify_certified_narrowKinds mp out w _ h
  have hw := EncInX86.narrowWit_of_certified h
  have hnk := EncInX86.narrowKinds_of_certified hcs
  have hnk' : ∀ (i : Nat) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (st : encode.verify.Step), w.steps.val[i]? = some v → v.val[j]? = some st →
      VerifyLocalX86.NarrowKind st := by
    intro i v j st hv hst
    have := hnk i j st (by simp [fnSteps, hv, hst])
    simpa [VerifyLocalX86.NarrowKind] using this
  have hkop := VerifyLocalX86.layout_kind_op ht hl hw hnk'
  have hkF : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (op : mach.MachOp), mp.functions.val[i]? = some f →
      w.steps.val[i]? = some v → v.val[j]? = some st → f.ops.val[st.first.val]? = some op →
      FuncSite op → st.kind = encode.verify.STEP_OP := by
    intro i f v j st op hf hv hst hop he
    exact hkop i f v j st op hf hv hst hop (EncInX86.funcSite_rule he).1
      (EncInX86.funcSite_rule he).2
  have htext := VerifyLocalX86.layout_text_len hl
  have hno := VerifyLocalX86.layout_code_noreloc_fields ht hl hw
  have hnf := verify_certified_nfuncs h
  intro f k op hop hfs hcal q hq
  obtain ⟨hf, hop'⟩ := opAt_mach hfuncs hop
  have hlenP : P.funcs.length = mp.functions.val.length := by rw [hfuncs]; simp
  have hN : abi_names.native_thunk.thunk_symbol (funcSiteCallee op) = ok none :=
    thunk_symbol_none (by omega)
  obtain ⟨e', st', -, hb, -, -, -, -, -, fi, pf, ex, rfl, hpf, hex, hexb, -, r, hr, hexf⟩ :=
    VerifyLocalX86.site_func ht hl hw htext hkF f hf k op hop' hfs
  have hbl5 : ex.bytes.val.length = 5 := by
    rw [hexb, hb, VerifyLocalX86.funcSiteBytes_length hfs]
  rw [haddr, show VerifyLocalX86.encAddr out addrs fi.val k + 1 + q =
    VerifyLocalX86.encAddr out addrs fi.val k + (1 + q) by omega]
  refine hno fi pf k ex hpf hex (by rw [hbl5]; simp [U32.max_eq]) (1 + q) (by omega) ?_
  intro fl hfl _ _
  rw [hexf] at hfl
  simp only [List.mem_singleton] at hfl
  subst hfl
  simp [VerifyCodeKeep.codeFieldPos, hN]

end BeamcProofs.Top.CallFieldX86
