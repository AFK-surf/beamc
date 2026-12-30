import BeamcProofs.Top.NativeGrowZoneX86
import BeamcProofs.Top.NativeRedsInstX86
import BeamcProofs.Sim.MachToIsa.VerifyRedsStep

/-!
# `nativeMachEv_x86`'s `growZone` input at `instX86` (owner L1)

`growZone_instX86`: `nativeMachEv_x86`'s `growZone` (`Top/NativeStmtX86.lean`) at the certified run's
`instX86`, with `costs := siteCost reds` (`reds` the validator's `reds_sites`). It is B3's
`growZone_of_certified` with its inputs from the instance and the validator: the functions are
`instX86`'s by definition, its op addresses are `encAddr` (`instX86_opAddr_enc`), every site is a
one-op debit step (`site_step`) and no site starts with a byte that is not `REX.W`
(`costs_none_of_not_debit`). The function text ranges' disjointness is #1438's
`funcs_disjoint_of_layout`, a named premise (`hdisj`) until #1438 is on main.
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcCore.Mach BeamcCore.Verify BeamcProofs.EncodeVerify
open BeamcProofs.Sim.VerifyRedsSites (siteCost costs_none_of_not_debit site_step)

/-- **`growZone`** at `instX86` (certified build): a `GrowStack fr` op's bytes before its thunk
call are a plain zone, and the call is no reduction site. -/
theorem growZone_instX86 {st : Stages} {img : Image} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {addrs : alloc.vec.Vec (alloc.vec.Vec Std.U32)} {bootRet : BitVec 64}
    {literals : ConstArea} {bifOfKey : Nat → Option (Nat × Nat × Nat)} {dataAddr : String → Option (BitVec 64)} {reds rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (hv : encode.verify.verify_encoded_layout_certified st.mach out w = ok (.Ok (reds, addrs, rets)))
    (hdisj : ∀ j k (hj : j < out.funcs.val.length) (hk : k < out.funcs.val.length), j ≠ k →
      ∀ x, (out.funcs.val[j].text_offset.val ≤ x ∧
          x < out.funcs.val[j].text_offset.val + out.funcs.val[j].text_len.val) →
        ¬ (out.funcs.val[k].text_offset.val ≤ x ∧
          x < out.funcs.val[k].text_offset.val + out.funcs.val[k].text_len.val)) :
    ∀ f k fr,
      (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.opAt f k = some (.GrowStack fr) →
      X86PlainZone out.text.val out.relocs.val (siteCost reds)
        (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f k)
        (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f (k + 1) - 5) ∧
      siteCost reds (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f (k + 1) - 5)
        = none :=
  GrowZoneX86.growZone_of_certified ht hv rfl (fun g k => instX86_opAddr_enc g k) hdisj
    (fun _ _ hc => site_step ht hv hc) (fun _ hp => costs_none_of_not_debit ht hv hp)

end BeamcProofs.Top
