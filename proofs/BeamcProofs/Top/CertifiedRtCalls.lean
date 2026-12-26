import BeamcProofs.Top.CertifiedRelocs
import BeamcProofs.Top.NativeEncodedInX86Cert
import BeamcProofs.Top.MachEvInst
import BeamcProofs.Sim.MachToIsa.VerifyRtX86
import BeamcProofs.Top.DecodeProj
import BeamcProofs.Top.NativeFinish

/-!
# The certified runtime callees (G4-try)

`certifiedRtName_eight`: a certified runtime callee (`CertifiedRtName`, E1, CERT-RT-RELOCS) is the symbol of `Yield`,
`GcAlloc`, `Raise`, `CallBifDirect`, `ApplyMfaPacked`, `GrowStack`, `BifCmp` or `MakeFun`, the admitted rows of `RT_ENTRIES`. So a `CallRt`
of a program the certified validator accepts is one of the admitted rows' (`CutRtOps.rt_op_of_layout`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top

open BeamcCore.Opt BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.EncodeVerify.Relocs
open BeamcProofs.Sim.VerifyLocalX86 (rt_u32_add rt_u32_sub thunk_first_func_id)
open BeamcProofs.Ssa (bind_eq_ok)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- **The certified runtime callees are exactly Yield, GcAlloc, Raise, CallBifDirect,
ApplyMfaPacked, GrowStack, BifCmp and MakeFun** (Fable P2 on #1652; GrowStack since STACK-EXIT closed, GcAlloc since
GCALLOC-NOT-INSTANTIATED closed): the admitted rows of the extracted `RT_ENTRIES`, fixed here in a
hand-written statement, so a PR that admits another thunk changes this theorem (and so a Lean
statement), not only a Rust bit. -/
theorem certifiedRtName_eight {nm : Str} (h : CertifiedRtName nm) :
    ∃ nt ∈ [abi_names.native_thunk.NativeThunk.Yield, abi_names.native_thunk.NativeThunk.GcAlloc,
        abi_names.native_thunk.NativeThunk.Raise, abi_names.native_thunk.NativeThunk.CallBifDirect,
        abi_names.native_thunk.NativeThunk.ApplyMfaPacked, abi_names.native_thunk.NativeThunk.GrowStack,
        abi_names.native_thunk.NativeThunk.BifCmp, abi_names.native_thunk.NativeThunk.MakeFun],
      ∃ (id : Std.U32) (symbol : Str), abi_names.native_thunk.NativeThunk.func_id nt = ok id ∧
        abi_names.native_thunk.NativeThunk.func_symbol id = ok (some symbol) ∧
        symbol.val = nm.val := by
  obtain ⟨a, i, e, id, symbol, ha, hnt, hadm, hid, hsym, hval⟩ := h
  unfold mach_verify.linear.table.RT_ENTRIES at ha
  obtain ⟨c1, -, ha1⟩ := (bind_eq_ok _ _ _).mp ha
  clear ha
  obtain ⟨c2, -, ha2⟩ := (bind_eq_ok _ _ _).mp ha1
  clear ha1
  obtain ⟨c3, -, ha3⟩ := (bind_eq_ok _ _ _).mp ha2
  clear ha2
  obtain ⟨c4, -, ha4⟩ := (bind_eq_ok _ _ _).mp ha3
  clear ha3
  obtain ⟨c5, -, ha5⟩ := (bind_eq_ok _ _ _).mp ha4
  clear ha4
  obtain rfl := (Result.ok_injective ha5).symm
  have hlt : i.val < 16 := by
    by_contra c
    have c' : 16 ≤ i.val := by omega
    unfold Array.index_usize at hnt
    simp [Array.make, List.getElem?_eq_none, c'] at hnt
  unfold Array.index_usize at hnt
  have casesN : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 := by omega
  rcases casesN with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> simp [Array.make, e] at hnt <;> subst hnt <;>
    simp at hadm <;> exact ⟨_, by simp, id, symbol, hid, hsym, hval⟩

end BeamcProofs.Top
