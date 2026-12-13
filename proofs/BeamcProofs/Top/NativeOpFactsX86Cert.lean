import BeamcProofs.Top.NativeEncodedInX86Cert
import BeamcProofs.Top.NativeOpFacts

/-!
# `X86OpFacts` from the certified validator (Front B, K2's block 1)

`x86OpFacts_of_certified`: the engine's op facts (`X86OpFacts`) at any `MachEv.Prog` whose ops are
the selected program's and whose op addresses are ENC-IN's (`opAddrOf P g k = encAddr out addrs g k`),
from an accepted `verify_encoded_layout_certified`. It instantiates K2's `x86OpFacts_of_encIn`:

* ENC-IN-X86 (`encodedInX86_of_certified`) gives the local layout, the site clause, the step size and
  the env layout;
* E4 (`layout_rtCall_certified`, `layout_growCall_certified`) and the site clause's thunk branch
  give the runtime-call sites' bytes and relocations, with the linker symbols `x86CalleeSym`;
* a function's address is its op 0's (`funcAddr_encAddr`).

The rest stays named, each a row of its owner: the instance's definitional fields (`consts`,
`savedCsrMask`, `entryRet`, the thunk table; K2), REGCLASS / FrameFits (L1), the reduction-check
costs and plain zones (V1b E7, LV's clause 5), `MovesEnc` (V1b) / `MovesJump` (V2), the x-entry and
`beamc_xret` stubs at the instance's `funcAt` / `xret` (K2, with V5's `Image.funcs` / `Image.xret`).
-/

namespace BeamcProofs.Top.OpFactsX86Cert

open Aeneas Aeneas.Std Result
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcCore.Mach BeamcCore.Verify BeamcProofs.EncodeVerify
open BeamcProofs.Top (encAddr fnMask x86OpsStateMask X86SiteAt SiteOp X86EnvOk x86XSymAddr
  x86FuncAddr x86OpFacts_of_encIn SiteNext)

/-! ## The linker symbols of the runtime callees -/

/-- The symbol `thunk_symbol` names for id `g` (empty when it names none). -/
def symOfId (g : Std.U32) : String :=
  match abi_names.native_thunk.thunk_symbol g with
  | .ok (some S) => S
  | _ => ""

/-- The reserved id of a native thunk (`NativeThunk::FIRST_FUNC_ID + index`, the `@native` group). -/
def thunkIdOf : ThunkKind → Std.U32
  | .bifDirect => ⟨BitVec.ofNat 32 (2 ^ 32 - 5)⟩
  | .applyMfaPacked => ⟨BitVec.ofNat 32 (2 ^ 32 - 4)⟩
  | .recvNext => ⟨BitVec.ofNat 32 (2 ^ 32 - 3)⟩
  | .flatMapPut1 => ⟨BitVec.ofNat 32 (2 ^ 32 - 2)⟩
  | .flatMapGet1 => ⟨BitVec.ofNat 32 (2 ^ 32 - 1)⟩

/-- **The x86-64 linker symbol of a runtime callee**: a `CallRt s`'s thunk (`runtime_call`), a native
thunk's, the grow thunk's, each as `thunk_symbol` names its id. -/
def x86CalleeSym : Callee → String
  | .rt s =>
    match abi_names.native_thunk.NativeThunk.from_rt s with
    | .ok nt =>
      match abi_names.native_thunk.NativeThunk.func_id nt with
      | .ok g => symOfId g
      | _ => ""
    | _ => ""
  | .thunk k => symOfId (thunkIdOf k)
  | .grow =>
    match abi_names.native_thunk.NativeThunk.func_id .GrowStack with
    | .ok g => symOfId g
    | _ => ""

theorem symOfId_eq {g : Std.U32} {S : String}
    (h : abi_names.native_thunk.thunk_symbol g = ok (some S)) : symOfId g = S := by
  simp [symOfId, h]

theorem x86CalleeSym_rt {s : mach.RtSym} {sp g : Std.U32} {S : String}
    (hr : encode.thunk_calls.runtime_call s sp = ok (.CallFunc g sp))
    (hS : abi_names.native_thunk.thunk_symbol g = ok (some S)) : x86CalleeSym (.rt s) = S := by
  unfold encode.thunk_calls.runtime_call encode.thunk_calls.thunk_call at hr
  obtain ⟨nt, hnt, hr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr
  obtain ⟨g', hg', hr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr
  have e := Result.ok_injective hr
  simp only [mach.MachOp.CallFunc.injEq] at e
  obtain ⟨rfl, -⟩ := e
  simp only [x86CalleeSym, hnt, hg', symOfId_eq hS]

theorem x86CalleeSym_grow {g : Std.U32} {S : String}
    (hg : abi_names.native_thunk.NativeThunk.func_id .GrowStack = ok g)
    (hS : abi_names.native_thunk.thunk_symbol g = ok (some S)) : x86CalleeSym .grow = S := by
  simp only [x86CalleeSym, hg, symOfId_eq hS]

/-! ## A function's address is its op 0's -/

/-- `encAddr g 0` is function `g`'s text offset when `verify_encoded_layout` accepts (x86-64,
narrow build). -/
theorem funcAddr_encAddr {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out w = ok (.Ok (reds, addrs, rets)))
    (hw : VerifyLocalX86.NarrowWit prog w) (g : Nat) (hg : g < prog.functions.val.length) :
    x86FuncAddr out g = encAddr out addrs g 0 := by
  obtain ⟨pre, Ws, Cs, H⟩ := VerifyLocalX86.layout_ops ht h hw
  obtain ⟨fi, rfl⟩ := VerifyLocalX86.fn_usize hg
  have hf : prog.functions.val[fi.val]? = some prog.functions.val[fi.val] :=
    List.getElem?_eq_getElem hg
  obtain ⟨hrun, henc, -⟩ := H fi _ hf
  obtain ⟨f', v, pf, cf, O, lb, -, -, -, hcf, -, hC0, -, -⟩ := hrun
  have h0 := henc 0 (Nat.zero_le _)
  rw [hC0] at h0
  show ((out.funcs.val[fi.val]?).map (fun cf => cf.text_offset.val)).getD 0 =
    VerifyLocalX86.encAddr out addrs fi.val 0
  rw [h0, hcf]
  rfl

/-- `walk_chunk` checks one compiled function per function. -/
theorem walk_chunk_funcs_len {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {pre : Slice encode.verify.PreparedFunc} {lo hi : Std.Usize}
    {val : encode.verify.WalkChunk}
    (h : encode.verify.walk_chunk prog out wit pre lo hi = ok (.Ok val)) :
    out.funcs.val.length = prog.functions.val.length := by
  unfold encode.verify.walk_chunk at h
  obtain ⟨_, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  vsplit
  vsplit
  rename_i h1
  simp at h1; exact h1

/-- When `verify_encoded_layout` accepts, `out` has one compiled function per function. -/
theorem layout_funcs_len {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets))) :
    out.funcs.val.length = prog.functions.val.length := by
  unfold encode.verify.verify_encoded_layout at h
  obtain ⟨all, _, ⟨val, chunks, t, hwc, -, -, -⟩, _⟩ :=
    VerifyStepAddr.layout_loop_ok prog out wit _ 0#usize _ rfl (by simp [alloc.vec.Vec.with_capacity]) h
  exact walk_chunk_funcs_len hwc

/-- When `verify_encoded_layout` accepts, the witness has one step row per function. -/
theorem layout_steps_len {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets))) :
    wit.steps.val.length = prog.functions.val.length := by
  unfold encode.verify.verify_encoded_layout at h
  obtain ⟨all, _, ⟨val, chunks, t, hwc, -, -, -⟩, _⟩ :=
    VerifyStepAddr.layout_loop_ok prog out wit _ 0#usize _ rfl (by simp [alloc.vec.Vec.with_capacity]) h
  exact VerifyLocalX86.walk_chunk_steps_len hwc

/-- `x86FuncAddr g` is op 0's address for every `g` (past the functions both are `0`). -/
theorem funcAddr_encAddr_all {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out w = ok (.Ok (reds, addrs, rets)))
    (hw : VerifyLocalX86.NarrowWit prog w) (g : Nat) :
    x86FuncAddr out g = encAddr out addrs g 0 := by
  by_cases hg : g < prog.functions.val.length
  · exact funcAddr_encAddr ht h hw g hg
  · have hl := layout_funcs_len h
    have hn : out.funcs.val[g]? = none := List.getElem?_eq_none (by omega)
    show ((out.funcs.val[g]?).map (fun cf => cf.text_offset.val)).getD 0 =
      VerifyLocalX86.encAddr out addrs g 0
    have hal := VerifyLocalX86.layout_addrs_len h
    have hsl := layout_steps_len h
    have ha : (addrs.val.map (·.val))[g]? = none := by
      rw [List.getElem?_eq_none]; simp; omega
    unfold VerifyLocalX86.encAddr
    simp [hn, ha]

end BeamcProofs.Top.OpFactsX86Cert
