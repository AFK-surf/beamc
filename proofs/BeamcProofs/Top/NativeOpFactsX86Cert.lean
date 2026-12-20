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
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Top (encAddr fnMask x86OpsStateMask X86SiteAt SiteOp X86EnvOk x86XSymAddr
  x86FuncAddr x86OpFacts_of_encIn SiteNext)

/-! ## The linker symbols of the runtime callees -/

/-- The symbol `thunk_symbol` names for id `g` (empty when it names none). -/
noncomputable def symOfId (g : Std.U32) : String :=
  open Classical in
  if h : ∃ S, abi_names.native_thunk.thunk_symbol g = .ok (some S) then h.choose else ""

/-- The reserved id of a native thunk (`NativeThunk::FIRST_FUNC_ID + index`, the `@native` group). -/
def thunkIdOf : ThunkKind → Std.U32
  | .bifDirect => ⟨BitVec.ofNat 32 (2 ^ 32 - 5)⟩
  | .applyMfaPacked => ⟨BitVec.ofNat 32 (2 ^ 32 - 4)⟩
  | .recvNext => ⟨BitVec.ofNat 32 (2 ^ 32 - 3)⟩
  | .flatMapPut1 => ⟨BitVec.ofNat 32 (2 ^ 32 - 2)⟩
  | .flatMapGet1 => ⟨BitVec.ofNat 32 (2 ^ 32 - 1)⟩

/-- The id `runtime_call` lowers `CallRt s` to (`NativeThunk::from_rt`, `func_id`). -/
noncomputable def rtIdOf (s : mach.RtSym) : Std.U32 :=
  open Classical in
  if h : ∃ nt g, abi_names.native_thunk.NativeThunk.from_rt s = .ok nt ∧
      abi_names.native_thunk.NativeThunk.func_id nt = .ok g then h.choose_spec.choose else 0#u32

/-- The grow thunk's id. -/
noncomputable def growId : Std.U32 :=
  open Classical in
  if h : ∃ g, abi_names.native_thunk.NativeThunk.func_id .GrowStack = .ok g then h.choose else 0#u32

/-- **The x86-64 linker symbol of a runtime callee**: a `CallRt s`'s thunk (`runtime_call`), a native
thunk's, the grow thunk's, each as `thunk_symbol` names its id. -/
noncomputable def x86CalleeSym : Callee → String
  | .rt s => symOfId (rtIdOf s)
  | .thunk k => symOfId (thunkIdOf k)
  | .grow => symOfId growId

theorem symOfId_eq {g : Std.U32} {S : String}
    (h : abi_names.native_thunk.thunk_symbol g = .ok (some S)) : symOfId g = S := by
  have hex : ∃ S, abi_names.native_thunk.thunk_symbol g = .ok (some S) := ⟨S, h⟩
  unfold symOfId
  rw [dif_pos hex]
  exact Option.some.inj (Result.ok_injective (hex.choose_spec.symm.trans h))

theorem x86CalleeSym_rt {s : mach.RtSym} {sp g : Std.U32} {S : String}
    (hr : encode.thunk_calls.runtime_call s sp = .ok (.CallFunc g sp))
    (hS : abi_names.native_thunk.thunk_symbol g = .ok (some S)) : x86CalleeSym (.rt s) = S := by
  unfold encode.thunk_calls.runtime_call encode.thunk_calls.thunk_call at hr
  obtain ⟨nt, hnt, hr⟩ := (bind_eq_ok _ _ _).mp hr
  obtain ⟨g', hg', hr⟩ := (bind_eq_ok _ _ _).mp hr
  have e := Result.ok_injective hr
  simp only [mach.MachOp.CallFunc.injEq] at e
  obtain ⟨rfl, -⟩ := e
  have hex : ∃ nt g, abi_names.native_thunk.NativeThunk.from_rt s = .ok nt ∧
      abi_names.native_thunk.NativeThunk.func_id nt = .ok g := ⟨nt, g', hnt, hg'⟩
  have hid : rtIdOf s = g' := by
    unfold rtIdOf
    rw [dif_pos hex]
    obtain ⟨h1, h2⟩ := hex.choose_spec.choose_spec
    have e1 : hex.choose = nt := Result.ok_injective (h1.symm.trans hnt)
    exact Result.ok_injective (h2.symm.trans (by rw [e1]; exact hg'))
  simp only [x86CalleeSym, hid, symOfId_eq hS]

theorem x86CalleeSym_grow {g : Std.U32} {S : String}
    (hg : abi_names.native_thunk.NativeThunk.func_id .GrowStack = .ok g)
    (hS : abi_names.native_thunk.thunk_symbol g = .ok (some S)) : x86CalleeSym .grow = S := by
  have hex : ∃ g, abi_names.native_thunk.NativeThunk.func_id .GrowStack = .ok g := ⟨g, hg⟩
  have hid : growId = g := by
    unfold growId
    rw [dif_pos hex]
    exact Result.ok_injective (hex.choose_spec.symm.trans hg)
  simp only [x86CalleeSym, hid, symOfId_eq hS]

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

/-! ## The ops of a `MachEv.Prog` that is the selected program -/

theorem opAt_mach {P : Prog} {mp : mach.PhysMachProgram}
    (hfuncs : P.funcs = mp.functions.val.map (·.ops.val)) {f k : Nat} {op : mach.MachOp}
    (h : P.opAt f k = some op) :
    f < mp.functions.val.length ∧ (BeamcProofs.Sim.fnOps mp f)[k]? = some op := by
  simp only [Prog.opAt, hfuncs] at h
  cases hf : (mp.functions.val.map (·.ops.val))[f]? with
  | none => rw [hf] at h; cases h
  | some ops =>
    rw [hf] at h
    have hl : f < mp.functions.val.length := by
      have := (List.getElem?_eq_some_iff.mp hf).1; simpa using this
    refine ⟨hl, ?_⟩
    simp only [BeamcProofs.Sim.fnOps, hf, Option.getD_some]
    exact h

theorem funcs_mach {P : Prog} {mp : mach.PhysMachProgram}
    (hfuncs : P.funcs = mp.functions.val.map (·.ops.val)) {f : Nat} {ops : List mach.MachOp}
    (h : P.funcs[f]? = some ops) :
    f < mp.functions.val.length ∧ ops = BeamcProofs.Sim.fnOps mp f := by
  rw [hfuncs] at h
  have hl : f < mp.functions.val.length := by
    have := (List.getElem?_eq_some_iff.mp h).1; simpa using this
  refine ⟨hl, ?_⟩
  simp only [BeamcProofs.Sim.fnOps, h, Option.getD_some]

/-- Four in-range bytes are some `le32 d`. -/
theorem bytesAt_le32 {code : List Std.U8} {p : Nat} (h : p + 4 ≤ code.length) :
    ∃ d : BitVec 32, X86BytesAt code p (le32 d) := by
  refine ⟨BeamcProofs.X86.le32val (code.getD p 0#u8).bv (code.getD (p + 1) 0#u8).bv
    (code.getD (p + 2) 0#u8).bv (code.getD (p + 3) 0#u8).bv, ?_⟩
  rw [VerifyEnvSym.le32_le32val]
  refine bytesAt_of_get (by simp; omega) fun k hk => ?_
  simp only [List.length_cons, List.length_nil] at hk
  interval_cases k <;>
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show p < code.length by omega),
      List.getElem?_eq_getElem (show p + 1 < code.length by omega),
      List.getElem?_eq_getElem (show p + 2 < code.length by omega),
      List.getElem?_eq_getElem (show p + 3 < code.length by omega)]

/-- **At most `2^32 - 25` functions** (K2's `nfuncs`: every function id lies below the reserved
native-thunk ids) when the certified build's validator accepts. -/
theorem verify_certified_nfuncs {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {x}
    (h : encode.verify.verify_encoded_layout_certified prog out w = ok (.Ok x)) :
    prog.functions.val.length ≤ 2 ^ 32 - 25 := by
  have hf := BeamcProofs.EncodeVerify.Certified.verify_certified_funcIds prog out w x h
  unfold encode.verify.func_ids_unreserved at hf
  have hl : (alloc.vec.Vec.len prog.functions).val = prog.functions.val.length := by
    simp [alloc.vec.Vec.len]
  split at hf
  · rename_i h0
    have : (alloc.vec.Vec.len prog.functions).val = 0 := by rw [h0]; rfl
    omega
  rename_i h0
  have h0' : (alloc.vec.Vec.len prog.functions).val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
  simp only [lift, bind_ok] at hf
  split at hf
  · exact absurd (Result.ok_injective hf) Bool.false_ne_true
  rename_i hmax
  have hm : core.num.U32.MAX.val = 2 ^ 32 - 1 := by
    (simp [core.num.U32.MAX]) <;> first | rfl | decide | simp [U32.rMax, U32.numBits]
  have hmax' : (alloc.vec.Vec.len prog.functions).val ≤ 2 ^ 32 - 1 := by
    have : ¬ (UScalar.cast .Usize core.num.U32.MAX).val < (alloc.vec.Vec.len prog.functions).val := hmax
    rw [VerifyStepAddr.cast_usize_u32, hm] at this
    omega
  obtain ⟨i1, hi1, hf⟩ := (bind_eq_ok _ _ _).mp hf
  have vi1 : i1.val = (alloc.vec.Vec.len prog.functions).val - 1 := by
    have := UScalar.sub_equiv (alloc.vec.Vec.len prog.functions) 1#usize
    rw [hi1] at this; simp at this; omega
  obtain ⟨b, hb, hf⟩ := (bind_eq_ok _ _ _).mp hf
  unfold abi_names.native_thunk.NativeThunk.is_reserved at hb
  rw [BeamcProofs.Sim.VerifyLocalX86.thunk_first_func_id] at hb
  simp only [bind_ok] at hb
  have hb' := Result.ok_injective hb
  split at hf
  · exact absurd (Result.ok_injective hf) Bool.false_ne_true
  rename_i hres
  rw [← hb'] at hres
  have hc : (UScalar.cast .U32 i1).val = i1.val := by
    rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; simp only [UScalarTy.numBits]; omega
  have hlt : (UScalar.cast .U32 i1).val < 4294967271 := by
    by_contra hc'
    apply hres
    simp only [decide_eq_true_eq, ge_iff_le]
    show (4294967271#u32).val ≤ (UScalar.cast .U32 i1).val
    first | omega | (simp; omega) | scalar_tac
  omega

/-! ## Block 1 -/

/-- **`X86OpFacts` from the certified validator** (K2's block 1). `P` is any `MachEv.Prog` whose
ops are `mp`'s and whose op addresses are ENC-IN's; the instance's definitional facts (`hconsts`,
`hmaskP`, `hland`, the thunk table) and the rows owned elsewhere (named below) are premises. -/
theorem x86OpFacts_of_certified {mp : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets} {P : Prog} {costs : Nat → Option Nat}
    {mabi : Abi} {ret : Nat} {thunkOf : Nat → Option ThunkKind}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified mp out w = ok (.Ok (reds, addrs, rets)))
    -- the instance (K2, by definition at `instX86`)
    (hfuncs : P.funcs = mp.functions.val.map (·.ops.val))
    (haddr : ∀ g k, opAddrOf P g k = encAddr out addrs g k)
    (hconsts : ∀ f, X86EnvOk mp out w f (P.consts f))
    (hmaskP : ∀ f, P.savedCsrMask f = (fnMask mp f).val)
    (hland : P.entryRet.toNat = ret)
    (hthNone : ∀ g : Std.U32, thunkOf g.val = none → g.val < P.funcs.length →
      abi_names.native_thunk.thunk_symbol g = .ok none)
    (hthSome : ∀ (g : Std.U32) kk, thunkOf g.val = some kk →
      abi_names.native_thunk.thunk_symbol g = .ok (some (x86CalleeSym (.thunk kk))))
    -- ENC-IN-X86's register classes and frame sizes (ENCODE-ENV-REGCLASS, ENC-IN-FRAMEFITS; L1)
    (hreg : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (op : mach.MachOp),
      mp.functions.val[i]? = some f → f.ops.val[k]? = some op → EffectOp op → EncodedX86 op)
    (hfreg : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (d s : Std.U8),
      mp.functions.val[i]? = some f → f.ops.val[k]? = some (.FloatNeg d s) →
      X86Fpr d.val ∧ X86Fpr s.val)
    (hpreg : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (d : Std.U8) (l : Std.U32),
      mp.functions.val[i]? = some f → f.ops.val[k]? = some (.PrimDesc d l) → d.val < 16)
    (hmask : ∀ (i : Nat) (f : mach.PhysMachFunction), mp.functions.val[i]? = some f →
      f.saved_csr_mask.val < 8)
    (hfr : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (fr : Std.U32),
      mp.functions.val[i]? = some f →
      (f.ops.val[k]? = some (.FrameEnter fr) ∨ f.ops.val[k]? = some (.FrameExit fr)) →
      fr.val < 2 ^ 31)
    -- the reduction-check costs and plain zones (V1b E7 costs; LV clause 5 relocations)
    (plain : ∀ f ops (m m' : MState), P.funcs[f]? = some ops → MachStep ops m m' →
      (∀ l, ops[m.pc]? ≠ some (.Label l)) → (∀ d sym, ops[m.pc]? ≠ some (.LeaSym d sym)) →
      costs (opAddrOf P f m.pc) = none →
      X86PlainBody out.text.val out.relocs.val costs (opAddrOf P f m.pc)
        (localEnd (opAddrOf P f) m.pc))
    (redsAt : ∀ f ops k c, P.funcs[f]? = some ops → opAddrOf P f (k + 1) ≠ opAddrOf P f k →
      costs (opAddrOf P f k) = some c →
      ∃ imm l, ops[k]? = some (.AluRI .Sub 14#u8 imm) ∧ ops[k + 1]? = some (.Jcc .Le l) ∧
        (∃ j, LabelAt ops l j) ∧
        (∀ j, LabelAt ops l j → ¬ (opAddrOf P f (k + 1) ≤ opAddrOf P f j ∧
          opAddrOf P f j < opAddrOf P f (k + 1 + 1))) ∧
        opAddrOf P f k < out.text.val.length ∧
        ∀ x : X86St, x.pc = opAddrOf P f k → ∃ taken t, X86Reduction out.text.val x c taken t)
    (sitePlain : ∀ f k op, P.opAt f k = some op → SiteOp op → (∀ fr, op = .FrameEnter fr ∨ op = .FrameExit fr → fr.val ≠ 0) →
      (∀ g n, op = .CallFunc g n → thunkOf g.val = none ∧ g.val < P.funcs.length) →
      (∀ g, op = .TailJmpFunc g → thunkOf g.val = none ∧ g.val < P.funcs.length) →
      X86PlainZone out.text.val out.relocs.val costs (opAddrOf P f k) (localEnd (opAddrOf P f) k))
    (costsRt : ∀ f k s n, P.opAt f k = some (.CallRt s n) → costs (opAddrOf P f k) = none)
    (costsThunk : ∀ f k g n kk, P.opAt f k = some (.CallFunc g n) → thunkOf g.val = some kk →
      costs (opAddrOf P f k) = none)
    (growZone : ∀ f k fr, P.opAt f k = some (.GrowStack fr) →
      X86PlainZone out.text.val out.relocs.val costs (opAddrOf P f k) (opAddrOf P f (k + 1) - 5) ∧
      costs (opAddrOf P f (k + 1) - 5) = none)
    (trapNoSite : ∀ p, X86BytesAt out.text.val p [15#u8, 11#u8] → costs p = none)
    -- moves (MOVES-ENC, V1b; MOVES-JUMP, V2), frames (FrameFits, L1), indirect registers (REGCLASS)
    (movesEnc : MovesEnc (opAddrOf P) P) (movesJump : MovesJump (opAddrOf P) P)
    (frame : ∀ f k fr, (P.opAt f k = some (.FrameEnter fr) ∨ P.opAt f k = some (.FrameExit fr)) →
      FrameOk P (fun f => (fnMask mp f).val) f fr)
    (regLt : ∀ f k r, (∃ n, P.opAt f k = some (.CallInd r n)) ∨
      P.opAt f k = some (.TailJmpInd r) → r.val < 16)
    -- the stubs at the instance's `funcAt` / `xret` (K2 with V5's `Image.funcs` / `Image.xret`)
    (funcEntry : ∀ a f, P.funcAt a = some f →
      XEntryStub out.text.val out.relocs.val costs mabi P a.toNat f)
    (xretStub : X86BytesAt out.text.val P.xret.toNat xretLoadBytes ∧
      X86BytesAt out.text.val (P.xret.toNat + 4) retBytes ∧
      X86PlainZone out.text.val out.relocs.val costs P.xret.toNat (P.xret.toNat + 5) ∧
      mabi.ctxOff (.xReg 0) = 104)
    (real : mabi = Sim.F0.AbiWitness.abiReal) :
    X86OpFacts out.text.val out.relocs.val costs mabi P ret (fun f => (fnMask mp f).val) thunkOf
      x86CalleeSym (X86EnvOk mp out w) (x86SymLitName mp) (x86XSymAddr out) := by
  have E := EncInX86.encodedInX86_of_certified ht h hreg hfreg hpreg hmask hfr
  obtain ⟨hcs, hl⟩ := EncodeVerify.Certified.verify_certified_narrowKinds mp out w _ h
  have hw := EncInX86.narrowWit_of_certified h
  have haddrF : ∀ g, opAddrOf P g = encAddr out addrs g := fun g => funext (haddr g)
  have hmaskLt : ∀ f, (fnMask mp f).val < 8 := by
    intro f
    unfold fnMask
    cases hf : mp.functions.val[f]? with
    | none => simp
    | some fn => simpa using hmask f fn hf
  refine x86OpFacts_of_encIn mp (x86FuncAddr out) (fnMask mp) ?lay ?site ?next ?envL hconsts
    (fun _ => rfl) hmaskLt ?funcAddr hthNone plain redsAt sitePlain movesEnc movesJump ?saved frame
    trapNoSite hland funcEntry regLt ?rtCallAt ?thunkCallAt ?growAt xretStub real
  case lay =>
    intro f ops hf
    obtain ⟨hlt, rfl⟩ := funcs_mach hfuncs hf
    rw [haddrF]
    exact (E f hlt).1
  case site =>
    intro f ops k op hf hop hs
    obtain ⟨hlt, rfl⟩ := funcs_mach hfuncs hf
    rw [haddr]
    exact (E f hlt).2.1 k op hop hs
  case next =>
    intro f ops k op hf hop hs r hr
    obtain ⟨hlt, rfl⟩ := funcs_mach hfuncs hf
    rw [haddr, haddr]
    exact (E f hlt).2.2.1 k op r hop hs hr
  case envL =>
    intro f ops hf
    obtain ⟨hlt, rfl⟩ := funcs_mach hfuncs hf
    rw [haddrF]
    exact (E f hlt).2.2.2
  case funcAddr =>
    intro g
    rw [haddr]
    exact funcAddr_encAddr_all ht hl hw g
  case saved =>
    intro f
    simp only [Prog.saved, hmaskP]
  case rtCallAt =>
    intro f k s n hop
    obtain ⟨hlt, hop'⟩ := opAt_mach hfuncs hop
    obtain ⟨g, S, hr, hS, hb, hrel, hnx⟩ := EncInX86.layout_rtCall_certified ht h f hlt k s n hop'
    rw [haddr, haddr, x86CalleeSym_rt hr hS]
    exact ⟨hb, hrel, by rw [← haddr]; exact costsRt f k s n hop, hnx⟩
  case thunkCallAt =>
    intro f k g n kk hop hth
    obtain ⟨hlt, hop'⟩ := opAt_mach hfuncs hop
    have hS := hthSome g kk hth
    obtain ⟨r, hr', hlen, hb, hfix, -, -⟩ := (E f hlt).2.1 k (.CallFunc g n) hop' trivial
    have hnx := (E f hlt).2.2.1 k (.CallFunc g n) r hop' trivial hr'
    obtain ⟨e', pos, -, ff, sps, emit, buf, hpos, hff, -, -⟩ := x86_emit_callFunc
      ⟨alloc.vec.Vec.new _⟩ (x86OpsStateMask (fnMask mp f)) (oneOp (.CallFunc g n)) 0#usize 0#u32
      g n (oneOp_get _) (by show 0 + 5 ≤ U32.max; scalar_tac) (by show 0 + 1 ≤ U32.max; scalar_tac)
    rw [emit] at hr'
    cases Result.ok_injective hr'
    have hff' : (x86OpsStateMask (fnMask mp f)).func_fixups.val ++ [⟨pos, g⟩] = [⟨pos, g⟩] := by
      simp [x86OpsStateMask, x86OpsState0]
    simp only [hff, hff', List.mem_singleton, forall_eq] at hfix
    have hrel := hfix.1 _ hS
    have hp1 : pos.val = 1 := by simpa using hpos
    simp only [buf] at hlen hb hnx
    have hl5 : ((alloc.vec.Vec.new Std.U8).val ++ call32Bytes 0).length = 5 := by
      simp [alloc.vec.Vec.new, call32Bytes, le32]
    rw [hl5] at hnx
    obtain ⟨d, hd⟩ := bytesAt_le32 (code := out.text.val) (p := encAddr out addrs f k + 1)
      (by rw [hl5] at hlen; omega)
    refine ⟨d, ?_, ?_, ?_, ?_⟩
    · rw [haddr]
      show X86BytesAt _ _ ([232#u8] ++ le32 d)
      refine bytesAt_cons_field ?_ hd
      have := hb 0 (by rw [hl5]; omega) (by simp [X86InField, hff, hp1, x86OpsStateMask, x86OpsState0])
      simpa [alloc.vec.Vec.new, call32Bytes] using this
    · rw [haddr, ← hp1]; exact hrel
    · rw [← haddr] at *; exact costsThunk f k g n kk hop hth
    · rw [haddr, haddr]; exact hnx
  case growAt =>
    intro f k fr hop
    obtain ⟨hlt, hop'⟩ := opAt_mach hfuncs hop
    obtain ⟨g, S, mv, v, hg, hS, hmv0, hmvl, hv, hblk, hb, hrel, hnx⟩ :=
      EncInX86.layout_growCall_certified ht h f hlt k fr hop'
    obtain ⟨hz, hc⟩ := growZone f k fr hop
    simp only [haddr] at hz hc
    rw [hnx, show encAddr out addrs f k + mv.length + 5 - 5 = encAddr out addrs f k + mv.length
      by omega] at hz hc
    simp only [haddr]
    refine ⟨mv, 0, v, hb, hmv0, fun code s m hb' hr _ => hblk code s m hb' hr trivial, ?_, hz,
      by rw [x86CalleeSym_grow hg hS]; exact hrel, hc, hnx⟩
    apply BitVec.eq_of_toNat_eq; simp [hv]
    first | scalar_tac | (have := fr.hBounds; omega) | (have := fr.hBounds; simp_all; omega)

end BeamcProofs.Top.OpFactsX86Cert
