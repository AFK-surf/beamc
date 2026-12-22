import BeamcProofs.Top.NativeOpFactsX86Cert
import BeamcProofs.Top.NativeInstX86

/-!
# `X86OpFacts` at `instX86` (owner K2)

`x86OpFacts_instX86`: Front B's `x86OpFacts_of_certified` at the instance of the run. The
instance's definitional premises hold here: its ops are the selected program's, its op addresses
the validated ones (below `2^64`: step addresses and text ends are `u32` sums), its constants
`X86EnvOk`'s values, its saved-CSR masks the functions', its entry activation returns to the boot
landing, and its thunk table `reservedThunk` names the `@native` ids as `thunk_symbol` does.

`thunk_symbol` names every id from `FIRST_FUNC_ID = 2^32 - 25` up (the grow, `CallRt` and native
thunks), so a function id names none only below it: the certified validator checks that the
selected program has at most `2^32 - 25` functions (`func_ids_unreserved`, `verify_certified_nfuncs`).
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcCore.Mach BeamcCore.Verify BeamcProofs.EncodeVerify
open BeamcProofs.Top.OpFactsX86Cert

theorem u32_val_lt (x : Std.U32) : x.val < 2 ^ 32 := x.bv.isLt

theorem getD_map_u32_lt (o : Option Std.U32) : (o.map (·.val)).getD 0 < 2 ^ 32 := by
  cases o with
  | none => simp
  | some x => simpa using u32_val_lt x

/-- The validated op addresses are below `2^64`. -/
theorem encAddr_lt (out : encode.CompiledProgram) (addrs : alloc.vec.Vec (alloc.vec.Vec Std.U32))
    (g k : Nat) : encAddr out addrs g k < 2 ^ 64 := by
  unfold encAddr
  split
  · have := getD_map_u32_lt ((((addrs.val.map (·.val))[g]?).getD [])[k]?)
    unfold stepAddr; omega
  · cases h : out.funcs.val[g]? with
    | none => simp
    | some cf =>
      have := u32_val_lt cf.text_offset
      have := u32_val_lt cf.text_len
      simp; omega

/-! ## The thunk table: `thunk_symbol` evaluated (25 thunks, `FIRST_FUNC_ID = 2^32 - 25`) -/

private theorem sub_u32_eq (a b c : U32) (h : b.val ≤ a.val) (heq : a.val - b.val = c.val) :
    a - b = ok c := by
  obtain ⟨out, hout, hval⟩ :=
    (BeamcProofs.Ssa.spec_iff_ok _ _).mp (UScalar.sub_spec (x := a) (y := b) h)
  rw [hout]; congr 1; apply UScalar.eq_of_val_eq; omega

theorem thunks_len : (Slice.len abi_names.native_thunk.NativeThunk.ALL).val = 25 := by
  rw [Slice.len_val]; simp [abi_names.native_thunk.NativeThunk.ALL, Array.to_slice]

theorem first_func_id :
    abi_names.native_thunk.NativeThunk.FIRST_FUNC_ID = ok ⟨BitVec.ofNat 32 (2 ^ 32 - 25)⟩ := by
  unfold abi_names.native_thunk.NativeThunk.FIRST_FUNC_ID
  have hc : (UScalar.cast .U32 (Slice.len abi_names.native_thunk.NativeThunk.ALL)).val = 25 := by
    rw [UScalar.cast_val_eq, thunks_len]; rfl
  simp [abi_names.native_thunk.NativeThunk.ALL, Array.to_slice, Slice.len, Array.make, lift,
    UScalar.cast] at hc ⊢
  rw [sub_u32_eq _ 1#u32 24#u32 (by simp; omega) (by simp; omega)]
  simp
  rfl

/-- `thunk_symbol` names no id below `FIRST_FUNC_ID = 2^32 - 25`. -/
theorem thunk_symbol_none {g : Std.U32} (hg : g.val < 2 ^ 32 - 25) :
    abi_names.native_thunk.thunk_symbol g = .ok none := by
  unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol
  have hlt : g < (⟨BitVec.ofNat 32 (2 ^ 32 - 25)⟩ : Std.U32) := by
    show g.val < (BitVec.ofNat 32 (2 ^ 32 - 25)).toNat
    simp; omega
  rw [first_func_id, bind_ok, if_pos hlt, bind_ok]

private theorem succ_u32_0 : (0#u32 + 1#u32 : Result U32) = ok 1#u32 := by rfl
private theorem succ_u32_1 : (1#u32 + 1#u32 : Result U32) = ok 2#u32 := by rfl
private theorem succ_u32_2 : (2#u32 + 1#u32 : Result U32) = ok 3#u32 := by rfl
private theorem succ_u32_3 : (3#u32 + 1#u32 : Result U32) = ok 4#u32 := by rfl
private theorem succ_u32_4 : (4#u32 + 1#u32 : Result U32) = ok 5#u32 := by rfl
private theorem succ_u32_5 : (5#u32 + 1#u32 : Result U32) = ok 6#u32 := by rfl
private theorem succ_u32_6 : (6#u32 + 1#u32 : Result U32) = ok 7#u32 := by rfl
private theorem succ_u32_7 : (7#u32 + 1#u32 : Result U32) = ok 8#u32 := by rfl
private theorem succ_u32_8 : (8#u32 + 1#u32 : Result U32) = ok 9#u32 := by rfl
private theorem succ_u32_9 : (9#u32 + 1#u32 : Result U32) = ok 10#u32 := by rfl
private theorem succ_u32_10 : (10#u32 + 1#u32 : Result U32) = ok 11#u32 := by rfl
private theorem succ_u32_11 : (11#u32 + 1#u32 : Result U32) = ok 12#u32 := by rfl
private theorem succ_u32_12 : (12#u32 + 1#u32 : Result U32) = ok 13#u32 := by rfl
private theorem succ_u32_13 : (13#u32 + 1#u32 : Result U32) = ok 14#u32 := by rfl
private theorem succ_u32_14 : (14#u32 + 1#u32 : Result U32) = ok 15#u32 := by rfl
private theorem succ_u32_15 : (15#u32 + 1#u32 : Result U32) = ok 16#u32 := by rfl
private theorem succ_u32_16 : (16#u32 + 1#u32 : Result U32) = ok 17#u32 := by rfl
private theorem succ_u32_17 : (17#u32 + 1#u32 : Result U32) = ok 18#u32 := by rfl
private theorem succ_u32_18 : (18#u32 + 1#u32 : Result U32) = ok 19#u32 := by rfl
private theorem succ_u32_19 : (19#u32 + 1#u32 : Result U32) = ok 20#u32 := by rfl
private theorem succ_u32_20 : (20#u32 + 1#u32 : Result U32) = ok 21#u32 := by rfl
private theorem succ_u32_21 : (21#u32 + 1#u32 : Result U32) = ok 22#u32 := by rfl
private theorem succ_u32_22 : (22#u32 + 1#u32 : Result U32) = ok 23#u32 := by rfl
private theorem succ_u32_23 : (23#u32 + 1#u32 : Result U32) = ok 24#u32 := by rfl
private theorem index_20 : ((⟨BitVec.ofNat 32 (2 ^ 32 - 5)⟩ : U32) -
    (⟨BitVec.ofNat 32 (2 ^ 32 - 25)⟩ : U32) : Result U32) = ok 20#u32 := by rfl

theorem func_symbol_bifDirect : abi_names.native_thunk.NativeThunk.func_symbol (thunkIdOf .bifDirect) =
    ok (some (toStr "beamrt_call_bif_direct")) := by
  unfold abi_names.native_thunk.NativeThunk.func_symbol thunkIdOf
  rw [first_func_id]
  simp (config := {decide := true}) only [bind_ok, index_20, succ_u32_0, succ_u32_1, succ_u32_2, succ_u32_3, succ_u32_4, succ_u32_5, succ_u32_6, succ_u32_7, succ_u32_8, succ_u32_9, succ_u32_10, succ_u32_11, succ_u32_12, succ_u32_13, succ_u32_14, succ_u32_15, succ_u32_16, succ_u32_17, succ_u32_18, succ_u32_19, succ_u32_20, succ_u32_21, succ_u32_22, succ_u32_23, ↓reduceIte]

private theorem index_21 : ((⟨BitVec.ofNat 32 (2 ^ 32 - 4)⟩ : U32) -
    (⟨BitVec.ofNat 32 (2 ^ 32 - 25)⟩ : U32) : Result U32) = ok 21#u32 := by rfl

theorem func_symbol_applyMfaPacked : abi_names.native_thunk.NativeThunk.func_symbol (thunkIdOf .applyMfaPacked) =
    ok (some (toStr "beamrt_apply_mfa_packed_thunk")) := by
  unfold abi_names.native_thunk.NativeThunk.func_symbol thunkIdOf
  rw [first_func_id]
  simp (config := {decide := true}) only [bind_ok, index_21, succ_u32_0, succ_u32_1, succ_u32_2, succ_u32_3, succ_u32_4, succ_u32_5, succ_u32_6, succ_u32_7, succ_u32_8, succ_u32_9, succ_u32_10, succ_u32_11, succ_u32_12, succ_u32_13, succ_u32_14, succ_u32_15, succ_u32_16, succ_u32_17, succ_u32_18, succ_u32_19, succ_u32_20, succ_u32_21, succ_u32_22, succ_u32_23, ↓reduceIte]

private theorem index_22 : ((⟨BitVec.ofNat 32 (2 ^ 32 - 3)⟩ : U32) -
    (⟨BitVec.ofNat 32 (2 ^ 32 - 25)⟩ : U32) : Result U32) = ok 22#u32 := by rfl

theorem func_symbol_recvNext : abi_names.native_thunk.NativeThunk.func_symbol (thunkIdOf .recvNext) =
    ok (some (toStr "beamrt_recv_next_thunk")) := by
  unfold abi_names.native_thunk.NativeThunk.func_symbol thunkIdOf
  rw [first_func_id]
  simp (config := {decide := true}) only [bind_ok, index_22, succ_u32_0, succ_u32_1, succ_u32_2, succ_u32_3, succ_u32_4, succ_u32_5, succ_u32_6, succ_u32_7, succ_u32_8, succ_u32_9, succ_u32_10, succ_u32_11, succ_u32_12, succ_u32_13, succ_u32_14, succ_u32_15, succ_u32_16, succ_u32_17, succ_u32_18, succ_u32_19, succ_u32_20, succ_u32_21, succ_u32_22, succ_u32_23, ↓reduceIte]

private theorem index_23 : ((⟨BitVec.ofNat 32 (2 ^ 32 - 2)⟩ : U32) -
    (⟨BitVec.ofNat 32 (2 ^ 32 - 25)⟩ : U32) : Result U32) = ok 23#u32 := by rfl

theorem func_symbol_flatMapPut1 : abi_names.native_thunk.NativeThunk.func_symbol (thunkIdOf .flatMapPut1) =
    ok (some (toStr "beamrt_flatmap_put1_thunk")) := by
  unfold abi_names.native_thunk.NativeThunk.func_symbol thunkIdOf
  rw [first_func_id]
  simp (config := {decide := true}) only [bind_ok, index_23, succ_u32_0, succ_u32_1, succ_u32_2, succ_u32_3, succ_u32_4, succ_u32_5, succ_u32_6, succ_u32_7, succ_u32_8, succ_u32_9, succ_u32_10, succ_u32_11, succ_u32_12, succ_u32_13, succ_u32_14, succ_u32_15, succ_u32_16, succ_u32_17, succ_u32_18, succ_u32_19, succ_u32_20, succ_u32_21, succ_u32_22, succ_u32_23, ↓reduceIte]

private theorem index_24 : ((⟨BitVec.ofNat 32 (2 ^ 32 - 1)⟩ : U32) -
    (⟨BitVec.ofNat 32 (2 ^ 32 - 25)⟩ : U32) : Result U32) = ok 24#u32 := by rfl

theorem func_symbol_flatMapGet1 : abi_names.native_thunk.NativeThunk.func_symbol (thunkIdOf .flatMapGet1) =
    ok (some (toStr "beamrt_flatmap_get1_thunk")) := by
  unfold abi_names.native_thunk.NativeThunk.func_symbol thunkIdOf
  rw [first_func_id]
  simp (config := {decide := true}) only [bind_ok, index_24, succ_u32_0, succ_u32_1, succ_u32_2, succ_u32_3, succ_u32_4, succ_u32_5, succ_u32_6, succ_u32_7, succ_u32_8, succ_u32_9, succ_u32_10, succ_u32_11, succ_u32_12, succ_u32_13, succ_u32_14, succ_u32_15, succ_u32_16, succ_u32_17, succ_u32_18, succ_u32_19, succ_u32_20, succ_u32_21, succ_u32_22, succ_u32_23, ↓reduceIte]

/-- `thunk_symbol` names each `@native` id. -/
theorem thunk_symbol_native (k : ThunkKind) :
    ∃ S, abi_names.native_thunk.thunk_symbol (thunkIdOf k) = .ok (some S) := by
  cases k <;> unfold abi_names.native_thunk.thunk_symbol
  · rw [func_symbol_bifDirect]; simp [alloc.string.String.Insts.CoreConvertFromShared0Str.from]
  · rw [func_symbol_applyMfaPacked]; simp [alloc.string.String.Insts.CoreConvertFromShared0Str.from]
  · rw [func_symbol_recvNext]; simp [alloc.string.String.Insts.CoreConvertFromShared0Str.from]
  · rw [func_symbol_flatMapGet1]; simp [alloc.string.String.Insts.CoreConvertFromShared0Str.from]
  · rw [func_symbol_flatMapPut1]; simp [alloc.string.String.Insts.CoreConvertFromShared0Str.from]

theorem reservedThunk_id {g : Std.U32} {k : ThunkKind} (h : reservedThunk g.val = some k) :
    g = thunkIdOf k := by
  obtain ⟨gb⟩ := g
  have hv : gb.toNat < 2 ^ 32 := gb.isLt
  have e : (UScalar.val (⟨gb⟩ : Std.U32) : Nat) = gb.toNat := rfl
  rw [e] at h
  unfold reservedThunk at h
  split_ifs at h with h1 h2 h3 h4 h5 <;> cases h <;>
    (simp only [thunkIdOf]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega)

/-- **The op facts at the instance of the run.** -/
theorem x86OpFacts_instX86 {st : Stages} {img : Image} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {addrs : alloc.vec.Vec (alloc.vec.Vec Std.U32)} {bootRet : BitVec 64}
    {literals : ConstArea} {bifOfKey : Nat → Option (Nat × Nat × Nat)} {dataAddr : String → Option (BitVec 64)} {reds rets}
    {costs : Nat → Option Nat} {mabi : Abi}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified st.mach out w = ok (.Ok (reds, addrs, rets)))
    -- ENC-IN-X86's register classes and frame sizes (ENCODE-ENV-REGCLASS, ENC-IN-FRAMEFITS; L1)
    (hreg : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (op : mach.MachOp),
      st.mach.functions.val[i]? = some f → f.ops.val[k]? = some op → EffectOp op → EncodedX86 op)
    (hfreg : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (d s : Std.U8),
      st.mach.functions.val[i]? = some f → f.ops.val[k]? = some (.FloatNeg d s) →
      X86Fpr d.val ∧ X86Fpr s.val)
    (hpreg : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (d : Std.U8) (l : Std.U32),
      st.mach.functions.val[i]? = some f → f.ops.val[k]? = some (.PrimDesc d l) → d.val < 16)
    (hmask : ∀ (i : Nat) (f : mach.PhysMachFunction), st.mach.functions.val[i]? = some f →
      f.saved_csr_mask.val < 8)
    (hfr : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (fr : Std.U32),
      st.mach.functions.val[i]? = some f →
      (f.ops.val[k]? = some (.FrameEnter fr) ∨ f.ops.val[k]? = some (.FrameExit fr)) →
      fr.val < 2 ^ 31)
    -- the reduction-check costs and plain zones (V1b E7 costs; LV clause 5 relocations)
    (plain : ∀ f ops (m m' : MState),
      (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.funcs[f]? = some ops →
      MachStep ops m m' →
      (∀ l, ops[m.pc]? ≠ some (.Label l)) → (∀ d sym, ops[m.pc]? ≠ some (.LeaSym d sym)) →
      costs (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f m.pc) = none →
      X86PlainBody out.text.val out.relocs.val costs
        (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f m.pc)
        (localEnd (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f) m.pc))
    (redsAt : ∀ f ops k c, (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.funcs[f]? = some ops → opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f (k + 1) ≠ opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f k →
      costs (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f k) = some c →
      ∃ imm l, ops[k]? = some (.AluRI .Sub 14#u8 imm) ∧ ops[k + 1]? = some (.Jcc .Le l) ∧
        (∃ j, LabelAt ops l j) ∧
        (∀ j, LabelAt ops l j → ¬ (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f (k + 1) ≤ opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f j ∧
          opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f j < opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f (k + 1 + 1))) ∧
        opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f k < out.text.val.length ∧
        ∀ x : X86St, x.pc = opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f k → ∃ taken t, X86Reduction out.text.val x c taken t)
    (sitePlain : ∀ f k op, (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.opAt f k = some op →
      SiteOp op → (∀ fr, op = .FrameEnter fr ∨ op = .FrameExit fr → fr.val ≠ 0) →
      (∀ g n, op = .CallFunc g n → reservedThunk g.val = none ∧ g.val < (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.funcs.length) →
      (∀ g, op = .TailJmpFunc g → reservedThunk g.val = none ∧ g.val < (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.funcs.length) →
      X86PlainZone out.text.val out.relocs.val costs
        (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f k)
        (localEnd (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f) k))
    (costsRt : ∀ f k s n,
      (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.opAt f k = some (.CallRt s n) →
      costs (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f k) = none)
    (costsThunk : ∀ f k g n kk,
      (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.opAt f k = some (.CallFunc g n) →
      reservedThunk g.val = some kk →
      costs (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f k) = none)
    (growZone : ∀ f k fr,
      (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.opAt f k = some (.GrowStack fr) →
      X86PlainZone out.text.val out.relocs.val costs
        (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f k)
        (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f (k + 1) - 5) ∧
      costs (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog f (k + 1) - 5) = none)
    (trapNoSite : ∀ p, X86BytesAt out.text.val p [15#u8, 11#u8] → costs p = none)
    -- moves (MOVES-ENC, V1b; MOVES-JUMP, V2), frames (FrameFits, L1), indirect registers (REGCLASS)
    (movesEnc : MovesEnc (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog)
      (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog)
    (movesJump : MovesJump (opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog)
      (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog)
    (frame : ∀ f k fr,
      ((instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.opAt f k = some (.FrameEnter fr) ∨
        (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.opAt f k = some (.FrameExit fr)) →
      FrameOk (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog
        (fun f => (fnMask st.mach f).val) f fr)
    (regLt : ∀ f k r,
      (∃ n, (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.opAt f k = some (.CallInd r n)) ∨
      (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.opAt f k = some (.TailJmpInd r) →
      r.val < 16)
    -- the stubs at the instance's `funcAt` / `xret` (K2 with V5's `Image.funcs` / `Image.xret`)
    (funcEntry : ∀ a f, (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.funcAt a = some f →
      XEntryStub out.text.val out.relocs.val costs mabi
        (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog a.toNat f)
    (xretStub :
      X86BytesAt out.text.val (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.xret.toNat
        xretLoadBytes ∧
      X86BytesAt out.text.val
        ((instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.xret.toNat + 4) retBytes ∧
      X86PlainZone out.text.val out.relocs.val costs
        (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.xret.toNat
        ((instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.xret.toNat + 5) ∧
      mabi.ctxOff (.xReg 0) = 104)
    (real : mabi = Sim.F0.AbiWitness.abiReal) :
    X86OpFacts out.text.val out.relocs.val costs mabi
      (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog bootRet.toNat
      (fun f => (fnMask st.mach f).val) reservedThunk
      x86CalleeSym (X86EnvOk st.mach out w) (x86SymLitName st.mach) (x86XSymAddr out) := by
  refine x86OpFacts_of_certified ht h rfl ?haddr ?hconsts ?hmaskP rfl ?hthNone ?hthSome
    hreg hfreg hpreg hmask hfr plain redsAt sitePlain costsRt costsThunk growZone trapNoSite
    movesEnc movesJump frame regLt funcEntry xretStub real
  case haddr =>
    intro g k
    show (BitVec.ofNat 64 (encAddr out addrs g k)).toNat = encAddr out addrs g k
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (encAddr_lt out addrs g k)
  case hconsts =>
    exact fun _ => ⟨rfl, rfl, fun x hx => by
      cases x <;> first | rfl | exact absurd rfl (hx _), fun _ _ => rfl⟩
  case hmaskP =>
    intro f
    show ((st.mach.functions.val[f]?).map (·.saved_csr_mask.val)).getD 0 = (fnMask st.mach f).val
    unfold fnMask
    cases st.mach.functions.val[f]? <;> rfl
  case hthNone =>
    intro g _ hg
    apply thunk_symbol_none
    have : g.val < st.mach.functions.val.length := by simpa [instX86] using hg
    have := verify_certified_nfuncs h
    omega
  case hthSome =>
    intro g kk hk
    obtain rfl := reservedThunk_id hk
    obtain ⟨S, hS⟩ := thunk_symbol_native kk
    rw [hS, show x86CalleeSym (.thunk kk) = S from symOfId_eq hS]

end BeamcProofs.Top
