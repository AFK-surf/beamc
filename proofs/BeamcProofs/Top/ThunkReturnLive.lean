import BeamcProofs.Top.LoadsImageWitness
import BeamcProofs.Sim.MachToIsa.VerifyRtX86
import BeamcProofs.Lift.AtomCollect

/-!
# THUNK-RETURN with a runtime call that returns (G4-try, `THUNK-RETURN-NONDEGENERATE`)

The R10 witness that `THUNK-RETURN`'s edge clause is satisfiable by a runtime that returns
(B on the fail-stop witness `LoadsImageWitness.thunkReturn_f0`, lead 12-13 21:34):

* Part A: the linker symbol of `ApplyMfaPacked`'s thunk names no other runtime callee
  (`x86CalleeSym_apply_inj`), so a relocation to `beamrt_apply_mfa_packed_thunk` fixes the callee,
  hence its `abiTable` row.
* Part B: the return address `call` pushes at `SP - 8` leaves every word apart from it.
* Part C: `modelLive`, objF0's model where `erlang:get_module_info/1` through the
  `apply_mfa_packed` thunk returns (`popRet`: the pushed return address, `rax := beamc_xret`), and
  `live_thunk`: each such native return is a `RowSat` successor of the MachEv call under
  `ApplyMfaPacked`'s row (pc at the call's next op, registers and memory related, the heap view,
  roots, `ctx`, stack, off-heap words and binaries unchanged).
* `thunkReturn_live`: `ThunkReturnAllX86` on `modelLive`; `live_returns`: a concrete thunk-entry
  state with that edge and no fail-stop (`progOfImage_f0` makes the quantifier non-empty).

What it exercises (the 12-13 fixes, each needed by the proof): `Separated` at the call (the ctx
words apart from the stack), `liveX = 0` with `Relocated` skipping the row's written ctx fields
(the BIF's result `ok` overwrites `x_regs[0]`, which held the argument), `RootsInStack` and
`CurRootsInStack` (no root slot on `SP - 8` or on `x_regs[0]`), `InMem` (off-heap words and
binaries), objF0's `xret` (`rax := beamc_xret`) and `funcs` (`progOfImage_f0`). Not exercised: a
raised BIF (`P0#3`, the exception roots), the Yield / Raise / grow rows.
-/

namespace BeamcProofs.Top.ThunkReturnLive

open Aeneas Aeneas.Std Result
open beamc_core
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.MachEv (Callee ThunkKind)
open BeamcProofs.Top.OpFactsX86Cert (symOfId thunkIdOf rtIdOf growId x86CalleeSym)
open BeamcProofs.Sim.VerifyLocalX86 (rt_u32_add rt_u32_sub thunk_first_func_id)

/-- The symbol of `ApplyMfaPacked`'s thunk. -/
def applySym : String := "beamrt_apply_mfa_packed_thunk"

/-- A Rust `str` literal's text is the literal. -/
theorem strText_toStr (s : String) (h : s.toByteArray.size ≤ U32.max) :
    beamc_core.strText (toStr s h) = s := by
  unfold beamc_core.strText beamc_core.bytesOf toStr
  rw [Slice.from_val, List.map_map]
  have e : ∀ l : List UInt8, ∀ f : UInt8 → U8, (∀ x, (f x).val = x.toNat) →
      (⟨(l.map ((fun b : U8 => UInt8.ofNat b.val) ∘ f)).toArray⟩ : ByteArray) = ⟨l.toArray⟩ := by
    intro l f hf
    congr 2
    conv => rhs; rw [← List.map_id l]
    apply List.map_congr_left
    intro x _
    simp [hf x]
  have back : ∀ bs : ByteArray, (⟨bs.toList.toArray⟩ : ByteArray) = bs := by
    intro bs
    rw [BeamcProofs.Lift.AtomTable.bytes_toList]
  rw [e _ _ (fun x => rfl), back]
  unfold String.fromUTF8?
  rw [dite_cond_eq_true (eq_true s.isValidUTF8)]
  cases s
  rfl

theorem thunk_symbol_of_symOfId {g : Std.U32} {S : String} (h : symOfId g = S) (ne : S ≠ "") :
    abi_names.native_thunk.thunk_symbol g = ok (some S) := by
  unfold symOfId at h
  split at h
  · rename_i hex
    rw [← h]
    exact hex.choose_spec
  · exact absurd h.symm ne

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The native thunks' symbols: only `ApplyMfaPacked`'s is `applySym`. -/
theorem thunk_thunk_symbol (k : ThunkKind)
    (h : abi_names.native_thunk.thunk_symbol (thunkIdOf k) = ok (some applySym)) :
    k = .applyMfaPacked := by
  cases k <;>
  first
  | rfl
  | (exfalso
     unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol
       thunkIdOf at h
     rw [thunk_first_func_id] at h
     simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
       UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
       alloc.string.String.Insts.CoreConvertFromShared0Str.from, applySym, strText_toStr] at h)

theorem rtIdOf_eq {s : beamc_core.mach.RtSym} {nt : abi_names.native_thunk.NativeThunk} {g : Std.U32}
    (h1 : abi_names.native_thunk.NativeThunk.from_rt s = ok nt)
    (h2 : abi_names.native_thunk.NativeThunk.func_id nt = ok g) : rtIdOf s = g := by
  have hex : ∃ nt g, abi_names.native_thunk.NativeThunk.from_rt s = ok nt ∧
      abi_names.native_thunk.NativeThunk.func_id nt = ok g := ⟨nt, g, h1, h2⟩
  unfold rtIdOf
  rw [dite_cond_eq_true (eq_true hex)]
  obtain ⟨e1, e2⟩ := hex.choose_spec.choose_spec
  have : hex.choose = nt := Result.ok_injective (e1.symm.trans h1)
  subst this
  exact Result.ok_injective (e2.symm.trans h2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- Only `ApplyMfaPacked`'s id names `applySym`. -/
theorem nt_of_applySym (nt : abi_names.native_thunk.NativeThunk) {g : Std.U32}
    (h1 : abi_names.native_thunk.NativeThunk.func_id nt = ok g)
    (h2 : abi_names.native_thunk.thunk_symbol g = ok (some applySym)) :
    nt = .ApplyMfaPacked := by
  cases nt <;>
  first
  | rfl
  | (exfalso
     unfold abi_names.native_thunk.NativeThunk.func_id at h1
     rw [thunk_first_func_id] at h1
     simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
       rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
       Result.ofOption, lift, IScalar.hcast_val_eq] at h1
     subst h1
     unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol at h2
     rw [thunk_first_func_id] at h2
     simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
       UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
       alloc.string.String.Insts.CoreConvertFromShared0Str.from, applySym, strText_toStr] at h2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem thunk_symbol_zero : abi_names.native_thunk.thunk_symbol 0#u32 = ok none := by
  unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol
  rw [thunk_first_func_id]
  simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
    UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption]

theorem symOfId_zero_ne : symOfId 0#u32 ≠ applySym := by
  intro h
  have := thunk_symbol_of_symOfId h (by decide)
  rw [thunk_symbol_zero] at this
  exact absurd (Result.ok_injective this) (by simp)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **The callee of a relocation to `applySym` is `ApplyMfaPacked`.** -/
theorem x86CalleeSym_apply_inj (c : Callee) (h : x86CalleeSym c = applySym) :
    c = .thunk .applyMfaPacked := by
  cases c with
  | thunk k =>
    exact congrArg Callee.thunk (thunk_thunk_symbol k (thunk_symbol_of_symOfId h (by decide)))
  | rt s =>
    exfalso
    change symOfId (rtIdOf s) = applySym at h
    by_cases hex : ∃ nt g, abi_names.native_thunk.NativeThunk.from_rt s = ok nt ∧
        abi_names.native_thunk.NativeThunk.func_id nt = ok g
    · obtain ⟨nt, g, h1, h2⟩ := hex
      rw [rtIdOf_eq h1 h2] at h
      have := nt_of_applySym nt h2 (thunk_symbol_of_symOfId h (by decide))
      subst this
      cases s <;> simp [abi_names.native_thunk.NativeThunk.from_rt] at h1
    · have : rtIdOf s = 0#u32 := by
        unfold rtIdOf
        rw [dite_cond_eq_false (eq_false hex)]
      rw [this] at h
      exact symOfId_zero_ne h
  | grow =>
    exfalso
    change symOfId growId = applySym at h
    by_cases hex : ∃ g, abi_names.native_thunk.NativeThunk.func_id .GrowStack = ok g
    · have e : growId = hex.choose := by
        unfold growId
        rw [dite_cond_eq_true (eq_true hex)]
      rw [e] at h
      have := nt_of_applySym _ hex.choose_spec (thunk_symbol_of_symOfId h (by decide))
      cases this
    · have : growId = 0#u32 := by
        unfold growId
        rw [dite_cond_eq_false (eq_false hex)]
      rw [this] at h
      exact symOfId_zero_ne h


/-! ## Part B: memory frames for the return-address write -/

open BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0 (Apart8 read64_write64_apart mem_write_byte_outside)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)

theorem apart_of {a b : BitVec 64} (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64)
    (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) : Apart8 a b := by
  unfold Apart8
  rw [BitVec.toNat_sub]
  have := a.isLt
  have := b.isLt
  rcases h with h | h <;> constructor <;> omega

/-- The word at `x` survives the write of the return address at `sp - 8` when `x` lies wholly
below `sp - 8` or at or above `sp`. -/
theorem read64_ret_write {m : Memory} {sp x w : BitVec 64} (h8 : 8 ≤ sp.toNat)
    (hx : x.toNat + 8 ≤ 2 ^ 64) (h : x.toNat + 8 ≤ sp.toNat - 8 ∨ sp.toNat ≤ x.toNat) :
    (m.write64 (sp - 8) w).read64 x = m.read64 x := by
  have e : (sp - 8).toNat = sp.toNat - 8 := by
    rw [BitVec.toNat_sub]
    have := sp.isLt
    have e8 : (8 : BitVec 64).toNat = 8 := rfl
    rw [e8]
    omega
  apply read64_write64_apart
  apply apart_of hx (by rw [e]; have := sp.isLt; omega)
  rw [e]; omega

/-- A byte outside `[sp - 8, sp)` survives the write of the return address. -/
theorem byte_ret_write {m : Memory} {sp x w : BitVec 64} (h8 : 8 ≤ sp.toNat)
    (h : x.toNat + 1 ≤ sp.toNat - 8 ∨ sp.toNat ≤ x.toNat) :
    (m.write64 (sp - 8) w) x = m x := by
  apply mem_write_byte_outside
  intro i hi he
  have e : (sp - 8 + BitVec.ofNat 64 i).toNat = sp.toNat - 8 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := sp.isLt
    have e8 : (8 : BitVec 64).toNat = 8 := rfl
    rw [e8]
    omega
  have hx : x.toNat = sp.toNat - 8 + i := by rw [he, e]
  omega


/-! ## Part C: a model whose `erlang:get_module_info/1` returns

objF0's `module_info/0,1` call `erlang:get_module_info/1,2` through the `apply_mfa_packed` thunk
(relocations at 38 and 113). `modelLive` runs that call: at the thunk entry of an `applySym`
relocation, when the packed MFA (`rsi`) is `erlang:get_module_info/1` and `x_regs[0]` holds an
immediate, the runtime emits the call's `evBif` and returns to the call's next op (`popRet`: the
pushed return address, `rax := beamc_xret`), its result the atom `ok` written over the argument in
`x_regs[0]` (`runtimeLive`, `apply`'s x-return convention). Elsewhere it fail-stops at thunk
entries as `modelF0` does. -/

open BeamcProofs.Top
open BeamcProofs.Opt.FullPassSound (eraseRuntimeEvents)
open BeamcProofs.Top.F0.RunData (objF0 xretOffF0 objF0_xret)
open BeamcProofs.Top.LoadsImageWitness (landingReturn landingExit runtimeF0 linkF0 bootRetNat
  bootRetBV noLiterals exportBootF0 text_le_extern)

/-- The empty heap view: below every view. -/
def emptyView : HeapView := ⟨fun _ => none, fun _ => none⟩

theorem emptyView_le (h : HeapView) : emptyView.Le h :=
  ⟨fun _ _ e => by simp [emptyView] at e, fun _ _ e => by simp [emptyView] at e⟩

/-- `ctx.x_regs[0]` at `ctx` address `c`. -/
def x0Addr (c : BitVec 64) : BitVec 64 := c + BitVec.ofNat 64 (abiReal.ctxOff (.xReg 0))

def mfaMod (w : BitVec 64) : Nat := w.toNat % 65536
def mfaFun (w : BitVec 64) : Nat := w.toNat / 65536 % 65536
def mfaArity (w : BitVec 64) : Nat := w.toNat / 4294967296 % 65536

theorem unpackMfa_eq (w : BitVec 64) : unpackMfa w = some (mfaMod w, mfaFun w, mfaArity w) := rfl

/-- At the thunk entry of an `applySym` relocation of the object. -/
def AtApply (s : X86St) : Prop := ∃ off, s.pc = externPc off ∧ RelocAtX86 objF0.relocs off applySym

/-- The packed MFA names `erlang:get_module_info/1`. -/
def IsGmi (w : BitVec 64) : Prop :=
  objF0.atoms.getD (mfaMod w) "" = "erlang" ∧ objF0.atoms.getD (mfaFun w) "" = "get_module_info" ∧
    mfaArity w = 1

/-- The runtime runs the call. -/
def Live (s : X86St) : Prop :=
  AtApply s ∧ IsGmi (s.r 6) ∧ ∃ v, FullRepr emptyView (s.mem.read64 (x0Addr (s.r 15))) v

open Classical in
noncomputable def liveCall (s : X86St) : Option BifCall :=
  if h : Live s then some ⟨mfaMod (s.r 6), mfaFun (s.r 6), [h.2.2.choose]⟩ else none

/-- The word of the atom `ok` (atom 2), the BIF's result. -/
def okWord : BitVec 64 := BitVec.ofNat 64 (encodeAtom 2).toNat

/-- The return to the call's next op: pop the pushed return address, `rax := beamc_xret`, the
result `ok` written to `x_regs[0]` (`apply`'s x-return convention). -/
def popRet (s : X86St) : X86St :=
  { pc := (s.mem.read64 (s.r 4)).toNat,
    r := Function.update (Function.update s.r 4 (s.r 4 + 8)) 0 (BitVec.ofNat 64 xretOffF0),
    flags := s.flags, mem := s.mem.write64 (x0Addr (s.r 15)) okWord }

noncomputable def abiLive : EventABI X86St Unit where
  definingModule _ := 0
  bifAt := liveCall
  resumeBif s out t := (∃ v, out = .returned v) ∧ t = popRet s
  gcAt _ _ _ := False
  exitAt := landingExit
  returnAt := landingReturn
  otherEvent _ _ _ _ _ := False
  failStopAt s := (∃ off sym, s.pc = externPc off ∧ RelocAtX86 objF0.relocs off sym) ∧
    liveCall s = none

/-- The runtime: `runtimeF0`'s, a BIF returning the atom `ok`. -/
def runtimeLive : Runtime Unit :=
  { runtimeF0 with invokeBif := fun w _ => (.returned (.atom 2), w) }

noncomputable def modelLive : NativeModel X86St Unit :=
  ⟨abiLive, runtimeLive, linkF0, exportBootF0.boot⟩

/-! ### Facts about the object -/

/-- The object's relocations. -/
theorem objF0_relocs' : objF0.relocs =
    [{ offset := 38#u32, symbol := "beamrt_apply_mfa_packed_thunk", kind := .X86PcRel32, addend := (-4)#i64 },
     { offset := 60#u32, symbol := "beamrt_yield_thunk", kind := .X86PcRel32, addend := (-4)#i64 },
     { offset := 113#u32, symbol := "beamrt_apply_mfa_packed_thunk", kind := .X86PcRel32, addend := (-4)#i64 },
     { offset := 139#u32, symbol := "beamrt_yield_thunk", kind := .X86PcRel32, addend := (-4)#i64 }] := rfl

theorem reloc_sym_unique {off : Nat} {S T : String} (h1 : RelocAtX86 objF0.relocs off S)
    (h2 : RelocAtX86 objF0.relocs off T) : S = T := by
  obtain ⟨r1, m1, o1, s1, -, -⟩ := h1
  obtain ⟨r2, m2, o2, s2, -, -⟩ := h2
  rw [objF0_relocs'] at m1 m2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m1 m2
  subst s1 s2
  rcases m1 with rfl | rfl | rfl | rfl <;> rcases m2 with rfl | rfl | rfl | rfl <;>
    first | rfl | (simp at o1 o2; omega)

theorem externPc_inj {a b : Nat} (h : externPc a = externPc b) : a = b := by
  unfold externPc at h; omega

theorem atApply_callee {c : Callee} {off : Nat} {s : X86St} (live : AtApply s)
    (hpc : s.pc = externPc off) (hrel : RelocAtX86 objF0.relocs off (x86CalleeSym c)) :
    c = .thunk .applyMfaPacked := by
  obtain ⟨off', hpc', hrel'⟩ := live
  rw [hpc] at hpc'
  obtain rfl := externPc_inj hpc'
  exact x86CalleeSym_apply_inj c (reloc_sym_unique hrel hrel')

theorem gcWalk_rows {arch : Arch} {prog : Prog} {rows : Nat → Option (Nat × List FLoc)}
    {mem : Memory} {frames : List MachFrame} {a : Nat} (hw : GcWalk arch prog rows mem a frames)
    (fr : MachFrame) (hm : fr ∈ frames) :
    ∃ fs l, rows (prog.retAddr fr.func fr.retOp).toNat = some (fs, l) ∧
      ∃ l', prog.stackRoots fr.func fr.retOp = some l' ∧ l'.Perm l := by
  induction frames generalizing a with
  | nil => cases hm
  | cons f rest ih =>
    obtain ⟨-, -, fs, l, hr, hl, hw'⟩ := hw
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨fs, l, hr, hl⟩
    · exact ih hw' hm

/-- A stack-map root of the object is a CSR or a slot below `2^15`. -/
theorem objRows_roots {obj : Image} {pc fs : Nat} {l : List FLoc}
    (h : objRows Arch.x86 obj pc = some (fs, l)) :
    ∀ x ∈ l, (∃ r ∈ Arch.x86.csrs, x = .reg r) ∨ ∃ off, off < 2 ^ 15 ∧ x = .slot off := by
  unfold objRows at h
  obtain ⟨e, -, he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨-, rfl⟩ := Prod.mk.inj he
  intro x hx
  unfold stackMapRoots at hx
  obtain ⟨r, -, hr⟩ := List.mem_filterMap.mp hx
  unfold flocOf at hr
  split_ifs at hr with h0
  have hlt : r.reg_or_slot.val < 2 ^ 15 := by scalar_tac
  cases hk : r.loc_kind <;> rw [hk] at hr
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hr
    exact .inl ⟨y, List.mem_of_getElem? hy, rfl⟩
  · cases hr
    exact .inr ⟨_, by omega, rfl⟩
  · cases hr


/-! ### The runtime's step -/

theorem getD_eq_some {l : List String} {n : Nat} {x : String} (h : l.getD n "" = x) (ne : x ≠ "") :
    l[n]? = some x := by
  rw [List.getD_eq_getElem?_getD] at h
  cases e : l[n]? with
  | none => rw [e] at h; exact absurd h.symm ne
  | some y => rw [e] at h; exact congrArg some h

/-- `get_module_info/1` is no pure BIF: `runtimeLive` asks its oracle, which returns `ok`. -/
theorem bifStep_gmi {m f : Nat} (hm : objF0.atoms[m]? = some "erlang")
    (hf : objF0.atoms[f]? = some "get_module_info") (w : Unit) (cm : Nat) (v : FullVal) :
    runtimeLive.bifStep w cm m f [v] =
      (.returned (.atom 2), w,
        [(BifRequest.at runtimeLive.atoms cm m f [v]).event (.returned (.atom 2))]) := by
  have hp : pureBif runtimeLive.atomNames m f [v].length = none := by
    change pureBif objF0.atoms m f 1 = none
    unfold pureBif
    rw [hm, hf]
    decide
  unfold Runtime.bifStep
  rw [hp]
  rfl

theorem bifStep_callerMod {m f : Nat} (w : Unit) (a b : Nat) (v : FullVal) :
    runtimeLive.bifStep w a m f [v] = runtimeLive.bifStep w b m f [v] := by
  have hs : isCallerModSensitive runtimeLive.atoms m f [v].length = false := by
    simp [isCallerModSensitive]
  unfold Runtime.bifStep
  rw [BifRequest.at_agnostic hs a b]

theorem live_spec {s : X86St} {call : BifCall} (h : liveCall s = some call) :
    ∃ hl : Live s, call = ⟨mfaMod (s.r 6), mfaFun (s.r 6), [hl.2.2.choose]⟩ := by
  unfold liveCall at h
  split at h
  · rename_i hl
    exact ⟨hl, (Option.some.inj h).symm⟩
  · cases h

theorem gmi_names {w : BitVec 64} (h : IsGmi w) :
    objF0.atoms[mfaMod w]? = some "erlang" ∧ objF0.atoms[mfaFun w]? = some "get_module_info" :=
  ⟨getD_eq_some h.1 (by decide), getD_eq_some h.2.1 (by decide)⟩

/-! ### The successor of a call site -/

theorem words_ret_write {m : Memory} {sp w : BitVec 64} {a : Nat} (h8 : 8 ≤ sp.toNat)
    (ha : a + 8 ≤ 2 ^ 64) (h : a + 8 ≤ sp.toNat - 8 ∨ sp.toNat ≤ a) :
    Memory.words (m.write64 (sp - 8) w) a = Memory.words m a := by
  unfold Memory.words
  split_ifs with hal
  · have e : (BitVec.ofNat 64 a).toNat = a := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [read64_ret_write h8 (by rw [e]; exact ha) (by rw [e]; exact h)]
  · rfl

theorem wordsKeep_refl (h : HeapView) (ws : List (BitVec 64)) : WordsKeep h h ws ws :=
  ⟨le_refl _, fun _ w _ hw r => ⟨w, hw, r⟩⟩

/-- A word apart from a written word keeps its value. -/
theorem read64_far {m : Memory} {b x w : BitVec 64} (hx : x.toNat + 8 ≤ 2 ^ 64)
    (hb : b.toNat + 8 ≤ 2 ^ 64) (h : x.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ x.toNat) :
    (m.write64 b w).read64 x = m.read64 x :=
  read64_write64_apart _ _ _ _ (apart_of hx hb h)

theorem words_far {m : Memory} {b w : BitVec 64} {a : Nat} (ha : a + 8 ≤ 2 ^ 64)
    (hb : b.toNat + 8 ≤ 2 ^ 64) (h : a + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a) :
    Memory.words (m.write64 b w) a = Memory.words m a := by
  unfold Memory.words
  split_ifs with hal
  · have e : (BitVec.ofNat 64 a).toNat = a := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [read64_far (by rw [e]; exact ha) hb (by rw [e]; exact h)]
  · rfl

theorem byte_far {m : Memory} {b x w : BitVec 64} (hb : b.toNat + 8 ≤ 2 ^ 64)
    (h : x.toNat + 1 ≤ b.toNat ∨ b.toNat + 8 ≤ x.toNat) : (m.write64 b w) x = m x := by
  apply mem_write_byte_outside
  intro i hi he
  have e : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hx : x.toNat = b.toNat + i := by rw [he, e]
  omega

/-- **The returning thunk's clause** at one call site: what `ThunkReturnX86` asks of `modelLive`. -/
theorem live_thunk (prog : Prog) (tbl : AbiTable Unit)
    (hp : ProgOfImage Arch.x86 objF0 noLiterals bootRetBV prog tbl)
    (c : Callee) (off : Nat) (hrel : RelocAtX86 objF0.relocs off (x86CalleeSym c))
    (t : X86St) (ms1 : State Unit) (hpc : t.pc = externPc off)
    (running : ms1.outcome = .running) (hc : tbl.calleeAt prog ms1.func ms1.m.pc = some c)
    (csok : CallSiteOk Arch.x86 abiReal prog (tbl.row c) c ms1)
    (sep : Separated Arch.x86 abiReal ms1) (hctx : ms1.m.regs Arch.x86.ctxReg = ms1.proc.ctxAddr)
    (hlo : ms1.stackLo.toNat ≤ (ms1.m.regs Arch.x86.spReg).toNat)
    (hhi : (ms1.m.regs Arch.x86.spReg).toNat ≤ ms1.stackTop.toNat)
    (chain : (tbl.row c).collects = true →
      GcChain Arch.x86 prog (objRows Arch.x86 objF0) ms1.m.pc ms1 ∧ RootsInStack Arch.x86 prog ms1)
    (curIn : (tbl.row c).collects = true → CurRootsInStack Arch.x86 prog ms1.m.pc ms1)
    (enter : X86RtEnter prog (x86Scratch c) ms1 t) :
    (∀ out v, EventEdge (x86LTSR objF0.text objF0.relocs) abiLive runtimeLive
        (x86RedsBackend objF0.text) objF0.redsSites ⟨t, ms1.proc.world⟩ out v →
      X86RtReturn abiReal prog runtimeLive tbl c ms1 out v) ∧
    (∀ value, ¬ abiLive.returnAt t value) ∧
    (∀ out final, EventFinal abiLive ⟨t, ms1.proc.world⟩ out final →
      ∃ last, MachEv.Ends Arch.x86 abiReal prog tbl ms1 last final ∧
        eraseRuntimeEvents last = eraseRuntimeEvents out) ∧
    ((∃ out v, EventEdge (x86LTSR objF0.text objF0.relocs) abiLive runtimeLive
        (x86RedsBackend objF0.text) objF0.redsSites ⟨t, ms1.proc.world⟩ out v) ∨
      (∃ out final, EventFinal abiLive ⟨t, ms1.proc.world⟩ out final) ∨ abiLive.failStopAt t) := by
  have notLanding : t.pc ≠ bootRetNat := by
    rw [hpc]; unfold externPc bootRetNat; omega
  have noSite : objF0.redsSites t.pc = none := by
    rw [hpc]
    change (([(12, 1), (83, 1)] : List (Nat × Nat)).find? (fun s => s.1 == externPc off)).map (·.2)
      = none
    have h1 : ((12 : Nat) == externPc off) = false := by
      rw [beq_eq_false_iff_ne]; unfold externPc; omega
    have h2 : ((83 : Nat) == externPc off) = false := by
      rw [beq_eq_false_iff_ne]; unfold externPc; omega
    simp [List.find?, h1, h2]
  refine ⟨fun out v edge => ?_, fun _ h => notLanding h.1, fun out final ended => ?_, ?_⟩
  rotate_left
  · exfalso
    cases ended with
    | exited h => exact notLanding h.1
    | returned h => exact notLanding h.1
  · -- liveness: the runtime runs the call, else the instance fail-stops at the thunk entry
    by_cases hl : liveCall t = none
    · exact .inr (.inr ⟨⟨off, _, hpc, hrel⟩, hl⟩)
    · obtain ⟨call, hcall⟩ := Option.ne_none_iff_exists'.mp hl
      obtain ⟨live, rfl⟩ := live_spec hcall
      obtain ⟨hm, hf⟩ := gmi_names live.2.1
      exact .inl ⟨_, _, .bif (call := ⟨mfaMod (t.r 6), mfaFun (t.r 6), [live.2.2.choose]⟩)
        hcall (bifStep_gmi hm hf _ _ _) ⟨⟨_, rfl⟩, rfl⟩⟩
  -- the edges
  cases edge with
  | instruction _ step => exact absurd step (x86LTSR_stuck_extern text_le_extern off hpc)
  | reduction hcost _ =>
    change objF0.redsSites t.pc = _ at hcost
    rw [noSite] at hcost
    cases hcost
  | gc h => exact h.elim
  | observable _ h => exact h.elim
  | «bif» hbif hstep hres =>
  obtain ⟨live, rfl⟩ := live_spec hbif
  obtain ⟨hm, hf⟩ := gmi_names live.2.1
  have hcc : c = .thunk .applyMfaPacked := atApply_callee live.1 hpc hrel
  subst hcc
  obtain ⟨-, rfl⟩ := hres
  set v0 := live.2.2.choose with hv0
  have v0spec : FullRepr emptyView (t.mem.read64 (x0Addr (t.r 15))) v0 := live.2.2.choose_spec
  rw [bifStep_gmi hm hf] at hstep
  simp only [Prod.mk.injEq] at hstep
  obtain ⟨rfl, -, rfl⟩ := hstep
  have htbl := hp.table
  subst htbl
  -- the machine facts
  obtain ⟨hr4, hmem, hregs, -⟩ := enter
  have hsc : x86Scratch (.thunk .applyMfaPacked) = [] := rfl
  rw [hsc] at hregs
  have treg : ∀ r, r < 16 → r ≠ 4 → t.r r = ms1.m.regs r :=
    fun r h1 h2 => hregs r h1 h2 (List.not_mem_nil)
  set sp := ms1.m.regs 4 with hsp
  have hcsok1 : ms1.stackLo.toNat + 8 ≤ sp.toNat := csok.1
  have h8 : 8 ≤ sp.toNat := by omega
  have hspLt := sp.isLt
  have htop : sp.toNat ≤ ms1.stackTop.toNat := hhi
  have htopLt := ms1.stackTop.isLt
  have hctx' : ms1.m.regs 15 = ms1.proc.ctxAddr := hctx
  -- the `ctx` words lie apart from the pushed return address
  have ctxKeep : ∀ f, CtxReal abiReal f →
      t.mem.read64 (ms1.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f)) =
        ms1.m.mem.read64 (ms1.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f)) := by
    intro f hf
    obtain ⟨hw, -, hs⟩ := sep.2.2 f hf
    rw [hmem]
    apply read64_ret_write h8 hw
    rcases hs with hs | hs <;> omega
  -- the result's word `x_regs[0]`, apart from the stack, the young generation and the heap
  obtain ⟨hx0w, hx0y, hx0s⟩ := sep.2.2 (.xReg 0) (show 0 < 16 by decide)
  set x0A := ms1.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff (.xReg 0)) with hx0A
  have memPop : (popRet t).mem = t.mem.write64 x0A okWord := by
    change t.mem.write64 (t.r 15 + _) okWord = _
    rw [treg 15 (by decide) (by decide), hctx']
  have farKeep : ∀ x : BitVec 64, x.toNat + 8 ≤ 2 ^ 64 →
      (x.toNat + 8 ≤ x0A.toNat ∨ x0A.toNat + 8 ≤ x.toNat) →
      (popRet t).mem.read64 x = t.mem.read64 x := by
    intro x hx h
    rw [memPop]
    exact read64_far hx hx0w h
  -- the other `ctx` words the clause reads lie apart from `x_regs[0]`
  have ctxFar : ∀ f, CtxReal abiReal f → abiReal.ctxOff f + 8 ≤ abiReal.ctxOff (.xReg 0) →
      ctxWord abiReal ms1 f =
        (popRet t).mem.read64 (ms1.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f)) := by
    intro f hf ho
    obtain ⟨hw, -, -⟩ := sep.2.2 f hf
    rw [farKeep _ hw ?_, ctxKeep f hf]
    · rfl
    rw [hx0A]
    have hc := ms1.proc.ctxAddr.isLt
    have hlt : abiReal.ctxOff (.xReg 0) < 2 ^ 64 := by decide
    have hlt2 : abiReal.ctxOff f < 2 ^ 64 := by omega
    have e1 : (ms1.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat =
        (ms1.proc.ctxAddr.toNat + abiReal.ctxOff f) % 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2]
    have e2 : (ms1.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff (.xReg 0))).toNat =
        (ms1.proc.ctxAddr.toNat + abiReal.ctxOff (.xReg 0)) % 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    rw [e1] at hw ⊢
    rw [e2] at hx0w ⊢
    have ho' : abiReal.ctxOff (.xReg 0) = 104 := rfl
    rw [ho'] at ho hx0w ⊢
    omega
  -- the successor: the call's next op, the native registers and memory
  let m' : MState :=
    { pc := ms1.m.pc + 1, regs := (popRet t).r, flags := none, mem := (popRet t).mem,
      mulOverflow := none, xflags := none, env := prog.consts ms1.func }
  let s' : State Unit := { ms1 with m := m' }
  have reg' : ∀ r, r < 16 → r ≠ 4 → r ≠ 0 → s'.m.regs r = ms1.m.regs r := by
    intro r h1 h2 h3
    change Function.update (Function.update t.r 4 (t.r 4 + 8)) 0 (BitVec.ofNat 64 xretOffF0) r = _
    rw [Function.update_of_ne h3, Function.update_of_ne h2]
    exact treg r h1 h2
  have sp' : s'.m.regs 4 = sp := by
    change Function.update (Function.update t.r 4 (t.r 4 + 8)) 0 (BitVec.ofNat 64 xretOffF0) 4 = _
    rw [Function.update_of_ne (by decide), Function.update_self, hr4]
    simp
  have cwH : ctxWord abiReal s' .heapLimit = ctxWord abiReal ms1 .heapLimit :=
    (ctxFar .heapLimit trivial (by decide)).symm
  have cwS : ctxWord abiReal s' .stackLimit = ctxWord abiReal ms1 .stackLimit :=
    (ctxFar .stackLimit trivial (by decide)).symm
  have heap13 : s'.m.regs 13 = ms1.m.regs 13 := reg' 13 (by decide) (by decide) (by decide)
  -- the heap view is unchanged: the young generation lies apart from the stack
  have hv : heapView Arch.x86 prog s' = heapView Arch.x86 prog ms1 := by
    unfold heapView
    congr 1
    funext a
    change (if ms1.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ (s'.m.regs 13).toNat then
        Memory.words (popRet t).mem a else _) =
      (if ms1.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ (ms1.m.regs 13).toNat then
        Memory.words ms1.m.mem a else _)
    rw [heap13]
    split_ifs with hy
    · have h13 := (ms1.m.regs 13).isLt
      obtain ⟨hhl, hsep2, -⟩ := sep
      change (ms1.m.regs 13).toNat ≤ _ at hhl
      rw [memPop, words_far (by omega) hx0w (by rcases hx0y with h | h <;> omega), hmem]
      apply words_ret_write h8 (by omega)
      rcases hsep2 with hs | hs <;> omega
    · rfl
  -- the roots read the same words
  have readEq : ∀ l ∈ machRoots Arch.x86 abiReal prog ms1 (ms1.m.pc + 1) 0
      (osBodyWrites [.excClass, .excReason, .excTrace]), s'.read l = ms1.read l := by
    obtain ⟨⟨fs, l0, hrow, ⟨l', hl', hperm⟩, hwalk⟩, roots⟩ := chain rfl
    have regCase : ∀ r ∈ Arch.x86.csrs, s'.read (.reg r) = ms1.read (.reg r) := by
      intro r hr
      simp only [Arch.x86, List.mem_cons, List.not_mem_nil, or_false] at hr
      change s'.m.regs r = ms1.m.regs r
      rcases hr with rfl | rfl | rfl <;> exact reg' _ (by decide) (by decide) (by decide)
    intro l hl
    simp only [machRoots, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap,
      List.mem_range] at hl
    rcases hl with ((⟨x, hx, rfl⟩ | ⟨fr, hfr, x, hx, rfl⟩) | ⟨f, ⟨hf, hw⟩, rfl⟩) | ⟨i, ⟨hi, -⟩, rfl⟩
    · -- this function's row
      rw [hl'] at hx
      rcases objRows_roots hrow x (hperm.mem_iff.mp hx) with ⟨r, hr, rfl⟩ | ⟨o, ho, rfl⟩
      · exact regCase r hr
      · have hin := curIn rfl o (by rw [hl']; exact hx)
        change sp.toNat + o + 8 ≤ ms1.stackTop.toNat at hin
        have eo : (sp + BitVec.ofNat 64 o).toNat = sp.toNat + o := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        change (popRet t).mem.read64 (sp + BitVec.ofNat 64 o) =
          ms1.m.mem.read64 (sp + BitVec.ofNat 64 o)
        rw [farKeep (sp + BitVec.ofNat 64 o) (by rw [eo]; omega)
          (by rw [eo]; rcases hx0s with h | h <;> omega), hmem]
        apply read64_write64_apart
        unfold Apart8
        have e : (sp + BitVec.ofNat 64 o - (sp - 8)).toNat = o + 8 := by
          have : sp + BitVec.ofNat 64 o - (sp - 8) = BitVec.ofNat 64 (o + 8) := by
            apply BitVec.eq_of_toNat_eq
            have e8 : (8 : BitVec 64).toNat = 8 := rfl
            simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, e8]
            omega
          rw [this, BitVec.toNat_ofNat]
          omega
        rw [e]; omega
    · -- a caller's row
      obtain ⟨fs', l1, hrow1, l1', hl1', hperm1⟩ := gcWalk_rows hwalk fr hfr
      have hx' := hx
      rw [hl1'] at hx
      rcases objRows_roots hrow1 x (hperm1.mem_iff.mp hx) with ⟨r, hr, rfl⟩ | ⟨o, ho, rfl⟩
      · exact regCase r hr
      · obtain ⟨hlo', hhi'⟩ := roots fr hfr o hx'
        change sp.toNat ≤ fr.sp.toNat + 8 + o at hlo'
        change fr.sp.toNat + 8 + o + 8 ≤ ms1.stackTop.toNat at hhi'
        change (popRet t).mem.read64 (fr.sp + BitVec.ofNat 64 8 + BitVec.ofNat 64 o) =
          ms1.m.mem.read64 (fr.sp + BitVec.ofNat 64 8 + BitVec.ofNat 64 o)
        have e : (fr.sp + BitVec.ofNat 64 8 + BitVec.ofNat 64 o).toNat = fr.sp.toNat + 8 + o := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        rw [farKeep (fr.sp + BitVec.ofNat 64 8 + BitVec.ofNat 64 o) (by rw [e]; omega)
          (by rw [e]; rcases hx0s with h | h <;> omega), hmem]
        apply read64_ret_write h8 (by rw [e]; omega) (by rw [e]; omega)
    · -- the `ctx` exception roots are written by the row
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp [osBodyWrites] at hw
    · simp at hi
  have regsRel : RegsRelX86 s'.m (popRet t) :=
    { tracked := fun _ _ => rfl
      cmp := fun _ _ h => by simp [s', m'] at h
      mem := rfl
      overflow := fun _ h => by simp [s', m'] at h
      xflags := fun _ h => by simp [s', m'] at h }
  have pcRet : (popRet t).pc = opAddrOf prog s'.func s'.m.pc := by
    change (t.mem.read64 (t.r 4)).toNat = (prog.retAddr ms1.func (ms1.m.pc + 1)).toNat
    rw [hmem, hr4, Memory.read64_write64_same]
  refine ⟨[(BifRequest.at runtimeLive.atoms 0 (mfaMod (t.r 6)) (mfaFun (t.r 6)) [v0]).event
    (.returned (.atom 2))], s', ?_, rfl, Subsingleton.elim _ _, pcRet, regsRel⟩
  have frameRule : ∀ f, CtxReal abiReal f → osBodyWrites [.excClass, .excReason, .excTrace] f = false →
      ctxWord abiReal s' f = ctxWord abiReal ms1 f := by
    intro f _ hw
    cases f with
    | stackLimit => exact cwS
    | xReg i => simp [osBodyWrites] at hw
    | _ => simp [osBodyWrites] at hw
  -- `RowSat` under `ApplyMfaPacked`'s row
  refine ⟨⟨rfl, rfl, rfl, rfl, sp'⟩, running, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    reg' 15 (by decide) (by decide) (by decide), fun _ h => absurd h (List.not_mem_nil),
    fun f hf hw => .inl (frameRule f hf hw), ?_, ?_, ?_⟩
  · -- the stack
    intro _ a hin _
    refine .inr (.inl ?_)
    obtain ⟨hin1, hin2⟩ := hin
    change sp.toNat ≤ a at hin1
    have e : (BitVec.ofNat 64 a).toNat = a := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    change (popRet t).mem.read64 _ = _
    rw [farKeep (BitVec.ofNat 64 a) (by rw [e]; omega)
      (by rw [e]; rcases hx0s with h | h <;> omega), hmem]
    exact read64_ret_write h8 (by rw [e]; omega) (by rw [e]; omega)
  · -- a collection that moves nothing
    refine ⟨⟨fun l hl v r => ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · change FullRepr (heapView Arch.x86 prog s') (s'.read l) v
      rw [hv, readEq l hl]; exact r
    · change WordsKeep (heapView Arch.x86 prog ms1) (heapView Arch.x86 prog s') _ _
      rw [hv]; exact wordsKeep_refl _ _
    · change WordsKeep (heapView Arch.x86 prog ms1) (heapView Arch.x86 prog s') _ _
      rw [hv]; exact wordsKeep_refl _ _
    · change WordsKeep (heapView Arch.x86 prog ms1) (heapView Arch.x86 prog s') _ _
      rw [hv]; exact wordsKeep_refl _ _
    · change WordsKeep (heapView Arch.x86 prog ms1) (heapView Arch.x86 prog s') _ _
      rw [hv]; exact wordsKeep_refl _ _
    · change WordsKeep (heapView Arch.x86 prog ms1) (heapView Arch.x86 prog s')
        (ms1.proc.xExtra.take (0 - 16)) ms1.proc.xExtra
      exact ⟨by simp, fun _ _ _ h => by simp at h⟩
    · intro r hr _
      simp only [Arch.x86, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact reg' _ (by decide) (by decide) (by decide)
  · -- `get_module_info/1` runs, returns `ok` into `x_regs[0]` (overwritten), `rax := xret`
    have hx0 : ctxWord abiReal ms1 (.xReg 0) = t.mem.read64 (x0Addr (t.r 15)) := by
      unfold x0Addr
      rw [treg 15 (by decide) (by decide), hctx']
      exact (ctxKeep (.xReg 0) (show 0 < 16 by decide)).symm
    have hrepr : FullRepr (heapView Arch.x86 prog ms1) (ctxWord abiReal ms1 (.xReg 0)) v0 := by
      rw [hx0]; exact v0spec.mono (emptyView_le _)
    have hxret : prog.xret = BitVec.ofNat 64 xretOffF0 := by
      have := hp.xret
      rw [objF0_xret] at this
      simp only [Option.map_some, Option.some.injEq] at this
      exact this.symm
    have hgmi := live.2.1
    refine ⟨ms1.proc.world, ⟨mfaMod (t.r 6), mfaFun (t.r 6), 1, ?_, by decide, ?_⟩, ?_, rfl, ?_, ?_, ?_⟩
    · change unpackMfa (ms1.m.regs 6) = _
      rw [← treg 6 (by decide) (by decide), unpackMfa_eq, hgmi.2.2]
    · rw [if_pos (by rw [hp.atomName, hp.atomName, hgmi.1, hgmi.2.1]; decide)]
      refine ⟨[v0], .returned (.atom 2), ?_, ?_, ?_⟩
      · exact List.Forall₂.cons hrepr List.Forall₂.nil
      · exact (bifStep_callerMod _ _ 0 _).trans (bifStep_gmi hm hf _ _ _)
      · refine ⟨?_, ?_⟩
        · show (popRet t).r 0 = prog.xret
          simp [popRet, hxret]
        · rw [hv]
          change FullRepr _ ((popRet t).mem.read64 x0A) _
          rw [memPop, Memory.read64_write64_same]
          exact fullRepr_atom (by decide)
    · refine ⟨[], none, ⟨rfl, rfl, Subsingleton.elim _ _⟩, ?_, le_refl _, ?_⟩
      · change List.Forall₂ _ (ms1.proc.mailbox.drop ms1.proc.mailbox.length) []
        rw [List.drop_length]; exact List.Forall₂.nil
      · change ms1.proc.pendingExit = _
        cases ms1.proc.pendingExit <;> rfl
    · intro hs
      obtain ⟨hs1, hs2, hs3⟩ := hs
      refine ⟨?_, ?_, ?_⟩
      · change (s'.m.regs 13).toNat ≤ (ctxWord abiReal s' .heapLimit).toNat
        rw [heap13, cwH]; exact hs1
      · change _ ∨ (ctxWord abiReal s' .heapLimit).toNat ≤ _
        rw [cwH]; exact hs2
      · intro f hf
        obtain ⟨a1, a2, a3⟩ := hs3 f hf
        refine ⟨a1, ?_, a3⟩
        change _ ∨ (ctxWord abiReal s' .heapLimit).toNat ≤ _
        rw [cwH]; exact a2
    · rintro ⟨hin, hsep⟩
      refine ⟨fun a x hx => ?_, fun a ha => ?_⟩
      · obtain ⟨w1, -, w3, w4⟩ := hsep a (by rw [hx]; rfl)
        change Memory.words (popRet t).mem a = some x
        rw [memPop, words_far w1 hx0w (by have h := w4 (.xReg 0) (show 0 < 16 by decide); rw [← hx0A] at h; omega),
          hmem, words_ret_write h8 w1 (by rcases w3 with w3 | w3 <;> omega)]
        exact hin a x hx
      · obtain ⟨w1, w2, w3, w4⟩ := hsep a ha
        refine ⟨w1, ?_, w3, w4⟩
        change _ ∨ (ctxWord abiReal s' .heapLimit).toNat ≤ a
        rw [cwH]; exact w2
    · rintro ⟨hin, hsep⟩
      have ra : ∀ a len, RangeApart abiReal ms1 a len → RangeApart abiReal s' a len := by
        rintro a len ⟨r1, r2, r3, r4⟩
        refine ⟨r1, ?_, r3, r4⟩
        change _ ∨ (ctxWord abiReal s' .heapLimit).toNat ≤ a
        rw [cwH]; exact r2
      have wd : ∀ rc bs, ms1.proc.bins rc = some bs →
          Memory.words s'.m.mem (rc + 32) = Memory.words ms1.m.mem (rc + 32) := by
        intro rc bs hb
        obtain ⟨⟨q1, -, q3, q4⟩, -⟩ := hsep rc bs hb
        change Memory.words (popRet t).mem _ = _
        rw [memPop, words_far (by omega) hx0w
          (by have h := q4 (.xReg 0) (show 0 < 16 by decide); rw [← hx0A] at h; omega), hmem]
        exact words_ret_write h8 (by omega) (by rcases q3 with q3 | q3 <;> omega)
      refine ⟨fun rc bs hb => ?_, fun rc bs hb => ?_⟩
      · obtain ⟨d, hd, hbytes⟩ := hin rc bs hb
        refine ⟨d, by rw [wd rc bs hb]; exact hd, fun i hi => ?_⟩
        obtain ⟨-, hpay⟩ := hsep rc bs hb
        obtain ⟨p1, -, p3, p4⟩ := hpay d hd
        change (popRet t).mem _ = _
        have e : (BitVec.ofNat 64 (d.toNat + i)).toNat = d.toNat + i := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        rw [memPop, byte_far hx0w
          (by rw [e]; have h := p4 (.xReg 0) (show 0 < 16 by decide); rw [← hx0A] at h; omega), hmem]
        rw [byte_ret_write h8 (by rw [e]; rcases p3 with p3 | p3 <;> omega)]
        exact hbytes i hi
      · obtain ⟨h1, h2⟩ := hsep rc bs hb
        refine ⟨ra _ _ h1, fun d hd => ra _ _ (h2 d (by rw [← wd rc bs hb]; exact hd))⟩


/-! ## The witness -/

/-- **`THUNK-RETURN` on a model whose runtime returns** (R10, `THUNK-RETURN-NONDEGENERATE`): every
program the object describes, every call site the clause admits. At an `applySym` thunk entry
with `erlang:get_module_info/1` packed in `rsi` and an immediate in `x_regs[0]`, the edge clause
runs: the native return, `ok` over the argument in `x_regs[0]`, is a `RowSat` successor of the call
under `ApplyMfaPacked`'s row. -/
theorem thunkReturn_live :
    General.ThunkReturnAllX86 (obj := objF0) modelLive bootRetBV noLiterals := by
  intro prog tbl hp c off hrel t ms1 hpc running hc csok sep hctx hlo hhi _guard _inmem chain enter
  exact live_thunk prog tbl hp c off hrel t ms1 hpc running hc csok sep hctx hlo hhi
    (fun h => ⟨(chain h).1, (chain h).2.1⟩) (fun h => (chain h).2.2) enter

/-- The packed MFA of `erlang:get_module_info/1` (`m | f << 16 | arity << 32`, atoms 25 and 34). -/
def gmiKey : BitVec 64 := BitVec.ofNat 64 (25 + 34 * 65536 + 4294967296)

/-- A native state at the thunk entry of the relocation at 38 (`module_info/0`'s call), the key
in `rsi`, `ctx` at `ctxBase`, every aligned word `nil`. -/
noncomputable def liveState : X86St :=
  { pc := externPc 38,
    r := fun i => if i = 6 then gmiKey
      else if i = 15 then BitVec.ofNat 64 BeamcProofs.Top.LoadsImageWitness.ctxBase else 0,
    flags := ⟨none, none, none, none, none⟩,
    mem := BeamcProofs.Top.LoadsImageWitness.wordMem (fun _ => BitVec.ofNat 64 termNil.toNat) }

set_option maxHeartbeats 2000000 in
theorem liveState_live : Live liveState := by
  refine ⟨⟨38, rfl, ?_⟩, ?_, ⟨.nil, ?_⟩⟩
  · refine ⟨⟨38#u32, "beamrt_apply_mfa_packed_thunk", .X86PcRel32, (-4)#i64⟩, ?_, rfl, rfl, rfl, rfl⟩
    rw [objF0_relocs']; simp
  · have h6 : liveState.r 6 = gmiKey := rfl
    rw [h6]
    have hm : mfaMod gmiKey = 25 := by unfold mfaMod gmiKey; simp
    have hf : mfaFun gmiKey = 34 := by unfold mfaFun gmiKey; simp
    have ha : mfaArity gmiKey = 1 := by unfold mfaArity gmiKey; simp
    rw [IsGmi, hm, hf, ha]
    exact ⟨rfl, rfl, rfl⟩
  · have al : (x0Addr (liveState.r 15)).toNat % 8 = 0 := by
      simp [x0Addr, liveState, BeamcProofs.Top.LoadsImageWitness.ctxBase, abiReal]
    have hmem : liveState.mem =
        BeamcProofs.Top.LoadsImageWitness.wordMem (fun _ => BitVec.ofNat 64 termNil.toNat) := rfl
    rw [hmem, BeamcProofs.Top.LoadsImageWitness.read64_wordMem _ _ al]
    exact fullRepr_nil

/-- **The runtime returns** (non-degeneracy): at the thunk entry of objF0's `module_info/0`
call, `modelLive` has a native edge (the `get_module_info/1` call and its return to the call's
next op), the return overwrites `x_regs[0]` with a word other than the argument's, and the
instance does not fail-stop there. With `thunkReturn_live`, every MachEv call state that state
enters from has a `RowSat` successor that edge represents. -/
theorem live_returns :
    ∃ out, EventEdge (x86LTSR objF0.text objF0.relocs) abiLive runtimeLive
        (x86RedsBackend objF0.text) objF0.redsSites ⟨liveState, ()⟩ out ⟨popRet liveState, ()⟩ ∧
      (popRet liveState).mem.read64 (x0Addr (liveState.r 15)) ≠
        liveState.mem.read64 (x0Addr (liveState.r 15)) ∧
      ¬ abiLive.failStopAt liveState := by
  have hl := liveState_live
  have hcall : liveCall liveState =
      some ⟨mfaMod (liveState.r 6), mfaFun (liveState.r 6), [hl.2.2.choose]⟩ := by
    unfold liveCall; rw [dif_pos hl]
  obtain ⟨hm, hf⟩ := gmi_names hl.2.1
  refine ⟨_, .bif hcall (bifStep_gmi hm hf _ _ _) ⟨⟨_, rfl⟩, rfl⟩, ?_, fun h => ?_⟩
  · have al : (x0Addr (liveState.r 15)).toNat % 8 = 0 := by
      simp [x0Addr, liveState, BeamcProofs.Top.LoadsImageWitness.ctxBase, abiReal]
    have hmem : liveState.mem =
        BeamcProofs.Top.LoadsImageWitness.wordMem (fun _ => BitVec.ofNat 64 termNil.toNat) := rfl
    change (liveState.mem.write64 (x0Addr (liveState.r 15)) okWord).read64 _ ≠ _
    rw [Memory.read64_write64_same, hmem, BeamcProofs.Top.LoadsImageWitness.read64_wordMem _ _ al]
    decide
  · have h2 : liveCall liveState = none := h.2
    rw [hcall] at h2
    cases h2

end BeamcProofs.Top.ThunkReturnLive
