import BeamcProofs.Top.LoadsImageWitness
import BeamcProofs.Sim.MachToIsa.VerifyRtX86
import BeamcProofs.Lift.AtomCollect
import BeamcProofs.Top.F0.NestedResult

/-!
# THUNK-RETURN with a runtime call that returns (G4-try, `THUNK-RETURN-NONDEGENERATE`)

The R10 witness that `THUNK-RETURN`'s edge clause is satisfiable by a runtime that returns
(B on the fail-stop witness `LoadsImageWitness.thunkReturn_f0`, lead 12-13 21:34):

* Part A: the linker symbol of `ApplyMfaPacked`'s thunk names no other runtime callee
  (`x86CalleeSym_apply_inj`), so a relocation to `beamrt_apply_mfa_packed_thunk` fixes the callee,
  hence its `abiTable` row.
* Part B: the return address `call` pushes at `SP - 8` leaves every word apart from it.
* Part C: `liveAbi`, a model of any object `LiveObj` describes under a runtime `LiveRt` describes, and
  `modelLive`, objF0's (`Top/R10/CutObjectLive.lean` has the `--cut-switch` object's),
  where `erlang:get_module_info/1` through the
  `apply_mfa_packed` thunk returns (`popRet`: to the word at `rsp`, the address the call pushed when
  a call led there; objF0's chosen `liveState` holds `nil` there; `rax := beamc_xret`), and
  `live_thunk`: each such native return is a `RowSat` successor of the MachEv call under
  `ApplyMfaPacked`'s row (pc at the call's next op, registers and memory related, the heap view,
  roots, `ctx`, stack, off-heap words and binaries unchanged).
* `thunkReturn_live`: `ThunkReturnAllX86` on `modelLive`; `live_returns`: a concrete thunk-entry
  state with that edge and no fail-stop (`progOfImage_f0` makes the quantifier non-empty).

What it exercises (the 12-13 fixes, each needed by the proof): `Separated` at the call (the ctx
words apart from the stack), `liveX = 0` with `Relocated` skipping the row's written ctx fields
(the BIF's result, a list pointer, overwrites `x_regs[0]`, which held the argument), `RootsInStack` and
`CurRootsInStack` (no root slot on `SP - 8` or on `x_regs[0]`), `InMem` (off-heap words and
binaries), objF0's `xret` (`rax := beamc_xret`) and `funcs` (`progOfImage_f0`); and the raised
branch (P0#3): on the argument `0` the BIF raises `error:badarg` over an earlier exception
(`live_raises`), writing the class and reason words, which `Relocated` skips as the row's written
exception roots.

The Yield row (lead 12-14 00:13): at a `beamrt_yield_thunk` entry (objF0's relocations 60 and
139) `modelLive` suspends the process and resumes it at the call's next op (`yieldRet`, a native
collection safepoint `[evGcSafepoint 0]`, erased like the row's `[evYield]`); `live_yield` shows
it a `RowSat` successor under `CallRt Yield`'s row (`x86CalleeSym_yield_inj` fixes the callee),
`live_yields` a concrete entry that resumes at `64` and does not fail-stop.

**The joint witness** `loadsImage_live`: `modelLive` satisfies every field of
`LoadsImageX86 objF0` at once (coherent, interned, booting, marks, loads, bifTable,
thunkReturn); `loadsImage_live_nondegenerate` bundles it with the return, the raise and the yield.
Not exercised: the Raise and grow rows (objF0 has no such call site).
-/

namespace BeamcProofs.Top.ThunkReturnLive

variable {dataAddr : String → Option (BitVec 64)}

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
set_option maxHeartbeats 3000000 in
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
set_option maxHeartbeats 3000000 in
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
set_option maxHeartbeats 3000000 in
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
set_option maxHeartbeats 3000000 in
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

/-- The symbol of the scheduler-yield thunk (`NativeThunk::Yield`). -/
def yieldSym : String := "beamrt_yield_thunk"

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- No native thunk kind's symbol is `yieldSym`. -/
theorem thunk_not_yield (k : ThunkKind)
    (h : abi_names.native_thunk.thunk_symbol (thunkIdOf k) = ok (some yieldSym)) : False := by
  cases k <;>
  (unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol
     thunkIdOf at h
   rw [thunk_first_func_id] at h
   simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
     UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
     alloc.string.String.Insts.CoreConvertFromShared0Str.from, yieldSym, strText_toStr] at h)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- Only `Yield`'s id names `yieldSym`. -/
theorem nt_of_yieldSym (nt : abi_names.native_thunk.NativeThunk) {g : Std.U32}
    (h1 : abi_names.native_thunk.NativeThunk.func_id nt = ok g)
    (h2 : abi_names.native_thunk.thunk_symbol g = ok (some yieldSym)) :
    nt = .Yield := by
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
       alloc.string.String.Insts.CoreConvertFromShared0Str.from, yieldSym, strText_toStr] at h2)

theorem symOfId_zero_ne_yield : symOfId 0#u32 ≠ yieldSym := by
  intro h
  have := thunk_symbol_of_symOfId h (by decide)
  rw [thunk_symbol_zero] at this
  exact absurd (Result.ok_injective this) (by simp)

/-- **The callee of a relocation to `yieldSym` is `CallRt Yield`.** -/
theorem x86CalleeSym_yield_inj (c : Callee) (h : x86CalleeSym c = yieldSym) :
    c = .rt .Yield := by
  cases c with
  | thunk k => exact (thunk_not_yield k (thunk_symbol_of_symOfId h (by decide))).elim
  | rt s =>
    change symOfId (rtIdOf s) = yieldSym at h
    by_cases hex : ∃ nt g, abi_names.native_thunk.NativeThunk.from_rt s = ok nt ∧
        abi_names.native_thunk.NativeThunk.func_id nt = ok g
    · obtain ⟨nt, g, h1, h2⟩ := hex
      rw [rtIdOf_eq h1 h2] at h
      have := nt_of_yieldSym nt h2 (thunk_symbol_of_symOfId h (by decide))
      subst this
      cases s <;> first | rfl | (simp [abi_names.native_thunk.NativeThunk.from_rt] at h1)
    · exfalso
      have : rtIdOf s = 0#u32 := by
        unfold rtIdOf
        rw [dite_cond_eq_false (eq_false hex)]
      rw [this] at h
      exact symOfId_zero_ne_yield h
  | grow =>
    exfalso
    change symOfId growId = yieldSym at h
    by_cases hex : ∃ g, abi_names.native_thunk.NativeThunk.func_id .GrowStack = ok g
    · have e : growId = hex.choose := by
        unfold growId
        rw [dite_cond_eq_true (eq_true hex)]
      rw [e] at h
      have := nt_of_yieldSym _ hex.choose_spec (thunk_symbol_of_symOfId h (by decide))
      cases this
    · have : growId = 0#u32 := by
        unfold growId
        rw [dite_cond_eq_false (eq_false hex)]
      rw [this] at h
      exact symOfId_zero_ne_yield h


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


theorem byte_far {m : Memory} {b x w : BitVec 64} (hb : b.toNat + 8 ≤ 2 ^ 64)
    (h : x.toNat + 1 ≤ b.toNat ∨ b.toNat + 8 ≤ x.toNat) : (m.write64 b w) x = m x := by
  apply mem_write_byte_outside
  intro i hi he
  have e : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hx : x.toNat = b.toNat + i := by rw [he, e]
  omega

/-! ### Words laid out at the heap top -/

/-- Write the words `ws` at consecutive 8-byte addresses from `a`. -/
def writeWords : Memory → BitVec 64 → List UInt64 → Memory
  | m, _, [] => m
  | m, a, w :: ws => writeWords (m.write64 a (BitVec.ofNat 64 w.toNat)) (a + 8) ws

/-- A word apart from the written block `[a, a + 8 n)` keeps its value. -/
theorem writeWords_read {x : BitVec 64} (hx : x.toNat + 8 ≤ 2 ^ 64) :
    ∀ (ws : List UInt64) (m : Memory) (a : BitVec 64), a.toNat + 8 * ws.length < 2 ^ 64 →
      (x.toNat + 8 ≤ a.toNat ∨ a.toNat + 8 * ws.length ≤ x.toNat) →
      (writeWords m a ws).read64 x = m.read64 x
  | [], _, _, _, _ => rfl
  | w :: ws, m, a, hb, h => by
    simp only [List.length_cons] at hb h
    have ea : (a + 8).toNat = a.toNat + 8 := by
      rw [BitVec.toNat_add]; have : (8 : BitVec 64).toNat = 8 := rfl; rw [this]; omega
    unfold writeWords
    rw [writeWords_read hx ws _ (a + 8) (by rw [ea]; omega) (by rw [ea]; omega)]
    exact read64_write64_apart _ _ _ _ (apart_of hx (by omega) (by omega))

theorem writeWords_byte {x : BitVec 64} :
    ∀ (ws : List UInt64) (m : Memory) (a : BitVec 64), a.toNat + 8 * ws.length < 2 ^ 64 →
      (x.toNat + 1 ≤ a.toNat ∨ a.toNat + 8 * ws.length ≤ x.toNat) →
      (writeWords m a ws) x = m x
  | [], _, _, _, _ => rfl
  | w :: ws, m, a, hb, h => by
    simp only [List.length_cons] at hb h
    have ea : (a + 8).toNat = a.toNat + 8 := by
      rw [BitVec.toNat_add]; have : (8 : BitVec 64).toNat = 8 := rfl; rw [this]; omega
    unfold writeWords
    rw [writeWords_byte ws _ (a + 8) (by rw [ea]; omega) (by rw [ea]; omega)]
    exact byte_far (by omega) (by omega)

/-- The written block holds the words. -/
theorem writeWords_wordsAt :
    ∀ (ws : List UInt64) (m : Memory) (a : BitVec 64), a.toNat % 8 = 0 →
      a.toNat + 8 * ws.length < 2 ^ 64 → WordsAt (Memory.words (writeWords m a ws)) a.toNat ws
  | [], _, _, _, _ => trivial
  | w :: ws, m, a, al, hb => by
    simp only [List.length_cons] at hb
    have ea : (a + 8).toNat = a.toNat + 8 := by
      rw [BitVec.toNat_add]; have : (8 : BitVec 64).toNat = 8 := rfl; rw [this]; omega
    refine ⟨?_, ?_⟩
    · unfold writeWords
      unfold Memory.words
      rw [if_pos ⟨al, by omega⟩, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        writeWords_read (by omega) ws _ (a + 8) (by rw [ea]; omega) (by rw [ea]; omega),
        Memory.read64_write64_same]
      simp
    · have := writeWords_wordsAt ws (m.write64 a (BitVec.ofNat 64 w.toNat)) (a + 8)
        (by rw [ea]; omega) (by rw [ea]; omega)
      rw [ea] at this
      exact this

/-! ## Part C: a model whose `erlang:get_module_info/1` returns

objF0's `module_info/0,1` call `erlang:get_module_info/1,2` through the `apply_mfa_packed` thunk
(relocations at 38 and 113). `modelLive` runs that call: at the thunk entry of an `applySym`
relocation, when the packed MFA (`rsi`) is `erlang:get_module_info/1` and `x_regs[0]` holds an
immediate, the runtime emits the call's `evBif` and returns to the call's next op (`popRet`: the
pushed return address), its result `[{ok, <<"x">>}]` (`NestedResult.gmiResult`, the shape of beamrt's
result: a binary inside a tuple inside a list) laid out in 8 words at the heap top `r13`, which
moves past them, the list pointer written over the argument in `x_regs[0]`, with
`rax := beamc_xret` (`apply`'s x-return convention); `HeapRoom`: the young block has room below
`heap_limit` (else beamrt's `alloc_words` puts the words into an overflow fragment and lowers `heap_limit` to the heap top, `process.rs:1186-1197`, a case this model fail-stops on), or on the argument `0` the exception
`error:badarg` written to the class and reason words with `rax := 0` (`runtimeLive`, `gmiOut`).
Elsewhere it fail-stops at thunk entries as `modelF0` does. -/

open BeamcProofs.Top
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.Top.F0.RunData (objF0 xretOffF0 objF0_xret)
open BeamcProofs.Top.LoadsImageWitness (landingReturn landingExit runtimeF0 linkF0 bootRetNat
  bootRetBV noLiterals exportBootF0 text_le_extern bootRetBV_toNat text_below_landing
  returnLanding_ofF0 linkF0_bifTable noFuns)

/-- The empty heap view: below every view. -/
def emptyView : HeapView := ⟨fun _ => none, fun _ => none, noLiterals⟩

theorem emptyView_le (h : HeapView) (c : h.consts = noLiterals) : emptyView.Le h :=
  ⟨fun _ _ e => by simp [emptyView] at e, fun _ _ e => by simp [emptyView] at e, c⟩

/-- `ctx.x_regs[0]` at `ctx` address `c`. -/
def x0Addr (c : BitVec 64) : BitVec 64 := c + BitVec.ofNat 64 (abiReal.ctxOff (.xReg 0))

def mfaMod (w : BitVec 64) : Nat := w.toNat % 65536
def mfaFun (w : BitVec 64) : Nat := w.toNat / 65536 % 65536
def mfaArity (w : BitVec 64) : Nat := w.toNat / 4294967296 % 65536

theorem unpackMfa_eq (w : BitVec 64) : unpackMfa w = some (mfaMod w, mfaFun w, mfaArity w) := rfl

/-- At the thunk entry of an `applySym` relocation of the object. -/
def AtApply (obj : Image) (s : X86St) : Prop := ∃ off, s.pc = externPc off ∧ RelocAtX86 obj.relocs off applySym

/-- The packed MFA names `erlang:get_module_info/1`. -/
def IsGmi (obj : Image) (w : BitVec 64) : Prop :=
  obj.atoms.getD (mfaMod w) "" = "erlang" ∧ obj.atoms.getD (mfaFun w) "" = "get_module_info" ∧
    mfaArity w = 1

/-- The heap top (`r13`) is aligned and the young block has room for the result's 8 words below
`ctx.heap_limit`. Otherwise beamrt's `alloc_words` (`process.rs:1186-1197`; a BIF body never
collects) puts the result into an overflow fragment off the young heap and lowers `heap_limit` to the
heap top; this model fail-stops there (`ABI-ROWS-NONDEGENERATE`). -/
def HeapRoom (s : X86St) : Prop :=
  (s.r 13).toNat % 8 = 0 ∧
    (s.r 13).toNat + 64 ≤ (s.mem.read64 (s.r 15 + BitVec.ofNat 64 (abiReal.ctxOff .heapLimit))).toNat

/-- The runtime runs the call. -/
def Live (obj : Image) (s : X86St) : Prop :=
  AtApply obj s ∧ IsGmi obj (s.r 6) ∧ ∃ v, FullRepr emptyView (s.mem.read64 (x0Addr (s.r 15))) v ∧
    HeapRoom s

open Classical in
noncomputable def liveCall (obj : Image) (s : X86St) : Option BifCall :=
  if h : Live obj s then some ⟨mfaMod (s.r 6), mfaFun (s.r 6), [h.2.2.choose]⟩ else none

/-- The word of the atom `ok` (atom 2), the BIF's result. -/
def okWord : BitVec 64 := BitVec.ofNat 64 (encodeAtom 2).toNat

/-- The word of the atom `badarg` (atom 5), the raised exception's reason. -/
def badargWord : BitVec 64 := BitVec.ofNat 64 (encodeAtom 5).toNat

/-- `error:badarg`. -/
def badargExc : Exception := ⟨.error, .atom 5, .nil⟩

/-- The BIF's outcome: `error:badarg` on `0`, else `[{ok, <<"x">>}]`, the shape of beamrt's
`get_module_info/1` result (a binary inside a tuple inside a list, `bif.rs:3316-3345`). -/
def gmiOut : FullVal → BifOutcome
  | .int 0 => .raised badargExc
  | _ => .returned F0.NestedResult.gmiResult

theorem gmiOut_cases (v : FullVal) :
    gmiOut v = .returned F0.NestedResult.gmiResult ∨ gmiOut v = .raised badargExc := by
  unfold gmiOut; split <;> simp

/-- The `ctx` words a return writes: the result's list pointer `H + 49` in `x_regs[0]` (`apply`'s
x-return convention; `H` the heap top the result is laid out at), or the exception's class and
reason. -/
def writtenFields (H : BitVec 64) : BifOutcome → List (CtxField × BitVec 64)
  | .returned _ => [(.xReg 0, BitVec.ofNat 64 (H.toNat + 49))]
  | .raised _ => [(.excClass, BitVec.ofNat 64 2), (.excReason, badargWord)]

/-- The memory after the runtime lays out a returned result at the heap top. -/
def allocMem (s : X86St) : BifOutcome → Memory
  | .returned _ => writeWords s.mem (s.r 13) (F0.NestedResult.gmiCells (s.r 13).toNat)
  | .raised _ => s.mem

/-- The heap top after the return: past the result's 8 words. -/
def heapAfter (s : X86St) : BifOutcome → BitVec 64
  | .returned _ => s.r 13 + 64
  | .raised _ => s.r 13

/-- `rax` after the return: `beamc_xret` (at offset `xr` of the object's code) for a value, `0`
for an exception (`apply`'s row). -/
def retWord (xr : Nat) : BifOutcome → BitVec 64
  | .returned _ => BitVec.ofNat 64 xr
  | .raised _ => 0

/-- Write the `ctx` words `ws` at `ctx` address `c`. -/
def ctxFold (c : BitVec 64) (m : Memory) : List (CtxField × BitVec 64) → Memory
  | [] => m
  | (f, w) :: rest => ctxFold c (m.write64 (c + BitVec.ofNat 64 (abiReal.ctxOff f)) w) rest

/-- The return to the call's next op: pop the pushed return address, `rax := retWord`, a
returned result laid out at the heap top (`r13` bumped past it), the outcome's `ctx` words
written. -/
def popRet (xr : Nat) (s : X86St) (out : BifOutcome) : X86St :=
  { pc := (s.mem.read64 (s.r 4)).toNat,
    r := Function.update (Function.update (Function.update s.r 4 (s.r 4 + 8)) 0 (retWord xr out))
      13 (heapAfter s out),
    flags := s.flags, mem := ctxFold (s.r 15) (allocMem s out) (writtenFields (s.r 13) out) }

/-- At the thunk entry of a `yieldSym` relocation of the object (objF0's loop back-edges, 60
and 139). -/
def AtYield (obj : Image) (s : X86St) : Prop := ∃ off, s.pc = externPc off ∧ RelocAtX86 obj.relocs off yieldSym

/-- The scheduler's resume after a yield: pop the pushed return address, nothing else written
(this model's collection at the suspend moves nothing). -/
def yieldRet (s : X86St) : X86St :=
  { pc := (s.mem.read64 (s.r 4)).toNat, r := Function.update s.r 4 (s.r 4 + 8),
    flags := s.flags, mem := s.mem }

/-- The ABI: the BIF call at `applySym` entries (`liveCall`, resumed by `popRet`); at `yieldSym`
entries the process is suspended and resumed (a collection safepoint, `yieldRet`); the landing's
return and exit; a fail-stop at the other thunk entries. `ends` marks where the environment ends
the process. -/
noncomputable def liveAbi {World : Type} (obj : Image) (xr : Nat) (ends : X86St → World → EnvEnd → Prop) :
    EventABI X86St World where
  definingModule _ := 0
  bifAt := liveCall obj
  resumeBif s out t := t = popRet xr s out
  gcAt s words t := AtYield obj s ∧ words = 0 ∧ t = yieldRet s
  exitAt := landingExit
  returnAt := landingReturn
  otherEvent _ _ _ _ _ := False
  failStopAt s := (∃ off sym, s.pc = externPc off ∧ RelocAtX86 obj.relocs off sym) ∧
    liveCall obj s = none ∧ ¬ AtYield obj s
  envEndAt := ends

/-! ### What the model needs of the object and the runtime -/

/-- The object: `beamc_xret` at `xr`, one symbol per relocated offset, no reduction site at a thunk
entry, its code below the landing. -/
structure LiveObj (obj : Image) (xr : Nat) : Prop where
  relocSym : ∀ {off : Nat} {S T : String}, RelocAtX86 obj.relocs off S →
    RelocAtX86 obj.relocs off T → S = T
  noSite : ∀ off, obj.redsSites (externPc off) = none
  xret : obj.xret = some xr
  below : obj.text.length < bootRetNat

theorem LiveObj.textLe {obj : Image} {xr : Nat} (lo : LiveObj obj xr) :
    obj.text.length ≤ 2 ^ 64 := by
  have := lo.below
  unfold bootRetNat at this
  omega

/-- The runtime: the object's atoms are its names, `get_module_info` answers `gmiOut`, and no NIF is
loaded. What any other BIF answers is open (`ThunkReturnAll` fixes `monotonic_time`'s). -/
structure LiveRt {World : Type} (obj : Image) (R : Runtime World) : Prop where
  names : R.atomNames = obj.atoms
  invoke : ∀ w req, obj.atoms[req.funAtom]? = some "get_module_info" →
    R.invokeBif w req = (gmiOut (req.args.headD .nil), w)
  noNif : ∀ w m f a, R.nifLoaded w m f a = false

variable {World : Type} {obj : Image} {xr : Nat} {R : Runtime World} {ends : X86St → World → EnvEnd → Prop}

theorem externPc_inj {a b : Nat} (h : externPc a = externPc b) : a = b := by
  unfold externPc at h; omega

theorem atApply_callee {c : Callee} {off : Nat} {s : X86St} (lo : LiveObj obj xr) (live : AtApply obj s)
    (hpc : s.pc = externPc off) (hrel : RelocAtX86 obj.relocs off (x86CalleeSym c)) :
    c = .thunk .applyMfaPacked := by
  obtain ⟨off', hpc', hrel'⟩ := live
  rw [hpc] at hpc'
  obtain rfl := externPc_inj hpc'
  exact x86CalleeSym_apply_inj c (lo.relocSym hrel hrel')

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
theorem objRows_roots {pc fs : Nat} {l : List FLoc}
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

/-- `get_module_info/1` is no pure BIF: the runtime asks its oracle (`gmiOut`). -/
theorem bifStep_gmi (rt : LiveRt obj R) {m f : Nat} (hm : obj.atoms[m]? = some "erlang")
    (hf : obj.atoms[f]? = some "get_module_info") (w : World) (cm : Nat) (v : FullVal) :
    R.bifStep w cm m f [v] =
      (gmiOut v, w, [(BifRequest.at R.atoms cm m f [v]).event (gmiOut v)]) := by
  have hp : pureBif R.atomNames m f [v].length = none := by
    rw [rt.names]
    change pureBif obj.atoms m f 1 = none
    unfold pureBif
    rw [hm, hf]
    decide
  have ht : pureTyped R.atomNames m f [v].length = none := by
    rw [rt.names]
    change pureTyped obj.atoms m f 1 = none
    unfold pureTyped
    rw [hm, hf]
    decide
  have hi := rt.invoke w (BifRequest.at R.atoms cm m f [v]) hf
  unfold Runtime.bifStep
  rw [pureOutcome_eq_none hp (pureArith_of_arity (by simp)) ht]
  change ((R.invokeBif w (BifRequest.at R.atoms cm m f [v])).1, (R.invokeBif w (BifRequest.at R.atoms cm m f [v])).2,
    [(BifRequest.at R.atoms cm m f [v]).event (R.invokeBif w (BifRequest.at R.atoms cm m f [v])).1]) = _
  rw [hi] <;> rfl

theorem bifStep_callerMod {m f : Nat} (w : World) (a b : Nat) (v : FullVal) :
    R.bifStep w a m f [v] = R.bifStep w b m f [v] := by
  have hs : isCallerModSensitive R.atoms m f [v].length = false := by
    simp [isCallerModSensitive]
  unfold Runtime.bifStep
  rw [BifRequest.at_agnostic hs a b]

theorem live_spec {s : X86St} {call : BifCall} (h : liveCall obj s = some call) :
    ∃ hl : Live obj s, call = ⟨mfaMod (s.r 6), mfaFun (s.r 6), [hl.2.2.choose]⟩ := by
  unfold liveCall at h
  split at h
  · rename_i hl
    exact ⟨hl, (Option.some.inj h).symm⟩
  · cases h

theorem gmi_names {w : BitVec 64} (h : IsGmi obj w) :
    obj.atoms[mfaMod w]? = some "erlang" ∧ obj.atoms[mfaFun w]? = some "get_module_info" :=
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

/-- A word apart from every written `ctx` word keeps its value. -/
theorem ctxFold_read {c x : BitVec 64} (hx : x.toNat + 8 ≤ 2 ^ 64) :
    ∀ (ws : List (CtxField × BitVec 64)) (m : Memory),
    (∀ p ∈ ws, (c + BitVec.ofNat 64 (abiReal.ctxOff p.1)).toNat + 8 ≤ 2 ^ 64 ∧
      (x.toNat + 8 ≤ (c + BitVec.ofNat 64 (abiReal.ctxOff p.1)).toNat ∨
        (c + BitVec.ofNat 64 (abiReal.ctxOff p.1)).toNat + 8 ≤ x.toNat)) →
    (ctxFold c m ws).read64 x = m.read64 x
  | [], _, _ => rfl
  | (f, w) :: rest, m, h => by
    unfold ctxFold
    rw [ctxFold_read hx rest _ (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    obtain ⟨hb, hd⟩ := h (f, w) (List.mem_cons_self ..)
    exact read64_far hx hb hd

theorem ctxFold_byte {c x : BitVec 64} :
    ∀ (ws : List (CtxField × BitVec 64)) (m : Memory),
    (∀ p ∈ ws, (c + BitVec.ofNat 64 (abiReal.ctxOff p.1)).toNat + 8 ≤ 2 ^ 64 ∧
      (x.toNat + 1 ≤ (c + BitVec.ofNat 64 (abiReal.ctxOff p.1)).toNat ∨
        (c + BitVec.ofNat 64 (abiReal.ctxOff p.1)).toNat + 8 ≤ x.toNat)) →
    (ctxFold c m ws) x = m x
  | [], _, _ => rfl
  | (f, w) :: rest, m, h => by
    unfold ctxFold
    rw [ctxFold_byte rest _ (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    obtain ⟨hb, hd⟩ := h (f, w) (List.mem_cons_self ..)
    exact byte_far hb hd

theorem ctxFold_words {c : BitVec 64} {a : Nat} (ha : a + 8 ≤ 2 ^ 64)
    (ws : List (CtxField × BitVec 64)) (m : Memory)
    (h : ∀ p ∈ ws, (c + BitVec.ofNat 64 (abiReal.ctxOff p.1)).toNat + 8 ≤ 2 ^ 64 ∧
      (a + 8 ≤ (c + BitVec.ofNat 64 (abiReal.ctxOff p.1)).toNat ∨
        (c + BitVec.ofNat 64 (abiReal.ctxOff p.1)).toNat + 8 ≤ a)) :
    Memory.words (ctxFold c m ws) a = Memory.words m a := by
  unfold Memory.words
  split_ifs with hal
  · have e : (BitVec.ofNat 64 a).toNat = a := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [ctxFold_read (by rw [e]; exact ha) ws m (by rw [e]; exact h)]
  · rfl

theorem ctxOff_lt (f : CtxField) (hf : CtxReal abiReal f) : abiReal.ctxOff f < 0x100 := by
  cases f <;> simp [abiReal, CtxReal] at * <;> omega

/-- The exception class and reason words do not overlap. -/
theorem ctx_apart_cls_rsn (c : BitVec 64)
    (hA : (c + BitVec.ofNat 64 (abiReal.ctxOff .excClass)).toNat + 8 ≤ 2 ^ 64)
    (hB : (c + BitVec.ofNat 64 (abiReal.ctxOff .excReason)).toNat + 8 ≤ 2 ^ 64) :
    (c + BitVec.ofNat 64 (abiReal.ctxOff .excClass)).toNat + 8 ≤
        (c + BitVec.ofNat 64 (abiReal.ctxOff .excReason)).toNat ∨
      (c + BitVec.ofNat 64 (abiReal.ctxOff .excReason)).toNat + 8 ≤
        (c + BitVec.ofNat 64 (abiReal.ctxOff .excClass)).toNat := by
  have e1 : abiReal.ctxOff .excClass = 0x30 := rfl
  have e2 : abiReal.ctxOff .excReason = 0x38 := rfl
  simp only [e1, e2] at hA hB ⊢
  have hc := c.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hA hB ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The written fields are real `ctx` fields at offsets from `0x30` on (past `heap_limit` and
`stack_limit`). -/
theorem writtenFields_real (H : BitVec 64) (out : BifOutcome) :
    ∀ p ∈ writtenFields H out, CtxReal abiReal p.1 ∧ 0x30 ≤ abiReal.ctxOff p.1 := by
  cases out <;> simp [writtenFields, CtxReal, abiReal]

/-- The written fields lie below `ctx.x_extra` (offset `0xe8`). -/
theorem writtenFields_off_le (H : BitVec 64) (out : BifOutcome) :
    ∀ p ∈ writtenFields H out, abiReal.ctxOff p.1 + 8 ≤ 0xe8 := by
  cases out <;> simp [writtenFields, abiReal]

/-! ### The result's block at the heap top -/

/-- A word apart from the result's block `[r13, r13 + 64)` keeps its value. -/
theorem allocMem_read {s : X86St} (out : BifOutcome) {x : BitVec 64} (hx : x.toNat + 8 ≤ 2 ^ 64)
    (hb : (s.r 13).toNat + 64 < 2 ^ 64)
    (h : x.toNat + 8 ≤ (s.r 13).toNat ∨ (s.r 13).toNat + 64 ≤ x.toNat) :
    (allocMem s out).read64 x = s.mem.read64 x := by
  cases out with
  | returned _ =>
    exact writeWords_read hx _ _ _ (by rw [F0.NestedResult.gmiCells_length]; omega)
      (by rw [F0.NestedResult.gmiCells_length]; omega)
  | raised _ => rfl

theorem allocMem_byte {s : X86St} (out : BifOutcome) {x : BitVec 64}
    (hb : (s.r 13).toNat + 64 < 2 ^ 64)
    (h : x.toNat + 1 ≤ (s.r 13).toNat ∨ (s.r 13).toNat + 64 ≤ x.toNat) :
    (allocMem s out) x = s.mem x := by
  cases out with
  | returned _ =>
    exact writeWords_byte _ _ _ (by rw [F0.NestedResult.gmiCells_length]; omega)
      (by rw [F0.NestedResult.gmiCells_length]; omega)
  | raised _ => rfl

theorem allocMem_words {s : X86St} (out : BifOutcome) {a : Nat} (ha : a + 8 ≤ 2 ^ 64)
    (hb : (s.r 13).toNat + 64 < 2 ^ 64)
    (h : a + 8 ≤ (s.r 13).toNat ∨ (s.r 13).toNat + 64 ≤ a) :
    Memory.words (allocMem s out) a = Memory.words s.mem a := by
  unfold Memory.words
  split_ifs with hal
  · have e : (BitVec.ofNat 64 a).toNat = a := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [allocMem_read out (by rw [e]; exact ha) hb (by rw [e]; exact h)]
  · rfl

/-- The heap top after the return lies between the old top and the block's end. -/
theorem heapAfter_toNat {s : X86St} (out : BifOutcome) (hb : (s.r 13).toNat + 64 < 2 ^ 64) :
    (s.r 13).toNat ≤ (heapAfter s out).toNat ∧ (heapAfter s out).toNat ≤ (s.r 13).toNat + 64 := by
  cases out with
  | returned _ =>
    have e : (s.r 13 + 64).toNat = (s.r 13).toNat + 64 := by
      rw [BitVec.toNat_add]; have : (64 : BitVec 64).toNat = 64 := rfl; rw [this]; omega
    show _ ≤ (s.r 13 + 64).toNat ∧ (s.r 13 + 64).toNat ≤ _
    rw [e]; omega
  | raised _ => exact ⟨le_refl _, by show (s.r 13).toNat ≤ _; omega⟩

/-- `WordsAt` carries over to a memory that agrees on the words' addresses. -/
theorem wordsAt_congr {m m' : Mem} :
    ∀ {a : Nat} {ws : List UInt64}, (∀ i, i < ws.length → m' (a + 8 * i) = m (a + 8 * i)) →
      WordsAt m a ws → WordsAt m' a ws
  | _, [], _, _ => trivial
  | a, _ :: ws, h, ⟨h0, t⟩ => by
    refine ⟨?_, wordsAt_congr (fun i hi => ?_) t⟩
    · have := h 0 (by simp)
      simp only [Nat.mul_zero, Nat.add_zero] at this
      rw [this]; exact h0
    · have := h (i + 1) (by simp; omega)
      have e : a + 8 * (i + 1) = a + 8 + 8 * i := by omega
      rw [e] at this; exact this

theorem wordsKeep_le {h h' : HeapView} (le : h.Le h') (ws : List (BitVec 64)) :
    WordsKeep h h' ws ws :=
  ⟨le_refl _, fun _ w _ hw r => ⟨w, hw, r.mono le⟩⟩

/-- **The yield thunk's clause** at one call site: the scheduler's resume (`yieldRet`, behind the
native safepoint edge `[evGcSafepoint 0]`) is a `RowSat` successor of the MachEv call under
`CallRt Yield`'s row (its `[evYield]` erases like the safepoint), at the call's next op, registers
and memory related; no `ctx` word written, the stack, roots, heap view, off-heap words and
binaries unchanged. -/
theorem live_yield (lo : LiveObj obj xr) (prog : Prog) (tbl : AbiTable World)
    (hp : ProgOfImage Arch.x86 obj noLiterals bootRetBV prog tbl)
    (c : Callee) (off : Nat) (hrel : RelocAtX86 obj.relocs off (x86CalleeSym c))
    (t : X86St) (ms1 : State World) (hpc : t.pc = externPc off)
    (running : ms1.outcome = .running)
    (csok : CallSiteOk Arch.x86 abiReal prog (tbl.row c) c ms1)
    (sep : Separated Arch.x86 abiReal ms1) (hctx : ms1.m.regs Arch.x86.ctxReg = ms1.proc.ctxAddr)
    (hhi : (ms1.m.regs Arch.x86.spReg).toNat ≤ ms1.stackTop.toNat)
    (chain : (tbl.row c).collects = true →
      GcChain Arch.x86 prog (objRows Arch.x86 obj) ms1.m.pc ms1 ∧ RootsInStack Arch.x86 prog ms1)
    (curIn : (tbl.row c).collects = true → CurRootsInStack Arch.x86 prog ms1.m.pc ms1)
    (enter : X86RtEnter prog (x86Scratch c) ms1 t) (hy : AtYield obj t) :
    X86RtReturn abiReal prog R tbl c ms1 [.evGcSafepoint 0]
      ⟨yieldRet t, ms1.proc.world⟩ := by
  have hcc : c = .rt .Yield := by
    obtain ⟨off', hpc', hrel'⟩ := hy
    rw [hpc] at hpc'
    obtain rfl := externPc_inj hpc'
    exact x86CalleeSym_yield_inj c (lo.relocSym hrel hrel')
  subst hcc
  have htbl := hp.table
  subst htbl
  obtain ⟨hr4, hmem, hregs, -⟩ := enter
  have hsc : x86Scratch (.rt .Yield) = [] := rfl
  rw [hsc] at hregs
  have treg : ∀ r, r < 16 → r ≠ 4 → t.r r = ms1.m.regs r :=
    fun r h1 h2 => hregs r h1 h2 (List.not_mem_nil)
  set sp := ms1.m.regs 4 with hsp
  have hcsok1 : ms1.stackLo.toNat + 8 ≤ sp.toNat := csok.1
  have h8 : 8 ≤ sp.toNat := by omega
  have hspLt := sp.isLt
  have htop : sp.toNat ≤ ms1.stackTop.toNat := hhi
  have htopLt := ms1.stackTop.isLt
  -- the `ctx` words lie apart from the pushed return address
  have ctxKeep : ∀ f, CtxReal abiReal f →
      t.mem.read64 (ms1.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f)) =
        ms1.m.mem.read64 (ms1.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f)) := by
    intro f hf
    obtain ⟨hw, -, hs⟩ := sep.2.2.1 f hf
    rw [hmem]
    apply read64_ret_write h8 hw
    rcases hs with hs | hs <;> omega
  have memY : (yieldRet t).mem = t.mem := rfl
  -- the successor: the call's next op, the native registers and memory
  let m' : MState :=
    { pc := ms1.m.pc + 1, regs := (yieldRet t).r, flags := none, mem := (yieldRet t).mem,
      mulOverflow := none, xflags := none, env := prog.consts ms1.func }
  let s' : State World := { ms1 with m := m' }
  have reg' : ∀ r, r < 16 → r ≠ 4 → s'.m.regs r = ms1.m.regs r := by
    intro r h1 h2
    change Function.update t.r 4 (t.r 4 + 8) r = _
    rw [Function.update_of_ne h2]
    exact treg r h1 h2
  have sp' : s'.m.regs 4 = sp := by
    change Function.update t.r 4 (t.r 4 + 8) 4 = _
    rw [Function.update_self, hr4]
    simp
  have cwH : ctxWord abiReal s' .heapLimit = ctxWord abiReal ms1 .heapLimit :=
    ctxKeep .heapLimit trivial
  have heap13 : s'.m.regs 13 = ms1.m.regs 13 := reg' 13 (by decide) (by decide)
  -- the heap view is unchanged: the young generation lies apart from the stack
  have hv : heapView Arch.x86 prog s' = heapView Arch.x86 prog ms1 := by
    unfold heapView
    congr 1
    funext a
    change (if (List.range 8).any (fun i => ms1.proc.ctxAddrs (a + i)) = true then none
      else if ms1.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ (s'.m.regs 13).toNat then
        Memory.words (yieldRet t).mem a else _) =
      (if (List.range 8).any (fun i => ms1.proc.ctxAddrs (a + i)) = true then none
      else if ms1.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ (ms1.m.regs 13).toNat then
        Memory.words ms1.m.mem a else _)
    rw [heap13]
    by_cases hca : (List.range 8).any (fun i => ms1.proc.ctxAddrs (a + i)) = true
    · simp [hca]
    · simp only [hca, ↓reduceIte]
      by_cases hyy : ms1.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ (ms1.m.regs 13).toNat
      · rw [if_pos hyy, if_pos hyy]
        have h13 := (ms1.m.regs 13).isLt
        have hhl := sep.1
        have hsep2 := sep.2.1
        change (ms1.m.regs 13).toNat ≤ _ at hhl
        rw [memY, hmem]
        apply words_ret_write h8 (by omega)
        rcases hsep2 with hs | hs <;> omega
      · rw [if_neg hyy, if_neg hyy]
  -- the roots read the same words
  have readEq : ∀ l ∈ machRoots Arch.x86 abiReal prog ms1 (ms1.m.pc + 1) 0 (osBodyWrites []),
      s'.read l = ms1.read l := by
    obtain ⟨⟨fs, l0, hrow, ⟨l', hl', hperm⟩, hwalk⟩, roots⟩ := chain rfl
    have regCase : ∀ r ∈ Arch.x86.csrs, s'.read (.reg r) = ms1.read (.reg r) := by
      intro r hr
      simp only [Arch.x86, List.mem_cons, List.not_mem_nil, or_false] at hr
      change s'.m.regs r = ms1.m.regs r
      rcases hr with rfl | rfl | rfl <;> exact reg' _ (by decide) (by decide)
    intro l hl
    simp only [machRoots, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap,
      List.mem_range] at hl
    rcases hl with ((⟨x, hx, rfl⟩ | ⟨⟨fr, j⟩, hfr, x, hx, rfl⟩) | ⟨f, ⟨hf, hw⟩, rfl⟩) | ⟨i, ⟨hi, -⟩, rfl⟩
    · -- this function's row
      rw [hl'] at hx
      rcases objRows_roots hrow x (hperm.mem_iff.mp hx) with ⟨r, hr, rfl⟩ | ⟨o, ho, rfl⟩
      · exact regCase r hr
      · have hin := curIn rfl o (by rw [hl']; exact hx)
        change sp.toNat + o + 8 ≤ ms1.stackTop.toNat at hin
        change (yieldRet t).mem.read64 (sp + BitVec.ofNat 64 o) =
          ms1.m.mem.read64 (sp + BitVec.ofNat 64 o)
        rw [memY, hmem]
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
    · -- a caller's row: a root in memory (a slot, or a younger frame's save slot) or a register
      have hfrm : fr ∈ ms1.frames := List.fst_mem_of_mem_zipIdx hfr
      obtain ⟨fs', l1, hrow1, l1', hl1', hperm1⟩ := gcWalk_rows hwalk fr hfrm
      have hx' := hx
      rw [hl1'] at hx
      cases hfl : frameLoc Arch.x86 prog ms1 j (fr.sp + BitVec.ofNat 64 Arch.x86.raPush) x with
      | slot a =>
        obtain ⟨hlo', hhi'⟩ := roots (fr, j) hfr x hx' a hfl
        change sp.toNat ≤ a.toNat at hlo'
        have hTop := ms1.stackTop.isLt
        change (yieldRet t).mem.read64 a = ms1.m.mem.read64 a
        rw [memY, hmem]
        exact read64_ret_write h8 (by omega) (.inr hlo')
      | reg r =>
        rcases objRows_roots hrow1 x (hperm1.mem_iff.mp hx) with ⟨r', hr, rfl⟩ | ⟨o, ho, rfl⟩
        · have e : r = r' := by
            simp only [frameLoc] at hfl
            split at hfl <;> cases hfl
            rfl
          subst e
          exact regCase r hr
        · simp [frameLoc] at hfl
    · -- the `ctx` exception roots: the yield writes no `ctx` word
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      change t.mem.read64 _ = ms1.m.mem.read64 _
      rcases hf with rfl | rfl <;> exact ctxKeep _ trivial
    · simp at hi
  have regsRel : RegsRelX86 s'.m (yieldRet t) :=
    { tracked := fun _ _ => rfl
      cmp := fun _ _ h => by simp [s', m'] at h
      mem := rfl
      overflow := fun _ h => by simp [s', m'] at h
      xflags := fun _ h => by simp [s', m'] at h }
  have pcRet : (yieldRet t).pc = opAddrOf prog s'.func s'.m.pc := by
    change (t.mem.read64 (t.r 4)).toNat = (prog.retAddr ms1.func (ms1.m.pc + 1)).toNat
    rw [hmem, hr4, Memory.read64_write64_same]
  refine ⟨[.evYield], s', ?_, rfl, rfl, fun h => h, pcRet, regsRel⟩
  -- `RowSat` under `CallRt Yield`'s row
  refine ⟨⟨rfl, rfl, rfl, rfl, sp'⟩, running, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    reg' 15 (by decide) (by decide), fun _ h => absurd h (List.not_mem_nil),
    fun f hf _ => .inl (ctxKeep f hf), ?_, ?_, ?_⟩
  · -- the stack
    intro _ a hin _
    refine .inr (.inl ?_)
    obtain ⟨hin1, hin2⟩ := hin
    change sp.toNat ≤ a at hin1
    have e : (BitVec.ofNat 64 a).toNat = a := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    change (yieldRet t).mem.read64 _ = _
    rw [memY, hmem]
    exact read64_ret_write h8 (by rw [e]; omega) (by rw [e]; omega)
  · -- a collection that moves nothing
    refine ⟨fun _ => ⟨fun l hl v r => ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => ?_, ?_⟩
    · change FullRepr (heapView Arch.x86 prog s') (s'.read l) v
      rw [hv, readEq l hl]; exact r
    · change WordsKeep (heapView Arch.x86 prog ms1) (heapView Arch.x86 prog s') _ _
      rw [hv]; exact wordsKeep_refl _ _
    · intro _
      change WordsKeep (heapView Arch.x86 prog ms1) (heapView Arch.x86 prog s') _ _
      rw [hv]; exact wordsKeep_refl _ _
    · intro _
      change WordsKeep (heapView Arch.x86 prog ms1) (heapView Arch.x86 prog s') _ _
      rw [hv]; exact wordsKeep_refl _ _
    · change WordsKeep (heapView Arch.x86 prog ms1) (heapView Arch.x86 prog s') _ _
      rw [hv]; exact wordsKeep_refl _ _
    · -- `liveX` is the packed arity 1 ≤ `xRegs` (`1 - xRegs = 0`): no overflow roots
      intro k hk; exact absurd hk (show ¬ k < 0 - abiReal.xRegs by omega)
    · exact ⟨id, fun _ _ => rfl, fun l hl _ => readEq l hl⟩
    · intro r hr _
      simp only [Arch.x86, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact reg' _ (by decide) (by decide)
  · -- the scheduler yields (`[evYield]`), no signal arrives, the world is unchanged
    refine ⟨ms1.proc.world, ⟨rfl, rfl⟩, ?_, ⟨rfl, .inl rfl, fun h => h⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [if_pos ⟨rfl, rfl⟩]
      refine ⟨[], none, Spec.Runtime.Fetches.done _, ?_, le_refl _, ?_, ?_⟩
      · change List.Forall₂ _ (ms1.proc.mailbox.drop ms1.proc.mailbox.length) _
        rw [List.drop_length, List.map_nil]; exact List.Forall₂.nil
      · change ms1.proc.mbox.ctl =
          (ms1.proc.mbox.arrive (ms1.proc.mailbox.drop ms1.proc.mailbox.length) _).ctl
        rw [List.drop_length]; rfl
      · change ms1.proc.pendingExit = _
        cases ms1.proc.pendingExit <;> rfl
    · intro hs
      obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6⟩ := hs
      refine ⟨?_, ?_, ?_, ?_, by rw [cwH]; exact hs5, fun a ha hlim => ?_⟩
      · change (s'.m.regs 13).toNat ≤ (ctxWord abiReal s' .heapLimit).toNat
        rw [heap13, cwH]; exact hs1
      · change _ ∨ (ctxWord abiReal s' .heapLimit).toNat ≤ _
        rw [cwH]; exact hs2
      · intro f hf
        obtain ⟨a1, a2, a3⟩ := hs3 f hf
        refine ⟨a1, ?_, a3⟩
        change _ ∨ (ctxWord abiReal s' .heapLimit).toNat ≤ _
        rw [cwH]; exact a2
      · change _ ≤ (s'.m.regs 13).toNat
        rw [heap13]; exact hs4
      · change ms1.proc.ctxAddrs a = false
        exact hs6 a ha (by rwa [cwH] at hlim)
    · rintro _ ⟨hin, hsep⟩
      refine ⟨fun a x hx => ?_, fun a ha => ?_⟩
      · obtain ⟨w1, -, w3, -⟩ := hsep a (by rw [hx]; rfl)
        change Memory.words (yieldRet t).mem a = some x
        rw [memY, hmem, words_ret_write h8 w1 (by rcases w3 with w3 | w3 <;> omega)]
        exact hin a x hx
      · obtain ⟨w1, w2, w3, w4⟩ := hsep a ha
        refine ⟨w1, ?_, w3, w4⟩
        change _ ∨ (ctxWord abiReal s' .heapLimit).toNat ≤ a
        rw [cwH]; exact w2
    · rintro _ ⟨hin, hsep⟩
      have ra : ∀ a len, RangeApart abiReal ms1 a len → RangeApart abiReal s' a len := by
        rintro a len ⟨r1, r2, r3, r4⟩
        refine ⟨r1, ?_, r3, r4⟩
        change _ ∨ (ctxWord abiReal s' .heapLimit).toNat ≤ a
        rw [cwH]; exact r2
      have wd : ∀ rc bs, ms1.proc.bins rc = some bs →
          Memory.words s'.m.mem (rc + 32) = Memory.words ms1.m.mem (rc + 32) := by
        intro rc bs hb
        obtain ⟨⟨q1, -, q3, -⟩, -⟩ := hsep rc bs hb
        change Memory.words (yieldRet t).mem _ = _
        rw [memY, hmem]
        exact words_ret_write h8 (by omega) (by rcases q3 with q3 | q3 <;> omega)
      refine ⟨fun rc bs hb => ?_, fun rc bs hb => ?_⟩
      · obtain ⟨d, hd, hbytes⟩ := hin rc bs hb
        refine ⟨d, by rw [wd rc bs hb]; exact hd, fun i hi => ?_⟩
        obtain ⟨-, hpay⟩ := hsep rc bs hb
        obtain ⟨p1, -, p3, -⟩ := hpay d hd
        change (yieldRet t).mem _ = _
        have e : (BitVec.ofNat 64 (d.toNat + i)).toNat = d.toNat + i := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        rw [memY, hmem, byte_ret_write h8 (by rw [e]; rcases p3 with p3 | p3 <;> omega)]
        exact hbytes i hi
      · obtain ⟨h1, h2⟩ := hsep rc bs hb
        refine ⟨ra _ _ h1, fun d hd => ra _ _ (h2 d (by rw [← wd rc bs hb]; exact hd))⟩
    · -- the overflow x registers: the yield writes only the return slot below SP
      intro hpl j hj _
      left
      have pin := hpl.1
      have cwX : ctxWord abiReal s' .xExtra = ctxWord abiReal ms1 .xExtra := ctxKeep .xExtra trivial
      have hsl := ms1.stackLo.isLt
      have e : (ctxWord abiReal ms1 .xExtra + BitVec.ofNat 64 (8 * j)).toNat =
          (ctxWord abiReal ms1 .xExtra).toNat + 8 * j := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * j) (by omega),
          Nat.mod_eq_of_lt (by omega)]
      unfold xExtraWord
      rw [cwX]
      change (yieldRet t).mem.read64 _ = _
      rw [memY, hmem]
      exact read64_ret_write h8 (by rw [e]; omega) (.inl (by rw [e]; omega))
    · rintro ⟨⟨pin, young, ctxs, offs, bins⟩, bsep⟩
      have cwX : ctxWord abiReal s' .xExtra = ctxWord abiReal ms1 .xExtra := ctxKeep .xExtra trivial
      have wd : ∀ rc bs, ms1.proc.bins rc = some bs →
          Memory.words s'.m.mem (rc + 32) = Memory.words ms1.m.mem (rc + 32) := by
        intro rc bs hb
        obtain ⟨⟨q1, -, q3, -⟩, -⟩ := bsep rc bs hb
        change Memory.words (yieldRet t).mem _ = _
        rw [memY, hmem]
        exact words_ret_write h8 (by omega) (by rcases q3 with q3 | q3 <;> omega)
      refine ⟨by rw [cwX]; exact pin, by rw [cwX, cwH]; exact young,
        fun f hf => by rw [cwX]; exact ctxs f hf, fun a x hx => by rw [cwX]; exact offs a x hx,
        fun rc bs hb => ?_⟩
      obtain ⟨r1, r2⟩ := bins rc bs hb
      exact ⟨by rw [cwX]; exact r1, fun d hd => by rw [cwX]; exact r2 d ((wd rc bs hb).symm.trans hd)⟩
    · rintro ⟨pin, young, ctxs⟩
      have cwX : ctxWord abiReal s' .xExtra = ctxWord abiReal ms1 .xExtra := ctxKeep .xExtra trivial
      exact ⟨by rw [cwX]; exact pin, by rw [cwX, cwH]; exact young,
        fun f hf => by rw [cwX]; exact ctxs f hf⟩
    · -- HEAP-ALIGN: the yield return keeps the heap register.
      intro h; exact (congrArg (fun x : BitVec 64 => x.toNat % 8) heap13).trans h

/-- **The returning thunk's clause** at one call site: what `ThunkReturnX86` asks of `liveAbi`. -/
theorem live_thunk (lo : LiveObj obj xr) (rt : LiveRt obj R) (prog : Prog) (tbl : AbiTable World)
    (hp : ProgOfImage Arch.x86 obj noLiterals bootRetBV prog tbl)
    (c : Callee) (off : Nat) (hrel : RelocAtX86 obj.relocs off (x86CalleeSym c))
    (t : X86St) (ms1 : State World) (hpc : t.pc = externPc off)
    (running : ms1.outcome = .running) (hc : tbl.calleeAt prog ms1.func ms1.m.pc = some c)
    (csok : CallSiteOk Arch.x86 abiReal prog (tbl.row c) c ms1)
    (sep : Separated Arch.x86 abiReal ms1) (hctx : ms1.m.regs Arch.x86.ctxReg = ms1.proc.ctxAddr)
    (hlo : ms1.stackLo.toNat ≤ (ms1.m.regs Arch.x86.spReg).toNat)
    (hhi : (ms1.m.regs Arch.x86.spReg).toNat ≤ ms1.stackTop.toNat)
    (chain : (tbl.row c).collects = true →
      GcChain Arch.x86 prog (objRows Arch.x86 obj) ms1.m.pc ms1 ∧ RootsInStack Arch.x86 prog ms1)
    (curIn : (tbl.row c).collects = true → CurRootsInStack Arch.x86 prog ms1.m.pc ms1)
    (inm : InMem abiReal prog ms1)
    (enter : X86RtEnter prog (x86Scratch c) ms1 t) :
    (∀ out v, EventEdge (x86LTSR obj.text obj.relocs dataAddr) (liveAbi obj xr ends) R
        (x86RedsBackend obj.text) obj.redsSites ⟨t, ms1.proc.world⟩ out v →
      X86RtReturn abiReal prog R tbl c ms1 out v) ∧
    (∀ value, ¬ (liveAbi obj xr ends).returnAt t value) ∧
    (∀ out final, EventFinal (liveAbi obj xr ends) ⟨t, ms1.proc.world⟩ out final →
      ∃ last, MachEv.Ends Arch.x86 abiReal prog tbl ms1 last final ∧
        eraseInternalEvents last = eraseInternalEvents out) ∧
    ((∃ out v, EventEdge (x86LTSR obj.text obj.relocs dataAddr) (liveAbi obj xr ends) R
        (x86RedsBackend obj.text) obj.redsSites ⟨t, ms1.proc.world⟩ out v) ∨
      (∃ out final, EventFinal (liveAbi obj xr ends) ⟨t, ms1.proc.world⟩ out final) ∨ (liveAbi obj xr ends).failStopAt t ∨
        ∃ e, (liveAbi obj xr ends).envEndAt t ms1.proc.world e) := by
  have notLanding : t.pc ≠ bootRetNat := by
    rw [hpc]; unfold externPc bootRetNat; omega
  have noSite : obj.redsSites t.pc = none := by rw [hpc]; exact lo.noSite off
  refine ⟨fun out v edge => ?_, fun _ h => notLanding h.1, fun out final ended => ?_, ?_⟩
  rotate_left
  · exfalso
    cases ended with
    | exited h => exact notLanding h.1
    | returned h => exact notLanding h.1
  · -- liveness: the runtime yields and resumes, or runs the call, else the instance fail-stops
    by_cases hy : AtYield obj t
    · exact .inl ⟨_, _, .gc (words := 0) (t := yieldRet t) ⟨hy, rfl, rfl⟩⟩
    by_cases hl : liveCall obj t = none
    · exact .inr (.inr (.inl ⟨⟨off, _, hpc, hrel⟩, hl, hy⟩))
    · obtain ⟨call, hcall⟩ := Option.ne_none_iff_exists'.mp hl
      obtain ⟨live, rfl⟩ := live_spec hcall
      obtain ⟨hm, hf⟩ := gmi_names live.2.1
      exact .inl ⟨_, _, .bif (call := ⟨mfaMod (t.r 6), mfaFun (t.r 6), [live.2.2.choose]⟩)
        hcall (bifStep_gmi rt hm hf _ _ _) rfl⟩
  -- the edges
  cases edge with
  | instruction _ step => exact absurd step (x86LTSR_stuck_extern lo.textLe off hpc)
  | reduction hcost _ =>
    change obj.redsSites t.pc = _ at hcost
    rw [noSite] at hcost
    cases hcost
  | gc h =>
    obtain ⟨hy, rfl, rfl⟩ := h
    exact live_yield lo prog tbl hp c off hrel t ms1 hpc running csok sep hctx hhi chain curIn enter hy
  | observable _ h => exact h.elim
  | «bif» hbif hstep hres =>
  obtain ⟨live, rfl⟩ := live_spec hbif
  obtain ⟨hm, hf⟩ := gmi_names live.2.1
  have hcc : c = .thunk .applyMfaPacked := atApply_callee lo live.1 hpc hrel
  subst hcc
  subst hres
  set v0 := live.2.2.choose with hv0
  have v0spec : FullRepr emptyView (t.mem.read64 (x0Addr (t.r 15))) v0 := live.2.2.choose_spec.1
  have room : HeapRoom t := live.2.2.choose_spec.2
  rw [bifStep_gmi rt hm hf] at hstep
  simp only [Prod.mk.injEq] at hstep
  obtain ⟨rfl, rfl, rfl⟩ := hstep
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
  have offSep : OffSeparated abiReal prog ms1 := inm.1.2
  -- the `ctx` words lie apart from the pushed return address
  have ctxKeep : ∀ f, CtxReal abiReal f →
      t.mem.read64 (ms1.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f)) =
        ms1.m.mem.read64 (ms1.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f)) := by
    intro f hf
    obtain ⟨hw, -, hs⟩ := sep.2.2.1 f hf
    rw [hmem]
    apply read64_ret_write h8 hw
    rcases hs with hs | hs <;> omega
  -- the result's block `[H, H + 64)` at the heap top: inside the young generation, below
  -- `heap_limit` (`HeapRoom`), so apart from the stack, `ctx`, the old generation and the binaries
  obtain ⟨H, hH⟩ : ∃ H, ms1.m.regs 13 = H := ⟨_, rfl⟩
  have t13 : t.r 13 = H := (treg 13 (by decide) (by decide)).trans hH
  have hYH : ms1.proc.youngLo.toNat ≤ H.toNat := by rw [← hH]; exact sep.2.2.2.1
  have hHL : H.toNat + 64 ≤ (ctxWord abiReal ms1 .heapLimit).toNat := by
    have r2 := room.2
    rw [treg 15 (by decide) (by decide), hctx', ctxKeep .heapLimit trivial, t13] at r2
    exact r2
  have hHal : H.toNat % 8 = 0 := by have r1 := room.1; rw [t13] at r1; exact r1
  have hlimLt := (ctxWord abiReal ms1 .heapLimit).isLt
  have hbH : (t.r 13).toNat + 64 < 2 ^ 64 := by rw [t13]; omega
  have allocFar : ∀ x : BitVec 64, x.toNat + 8 ≤ 2 ^ 64 →
      (x.toNat + 8 ≤ ms1.proc.youngLo.toNat ∨ (ctxWord abiReal ms1 .heapLimit).toNat ≤ x.toNat) →
      (allocMem t (gmiOut v0)).read64 x = t.mem.read64 x :=
    fun x hx h => allocMem_read _ hx hbH (by rw [t13]; omega)
  -- the written `ctx` words: apart from the stack, the young generation and the heap
  have memPop : (popRet xr t (gmiOut v0)).mem =
      ctxFold ms1.proc.ctxAddr (allocMem t (gmiOut v0)) (writtenFields H (gmiOut v0)) := by
    change ctxFold (t.r 15) (allocMem t (gmiOut v0)) (writtenFields (t.r 13) (gmiOut v0)) = _
    rw [treg 15 (by decide) (by decide), hctx', t13]
  have wBound : ∀ p ∈ writtenFields H (gmiOut v0),
      (ms1.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff p.1)).toNat + 8 ≤ 2 ^ 64 :=
    fun p hp => (sep.2.2.1 p.1 (writtenFields_real _ _ p hp).1).1
  have farKeep : ∀ x : BitVec 64, x.toNat + 8 ≤ 2 ^ 64 →
      (∀ f, CtxReal abiReal f →
        x.toNat + 8 ≤ (ms1.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat ∨
          (ms1.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat + 8 ≤ x.toNat) →
      (popRet xr t (gmiOut v0)).mem.read64 x = (allocMem t (gmiOut v0)).read64 x := by
    intro x hx h
    rw [memPop]
    exact ctxFold_read hx _ _ (fun p hp => ⟨wBound p hp, h p.1 (writtenFields_real _ _ p hp).1⟩)
  have stackFar : ∀ x : BitVec 64, ms1.stackLo.toNat ≤ x.toNat →
      x.toNat + 8 ≤ ms1.stackTop.toNat →
      (popRet xr t (gmiOut v0)).mem.read64 x = t.mem.read64 x :=
    fun x h1 h2 => by
      rw [farKeep x (by omega) (fun f hf => by rcases (sep.2.2.1 f hf).2.2 with h | h <;> omega),
        allocFar x (by omega) (by rcases sep.2.1 with h | h <;> omega)]
  -- `heap_limit` and `stack_limit` lie below the written words
  have ctxFar : ∀ f, CtxReal abiReal f → abiReal.ctxOff f + 8 ≤ 0x30 →
      ctxWord abiReal ms1 f =
        (popRet xr t (gmiOut v0)).mem.read64 (ms1.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f)) := by
    intro f hf ho
    obtain ⟨hw, hy, -⟩ := sep.2.2.1 f hf
    rw [memPop, ctxFold_read hw _ _ ?_, allocFar _ hw hy, ctxKeep f hf]
    · rfl
    intro p hp
    obtain ⟨hpr, hpo⟩ := writtenFields_real _ _ p hp
    have hpw := wBound p hp
    refine ⟨hpw, ?_⟩
    have hc := ms1.proc.ctxAddr.isLt
    have hlt2 : abiReal.ctxOff f < 2 ^ 64 := by omega
    have hlt : abiReal.ctxOff p.1 < 2 ^ 64 := by have := ctxOff_lt p.1 hpr; omega
    have e1 : (ms1.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat =
        (ms1.proc.ctxAddr.toNat + abiReal.ctxOff f) % 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2]
    have e2 : (ms1.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff p.1)).toNat =
        (ms1.proc.ctxAddr.toNat + abiReal.ctxOff p.1) % 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hlt' : abiReal.ctxOff p.1 < 0x100 := ctxOff_lt p.1 hpr
    rw [e1] at hw ⊢
    rw [e2] at hpw ⊢
    omega
  -- the successor: the call's next op, the native registers and memory
  let m' : MState :=
    { pc := ms1.m.pc + 1, regs := (popRet xr t (gmiOut v0)).r, flags := none,
      mem := (popRet xr t (gmiOut v0)).mem,
      mulOverflow := none, xflags := none, env := prog.consts ms1.func }
  let s' : State World := { ms1 with m := m' }
  have reg' : ∀ r, r < 16 → r ≠ 4 → r ≠ 0 → r ≠ 13 → s'.m.regs r = ms1.m.regs r := by
    intro r h1 h2 h3 h4
    change Function.update (Function.update (Function.update t.r 4 (t.r 4 + 8)) 0
      (retWord xr (gmiOut v0))) 13 (heapAfter t (gmiOut v0)) r = _
    rw [Function.update_of_ne h4, Function.update_of_ne h3, Function.update_of_ne h2]
    exact treg r h1 h2
  have sp' : s'.m.regs 4 = sp := by
    change Function.update (Function.update (Function.update t.r 4 (t.r 4 + 8)) 0
      (retWord xr (gmiOut v0))) 13 (heapAfter t (gmiOut v0)) 4 = _
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self,
      hr4]
    simp
  have cwH : ctxWord abiReal s' .heapLimit = ctxWord abiReal ms1 .heapLimit :=
    (ctxFar .heapLimit trivial (by decide)).symm
  have cwS : ctxWord abiReal s' .stackLimit = ctxWord abiReal ms1 .stackLimit :=
    (ctxFar .stackLimit trivial (by decide)).symm
  have cwX : ctxWord abiReal s' .xExtra = ctxWord abiReal ms1 .xExtra := by
    obtain ⟨hw, hy, hs⟩ := sep.2.2.1 .xExtra trivial
    have hc := ms1.proc.ctxAddr.isLt
    change (popRet xr t (gmiOut v0)).mem.read64 _ = _
    rw [memPop, ctxFold_read hw _ _ (fun p hp => ⟨wBound p hp, ?_⟩), allocFar _ hw hy, hmem]
    · exact read64_ret_write h8 hw (by rcases hs with h | h <;> omega)
    · have h1 := writtenFields_off_le _ _ p hp
      have h2 := wBound p hp
      have e : abiReal.ctxOff .xExtra = 0xe8 := rfl
      rw [e] at hw ⊢
      rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hw h2 ⊢
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  have heap13 : s'.m.regs 13 = heapAfter t (gmiOut v0) := by
    change Function.update (Function.update (Function.update t.r 4 (t.r 4 + 8)) 0
      (retWord xr (gmiOut v0))) 13 (heapAfter t (gmiOut v0)) 13 = _
    rw [Function.update_self]
  have hA := heapAfter_toNat (s := t) (gmiOut v0) hbH
  rw [t13] at hA
  -- the heap view only grows: the young words below `H` stay, the result's words are added
  have hle : (heapView Arch.x86 prog ms1).Le (heapView Arch.x86 prog s') := by
    refine ⟨fun a x hx => ?_, fun a bs hb' => ⟨bs, hb', List.prefix_refl _⟩, rfl⟩
    change (if (List.range 8).any (fun i => ms1.proc.ctxAddrs (a + i)) = true then none
      else if ms1.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ (ms1.m.regs 13).toNat then
        Memory.words ms1.m.mem a else (ms1.proc.off a).orElse fun _ => prog.literals a) = some x at hx
    change (if (List.range 8).any (fun i => ms1.proc.ctxAddrs (a + i)) = true then none
      else if ms1.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ (s'.m.regs 13).toNat then
        Memory.words (popRet xr t (gmiOut v0)).mem a
      else (ms1.proc.off a).orElse fun _ => prog.literals a) = some x
    rw [hH] at hx
    rw [heap13]
    by_cases hca : (List.range 8).any (fun i => ms1.proc.ctxAddrs (a + i)) = true
    · simp [hca] at hx
    · have hcaf : (List.range 8).any (fun i => ms1.proc.ctxAddrs (a + i)) = false := by
        cases h : (List.range 8).any (fun i => ms1.proc.ctxAddrs (a + i)) <;> simp_all
      simp only [hcaf, Bool.false_eq_true, ↓reduceIte] at hx ⊢
      by_cases hy : ms1.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ H.toNat
      · rw [if_pos hy] at hx
        have hy' : ms1.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ (heapAfter t (gmiOut v0)).toNat :=
          ⟨hy.1, by omega⟩
        rw [if_pos hy']
        have h13 := H.isLt
        rw [memPop, ctxFold_words (by omega) _ _ (fun p hp => ⟨wBound p hp, by
          rcases (sep.2.2.1 p.1 (writtenFields_real _ _ p hp).1).2.1 with h | h <;> omega⟩),
          allocMem_words _ (by omega) hbH (by rw [t13]; omega), hmem,
          words_ret_write h8 (by omega) (by rcases sep.2.1 with hs | hs <;> omega)]
        exact hx
      · rw [if_neg hy] at hx
        have notY : ¬ (ms1.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ (heapAfter t (gmiOut v0)).toNat) := by
          rintro ⟨y1, y2⟩
          obtain ⟨-, w2, -, -⟩ := offSep a (by rw [hx]; rfl)
          rcases w2 with w2 | w2 <;> omega
        rw [if_neg notY]; exact hx
  -- the roots read the same words
  -- the packed arity is 1 (`IsGmi`): the row's `liveX`
  have liveX1 : ((unpackMfa (Arch.x86.arg ms1.m 1)).map (·.2.2)).getD 0 = 1 := by
    have h1 : mfaArity (t.r 6) = 1 := live.2.1.2.2
    have h6 : t.r 6 = ms1.m.regs 6 := treg 6 (by decide) (by decide)
    rw [show Arch.x86.arg ms1.m 1 = ms1.m.regs 6 from rfl, ← h6, unpackMfa_eq]
    simp only [Option.map_some, Option.getD_some, h1]
  have readEq : ∀ n : Nat, n ≤ 1 → ∀ l ∈ machRoots Arch.x86 abiReal prog ms1 (ms1.m.pc + 1) n
      (osBodyWrites [.excClass, .excReason, .excTrace] xWritesX0), s'.read l = ms1.read l := by
    obtain ⟨⟨fs, l0, hrow, ⟨l', hl', hperm⟩, hwalk⟩, roots⟩ := chain rfl
    have regCase : ∀ r ∈ Arch.x86.csrs, s'.read (.reg r) = ms1.read (.reg r) := by
      intro r hr
      simp only [Arch.x86, List.mem_cons, List.not_mem_nil, or_false] at hr
      change s'.m.regs r = ms1.m.regs r
      rcases hr with rfl | rfl | rfl <;> exact reg' _ (by decide) (by decide) (by decide) (by decide)
    intro n hn l hl
    simp only [machRoots, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap,
      List.mem_range] at hl
    rcases hl with ((⟨x, hx, rfl⟩ | ⟨⟨fr, j⟩, hfr, x, hx, rfl⟩) | ⟨f, ⟨hf, hw⟩, rfl⟩) | ⟨i, ⟨hir, hwi⟩, rfl⟩
    · -- this function's row
      rw [hl'] at hx
      rcases objRows_roots hrow x (hperm.mem_iff.mp hx) with ⟨r, hr, rfl⟩ | ⟨o, ho, rfl⟩
      · exact regCase r hr
      · have hin := curIn rfl o (by rw [hl']; exact hx)
        change sp.toNat + o + 8 ≤ ms1.stackTop.toNat at hin
        have eo : (sp + BitVec.ofNat 64 o).toNat = sp.toNat + o := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        change (popRet xr t (gmiOut v0)).mem.read64 (sp + BitVec.ofNat 64 o) =
          ms1.m.mem.read64 (sp + BitVec.ofNat 64 o)
        rw [stackFar (sp + BitVec.ofNat 64 o) (by rw [eo]; omega) (by rw [eo]; omega), hmem]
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
    · -- a caller's row: a root in memory (a slot, or a younger frame's save slot) or a register
      have hfrm : fr ∈ ms1.frames := List.fst_mem_of_mem_zipIdx hfr
      obtain ⟨fs', l1, hrow1, l1', hl1', hperm1⟩ := gcWalk_rows hwalk fr hfrm
      have hx' := hx
      rw [hl1'] at hx
      cases hfl : frameLoc Arch.x86 prog ms1 j (fr.sp + BitVec.ofNat 64 Arch.x86.raPush) x with
      | slot a =>
        obtain ⟨hlo', hhi'⟩ := roots (fr, j) hfr x hx' a hfl
        change sp.toNat ≤ a.toNat at hlo'
        have hTop := ms1.stackTop.isLt
        change (popRet xr t (gmiOut v0)).mem.read64 a = ms1.m.mem.read64 a
        rw [stackFar a (by omega) (by omega), hmem]
        exact read64_ret_write h8 (by omega) (.inr hlo')
      | reg r =>
        rcases objRows_roots hrow1 x (hperm1.mem_iff.mp hx) with ⟨r', hr, rfl⟩ | ⟨o, ho, rfl⟩
        · have e : r = r' := by
            simp only [frameLoc] at hfl
            split at hfl <;> cases hfl
            rfl
          subst e
          exact regCase r hr
        · simp [frameLoc] at hfl
    · -- the `ctx` exception roots are written by the row
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp [osBodyWrites] at hw
    · -- the only live x register, `x0` (`liveX` 1), is written by the row (`xWritesX0`): no
      -- `ctx.x_regs` root
      have hi : i = 0 := by omega
      subst hi
      simp [osBodyWrites, xWritesX0] at hwi
  have regsRel : RegsRelX86 s'.m (popRet xr t (gmiOut v0)) :=
    { tracked := fun _ _ => rfl
      cmp := fun _ _ h => by simp [s', m'] at h
      mem := rfl
      overflow := fun _ h => by simp [s', m'] at h
      xflags := fun _ h => by simp [s', m'] at h }
  have pcRet : (popRet xr t (gmiOut v0)).pc = opAddrOf prog s'.func s'.m.pc := by
    change (t.mem.read64 (t.r 4)).toNat = (prog.retAddr ms1.func (ms1.m.pc + 1)).toNat
    rw [hmem, hr4, Memory.read64_write64_same]
  refine ⟨[(BifRequest.at R.atoms 0 (mfaMod (t.r 6)) (mfaFun (t.r 6)) [v0]).event
    (gmiOut v0)], s', ?_, rfl, rfl, fun h => h, pcRet, regsRel⟩
  have frameRule : ∀ f, CtxReal abiReal f →
      osBodyWrites [.excClass, .excReason, .excTrace] xWritesX0 f = false →
      ctxWord abiReal s' f = ctxWord abiReal ms1 f ∨
        (true = true ∧ (f = .excReason ∨ f = .excTrace ∨ ∃ i, f = .xReg i)) := by
    intro f _ hw
    cases f with
    | stackLimit => exact .inl cwS
    | xExtra => exact .inl cwX
    -- `x1..` are not the row's written fields (`xWritesX0`); a collecting row may change them
    | xReg i => exact .inr ⟨rfl, .inr (.inr ⟨i, rfl⟩)⟩
    | _ => simp [osBodyWrites] at hw
  -- `RowSat` under `ApplyMfaPacked`'s row
  refine ⟨⟨rfl, rfl, rfl, rfl, sp'⟩, running, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    reg' 15 (by decide) (by decide) (by decide) (by decide), fun _ h => absurd h (List.not_mem_nil),
    fun f hf hw => frameRule f hf hw, ?_, ?_, ?_⟩
  · -- the stack
    intro _ a hin _
    refine .inr (.inl ?_)
    obtain ⟨hin1, hin2⟩ := hin
    change sp.toNat ≤ a at hin1
    have e : (BitVec.ofNat 64 a).toNat = a := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    change (popRet xr t (gmiOut v0)).mem.read64 _ = _
    rw [stackFar (BitVec.ofNat 64 a) (by rw [e]; omega) (by rw [e]; omega), hmem]
    exact read64_ret_write h8 (by rw [e]; omega) (by rw [e]; omega)
  · -- a collection that moves nothing
    refine ⟨fun _ => ⟨fun l hl v r => ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => ?_, ?_⟩
    · change FullRepr (heapView Arch.x86 prog s') (s'.read l) v
      rw [readEq _ liveX1.le l hl]; exact r.mono hle
    · change WordsKeep (heapView Arch.x86 prog ms1) (heapView Arch.x86 prog s') _ _
      exact wordsKeep_le hle _
    · intro _
      change WordsKeep (heapView Arch.x86 prog ms1) (heapView Arch.x86 prog s') _ _
      exact wordsKeep_le hle _
    · intro _
      change WordsKeep (heapView Arch.x86 prog ms1) (heapView Arch.x86 prog s') _ _
      exact wordsKeep_le hle _
    · change WordsKeep (heapView Arch.x86 prog ms1) (heapView Arch.x86 prog s') _ _
      exact wordsKeep_le hle _
    · -- `liveX` is the packed arity, 1 (`IsGmi`), within `xRegs`: no overflow roots
      intro k hk
      have h1 : mfaArity (t.r 6) = 1 := live.2.1.2.2
      have h6 : t.r 6 = ms1.m.regs 6 := treg 6 (by decide) (by decide)
      change k < ((unpackMfa (Arch.x86.arg ms1.m 1)).map (·.2.2)).getD 0 - abiReal.xRegs at hk
      rw [show Arch.x86.arg ms1.m 1 = ms1.m.regs 6 from rfl, ← h6, unpackMfa_eq] at hk
      simp only [Option.map_some, Option.getD_some, h1] at hk
      have hx : 1 ≤ abiReal.xRegs := by first | decide | simp [abiReal]
      omega
    · exact ⟨id, fun _ _ => rfl, fun l hl _ => readEq _ liveX1.le l hl⟩
    · intro r hr _
      simp only [Arch.x86, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact reg' _ (by decide) (by decide) (by decide) (by decide)
  · -- `get_module_info/1` runs, returns its list pointer into `x_regs[0]` (overwritten), `rax := xret`
    have hx0 : ctxWord abiReal ms1 (.xReg 0) = t.mem.read64 (x0Addr (t.r 15)) := by
      unfold x0Addr
      rw [treg 15 (by decide) (by decide), hctx']
      exact (ctxKeep (.xReg 0) (show 0 < 16 by decide)).symm
    have hrepr : FullRepr (heapView Arch.x86 prog ms1) (ctxWord abiReal ms1 (.xReg 0)) v0 := by
      rw [hx0]; exact v0spec.mono (emptyView_le _ hp.literals)
    have hxret : prog.xret = BitVec.ofNat 64 xr := by
      have := hp.xret
      rw [lo.xret] at this
      simp only [Option.map_some, Option.some.injEq] at this
      exact this.symm
    have hgmi := live.2.1
    refine ⟨ms1.proc.world, ⟨mfaMod (t.r 6), mfaFun (t.r 6), 1, ?_, ?_⟩, ?_, ⟨rfl, .inl rfl, fun h => h⟩, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · change unpackMfa (ms1.m.regs 6) = _
      rw [← treg 6 (by decide) (by decide), unpackMfa_eq, hgmi.2.2]
    -- arity 1 is below `resolve_call`'s `undef` bound (`xMax`)
    rw [if_pos (show (1 : Nat) < abiReal.xMax by decide)]
    refine ⟨rt.noNif _ _ _ _,
      (by rw [hp.atomName, hp.atomName, hgmi.1, hgmi.2.1]; decide), ?_⟩
    · rw [if_pos (by rw [hp.atomName, hp.atomName, hgmi.1, hgmi.2.1]; decide)]
      refine ⟨[v0], gmiOut v0, ?_, ?_, ?_, ?_⟩
      · exact List.Forall₂.cons hrepr List.Forall₂.nil
      · unfold F0BifCall
        exact Or.inl (by rw [hp.atomName, hp.atomName, hgmi.1, hgmi.2.1, List.length_singleton]; decide)
      · exact (bifStep_callerMod _ _ 0 _).trans (bifStep_gmi rt hm hf _ _ _)
      · -- the outcome: the result over `x_regs[0]`, or `error:badarg` in the exception words
        have hcA := (sep.2.2.1 .excClass trivial).1
        have hrA := (sep.2.2.1 .excReason trivial).1
        rcases gmiOut_cases v0 with hg | hg
        · rw [hg]
          refine ⟨?_, ?_⟩
          · show retWord xr (gmiOut v0) = prog.xret
            rw [hg, hxret]; rfl
          · change FullRepr _ ((popRet xr t (gmiOut v0)).mem.read64
              (ms1.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff (.xReg 0)))) _
            -- the result's 8 words at `H`, now below the heap top `H + 64`
            have e64 : (H + 64).toNat = H.toNat + 64 := by
              rw [BitVec.toNat_add]; have : (64 : BitVec 64).toNat = 64 := rfl; rw [this]; omega
            have h13' : (s'.m.regs 13).toNat = H.toNat + 64 := by
              rw [heap13, hg]; show (t.r 13 + 64).toNat = _; rw [t13, e64]
            have cells : WordsAt (heapView Arch.x86 prog s').stable H.toNat
                (F0.NestedResult.gmiCells H.toNat) := by
              have w := writeWords_wordsAt (F0.NestedResult.gmiCells H.toNat) t.mem H hHal
                (by rw [F0.NestedResult.gmiCells_length]; omega)
              refine wordsAt_congr (fun i hi => ?_) w
              rw [F0.NestedResult.gmiCells_length] at hi
              change (if (List.range 8).any (fun j => ms1.proc.ctxAddrs (H.toNat + 8 * i + j)) = true then none
                else if ms1.proc.youngLo.toNat ≤ H.toNat + 8 * i ∧
                    H.toNat + 8 * i + 8 ≤ (s'.m.regs 13).toNat then
                  Memory.words (popRet xr t (gmiOut v0)).mem (H.toNat + 8 * i) else _) = _
              have hnca : (List.range 8).any (fun j => ms1.proc.ctxAddrs (H.toNat + 8 * i + j)) = false := by
                rw [List.any_eq_false]
                intro j hj
                rw [List.mem_range] at hj
                rw [sep.2.2.2.2.2 (H.toNat + 8 * i + j) (by omega) (by omega)]; decide
              rw [if_neg (by simp [hnca])]
              rw [if_pos ⟨by omega, by rw [h13']; omega⟩, memPop,
                ctxFold_words (by omega) _ _ (fun p hp => ⟨wBound p hp, by
                  rcases (sep.2.2.1 p.1 (writtenFields_real _ _ p hp).1).2.1 with h | h <;>
                    omega⟩), hg]
              show Memory.words (writeWords t.mem (t.r 13)
                (F0.NestedResult.gmiCells (t.r 13).toNat)) _ = _
              rw [t13]
            rw [memPop, hg]
            simp only [writtenFields, ctxFold]
            rw [Memory.read64_write64_same]
            exact F0.NestedResult.gmiCells_repr hHal (by omega) cells
        · rw [hg]
          refine ⟨?_, ?_, ?_, rfl⟩
          · show retWord xr (gmiOut v0) = 0
            rw [hg]; rfl
          · change abiReal.excClassOf ((popRet xr t (gmiOut v0)).mem.read64
              (ms1.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff .excClass))) = _
            rw [memPop, hg]
            simp only [writtenFields, ctxFold]
            rw [read64_far hcA hrA (ctx_apart_cls_rsn ms1.proc.ctxAddr hcA hrA),
              Memory.read64_write64_same]
            rfl
          · change FullRepr _ ((popRet xr t (gmiOut v0)).mem.read64
              (ms1.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff .excReason))) _
            rw [memPop, hg]
            simp only [writtenFields, ctxFold]
            rw [Memory.read64_write64_same]
            exact fullRepr_atom (by decide)
    · rw [if_pos ⟨rfl, rfl⟩]
      refine ⟨[], none, Spec.Runtime.Fetches.done _, ?_, le_refl _, ?_, ?_⟩
      · change List.Forall₂ _ (ms1.proc.mailbox.drop ms1.proc.mailbox.length) _
        rw [List.drop_length, List.map_nil]; exact List.Forall₂.nil
      · change ms1.proc.mbox.ctl =
          (ms1.proc.mbox.arrive (ms1.proc.mailbox.drop ms1.proc.mailbox.length) _).ctl
        rw [List.drop_length]; rfl
      · change ms1.proc.pendingExit = _
        cases ms1.proc.pendingExit <;> rfl
    · intro hs
      obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6⟩ := hs
      refine ⟨?_, ?_, ?_, ?_, by rw [cwH]; exact hs5, fun a ha hlim => ?_⟩
      · change (s'.m.regs 13).toNat ≤ (ctxWord abiReal s' .heapLimit).toNat
        rw [heap13, cwH]; omega
      · change _ ∨ (ctxWord abiReal s' .heapLimit).toNat ≤ _
        rw [cwH]; exact hs2
      · intro f hf
        obtain ⟨a1, a2, a3⟩ := hs3 f hf
        refine ⟨a1, ?_, a3⟩
        change _ ∨ (ctxWord abiReal s' .heapLimit).toNat ≤ _
        rw [cwH]; exact a2
      · change ms1.proc.youngLo.toNat ≤ (s'.m.regs 13).toNat
        rw [heap13]; omega
      · change ms1.proc.ctxAddrs a = false
        exact hs6 a ha (by rwa [cwH] at hlim)
    · rintro _ ⟨hin, hsep⟩
      refine ⟨fun a x hx => ?_, fun a ha => ?_⟩
      · obtain ⟨w1, w2, w3, w4, -⟩ := hsep a (by rw [hx]; rfl)
        change Memory.words (popRet xr t (gmiOut v0)).mem a = some x
        rw [memPop, ctxFold_words w1 _ _ (fun p hp => ⟨wBound p hp, by
            rcases w4 p.1 (writtenFields_real _ _ p hp).1 with h | h <;> omega⟩),
          allocMem_words _ w1 hbH (by rw [t13]; rcases w2 with h | h <;> omega), hmem, words_ret_write h8 w1 (by rcases w3 with w3 | w3 <;> omega)]
        exact hin a x hx
      · obtain ⟨w1, w2, w3, w4⟩ := hsep a ha
        refine ⟨w1, ?_, w3, w4⟩
        change _ ∨ (ctxWord abiReal s' .heapLimit).toNat ≤ a
        rw [cwH]; exact w2
    · rintro _ ⟨hin, hsep⟩
      have ra : ∀ a len, RangeApart abiReal ms1 a len → RangeApart abiReal s' a len := by
        rintro a len ⟨r1, r2, r3, r4⟩
        refine ⟨r1, ?_, r3, r4⟩
        change _ ∨ (ctxWord abiReal s' .heapLimit).toNat ≤ a
        rw [cwH]; exact r2
      have wd : ∀ rc bs, ms1.proc.bins rc = some bs →
          Memory.words s'.m.mem (rc + 32) = Memory.words ms1.m.mem (rc + 32) := by
        intro rc bs hb
        obtain ⟨⟨q1, q2, q3, q4⟩, -⟩ := hsep rc bs hb
        change Memory.words (popRet xr t (gmiOut v0)).mem _ = _
        rw [memPop, ctxFold_words (by omega) _ _ (fun p hp => ⟨wBound p hp, by
          rcases q4 p.1 (writtenFields_real _ _ p hp).1 with h | h <;> omega⟩),
          allocMem_words _ (by omega) hbH (by rw [t13]; rcases q2 with h | h <;> omega), hmem]
        exact words_ret_write h8 (by omega) (by rcases q3 with q3 | q3 <;> omega)
      refine ⟨fun rc bs hb => ?_, fun rc bs hb => ?_⟩
      · obtain ⟨d, hd, hbytes⟩ := hin rc bs hb
        refine ⟨d, by rw [wd rc bs hb]; exact hd, fun i hi => ?_⟩
        obtain ⟨-, hpay⟩ := hsep rc bs hb
        obtain ⟨p1, p2, p3, p4⟩ := hpay d hd
        change (popRet xr t (gmiOut v0)).mem _ = _
        have e : (BitVec.ofNat 64 (d.toNat + i)).toNat = d.toNat + i := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        rw [memPop, ctxFold_byte _ _ (fun p hp => ⟨wBound p hp, by
          rw [e]; rcases p4 p.1 (writtenFields_real _ _ p hp).1 with h | h <;> omega⟩),
          allocMem_byte _ hbH (by rw [t13, e]; rcases p2 with h | h <;> omega), hmem]
        rw [byte_ret_write h8 (by rw [e]; rcases p3 with p3 | p3 <;> omega)]
        exact hbytes i hi
      · obtain ⟨h1, h2⟩ := hsep rc bs hb
        refine ⟨ra _ _ h1, fun d hd => ra _ _ (h2 d (by rw [← wd rc bs hb]; exact hd))⟩
    · -- the overflow x registers: the call writes the return slot and `ctx` words, none of them
      intro hpl j hj _
      left
      obtain ⟨pin, hpy, hc⟩ := hpl
      have hsl := ms1.stackLo.isLt
      have e : (ctxWord abiReal ms1 .xExtra + BitVec.ofNat 64 (8 * j)).toNat =
          (ctxWord abiReal ms1 .xExtra).toNat + 8 * j := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * j) (by omega),
          Nat.mod_eq_of_lt (by omega)]
      unfold xExtraWord
      rw [cwX]
      change (popRet xr t (gmiOut v0)).mem.read64 _ = _
      rw [farKeep _ (by rw [e]; omega) (fun f hf => by
        rcases hc f hf with h | h
        · right; rw [e]; omega
        · left; rw [e]; omega),
        allocFar _ (by rw [e]; omega) (by rw [e]; rcases hpy with h | h <;> omega),
        hmem]
      exact read64_ret_write h8 (by rw [e]; omega) (.inl (by rw [e]; omega))
    · rintro ⟨⟨pin, young, ctxs, offs, bins⟩, bsep⟩
      have wd : ∀ rc bs, ms1.proc.bins rc = some bs →
          Memory.words s'.m.mem (rc + 32) = Memory.words ms1.m.mem (rc + 32) := by
        intro rc bs hb
        obtain ⟨⟨q1, q2, q3, q4⟩, -⟩ := bsep rc bs hb
        change Memory.words (popRet xr t (gmiOut v0)).mem _ = _
        rw [memPop, ctxFold_words (by omega) _ _ (fun p hp => ⟨wBound p hp, by
          rcases q4 p.1 (writtenFields_real _ _ p hp).1 with h | h <;> omega⟩),
          allocMem_words _ (by omega) hbH (by rw [t13]; rcases q2 with h | h <;> omega), hmem]
        exact words_ret_write h8 (by omega) (by rcases q3 with q3 | q3 <;> omega)
      refine ⟨by rw [cwX]; exact pin, by rw [cwX, cwH]; exact young,
        fun f hf => by rw [cwX]; exact ctxs f hf, fun a x hx => by rw [cwX]; exact offs a x hx,
        fun rc bs hb => ?_⟩
      obtain ⟨r1, r2⟩ := bins rc bs hb
      exact ⟨by rw [cwX]; exact r1, fun d hd => by rw [cwX]; exact r2 d ((wd rc bs hb).symm.trans hd)⟩
    · rintro ⟨pin, young, ctxs⟩
      exact ⟨by rw [cwX]; exact pin, by rw [cwX, cwH]; exact young,
        fun f hf => by rw [cwX]; exact ctxs f hf⟩
    · -- HEAP-ALIGN: the thunk return leaves the heap register at `H` or `H + 64`, `H` aligned.
      intro _
      refine (congrArg (fun x : BitVec 64 => x.toNat % 8) heap13).trans ?_
      generalize gmiOut v0 = out
      cases out with
      | returned _ =>
        show (t.r 13 + 64).toNat % 8 = 0
        have e : (64 : BitVec 64).toNat = 64 := rfl
        rw [t13, BitVec.toNat_add, e]
        omega
      | raised _ =>
        show (t.r 13).toNat % 8 = 0
        rw [t13]; exact hHal


/-! ### The clause, the edges and the marks, for any such object -/

/-- At a thunk entry the runtime runs (`Live`), the model has the BIF's edge and does not fail-stop. -/
theorem edge_of_live (rt : LiveRt obj R) (w : World) {s : X86St} (hl : Live obj s) :
    ∃ out, EventEdge (x86LTSR obj.text obj.relocs dataAddr) (liveAbi obj xr ends) R
        (x86RedsBackend obj.text) obj.redsSites ⟨s, w⟩ out
        ⟨popRet xr s (gmiOut hl.2.2.choose), w⟩ ∧
      ¬ (liveAbi obj xr ends).failStopAt s := by
  have hcall : liveCall obj s = some ⟨mfaMod (s.r 6), mfaFun (s.r 6), [hl.2.2.choose]⟩ := by
    unfold liveCall; rw [dif_pos hl]
  obtain ⟨hm, hf⟩ := gmi_names hl.2.1
  refine ⟨_, EventEdge.bif (I := x86LTSR obj.text obj.relocs dataAddr)
    (abi := liveAbi obj xr ends) (runtime := R) (reds := x86RedsBackend obj.text)
    (costs := obj.redsSites) (world := w) hcall (bifStep_gmi rt hm hf _ _ _) rfl, fun h => ?_⟩
  have h2 : liveCall obj s = none := h.2.1
  rw [hcall] at h2
  cases h2

/-- At a yield thunk's entry the model suspends and resumes the process and does not fail-stop. -/
theorem edge_of_yield (w : World) {s : X86St} (hy : AtYield obj s) :
    EventEdge (x86LTSR obj.text obj.relocs dataAddr) (liveAbi obj xr ends) R
        (x86RedsBackend obj.text) obj.redsSites ⟨s, w⟩ [.evGcSafepoint 0] ⟨yieldRet s, w⟩ ∧
      ¬ (liveAbi obj xr ends).failStopAt s :=
  ⟨EventEdge.gc (I := x86LTSR obj.text obj.relocs dataAddr) (abi := liveAbi obj xr ends)
    (runtime := R) (reds := x86RedsBackend obj.text) (costs := obj.redsSites)
    (world := w) (words := 0) (t := yieldRet s)
    (show (liveAbi obj xr ends).gcAt s 0 (yieldRet s) from ⟨hy, rfl, rfl⟩), fun h => h.2.2 hy⟩

/-- Away from the thunk entries the model marks no runtime event and does not fail-stop. -/
theorem quiet_far {s : X86St} (far : ∀ off, s.pc ≠ externPc off) :
    (liveAbi obj xr ends).bifAt s = none ∧ (∀ words t, ¬ (liveAbi obj xr ends).gcAt s words t) ∧
      (∀ event world next t, ¬ (liveAbi obj xr ends).otherEvent s event world next t) ∧
      ¬ (liveAbi obj xr ends).failStopAt s := by
  refine ⟨?_, fun _ _ h => ?_, fun _ _ _ _ h => h, fun h => ?_⟩
  · change liveCall obj s = none
    unfold liveCall
    split
    · rename_i hl
      obtain ⟨⟨off, h, -⟩, -⟩ := hl
      exact (far off h).elim
    · rfl
  · obtain ⟨⟨off, h, -⟩, -⟩ := h
    exact far off h
  · obtain ⟨⟨off, _, h, -⟩, -⟩ := h
    exact far off h

theorem codeQuiet_of (lo : LiveObj obj xr) :
    CodeQuiet x86View (liveAbi obj xr ends) obj.text.length := by
  intro s lt
  change s.pc < _ at lt
  have below := lo.below
  have far : ∀ off, s.pc ≠ externPc off := by
    intro off h
    unfold externPc at h
    unfold bootRetNat at below
    omega
  have ne : s.pc ≠ bootRetNat := by omega
  obtain ⟨q1, q2, q3, q4⟩ := quiet_far far
  exact ⟨q1, q2, q3, fun _ h => ne h.1, fun _ h => ne h.1, q4⟩

/-- The landing is no thunk entry. -/
theorem landing_far {s : X86St} (hpc : s.pc = bootRetNat) (off : Nat) : s.pc ≠ externPc off := by
  intro h
  rw [hpc] at h
  unfold externPc bootRetNat at h
  omega

/-- The landing: `modelF0`'s (the return and exit relations are the same), quiet there; `ends` marks a
kill there exactly when the runtime holds a fetched exit. -/
theorem returnLanding_of (lo : LiveObj obj xr)
    (killed : ∀ s w, s.pc = bootRetNat → (ends s w .killed ↔ (R.fetchedExit w).isSome)) :
    ReturnLanding x86View (liveAbi obj xr ends) R Arch.x86 abiReal noLiterals obj.text.length
      bootRetBV.toNat :=
  have f0 := returnLanding_ofF0 (abi := liveAbi obj xr ends) (runtime := R) rfl rfl
    (fun _ hpc => quiet_far (landing_far hpc)) killed
  { outside := by rw [bootRetBV_toNat]; exact Nat.le_of_lt lo.below
    notThunk := f0.notThunk
    quiet := f0.quiet
    done := f0.done
    killed := f0.killed
    nonValue := f0.nonValue
    repr := f0.repr
    exitSound := f0.exitSound }

theorem failStopScope_of :
    FailStopScope x86View (liveAbi obj xr ends) (RelocAtX86 obj.relocs) :=
  fun _ h => h.1

/-! ## objF0's model -/

/-- Where the environment ends the process (ENV-END `killed`, NO-EXIT-SIGNAL's joint witness, lead
12-18 14:20): the kill is marked at the yield thunk's entry, where the killing exit the runtime has
delivered is fetched (world `false`: the exit is still queued), and at the landing once it has been
fetched (`true`). -/
def endsLive : X86St → Bool → EnvEnd → Prop := fun s w e =>
  e = .killed ∧ ((AtYield objF0 s ∧ w = false) ∨ (s.pc = bootRetNat ∧ w = true))

/-- `liveAbi` on objF0, the kill marked by `endsLive`. -/
noncomputable def abiLive : EventABI X86St Bool := liveAbi objF0 xretOffF0 endsLive

/-- The runtime: `runtimeF0`'s atoms, a BIF returning `[{ok, <<"x">>}]`, or raising `error:badarg`
on `0`; and a killing exit signal (`NO-EXIT-SIGNAL`'s joint witness). The world is whether it has been
fetched: in `false` it has reached the process and is still queued (`Runtime.pendingExit`), the next
fetch delivers it (`runtimeLive_reached_by_fetch`), and from then on (`true`) the process holds it
(`Runtime.fetchedExit`). -/
def runtimeLive : Runtime Bool where
  atoms := runtimeF0.atoms
  tryClauseAtom := runtimeF0.tryClauseAtom
  exceptionExitAtom := runtimeF0.exceptionExitAtom
  infinityAtom := runtimeF0.infinityAtom
  timeoutValueAtom := runtimeF0.timeoutValueAtom
  allAtom := runtimeF0.allAtom
  badfieldAtom := runtimeF0.badfieldAtom
  novalueAtom := runtimeF0.novalueAtom
  atomNames := objF0.atoms
  invokeBif := fun w req => (gmiOut (req.args.headD .nil), w)
  send := fun w _ _ _ => (.returned .nil, w)
  fetch := fun w _ => ({ exit := if w then none else some .nil }, true)
  pendingExit := fun w => if w then none else some .nil
  fetchedExit := fun w => if w then some .nil else none

/-- The oracle's "reached" is the fetch's delivery: in every world a fetch the call makes
delivers exactly the exit the oracle reads (the link `NO-EXIT-SIGNAL`'s joint witness states). -/
theorem runtimeLive_reached_by_fetch (w : Bool) (pid : EntityId) :
    runtimeLive.pendingExit w = (runtimeLive.fetch w pid).1.exit := rfl

/-- The held exit follows the fetches (`ArrivalsOk.exitKept`). -/
theorem runtimeLive_exitKept (w : Bool) (pid : EntityId) :
    runtimeLive.fetchedExit (runtimeLive.fetch w pid).2 =
      (runtimeLive.fetchedExit w).orElse fun _ => (runtimeLive.fetch w pid).1.exit := by
  cases w <;> rfl

/-- A BIF leaves `runtimeLive`'s world as it was. -/
theorem runtimeLive_bifStep_world (w : Bool) (callerMod modAtom funAtom : Nat) (args : List FullVal) :
    (runtimeLive.bifStep w callerMod modAtom funAtom args).2.1 = w := by
  unfold Runtime.bifStep
  cases pureOutcome runtimeLive.atomNames modAtom funAtom args <;> rfl

/-- A BIF of `runtimeLive` answers the same in both worlds. -/
theorem runtimeLive_bifStep_outcome (w w' : Bool) (callerMod modAtom funAtom : Nat)
    (args : List FullVal) :
    (runtimeLive.bifStep w' callerMod modAtom funAtom args).1 =
      (runtimeLive.bifStep w callerMod modAtom funAtom args).1 := by
  unfold Runtime.bifStep
  cases pureOutcome runtimeLive.atomNames modAtom funAtom args <;> rfl

/-- `ArrivalsOk` on any admission set. -/
theorem arrivalsOk_live {admitted : Nat → Nat → Nat → Prop} : runtimeLive.ArrivalsOk admitted where
  fetchLocal _ w w' _ _ _ _ _ _ _ := runtimeLive_bifStep_outcome w w' _ _ _ _
  exitFetched w pid _ h := (runtimeLive_reached_by_fetch w pid).symm.trans h
  exitKept := runtimeLive_exitKept
  bifKeepsExit w _ _ _ _ _ := by rw [runtimeLive_bifStep_world]
  sendKeepsExit _ _ _ _ := rfl

noncomputable def modelLive : NativeModel X86St Bool :=
  ⟨abiLive, runtimeLive, linkF0, exportBootF0.boot⟩

/-! ### Facts about the object -/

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

theorem liveObj_f0 : LiveObj objF0 xretOffF0 where
  relocSym := reloc_sym_unique
  noSite off := by
    change (([(12, 1), (83, 1)] : List (Nat × Nat)).find? (fun s => s.1 == externPc off)).map (·.2)
      = none
    have h1 : ((12 : Nat) == externPc off) = false := by
      rw [beq_eq_false_iff_ne]; unfold externPc; omega
    have h2 : ((83 : Nat) == externPc off) = false := by
      rw [beq_eq_false_iff_ne]; unfold externPc; omega
    simp [List.find?, h1, h2]
  xret := objF0_xret
  below := text_below_landing

theorem liveRt_f0 : LiveRt objF0 runtimeLive := ⟨rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-! ## The witness -/

/-- **`THUNK-RETURN` on a model whose runtime returns** (R10, `THUNK-RETURN-NONDEGENERATE`): every
program the object describes, every call site the clause admits. At an `applySym` thunk entry
with `erlang:get_module_info/1` packed in `rsi` and an immediate in `x_regs[0]`, the edge clause
runs: the native return, the result laid out at the heap top and its list pointer over the
argument in `x_regs[0]`, is a `RowSat` successor of the call under `ApplyMfaPacked`'s row: the
heap view only grows (`hle`), the result's words lie in `[youngLo, heap_limit)` apart from the
stack, `ctx`, the old generation and the binaries (`Separated` with `youngLo ≤ r13`, `HeapRoom`,
`InMem`), and `x_regs[0]` represents `[{ok, <<"x">>}]` (`NestedResult.gmiCells_repr`). -/
theorem thunkReturn_live :
    General.ThunkReturnAllX86 (obj := objF0) modelLive bootRetBV noLiterals := by
  intro prog tbl hp c off hrel t ms1 hpc running hc csok _pre sep hctx _lim hlo hhi _guard inmem _pend _env _al chain enter
  obtain ⟨hr, hn, he, hl⟩ := live_thunk liveObj_f0 liveRt_f0 prog tbl hp c off hrel t ms1 hpc running hc csok sep hctx hlo hhi
    (fun h => ⟨(chain h).1, (chain h).2.1⟩) (fun h => (chain h).2.2) inmem enter
  exact ⟨hr, hn, he, hl, fun h => nomatch h.1⟩

/-- The packed MFA of `erlang:get_module_info/1` (`m | f << 16 | arity << 32`, atoms 25 and 34). -/
def gmiKey : BitVec 64 := BitVec.ofNat 64 (25 + 34 * 65536 + 4294967296)

/-- The aligned words of `liveState`: `ctx.heap_limit` (`ctx + 0x08`) a page above the heap top
`0`, every other word `nil`. -/
def liveWords (a : Nat) : BitVec 64 :=
  if a = BeamcProofs.Top.LoadsImageWitness.ctxBase + 0x08 then BitVec.ofNat 64 4096
  else BitVec.ofNat 64 termNil.toNat

/-- A native state at the thunk entry of the relocation at 38 (`module_info/0`'s call), the key
in `rsi`, `ctx` at `ctxBase`, the heap top `r13` at `0` with a page of room below
`heap_limit`, every other aligned word `nil`. -/
noncomputable def liveState : X86St :=
  { pc := externPc 38,
    r := fun i => if i = 6 then gmiKey
      else if i = 15 then BitVec.ofNat 64 BeamcProofs.Top.LoadsImageWitness.ctxBase else 0,
    flags := ⟨none, none, none, none, none⟩,
    mem := BeamcProofs.Top.LoadsImageWitness.wordMem liveWords }

theorem liveState_r13 : liveState.r 13 = 0 := by simp [liveState]

theorem liveState_x0 : (x0Addr (liveState.r 15)).toNat =
    BeamcProofs.Top.LoadsImageWitness.ctxBase + 0x68 := by
  simp [x0Addr, liveState, BeamcProofs.Top.LoadsImageWitness.ctxBase, abiReal]

theorem liveState_limit : (liveState.r 15 + BitVec.ofNat 64 (abiReal.ctxOff .heapLimit)).toNat =
    BeamcProofs.Top.LoadsImageWitness.ctxBase + 0x08 := by
  change (BitVec.ofNat 64 BeamcProofs.Top.LoadsImageWitness.ctxBase + BitVec.ofNat 64 8).toNat = _
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BeamcProofs.Top.LoadsImageWitness.ctxBase]

/-- A state whose `r13` is `0` and whose `heap_limit` word is `liveWords`' has room. -/
theorem room_of {s : X86St} (h13 : s.r 13 = 0)
    (lim : (s.mem.read64 (s.r 15 + BitVec.ofNat 64 (abiReal.ctxOff .heapLimit))) =
      BitVec.ofNat 64 4096) : HeapRoom s := by
  refine ⟨by rw [h13]; rfl, ?_⟩
  rw [h13, lim]; decide

set_option maxHeartbeats 2000000 in
theorem liveState_live : Live objF0 liveState := by
  refine ⟨⟨38, rfl, ?_⟩, ?_, ⟨.nil, ?_, ?_⟩⟩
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
    have hmem : liveState.mem = BeamcProofs.Top.LoadsImageWitness.wordMem liveWords := rfl
    rw [hmem, BeamcProofs.Top.LoadsImageWitness.read64_wordMem _ _ al, liveState_x0]
    unfold liveWords
    rw [if_neg (by unfold BeamcProofs.Top.LoadsImageWitness.ctxBase; omega)]
    exact fullRepr_nil
  · refine room_of liveState_r13 ?_
    have hmem : liveState.mem = BeamcProofs.Top.LoadsImageWitness.wordMem liveWords := rfl
    rw [hmem, BeamcProofs.Top.LoadsImageWitness.read64_wordMem _ _
      (by rw [liveState_limit]; simp [BeamcProofs.Top.LoadsImageWitness.ctxBase]), liveState_limit]
    unfold liveWords; rw [if_pos rfl]

theorem functional_of_eq {h : HeapView} {w w' : BitVec 64} {v v' : FullVal}
    (r : FullRepr h w v) (e : w = w') (r' : FullRepr h w' v') : v = v' := by
  subst e; exact FullRepr.functional r r'

theorem choose_nil {obj : Image} {s : X86St} (hl : Live obj s)
    (hw : s.mem.read64 (x0Addr (s.r 15)) = BitVec.ofNat 64 termNil.toNat) :
    hl.2.2.choose = .nil :=
  functional_of_eq hl.2.2.choose_spec.1 hw fullRepr_nil

/-- `choose_nil` for the argument `0`. -/
theorem choose_zero {obj : Image} {s : X86St} (hl : Live obj s)
    (hw : s.mem.read64 (x0Addr (s.r 15)) = BitVec.ofNat 64 (encodeSmall 0).toNat) :
    hl.2.2.choose = .int 0 :=
  functional_of_eq hl.2.2.choose_spec.1 hw
    (fullRepr_small (by unfold IsFixnum fixMin fixMax; norm_num))

/-- `liveState`'s argument is `[]`. -/
theorem liveState_arg :
    liveState.mem.read64 (x0Addr (liveState.r 15)) = BitVec.ofNat 64 termNil.toNat := by
  have al : (x0Addr (liveState.r 15)).toNat % 8 = 0 := by
    simp [x0Addr, liveState, BeamcProofs.Top.LoadsImageWitness.ctxBase, abiReal]
  have hmem : liveState.mem = BeamcProofs.Top.LoadsImageWitness.wordMem liveWords := rfl
  rw [hmem, BeamcProofs.Top.LoadsImageWitness.read64_wordMem _ _ al, liveState_x0]
  unfold liveWords
  rw [if_neg (by unfold BeamcProofs.Top.LoadsImageWitness.ctxBase; omega)]

/-- **The runtime returns** (non-degeneracy): at the thunk entry of objF0's `module_info/0`
call, `modelLive` has a native edge (the `get_module_info/1` call and its return to the word at
`rsp`; `liveState` has `nil` there, no return address: `F0/NestedHop.lean` `nested_hop_f0` has the
return to the call's next op, from a call state), the return overwrites `x_regs[0]` with a word other than the argument's, and the
instance does not fail-stop there, in either world. With `thunkReturn_live`, every MachEv call state that state
enters from has a `RowSat` successor that edge represents. -/
theorem live_returns (w : Bool) :
    ∃ out, EventEdge (x86LTSR objF0.text objF0.relocs dataAddr) abiLive runtimeLive
        (x86RedsBackend objF0.text) objF0.redsSites ⟨liveState, w⟩ out
        ⟨popRet xretOffF0 liveState (.returned F0.NestedResult.gmiResult), w⟩ ∧
      (popRet xretOffF0 liveState (.returned F0.NestedResult.gmiResult)).mem.read64
          (x0Addr (liveState.r 15)) ≠
        liveState.mem.read64 (x0Addr (liveState.r 15)) ∧
      ¬ abiLive.failStopAt liveState := by
  have hl := liveState_live
  have hw := liveState_arg
  have hout : gmiOut hl.2.2.choose = .returned F0.NestedResult.gmiResult := by
    rw [choose_nil hl hw]; rfl
  obtain ⟨out, edge, quiet⟩ := edge_of_live (dataAddr := dataAddr) (xr := xretOffF0)
    (ends := endsLive) liveRt_f0 w hl
  rw [hout] at edge
  refine ⟨out, edge, ?_, quiet⟩
  · change (ctxFold (liveState.r 15) (allocMem liveState (.returned F0.NestedResult.gmiResult))
      [(.xReg 0, BitVec.ofNat 64 ((liveState.r 13).toNat + 49))]).read64 _ ≠ _
    simp only [ctxFold]
    rw [show liveState.r 15 + BitVec.ofNat 64 (abiReal.ctxOff (.xReg 0)) = x0Addr (liveState.r 15)
      from rfl, Memory.read64_write64_same, hw, liveState_r13]
    decide

/-- The word of the atom `badarith` (atom 6), an earlier exception's reason. -/
def badarithWord : BitVec 64 := BitVec.ofNat 64 (encodeAtom 6).toNat

/-- `liveState` with the argument `0` in `x_regs[0]` and an earlier `error:badarith` still in
`ctx` (class `2`, reason `badarith`). -/
noncomputable def raiseState : X86St :=
  { liveState with
    mem := BeamcProofs.Top.LoadsImageWitness.wordMem (fun a =>
      if a = BeamcProofs.Top.LoadsImageWitness.ctxBase + 0x68 then
        BitVec.ofNat 64 (encodeSmall 0).toNat
      else if a = BeamcProofs.Top.LoadsImageWitness.ctxBase + 0x38 then badarithWord
      else if a = BeamcProofs.Top.LoadsImageWitness.ctxBase + 0x30 then BitVec.ofNat 64 2
      else liveWords a) }

theorem raiseState_word (o : Nat) (ho : o < 0x100) (al : o % 8 = 0) :
    raiseState.mem.read64 (raiseState.r 15 + BitVec.ofNat 64 o) =
      (if BeamcProofs.Top.LoadsImageWitness.ctxBase + o = BeamcProofs.Top.LoadsImageWitness.ctxBase + 0x68 then
        BitVec.ofNat 64 (encodeSmall 0).toNat
      else if BeamcProofs.Top.LoadsImageWitness.ctxBase + o = BeamcProofs.Top.LoadsImageWitness.ctxBase + 0x38 then badarithWord
      else if BeamcProofs.Top.LoadsImageWitness.ctxBase + o = BeamcProofs.Top.LoadsImageWitness.ctxBase + 0x30 then BitVec.ofNat 64 2
      else liveWords (BeamcProofs.Top.LoadsImageWitness.ctxBase + o)) := by
  have e : (raiseState.r 15 + BitVec.ofNat 64 o).toNat = BeamcProofs.Top.LoadsImageWitness.ctxBase + o := by
    change (BitVec.ofNat 64 BeamcProofs.Top.LoadsImageWitness.ctxBase + BitVec.ofNat 64 o).toNat = _
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BeamcProofs.Top.LoadsImageWitness.ctxBase]
    omega
  change (BeamcProofs.Top.LoadsImageWitness.wordMem _).read64 _ = _
  rw [BeamcProofs.Top.LoadsImageWitness.read64_wordMem _ _ (by rw [e]; simp [BeamcProofs.Top.LoadsImageWitness.ctxBase]; omega), e]

set_option maxHeartbeats 2000000 in
theorem raiseState_live : Live objF0 raiseState := by
  refine ⟨liveState_live.1, liveState_live.2.1, ⟨.int 0, ?_, ?_⟩⟩
  · change FullRepr emptyView (raiseState.mem.read64 (raiseState.r 15 + BitVec.ofNat 64 0x68)) _
    rw [raiseState_word 0x68 (by decide) (by decide), if_pos rfl]
    exact fullRepr_small (by unfold IsFixnum fixMin fixMax; norm_num)
  · refine room_of liveState_r13 ?_
    change raiseState.mem.read64 (raiseState.r 15 + BitVec.ofNat 64 0x08) = _
    rw [raiseState_word 0x08 (by decide) (by decide)]
    unfold liveWords BeamcProofs.Top.LoadsImageWitness.ctxBase
    simp

/-- `raiseState`'s argument is `0`. -/
theorem raiseState_arg :
    raiseState.mem.read64 (x0Addr (raiseState.r 15)) = BitVec.ofNat 64 (encodeSmall 0).toNat :=
  (raiseState_word 0x68 (by decide) (by decide)).trans (if_pos rfl)

/-- **The runtime raises over an earlier exception** (non-degeneracy of the raised branch, P0#3):
at the same thunk entry with the argument `0` and an earlier `error:badarith` in `ctx`,
`modelLive`'s edge raises `error:badarg`: the reason word goes from `badarith` (a value the old
word represents) to `badarg`. With `thunkReturn_live`, that return too is a `RowSat` successor
of the call: `Relocated` skips the exception roots the row writes. -/
theorem live_raises :
    ∃ out, EventEdge (x86LTSR objF0.text objF0.relocs dataAddr) abiLive runtimeLive
        (x86RedsBackend objF0.text) objF0.redsSites ⟨raiseState, false⟩ out
        ⟨popRet xretOffF0 raiseState (.raised badargExc), false⟩ ∧
      FullRepr emptyView (raiseState.mem.read64
        (raiseState.r 15 + BitVec.ofNat 64 (abiReal.ctxOff .excReason))) (.atom 6) ∧
      (popRet xretOffF0 raiseState (.raised badargExc)).mem.read64
          (raiseState.r 15 + BitVec.ofNat 64 (abiReal.ctxOff .excReason)) = badargWord ∧
      badargWord ≠ badarithWord ∧
      ¬ abiLive.failStopAt raiseState := by
  have hl := raiseState_live
  have hv : hl.2.2.choose = .int 0 := choose_zero hl raiseState_arg
  have hout : gmiOut hl.2.2.choose = .raised badargExc := by rw [hv]; rfl
  obtain ⟨out, edge, quiet⟩ := edge_of_live (dataAddr := dataAddr) (xr := xretOffF0)
    (ends := endsLive) liveRt_f0 false hl
  rw [hout] at edge
  refine ⟨out, edge, ?_, ?_, by decide, quiet⟩
  · change FullRepr emptyView (raiseState.mem.read64 (raiseState.r 15 + BitVec.ofNat 64 0x38)) _
    rw [raiseState_word 0x38 (by decide) (by decide), if_neg (by decide), if_pos rfl]
    exact fullRepr_atom (by decide)
  · change (ctxFold (raiseState.r 15) raiseState.mem
      [(.excClass, BitVec.ofNat 64 2), (.excReason, badargWord)]).read64 _ = _
    simp only [ctxFold]
    exact Memory.read64_write64_same _ _ _


/-! ## The yield resumes -/

/-- A native state at the thunk entry of the relocation at 60 (objF0's first `beamrt_yield_thunk`
call, its rel32 field at 60..64), the return address `64` (the op after that call) on the stack
at `rsp`. -/
noncomputable def yieldState : X86St :=
  { pc := externPc 60,
    r := fun i => if i = 4 then BitVec.ofNat 64 BeamcProofs.Top.LoadsImageWitness.spAt
      else if i = 15 then BitVec.ofNat 64 BeamcProofs.Top.LoadsImageWitness.ctxBase else 0,
    flags := ⟨none, none, none, none, none⟩,
    mem := BeamcProofs.Top.LoadsImageWitness.wordMem (fun _ => BitVec.ofNat 64 64) }

theorem yieldState_at : AtYield objF0 yieldState := by
  refine ⟨60, rfl, ?_⟩
  refine ⟨⟨60#u32, "beamrt_yield_thunk", .X86PcRel32, (-4)#i64⟩, ?_, rfl, rfl, rfl, rfl⟩
  rw [objF0_relocs']; simp

/-- **The yield is no fail-stop** (non-degeneracy of the Yield row): at the thunk entry of
objF0's `beamrt_yield_thunk` call, `modelLive` suspends the process (the safepoint edge, its
`evGcSafepoint` erased like the row's `evYield`) and resumes it at the op after the call (`64`),
and the instance does not fail-stop there. With `thunkReturn_live` (`live_yield`), that resume is
a `RowSat` successor of every MachEv call state the entry represents, under `CallRt Yield`'s row. -/
theorem live_yields :
    EventEdge (x86LTSR objF0.text objF0.relocs dataAddr) abiLive runtimeLive
        (x86RedsBackend objF0.text) objF0.redsSites ⟨yieldState, false⟩ [.evGcSafepoint 0]
        ⟨yieldRet yieldState, false⟩ ∧
      (yieldRet yieldState).pc = 64 ∧ ¬ abiLive.failStopAt yieldState := by
  obtain ⟨edge, quiet⟩ := edge_of_yield (dataAddr := dataAddr) (xr := xretOffF0) (R := runtimeLive)
    (ends := endsLive) false yieldState_at
  refine ⟨edge, ?_, quiet⟩
  change ((BeamcProofs.Top.LoadsImageWitness.wordMem (fun _ => BitVec.ofNat 64 64)).read64
    (BitVec.ofNat 64 BeamcProofs.Top.LoadsImageWitness.spAt)).toNat = 64
  rw [BeamcProofs.Top.LoadsImageWitness.read64_wordMem _ _ (by
    simp [BeamcProofs.Top.LoadsImageWitness.spAt, BeamcProofs.Top.LoadsImageWitness.stackEnd])]
  rfl

/-! ## The joint `LoadsImage` witness -/

theorem runtimeLive_agrees : RuntimeAtomsAgree objF0.atoms runtimeLive where
  erlang := Or.inl (by decide)
  loadNif := Or.inr ⟨by decide, by decide⟩
  tryClause := Or.inl (by decide)
  exceptionExit := Or.inr ⟨by decide, by decide⟩
  infinity := Or.inr ⟨by decide, by decide⟩
  timeoutValue := Or.inr ⟨by decide, by decide⟩
  all := Or.inl (by decide)
  badfield := Or.inr ⟨by decide, by decide⟩
  novalue := Or.inr ⟨by decide, by decide⟩
  names := rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- `CallRt Yield`'s thunk is `beamrt_yield_thunk`. -/
theorem yield_callee_sym : x86CalleeSym (.rt .Yield) = yieldSym := by
  have hrt : abi_names.native_thunk.NativeThunk.from_rt .Yield = ok .Yield := by
    unfold abi_names.native_thunk.NativeThunk.from_rt; rfl
  obtain ⟨g, hg⟩ : ∃ g, abi_names.native_thunk.NativeThunk.func_id .Yield = ok g := by
    unfold abi_names.native_thunk.NativeThunk.func_id
    rw [thunk_first_func_id]
    simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
      rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
      Result.ofOption, lift, IScalar.hcast_val_eq]
  have hid := rtIdOf_eq hrt hg
  change symOfId (rtIdOf .Yield) = yieldSym
  rw [hid]
  suffices hS : abi_names.native_thunk.thunk_symbol g = ok (some yieldSym) by
    have hex : ∃ S, abi_names.native_thunk.thunk_symbol g = ok (some S) := ⟨_, hS⟩
    unfold symOfId
    rw [dif_pos hex]
    exact Option.some.inj (Result.ok_injective (hex.choose_spec.symm.trans hS))
  unfold abi_names.native_thunk.NativeThunk.func_id at hg
  rw [thunk_first_func_id] at hg
  simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
    rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
    Result.ofOption, lift, IScalar.hcast_val_eq] at hg
  subst hg
  unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol
  rw [thunk_first_func_id]
  simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
    UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
    alloc.string.String.Insts.CoreConvertFromShared0Str.from, yieldSym, strText_toStr]

/-- `beamrt_yield_thunk` may end the process (its row `mayExit`). -/
theorem yield_mayExitSym : OpFactsX86Cert.mayExitSym yieldSym :=
  ⟨.rt .Yield, rfl, yield_callee_sym⟩

/-- **Q5** on `modelLive`: the kill is marked at a relocated call to the yield thunk, whose row may
exit, in the world where a killing exit has reached the process, and at the landing in the world
where it has been fetched. -/
theorem envEndScope_live :
    EnvEndScope x86View abiLive runtimeLive (RelocAtX86 objF0.relocs) bootRetBV.toNat := by
  rintro s w e ⟨rfl, ⟨⟨off, hpc, hrel⟩, rfl⟩ | ⟨hpc, rfl⟩⟩
  · exact .inr ⟨off, hpc, yieldSym, hrel, yield_mayExitSym, rfl⟩
  · exact .inl ⟨by rw [bootRetBV_toNat]; exact hpc, rfl, rfl⟩

/-- The landing on `modelLive`: killed once the exit has been fetched. -/
theorem returnLanding_live :
    ReturnLanding x86View abiLive runtimeLive Arch.x86 abiReal noLiterals objF0.text.length
      bootRetBV.toNat :=
  returnLanding_of liveObj_f0 fun s w hpc => by
    constructor
    · rintro ⟨-, ⟨⟨off, h, -⟩, -⟩ | ⟨-, rfl⟩⟩
      · exact (landing_far hpc off h).elim
      · rfl
    · intro h
      cases w with
      | false => cases h
      | true => exact ⟨rfl, .inr ⟨hpc, rfl⟩⟩

/-- **The joint `LoadsImage` witness (x86-64)**: one model, `modelLive`, satisfies every field of
the headline's loader premise on objF0 at once (coherent, interned, booting, marks, loads,
bifTable, thunkReturn), and in it the runtime really runs: `apply_mfa_packed`'s
`get_module_info/1` returns (`live_returns`) and raises (`live_raises`), and the yield suspends
and resumes without fail-stop (`live_yields`), each a `RowSat` successor of the MachEv call
(`thunkReturn_live`). -/
theorem loadsImage_live :
    General.LoadsImageX86 (obj := objF0) modelLive noFuns bootRetBV noLiterals :=
  { coherent := ⟨fun _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim,
      fun _ _ _ _ _ h _ => h.elim⟩
    interned := runtimeLive_agrees
    booting := ⟨⟨exportBootF0, rfl⟩, by rw [bootRetBV_toNat]; exact text_below_landing⟩
    marks := ⟨codeQuiet_of liveObj_f0, returnLanding_live, failStopScope_of, envEndScope_live⟩
    loads := rfl
    bifTable := linkF0_bifTable
    thunkReturn := thunkReturn_live
    arrivals := arrivalsOk_live
    linkData := NativeModel.LinkData.of_eq fun _ => rfl
    litLoaded := fun _ h => by cases h
    lambdas := LoadsImageWitness.lambdaCode_f0.symm }

/-- **`NO-EXIT-SIGNAL`'s joint witness (x86-64; lead 12-18 14:20).** In `modelLive` every field
of the loader premise holds at once (`loadsImage_live`), a killing exit signal reaches the process
(`NO-EXIT-SIGNAL` fails, and the first fetch delivers it, `runtimeLive_reached_by_fetch`), and at
`yieldState`, the entry of a certified call's thunk (`beamrt_yield_thunk`, row `mayExit`), the
model marks the kill and does not fail-stop: the conclusion's `progress` ends that run by its
`envEndAt` branch. Not shown: that a native path from the boot reaches `yieldState` (the state is
chosen, as in `loadsImage_live_nondegenerate`), and that the yield then has no edge (the model keeps
its resume edge; `progress` may stop at the kill either way). -/
theorem loadsImage_live_killed :
    General.LoadsImageX86 (obj := objF0) modelLive noFuns bootRetBV noLiterals ∧
      ¬ runtimeLive.NoExitSignal ∧ (runtimeLive.fetch false ⟨0, 0, 0, 0⟩).1.exit = some .nil ∧
      abiLive.envEndAt yieldState false .killed ∧ ¬ abiLive.failStopAt yieldState := by
  refine ⟨loadsImage_live, fun no => ?_, rfl, ⟨rfl, .inl ⟨yieldState_at, rfl⟩⟩,
    (live_yields (dataAddr := fun _ => none)).2.2⟩
  have := no.2.1 false
  simp [runtimeLive] at this

/-- **The row domain is not degenerate on the witness** (`THUNK-RETURN-ROWPRE`, Fable P2 of #1873):
every `MachEv` call state that enters `liveState` (the `ApplyMfaPacked` call of `module_info/0`,
key `erlang:get_module_info/1`) is inside its row's domain (`RowSem.pre`): beamrt returns there
(`live_returns`), the return is a `RowSat` successor (`live_thunk`), and a successor's `holds`
gives `pre` (`RowSem.pre_of_holds`). So `pre` does not exclude the witness's returning call. -/
theorem live_pre (prog : Prog) (tbl : AbiTable Bool)
    (hp : ProgOfImage Arch.x86 objF0 noLiterals bootRetBV prog tbl)
    (c : Callee) (off : Nat) (hrel : RelocAtX86 objF0.relocs off (x86CalleeSym c))
    (ms1 : State Bool) (hpc : liveState.pc = externPc off)
    (running : ms1.outcome = .running) (hc : tbl.calleeAt prog ms1.func ms1.m.pc = some c)
    (csok : CallSiteOk Arch.x86 abiReal prog (tbl.row c) c ms1)
    (sep : Separated Arch.x86 abiReal ms1) (hctx : ms1.m.regs Arch.x86.ctxReg = ms1.proc.ctxAddr)
    (hlo : ms1.stackLo.toNat ≤ (ms1.m.regs Arch.x86.spReg).toNat)
    (hhi : (ms1.m.regs Arch.x86.spReg).toNat ≤ ms1.stackTop.toNat)
    (chain : (tbl.row c).collects = true →
      GcChain Arch.x86 prog (objRows Arch.x86 objF0) ms1.m.pc ms1 ∧ RootsInStack Arch.x86 prog ms1)
    (curIn : (tbl.row c).collects = true → CurRootsInStack Arch.x86 prog ms1.m.pc ms1)
    (inm : InMem abiReal prog ms1)
    (enter : X86RtEnter prog (x86Scratch c) ms1 liveState) :
    (tbl.row c).sem.pre Arch.x86 abiReal prog ms1 := by
  -- `pre` does not mention the linked data addresses: any choice of `dataAddr` gives the witness.
  obtain ⟨out, edge, -, -⟩ := live_returns (dataAddr := fun _ => none) ms1.proc.world
  obtain ⟨tr, s', sat, -⟩ := (live_thunk (dataAddr := fun _ => none) liveObj_f0 liveRt_f0 prog tbl hp c off hrel liveState ms1 hpc running hc csok sep
    hctx hlo hhi chain curIn inm enter).1 out _ edge
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, holds, -⟩ := sat
  exact RowSem.pre_of_holds holds

/-- The joint witness and its three non-degenerate runtime transitions, in one statement. -/
theorem loadsImage_live_nondegenerate :
    General.LoadsImageX86 (obj := objF0) modelLive noFuns bootRetBV noLiterals ∧
      (∃ out, EventEdge (x86LTSR objF0.text objF0.relocs dataAddr) abiLive runtimeLive
        (x86RedsBackend objF0.text) objF0.redsSites ⟨liveState, false⟩ out
        ⟨popRet xretOffF0 liveState (.returned F0.NestedResult.gmiResult), false⟩) ∧
      (∃ out, EventEdge (x86LTSR objF0.text objF0.relocs dataAddr) abiLive runtimeLive
        (x86RedsBackend objF0.text) objF0.redsSites ⟨raiseState, false⟩ out
        ⟨popRet xretOffF0 raiseState (.raised badargExc), false⟩) ∧
      EventEdge (x86LTSR objF0.text objF0.relocs dataAddr) abiLive runtimeLive
        (x86RedsBackend objF0.text) objF0.redsSites ⟨yieldState, false⟩ [.evGcSafepoint 0]
        ⟨yieldRet yieldState, false⟩ ∧
      ¬ abiLive.failStopAt liveState ∧ ¬ abiLive.failStopAt raiseState ∧
      ¬ abiLive.failStopAt yieldState := by
  obtain ⟨o1, e1, -, f1⟩ := live_returns (dataAddr := dataAddr) false
  obtain ⟨o2, e2, -, -, -, f2⟩ := live_raises (dataAddr := dataAddr)
  obtain ⟨e3, -, f3⟩ := live_yields (dataAddr := dataAddr)
  exact ⟨loadsImage_live, ⟨o1, e1⟩, ⟨o2, e2⟩, e3, f1, f2, f3⟩

end BeamcProofs.Top.ThunkReturnLive
