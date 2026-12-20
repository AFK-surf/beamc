/-
# The x-entry stub's shift loop (MACHEV-XENTRY-ARGS, `n ≤ CTX_X_MAX_ARGS`)

`encode_xentry` (`encode/x86_64.rs:1484-1517`, `encode/aarch64.rs:1794-1827`) moves BEAM argument
`i` (`|cArgs| ≤ i < n`) down to x register `j = i - |cArgs|`, in ascending `i`: it reads `x[i]`
into the scratch register `s0` (from `ctx.x_regs`, or from the overflow buffer through `s1`, loaded
with `ctx.x_extra`), then stores `s0` into `x[j]` (again through `s1` when `j` is in the buffer).
Since `j < i` and the loop ascends, every word it reads is still the one from before the stub.

`shiftRun` is that loop as `MState` loads and stores (the effects of the stub's `Load` / `Store`
blocks, `effOp`); `shiftRun_spec` shows it ends with the memory `xentryMem` describes and every
register but the two scratch registers unchanged.
-/
import BeamcProofs.Sim.MachEvXEntry
import BeamcProofs.Sim.F0.Moves

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.MachEv

open BeamcProofs.Sim.F0 (Apart8 read64_write64_apart)

/-- The shift loop's registers and offsets: base `b` (the `ctx` register), scratch `s0` (the
value), scratch `s1` (the `x_extra` pointer), `offX i` the offset of `ctx.x_regs[i]`, `offXE` the
offset of `ctx.x_extra`, `offE k` the offset of buffer word `k` from `x_extra`. -/
structure ShiftCfg where
  b : Nat
  s0 : Nat
  s1 : Nat
  nreg : Nat
  xRegs : Nat
  offX : Nat → Std.I32
  offXE : Std.I32
  offE : Nat → Std.I32

/-- One step: `x[i] → x[i - nreg]`. -/
def shiftStep (c : ShiftCfg) (i : Nat) (m : MState) : MState :=
  let m := if i < c.xRegs then m.load64 c.s0 c.b (c.offX i)
    else (m.load64 c.s1 c.b c.offXE).load64 c.s0 c.s1 (c.offE (i - c.xRegs))
  let j := i - c.nreg
  if j < c.xRegs then m.store64 c.s0 c.b (c.offX j)
  else (m.load64 c.s1 c.b c.offXE).store64 c.s0 c.s1 (c.offE (j - c.xRegs))

/-- The loop over `nreg ≤ i < nreg + k`. -/
def shiftRun (c : ShiftCfg) (k : Nat) (m : MState) : MState :=
  (List.range k).foldl (fun m t => shiftStep c (c.nreg + t) m) m

/-- The memory after the first `k` stores: `x[j] := W (nreg + j)` for `j < k`. -/
def shiftMem (A : Nat → BitVec 64) (W : Nat → BitVec 64) (nreg k : Nat) (mem : Memory) : Memory :=
  (List.range k).foldl (fun mem j => mem.write64 (A j) (W (nreg + j))) mem

theorem shiftMem_succ (A W : Nat → BitVec 64) (nreg k : Nat) (mem : Memory) :
    shiftMem A W nreg (k + 1) mem = (shiftMem A W nreg k mem).write64 (A k) (W (nreg + k)) := by
  simp [shiftMem, List.range_succ, List.foldl_append]

/-- A word apart from every store reads as before. -/
theorem shiftMem_read (A W : Nat → BitVec 64) (nreg : Nat) (mem : Memory) (a : BitVec 64) :
    ∀ k, (∀ j < k, Apart8 a (A j)) → (shiftMem A W nreg k mem).read64 a = mem.read64 a
  | 0, _ => rfl
  | k + 1, h => by
    rw [shiftMem_succ, read64_write64_apart _ _ _ _ (h k (Nat.lt_succ_self _))]
    exact shiftMem_read A W nreg mem a k (fun j hj => h j (Nat.lt_succ_of_lt hj))

/-- **The shift loop's specification.** With the base register holding `ctxA`, the pointer word
`P = ctxA + offXE` holding `xeA`, the addresses `A i` (`x_regs[i]` at `ctxA + offX i` below
`xRegs`, buffer word `i - xRegs` at `xeA + offE (i - xRegs)` above) pairwise apart and apart from
`P`, and `b`, `s0`, `s1` distinct: after `k` steps (`nreg + k ≤ n`) the memory is `shiftMem` of the
original words `W i = mem.read64 (A i)`, `b` still holds `ctxA`, and only `s0`, `s1` changed. -/
theorem shiftRun_spec (c : ShiftCfg) (A : Nat → BitVec 64) (ctxA xeA : BitVec 64) (n : Nat)
    (m0 : MState) (hb0 : m0.regs c.b = ctxA)
    (hP : m0.mem.read64 (ctxA + c.offXE.bv.signExtend 64) = xeA)
    (hAX : ∀ i < c.xRegs, ctxA + (c.offX i).bv.signExtend 64 = A i)
    (hAE : ∀ i, c.xRegs ≤ i → i < n → xeA + (c.offE (i - c.xRegs)).bv.signExtend 64 = A i)
    (apart : ∀ i < n, ∀ j < n, i ≠ j → Apart8 (A i) (A j))
    (apartP : ∀ j < n, Apart8 (ctxA + c.offXE.bv.signExtend 64) (A j))
    (hbs0 : c.b ≠ c.s0) (hbs1 : c.b ≠ c.s1) (hs01 : c.s0 ≠ c.s1) (hlt : c.nreg ≤ n) :
    ∀ k, c.nreg + k ≤ n →
      let m := shiftRun c k m0
      m.regs c.b = ctxA ∧
      (∀ r, r ≠ c.s0 → r ≠ c.s1 → m.regs r = m0.regs r) ∧
      m.mem = shiftMem (fun j => A j) (fun i => m0.mem.read64 (A i)) c.nreg k m0.mem ∧
      m.pc = m0.pc ∧ m.env = m0.env ∧ m.flags = m0.flags ∧ m.mulOverflow = m0.mulOverflow ∧
      m.xflags = m0.xflags
  | 0, _ => by simp [shiftRun, shiftMem, hb0]
  | k + 1, hk => by
    obtain ⟨ib, iregs, imem, ipc, ienv, iflags, imul, ixf⟩ :=
      shiftRun_spec c A ctxA xeA n m0 hb0 hP hAX hAE apart apartP hbs0 hbs1 hs01 hlt k (by omega)
    have hrun : shiftRun c (k + 1) m0 = shiftStep c (c.nreg + k) (shiftRun c k m0) := by
      simp [shiftRun, List.range_succ, List.foldl_append]
    rw [hrun]
    set m := shiftRun c k m0 with hm
    set i := c.nreg + k with hi_def
    -- every word not yet stored reads as before
    have rdA : ∀ a, (∀ j < k, Apart8 a (A j)) → m.mem.read64 a = m0.mem.read64 a := by
      intro a ha; rw [imem]; exact shiftMem_read _ _ _ _ a k ha
    have rdP : m.mem.read64 (ctxA + c.offXE.bv.signExtend 64) = xeA := by
      rw [rdA _ (fun j hj => apartP j (by omega))]; exact hP
    have rdI : m.mem.read64 (A i) = m0.mem.read64 (A i) :=
      rdA _ (fun j hj => apart i (by omega) j (by omega) (by omega))
    have hjk : i - c.nreg = k := by omega
    have hs1v : (m.load64 c.s1 c.b c.offXE).regs c.s1 = xeA := by
      simp [MState.load64, MState.set, MState.addr, ib, rdP]
    -- the value moved: `W i`, at `A i`, then stored at `A k`
    have hmemS : m.mem.write64 (A k) (m0.mem.read64 (A i)) =
        shiftMem (fun j => A j) (fun i => m0.mem.read64 (A i)) c.nreg (k + 1) m0.mem := by
      rw [shiftMem_succ, ← imem]
    have hAk_lt : k < n := by omega
    by_cases hi : i < c.xRegs <;> by_cases hj : k < c.xRegs
    · have ea : ctxA + (c.offX i).bv.signExtend 64 = A i := hAX i hi
      have eb : ctxA + (c.offX k).bv.signExtend 64 = A k := hAX k hj
      simp only [shiftStep, if_pos hi, hjk, if_pos hj]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [MState.load64, MState.store64, MState.set, Function.update_of_ne hbs0, ib]
      · intro r h0 h1
        simp [MState.load64, MState.store64, MState.set, Function.update_of_ne h0, iregs r h0 h1]
      · simp [MState.load64, MState.store64, MState.set, MState.addr, Function.update_of_ne hbs0,
          ib, ea, eb, rdI, ← hmemS]
      · simp [MState.load64, MState.store64, MState.set, ipc, ienv, iflags, imul, ixf]
    · omega
    · have ea : xeA + (c.offE (i - c.xRegs)).bv.signExtend 64 = A i := hAE i (by omega) (by omega)
      have eb : ctxA + (c.offX k).bv.signExtend 64 = A k := hAX k hj
      simp only [shiftStep, if_neg hi, hjk, if_pos hj]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [MState.load64, MState.store64, MState.set, Function.update_of_ne hbs0,
          Function.update_of_ne hbs1, ib]
      · intro r h0 h1
        simp [MState.load64, MState.store64, MState.set, Function.update_of_ne h0,
          Function.update_of_ne h1, iregs r h0 h1]
      · simp [MState.load64, MState.store64, MState.set, MState.addr, Function.update_of_ne hbs0,
          Function.update_of_ne hbs1, Function.update_of_ne hs01, ib, ea, eb, rdI, rdP,
          ← hmemS]
      · simp [MState.load64, MState.store64, MState.set, ipc, ienv, iflags, imul, ixf]
    · have ea : xeA + (c.offE (i - c.xRegs)).bv.signExtend 64 = A i := hAE i (by omega) (by omega)
      have eb : xeA + (c.offE (k - c.xRegs)).bv.signExtend 64 = A k := hAE k (by omega) hAk_lt
      simp only [shiftStep, if_neg hi, hjk, if_neg hj]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [MState.load64, MState.store64, MState.set, Function.update_of_ne hbs0,
          Function.update_of_ne hbs1, ib]
      · intro r h0 h1
        simp [MState.load64, MState.store64, MState.set, Function.update_of_ne h0,
          Function.update_of_ne h1, iregs r h0 h1]
      · simp [MState.load64, MState.store64, MState.set, MState.addr, Function.update_of_ne hbs0,
          Function.update_of_ne hbs1, Function.update_of_ne hs01, ib, ea, eb, rdI, rdP,
          ← hmemS]
      · simp [MState.load64, MState.store64, MState.set, ipc, ienv, iflags, imul, ixf]

/-- `shiftMem` depends only on the moved words. -/
theorem shiftMem_congr (A W W' : Nat → BitVec 64) (nreg : Nat) (mem : Memory) :
    ∀ k, (∀ j < k, W (nreg + j) = W' (nreg + j)) → shiftMem A W nreg k mem = shiftMem A W' nreg k mem
  | 0, _ => rfl
  | k + 1, h => by
    rw [shiftMem_succ, shiftMem_succ, h k (Nat.lt_succ_self _),
      shiftMem_congr A W W' nreg mem k (fun j hj => h j (Nat.lt_succ_of_lt hj))]

/-- `xentryMem` is the shift loop's memory over the x register addresses. -/
theorem xentryMem_eq_shiftMem (arch : Arch) (abi : Abi) (ctxA xeA : BitVec 64)
    (xWords : Nat → BitVec 64) (n : Nat) (mem : Memory) :
    xentryMem arch abi ctxA xeA xWords n mem =
      shiftMem (xAddr abi ctxA xeA) xWords arch.cArgs.length (n - arch.cArgs.length) mem := rfl

/-- Below `xRegs` the loop never touches `s1`. -/
theorem shiftRun_s1 (c : ShiftCfg) (hs01 : c.s0 ≠ c.s1) (m0 : MState) :
    ∀ k, c.nreg + k ≤ c.xRegs → (shiftRun c k m0).regs c.s1 = m0.regs c.s1
  | 0, _ => rfl
  | k + 1, hk => by
    have hrun : shiftRun c (k + 1) m0 = shiftStep c (c.nreg + k) (shiftRun c k m0) := by
      simp [shiftRun, List.range_succ, List.foldl_append]
    rw [hrun]
    have hi : c.nreg + k < c.xRegs := by omega
    have hj : c.nreg + k - c.nreg < c.xRegs := by omega
    simp only [shiftStep, if_pos hi, if_pos hj]
    simp [MState.load64, MState.store64, MState.set, Function.update_of_ne (Ne.symm hs01)]
    exact shiftRun_s1 c hs01 m0 k (by omega)

/-- **The x-entry post-state of the real stub.** The stub loads `cArgs` (`xentryState`), then runs
the shift loop over `xAddr` with scratch registers `xScratch` / `xScratch2` (outside `cArgs`): its
final state is an `XEntryPost` post-state, given `xWords` are the words at `xAddr` before the stub
and the layout facts of `shiftRun_spec`. -/
theorem xentryPost_of_shift (arch : Arch) (abi : Abi) (c : ShiftCfg) (ctxA xeA : BitVec 64)
    (xWords : Nat → BitVec 64) (n : Nat) (m : MState) (nodup : arch.cArgs.Nodup)
    (hn : n ≤ abi.xMax) (hreg : c.nreg = arch.cArgs.length) (hxr : c.xRegs = abi.xRegs)
    (hs0 : c.s0 = arch.xScratch) (hs1 : c.s1 = arch.xScratch2)
    (s0out : c.s0 ∉ arch.cArgs) (s1out : c.s1 ∉ arch.cArgs) (bout : c.b ∉ arch.cArgs)
    (hb0 : m.regs c.b = ctxA)
    (hP : m.mem.read64 (ctxA + c.offXE.bv.signExtend 64) = xeA)
    (hAX : ∀ i < c.xRegs, ctxA + (c.offX i).bv.signExtend 64 = xAddr abi ctxA xeA i)
    (hAE : ∀ i, c.xRegs ≤ i → i < n →
      xeA + (c.offE (i - c.xRegs)).bv.signExtend 64 = xAddr abi ctxA xeA i)
    (apart : ∀ i < n, ∀ j < n, i ≠ j → Apart8 (xAddr abi ctxA xeA i) (xAddr abi ctxA xeA j))
    (apartP : ∀ j < n, Apart8 (ctxA + c.offXE.bv.signExtend 64) (xAddr abi ctxA xeA j))
    (hbs0 : c.b ≠ c.s0) (hbs1 : c.b ≠ c.s1) (hs01 : c.s0 ≠ c.s1)
    (hW : ∀ i < n, m.mem.read64 (xAddr abi ctxA xeA i) = xWords i) :
    XEntryPost arch abi ctxA xeA xWords n m
      (shiftRun c (n - arch.cArgs.length) (xentryState arch xWords n m)) := by
  set m0 := xentryState arch xWords n m with hm0
  have m0mem : m0.mem = m.mem := rfl
  have m0keep : ∀ r, r ∉ arch.cArgs → m0.regs r = m.regs r := by
    intro r hr; simp only [hm0, xentryState]; rw [if_neg (fun h => hr (List.mem_of_mem_take h))]
  by_cases hle : n ≤ arch.cArgs.length
  · have hz : n - arch.cArgs.length = 0 := by omega
    rw [hz]
    have := xentryPost_exists_le arch abi ctxA xeA nodup xWords hn m
    simpa [shiftRun, xentryStateMem_of_le hle] using this
  · have hlt : c.nreg ≤ n := by omega
    rw [← hreg]
    obtain ⟨ib, iregs, imem, ipc, ienv, iflags, imul, ixf⟩ :=
      shiftRun_spec c (xAddr abi ctxA xeA) ctxA xeA n m0 (by rw [m0keep _ bout]; exact hb0)
        (by rw [m0mem]; exact hP) hAX hAE apart apartP hbs0 hbs1 hs01 hlt (n - c.nreg) (by omega)
    refine ⟨hn, ?_, ?_, ipc, ?_, ienv, iflags, imul, ixf⟩
    · intro i r hi hr
      have hrin : r ∈ arch.cArgs := List.mem_of_getElem? hr
      rw [iregs r (fun h => s0out (h ▸ hrin)) (fun h => s1out (h ▸ hrin))]
      exact (xentryPost_exists_le arch abi ctxA xeA nodup xWords hn m).2.1 i r hi hr
    · intro r hr h0 h1
      have r0 : r ≠ c.s0 := by rw [hs0]; exact h0 (by omega)
      by_cases hx : abi.xRegs < n
      · rw [iregs r r0 (by rw [hs1]; exact h1 hx)]
        exact (xentryPost_exists_le arch abi ctxA xeA nodup xWords hn m).2.2.1 r hr h0 h1
      · by_cases hr1 : r = c.s1
        · subst hr1
          rw [shiftRun_s1 c hs01 m0 (n - c.nreg) (by omega)]
          exact m0keep _ s1out
        · rw [iregs r r0 hr1]
          exact (xentryPost_exists_le arch abi ctxA xeA nodup xWords hn m).2.2.1 r hr h0 (fun h => absurd h hx)
    · rw [imem, m0mem, xentryMem_eq_shiftMem, ← hreg]
      exact shiftMem_congr _ _ _ _ _ _ (fun j hj => hW _ (by omega))

/-- **The x86-64 shift loop's registers and offsets** (`encode_xentry`, `encode/x86_64.rs:1494-1510`):
base `r15`, value `r10`, pointer `r11`, `ctx.x_regs[i]` at `104 + 8 i`, `ctx.x_extra` at `232`,
buffer word `k` at `8 k` (the same configuration as the encoder lemmas' `VerifyLocalX86.x86Cfg`). -/
def x86ShiftCfg : ShiftCfg where
  b := 15
  s0 := 10
  s1 := 11
  nreg := 6
  xRegs := 16
  offX := fun i => ⟨BitVec.ofInt 32 (104 + 8 * (i : Int))⟩
  offXE := ⟨BitVec.ofInt 32 232⟩
  offE := fun k => ⟨BitVec.ofInt 32 (8 * (k : Int))⟩

/-- **The x86-64 x-entry stub's post-state** (`encode_xentry`): the argument loads into `cArgs`
(`xentryState`), then the shift loop over the remaining `n - 6` parameters (`shiftRun`). With at
most six parameters it is `xentryState` (`xentryOutX86_le`). -/
def xentryOutX86 (xWords : Nat → BitVec 64) (n : Nat) (m : MState) : MState :=
  shiftRun x86ShiftCfg (n - 6) (xentryState Arch.x86 xWords n m)

theorem xentryOutX86_le {xWords : Nat → BitVec 64} {n : Nat} (h : n ≤ 6) (m : MState) :
    xentryOutX86 xWords n m = xentryState Arch.x86 xWords n m := by
  simp [xentryOutX86, Nat.sub_eq_zero_of_le h, shiftRun]

/-- The shift loop writes only its scratch registers. -/
theorem shiftRun_regs (c : ShiftCfg) {r : Nat} (h0 : r ≠ c.s0) (h1 : r ≠ c.s1) :
    ∀ k (m : MState), (shiftRun c k m).regs r = m.regs r
  | 0, _ => rfl
  | k + 1, m => by
    have hrun : shiftRun c (k + 1) m = shiftStep c (c.nreg + k) (shiftRun c k m) := by
      simp [shiftRun, List.range_succ, List.foldl_append]
    rw [hrun, ← shiftRun_regs c h0 h1 k m]
    generalize shiftRun c k m = m'
    simp only [shiftStep]
    split_ifs <;>
      simp [MState.load64, MState.store64, MState.set, Function.update_of_ne h0,
        Function.update_of_ne h1]

/-- The x86-64 stub keeps every register outside `cArgs` but `r10` / `r11`. -/
theorem xentryOutX86_regs {xWords : Nat → BitVec 64} {n : Nat} {m : MState} {r : Nat}
    (hr : r ∉ Arch.x86.cArgs) (h10 : r ≠ 10) (h11 : r ≠ 11) :
    (xentryOutX86 xWords n m).regs r = m.regs r := by
  unfold xentryOutX86
  rw [shiftRun_regs x86ShiftCfg h10 h11]
  simp only [xentryState]
  rw [if_neg (fun h => hr (List.mem_of_mem_take h))]

end BeamcProofs.Sim.MachEv
