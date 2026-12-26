/-
# The x-entry stub's shift on the real layout (C3, XENTRY-SHIFT)

`abiReal`: `ctx.x_regs[i]` at `104 + 8 i` (`i < 16`), `ctx.x_extra` at `232`, the overflow buffer's
240 words below `stackLo` (`XExtraPlaced`). Every word the x86-64 stub writes is x register
`xAddr i`, `i < 256`:

* `xAddr_num` / `xAddr_nw`: distinct x registers below 256 are apart and do not wrap;
  `ctx_xAddr_num`, `stack_xAddr_num`, `young_xAddr_num`: a real `ctx` word, a stack word and a young
  word are apart from every x register (`Separated`, `XExtraPlaced` / `XExtraSep`);
* `wordKeeps_xbuf`: an overflow buffer word may be written (`KeepsOff`'s `WordKeeps`);
* `xentryOutX86_post`: the whole stub (`xentryOutX86`) ends in `XEntryPost` for every `n ≤ 256`
  (`xentryPost_of_shift` at `x86ShiftCfg`);
* `xWord_xAddr`, `shiftMem_hit`: x register `i` is the word at `xAddr i`, and the shift's memory
  reads back what it stored.
-/
import BeamcProofs.Sim.BinsKeep
import BeamcProofs.Sim.MachEvXShift
import BeamcProofs.Sim.MachToIsa.AbiReal
import BeamcProofs.Sim.MachToIsa.SpillReadWrite
import BeamcProofs.Sim.MachToIsa.X86Frame

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.MachEv

open BeamcProofs.Sim.F0 (Apart8 read64_write64_apart)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)

variable {W : Type}

theorem real_xReg (i : Nat) : abiReal.ctxOff (.xReg i) = 104 + 8 * i := rfl

theorem xAddr_lt {c xe : BitVec 64} {i : Nat} (h : i < 16) :
    xAddr abiReal c xe i = c + BitVec.ofNat 64 (abiReal.ctxOff (.xReg i)) := by
  unfold xAddr
  rw [if_pos (show i < abiReal.xRegs from h)]

theorem xAddr_ge {c xe : BitVec 64} {i : Nat} (h : 16 ≤ i) :
    xAddr abiReal c xe i = xe + BitVec.ofNat 64 (8 * (i - 16)) := by
  unfold xAddr
  rw [if_neg (show ¬ i < abiReal.xRegs from fun h' => absurd (show i < 16 from h') (by omega))]
  rfl

theorem buf_toNat {xe : BitVec 64} {k : Nat} (hk : xe.toNat + 8 * k + 8 ≤ 2 ^ 64) :
    (xe + BitVec.ofNat 64 (8 * k)).toNat = xe.toNat + 8 * k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * k) (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem add8_toNat {b : BitVec 64} {i : Nat} (hb : b.toNat + 8 ≤ 2 ^ 64) (hi : i < 8) :
    (b + BitVec.ofNat 64 i).toNat = b.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- Two words that do not overlap as numbers (and do not wrap) are `Apart8`. -/
theorem apart8_of_num {a b : BitVec 64} (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64) : Apart8 a b := by
  unfold Apart8
  rw [BitVec.toNat_sub]
  rcases h with h | h
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Two `ctx` words at offsets 8 apart (both below `2 ^ 31`) from one base, each not wrapping as a
word, are apart as numbers, whether or not the base addition wraps (`F0.Moves`' `ctx_apart`). -/
theorem ctx_apart_num {c : BitVec 64} {o o' : Nat} (ho : o + 8 ≤ 2 ^ 31) (ho' : o' + 8 ≤ 2 ^ 31)
    (h : o + 8 ≤ o' ∨ o' + 8 ≤ o)
    (nw : (c + BitVec.ofNat 64 o).toNat + 8 ≤ 2 ^ 64)
    (nw' : (c + BitVec.ofNat 64 o').toNat + 8 ≤ 2 ^ 64) :
    (c + BitVec.ofNat 64 o).toNat + 8 ≤ (c + BitVec.ofNat 64 o').toNat ∨
      (c + BitVec.ofNat 64 o').toNat + 8 ≤ (c + BitVec.ofNat 64 o).toNat := by
  have hc := c.isLt
  have key : ∀ q : Nat, q + 8 ≤ 2 ^ 31 → (c + BitVec.ofNat 64 q).toNat =
      if c.toNat + q < 2 ^ 64 then c.toNat + q else c.toNat + q - 2 ^ 64 := by
    intro q hq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := q) (by omega)]
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [key o ho] at nw ⊢
  rw [key o' ho'] at nw' ⊢
  split_ifs at nw nw' ⊢ <;> omega

/-- **A real `ctx` word is apart from x register `i < 256`** as numbers (other than x register `i`
itself): below 16 two `ctx` words, from 16 on the overflow buffer, which `XExtraPlaced` keeps apart
from every `ctx` word. -/
theorem ctx_xAddr_num {s : State W} (sep : Separated Arch.x86 abiReal s)
    (pl : XExtraPlaced abiReal s) {f : CtxField} (hf : CtxReal abiReal f)
    (hsmall : abiReal.ctxOff f + 8 ≤ 2 ^ 31) {i : Nat} (hi : i < 256)
    (hne : i < 16 → abiReal.ctxOff f + 8 ≤ 104 + 8 * i ∨ 104 + 8 * i + 8 ≤ abiReal.ctxOff f) :
    (s.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat + 8 ≤
        (xAddr abiReal s.proc.ctxAddr (ctxWord abiReal s .xExtra) i).toNat ∨
      (xAddr abiReal s.proc.ctxAddr (ctxWord abiReal s .xExtra) i).toNat + 8 ≤
        (s.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat := by
  by_cases h : i < 16
  · rw [xAddr_lt h]
    have hx : CtxReal abiReal (.xReg i) := show i < abiReal.xRegs from h
    exact ctx_apart_num hsmall (by rw [real_xReg]; omega) (by rw [real_xReg]; exact hne h)
      (sep.2.2.1 f hf).1 (sep.2.2.1 _ hx).1
  · rw [xAddr_ge (by omega)]
    obtain ⟨pin, -, ctxs⟩ := pl
    have cap : xExtraCap abiReal = 240 := rfl
    have hst := s.stackLo.isLt
    have e := buf_toNat (xe := ctxWord abiReal s .xExtra) (k := i - 16) (by omega)
    rw [e]
    rcases ctxs f hf with h1 | h1
    · left; omega
    · right; omega

/-- X register `i < 256` does not wrap. -/
theorem xAddr_nw {s : State W} (sep : Separated Arch.x86 abiReal s)
    (pl : XExtraPlaced abiReal s) {i : Nat} (hi : i < 256) :
    (xAddr abiReal s.proc.ctxAddr (ctxWord abiReal s .xExtra) i).toNat + 8 ≤ 2 ^ 64 := by
  by_cases h : i < 16
  · rw [xAddr_lt h]
    exact (sep.2.2.1 (.xReg i) (show i < abiReal.xRegs from h)).1
  · rw [xAddr_ge (by omega)]
    obtain ⟨pin, -, -⟩ := pl
    have cap : xExtraCap abiReal = 240 := rfl
    have hst := s.stackLo.isLt
    rw [buf_toNat (by omega)]
    omega

/-- **Distinct x registers below 256 are apart** as numbers. -/
theorem xAddr_num {s : State W} (sep : Separated Arch.x86 abiReal s)
    (pl : XExtraPlaced abiReal s) {i j : Nat} (hi : i < 256) (hj : j < 256) (hij : i ≠ j) :
    (xAddr abiReal s.proc.ctxAddr (ctxWord abiReal s .xExtra) i).toNat + 8 ≤
        (xAddr abiReal s.proc.ctxAddr (ctxWord abiReal s .xExtra) j).toNat ∨
      (xAddr abiReal s.proc.ctxAddr (ctxWord abiReal s .xExtra) j).toNat + 8 ≤
        (xAddr abiReal s.proc.ctxAddr (ctxWord abiReal s .xExtra) i).toNat := by
  by_cases h : i < 16
  · have := ctx_xAddr_num sep pl (f := .xReg i) (show i < abiReal.xRegs from h)
      (by rw [real_xReg]; omega) hj (fun _ => by rw [real_xReg]; omega)
    rw [xAddr_lt h]; exact this
  · by_cases h' : j < 16
    · have := ctx_xAddr_num sep pl (f := .xReg j) (show j < abiReal.xRegs from h')
        (by rw [real_xReg]; omega) hi (fun hlt => absurd hlt h)
      rw [xAddr_lt h']; exact this.symm
    · rw [xAddr_ge (by omega), xAddr_ge (by omega)]
      obtain ⟨pin, -, -⟩ := pl
      have cap : xExtraCap abiReal = 240 := rfl
      have hst := s.stackLo.isLt
      rw [buf_toNat (by omega), buf_toNat (by omega)]
      omega

/-- A word of `[stackLo, stackTop)` is apart from x register `i < 256` as numbers. -/
theorem stack_xAddr_num {s : State W} (sep : Separated Arch.x86 abiReal s)
    (pl : XExtraPlaced abiReal s) {a : Nat} (lo : s.stackLo.toNat ≤ a)
    (hi : a + 8 ≤ s.stackTop.toNat) {i : Nat} (hi256 : i < 256) :
    a + 8 ≤ (xAddr abiReal s.proc.ctxAddr (ctxWord abiReal s .xExtra) i).toNat ∨
      (xAddr abiReal s.proc.ctxAddr (ctxWord abiReal s .xExtra) i).toNat + 8 ≤ a := by
  by_cases h : i < 16
  · rw [xAddr_lt h]
    rcases (sep.2.2.1 (.xReg i) (show i < abiReal.xRegs from h)).2.2 with h1 | h1
    · right; omega
    · left; omega
  · rw [xAddr_ge (by omega)]
    obtain ⟨pin, -, -⟩ := pl
    have cap : xExtraCap abiReal = 240 := rfl
    have hst := s.stackLo.isLt
    rw [buf_toNat (by omega)]
    right; omega

/-- A word of the young generation below `heap_limit` is apart from x register `i < 256` as
numbers. -/
theorem young_xAddr_num {prog : Prog} {s : State W} (sep : Separated Arch.x86 abiReal s)
    (xs : XExtraSep abiReal prog s) (stk : s.stackLo.toNat ≤ s.stackTop.toNat) {a : Nat}
    (lo : s.proc.youngLo.toNat ≤ a) (hi : a + 8 ≤ (ctxWord abiReal s .heapLimit).toNat)
    {i : Nat} (hi256 : i < 256) :
    a + 8 ≤ (xAddr abiReal s.proc.ctxAddr (ctxWord abiReal s .xExtra) i).toNat ∨
      (xAddr abiReal s.proc.ctxAddr (ctxWord abiReal s .xExtra) i).toNat + 8 ≤ a := by
  by_cases h : i < 16
  · rw [xAddr_lt h]
    rcases (sep.2.2.1 (.xReg i) (show i < abiReal.xRegs from h)).2.1 with h1 | h1
    · right; omega
    · left; omega
  · rw [xAddr_ge (by omega)]
    obtain ⟨pin, young, -⟩ := xs
    have cap : xExtraCap abiReal = 240 := rfl
    have hst := s.stackLo.isLt
    rw [buf_toNat (by omega)]
    rcases young with h1 | h1
    · right; omega
    · left; omega

/-- **A word of the overflow buffer may be written** (`XExtraSep`): `[ctx.x_extra, stackLo)` lies
apart from every word of `proc.off` (else the constant area), every `ctx` word (`heap_limit` and the
`x_extra` pointer among them) and every binary. -/
theorem wordKeeps_xbuf {prog : Prog} {s : State W} (cs : CtxApart abiReal s)
    (os : OffSeparated abiReal prog s) (xs : XExtraSep abiReal prog s) {a : BitVec 64}
    (lo : (ctxWord abiReal s .xExtra).toNat ≤ a.toNat) (hi : a.toNat + 8 ≤ s.stackLo.toNat) :
    WordKeeps abiReal prog s a := by
  intro i hi8
  have hst := s.stackLo.isLt
  have e : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := add8_toNat (by omega) hi8
  obtain ⟨-, -, ctxs, offs, bins⟩ := xs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨b, hb, j, hj, he⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hb
    obtain ⟨nw, -⟩ := os b hb
    have eb : (BitVec.ofNat 64 b + BitVec.ofNat 64 j).toNat = b + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := b) (by omega),
        Nat.mod_eq_of_lt (a := j) (by omega), Nat.mod_eq_of_lt (by omega)]
    have := congrArg BitVec.toNat he
    rw [e, eb] at this
    rcases offs b x hx with h | h <;> omega
  · rintro ⟨j, hj, he⟩
    obtain ⟨nw, -⟩ := cs .heapLimit trivial
    have := congrArg BitVec.toNat he
    rw [e, add8_toNat nw hj] at this
    rcases ctxs .heapLimit trivial with h | h <;> omega
  · rintro ⟨rc, bs, hb, ⟨h1, h2⟩ | ⟨d, hd, h1, h2⟩⟩
    · rw [e] at h1 h2
      rcases (bins rc bs hb).1 with h | h <;> omega
    · rw [e] at h1 h2
      rcases (bins rc bs hb).2 d hd with h | h <;> omega
  · rintro ⟨j, hj, he⟩
    obtain ⟨nw, -⟩ := cs .xExtra trivial
    have := congrArg BitVec.toNat he
    rw [e, add8_toNat nw hj] at this
    rcases ctxs .xExtra trivial with h | h <;> omega
  · rintro ⟨j, hj, he⟩
    obtain ⟨nw, -⟩ := cs .stackLimit trivial
    have := congrArg BitVec.toNat he
    rw [e, add8_toNat nw hj] at this
    rcases ctxs .stackLimit trivial with h | h <;> omega

/-- **The word of an x register below 256 may be written**: a `ctx` word past `heap_limit` and `stack_limit` and below
`x_extra`, or a word of the overflow buffer. What an x-entry stub's shift writes (`StepWritesKeep`). -/
theorem wordKeeps_xAddr {prog : Prog} {s : State W} (cs : CtxApart abiReal s) (os : OffSeparated abiReal prog s)
    (bs : BinsSeparated abiReal s) (xs : XExtraSep abiReal prog s) {i : Nat} (hi : i < 256) :
    WordKeeps abiReal prog s (xAddr abiReal s.proc.ctxAddr (ctxWord abiReal s .xExtra) i) := by
  by_cases h : i < 16
  · rw [xAddr_lt h]
    have hx : CtxReal abiReal (.xReg i) := show i < abiReal.xRegs from h
    have o : abiReal.ctxOff (.xReg i) + 8 ≤ 2 ^ 31 := by rw [real_xReg]; omega
    refine wordKeeps_ctx cs os bs hx ?_ ?_ ?_
    · exact ctx_apart_num o (show 8 + 8 ≤ 2 ^ 31 by decide)
        (.inr (by rw [real_xReg]; show 8 + 8 ≤ 104 + 8 * i; omega)) (cs _ hx).1 (cs .heapLimit trivial).1
    · exact ctx_apart_num o (show 232 + 8 ≤ 2 ^ 31 by decide)
        (.inl (by rw [real_xReg]; show 104 + 8 * i + 8 ≤ 232; omega)) (cs _ hx).1 (cs .xExtra trivial).1
    · exact ctx_apart_num o (show 16 + 8 ≤ 2 ^ 31 by decide)
        (.inr (by rw [real_xReg]; show 16 + 8 ≤ 104 + 8 * i; omega)) (cs _ hx).1 (cs .stackLimit trivial).1
  · rw [xAddr_ge (by omega)]
    have pin := xs.1
    have cap : xExtraCap abiReal = 240 := rfl
    have hst := s.stackLo.isLt
    have e := buf_toNat (xe := ctxWord abiReal s .xExtra) (k := i - 16) (by omega)
    exact wordKeeps_xbuf cs os xs (by rw [e]; omega) (by rw [e]; omega)

theorem sext232 : x86ShiftCfg.offXE.bv.signExtend 64 = BitVec.ofNat 64 232 := by
  show (BitVec.ofInt 32 232).signExtend 64 = _
  rw [show BitVec.ofInt 32 232 = BitVec.ofNat 32 232 by decide]
  exact sext_ofNat_small 232 (by decide)

/-- **The x86-64 stub's post-state on the real layout** (`xentryPost_of_shift` at `x86ShiftCfg`):
from `m` with `r15` the `ctx` base of `s`, the `ctx.x_extra` word its buffer pointer and `xW` the
x register words, the whole stub (`xentryOutX86`) ends in `XEntryPost`, for every `n ≤ 256`. -/
theorem xentryOutX86_post {s : State W} (sep : Separated Arch.x86 abiReal s)
    (pl : XExtraPlaced abiReal s) {xW : Nat → BitVec 64} {n : Nat} (hn : n ≤ 256) (m : MState)
    (hb : m.regs 15 = s.proc.ctxAddr)
    (hP : m.mem.read64 (s.proc.ctxAddr + BitVec.ofNat 64 232) = ctxWord abiReal s .xExtra)
    (hW : ∀ i < n,
      m.mem.read64 (xAddr abiReal s.proc.ctxAddr (ctxWord abiReal s .xExtra) i) = xW i) :
    XEntryPost Arch.x86 abiReal s.proc.ctxAddr (ctxWord abiReal s .xExtra) xW n m
      (xentryOutX86 xW n m) := by
  refine xentryPost_of_shift Arch.x86 abiReal x86ShiftCfg s.proc.ctxAddr (ctxWord abiReal s .xExtra)
    xW n m x86_cArgs_nodup hn rfl rfl rfl rfl (by decide) (by decide) (by decide) hb
    (by rw [sext232]; exact hP) (fun i hi => ?_) (fun i h1 h2 => ?_)
    (fun i hi j hj hij => apart8_of_num (xAddr_num sep pl (by omega) (by omega) hij)
      (xAddr_nw sep pl (by omega)) (xAddr_nw sep pl (by omega)))
    (fun j hj => ?_) (by decide) (by decide) (by decide) hW
  · have hi' : i < 16 := hi
    rw [xAddr_lt hi', real_xReg]
    show s.proc.ctxAddr + (BitVec.ofInt 32 (104 + 8 * (i : Int))).signExtend 64 = _
    rw [show (104 + 8 * (i : Int)) = ((104 + 8 * i : Nat) : Int) by omega, BitVec.ofInt_natCast,
      sext_ofNat_small _ (by omega)]
  · have h1' : 16 ≤ i := h1
    rw [xAddr_ge h1']
    show ctxWord abiReal s .xExtra + (BitVec.ofInt 32 (8 * ((i - 16 : Nat) : Int))).signExtend 64 = _
    rw [show (8 * ((i - 16 : Nat) : Int)) = ((8 * (i - 16) : Nat) : Int) by omega,
      BitVec.ofInt_natCast, sext_ofNat_small _ (by omega)]
  · rw [sext232]
    have hx : CtxReal abiReal .xExtra := trivial
    exact apart8_of_num (ctx_xAddr_num sep pl hx (by decide) (by omega)
      (fun hlt => Or.inr (show 104 + 8 * j + 8 ≤ 232 by omega))) (sep.2.2.1 .xExtra hx).1
      (xAddr_nw sep pl (by omega))

/-- The word of x register `i` read through the `ctx.x_extra` pointer is the word at `xAddr`. -/
theorem xWord_xAddr (abi : Abi) (s : State W) (i : Nat) :
    xWord abi s i = s.m.mem.read64 (xAddr abi s.proc.ctxAddr (ctxWord abi s .xExtra) i) := by
  unfold xWord xAddr xExtraWord ctxWord
  split <;> rfl

/-- The shift's memory reads back the word it stored at each x register it wrote. -/
theorem shiftMem_hit (A Wd : Nat → BitVec 64) (nreg : Nat) (mem : Memory) :
    ∀ k, (∀ i < k, ∀ j < k, i ≠ j → Apart8 (A i) (A j)) →
      ∀ j < k, (shiftMem A Wd nreg k mem).read64 (A j) = Wd (nreg + j)
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, hap, j, hj => by
    rw [shiftMem_succ]
    by_cases e : j = k
    · subst e; exact BeamcProofs.Sim.Memory.read64_write64_same _ _ _
    · rw [read64_write64_apart _ _ _ _ (hap j hj k (Nat.lt_succ_self _) e)]
      exact shiftMem_hit A Wd nreg mem k (fun i hi j' hj' => hap i (by omega) j' (by omega)) j
        (by omega)


end BeamcProofs.Sim.MachEv
