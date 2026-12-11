/-
**Young-generation invariant and the heap bump** (B3, workstream B E4c; V2 12-11 15:37).

What a checker of inline allocation needs about the heap register beyond `Separated` (which
gives `hp ≤ heap_limit`):

* `YoungInv`: the heap register is 8-aligned and at or above the young base, and the heap limit
  leaves room for the largest inline allocation without wrapping (`maxInlineAllocBytes`).
* `heapAdd_toNat`, `heapCheck_pass_iff`, `heapRoom_pass_iff`: the two machine forms of the
  capacity check (`HeapCheck`: `lea s0, [hp + 8n]; cmp s0, limit`, and the inline BIFs'
  `limit - hp ≥ n`) compute the unbounded `hp + n ≤ limit`.
* `youngInv_bump`: after a passed check, bumping the heap register by any `n` (8-aligned, at
  most `maxInlineAllocBytes`) keeps `YoungInv` and `hp ≤ limit`, and every word `[a, a + 8)` of
  the claimed range `[hp, hp + n)` lies in the young generation `[youngLo, limit)` and does not
  wrap.

`YoungInv` is taken here as a premise. It joins `Init` / `RowSat` (boot and every runtime row
keep it) when those carry the off-heap separation (V5 marks-runtime), with witnesses on real
objects then.
-/
import BeamcProofs.Sim.MachEv

namespace BeamcProofs.Sim

namespace MachEv

variable {W : Type}

/-- The largest inline allocation, in bytes: `8 * MAX_HEAP_CHECK_WORDS`
(`crates/beamc-core/src/lower_rt.rs:77`, `MAX_HEAP_CHECK_WORDS = 1 << 24`). `lower_rt.rs:2551-2565`
rejects (`CompileError`) any allocation run over that many words, so every `HeapCheck { words }`
adds at most this to the heap register; the other inline allocations (`mach/hot_path.rs`
`check_heap`, `mach/inline_bif.rs`, the boxed float of `mach.rs` `sqrt`) are constant and smaller.
Allocations sized at run time go through runtime calls. -/
def maxInlineAllocBytes : Nat := 8 * 2 ^ 24

/-- **The young-generation invariant.** The heap register is 8-aligned and at or above the young
base `youngLo`, and `heap_limit + maxInlineAllocBytes` stays below `2 ^ 64` (so `hp + n` never wraps to 0). The last is a runtime
contract: the young generation is a Rust allocation in user address space, below `2 ^ 47`
(x86-64) or `2 ^ 48` (AArch64). -/
def YoungInv (arch : Arch) (abi : Abi) (s : State W) : Prop :=
  s.proc.youngLo.toNat ≤ (s.m.regs arch.heapReg).toNat ∧
  (s.m.regs arch.heapReg).toNat % 8 = 0 ∧
  (ctxWord abi s .heapLimit).toNat + maxInlineAllocBytes < 2 ^ 64

/-- `hp + n` does not wrap when `hp ≤ limit` and `n ≤ maxInlineAllocBytes`. -/
theorem heapAdd_toNat {hp lim : BitVec 64} (hl : hp.toNat ≤ lim.toNat)
    (nw : lim.toNat + maxInlineAllocBytes < 2 ^ 64) {n : Nat} (hn : n ≤ maxInlineAllocBytes) :
    (hp + BitVec.ofNat 64 n).toNat = hp.toNat + n := by
  unfold maxInlineAllocBytes at nw hn
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := n) (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- **`HeapCheck`'s compare** (`lea s0, [hp + n]; cmp s0, limit`, slow path when above): the
unsigned compare of the wrapped sum is the unbounded one. -/
theorem heapCheck_pass_iff {hp lim : BitVec 64} (hl : hp.toNat ≤ lim.toNat)
    (nw : lim.toNat + maxInlineAllocBytes < 2 ^ 64) {n : Nat} (hn : n ≤ maxInlineAllocBytes) :
    (hp + BitVec.ofNat 64 n).toNat ≤ lim.toNat ↔ hp.toNat + n ≤ lim.toNat := by
  rw [heapAdd_toNat hl nw hn]

/-- **The inline BIFs' room check** (`limit - hp`, slow path when below `n`): with `hp ≤ limit`
the difference does not wrap. -/
theorem heapRoom_pass_iff {hp lim : BitVec 64} (hl : hp.toNat ≤ lim.toNat) {n : Nat} :
    n ≤ (lim - hp).toNat ↔ hp.toNat + n ≤ lim.toNat := by
  rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using hl)]
  omega

/-- **The heap bump.** From `s` with `Separated`-style `hp ≤ limit` and `YoungInv`, a passed
capacity check for `n` bytes (`n` 8-aligned, at most `maxInlineAllocBytes`) and a step to `s'`
that sets the heap register to `hp + n` and keeps the young base and `heap_limit`:
* `s'` has `YoungInv` and `hp' ≤ limit`, and `hp' = hp + n` as numbers;
* every word `[a, a + 8)` with `hp ≤ a`, `a + 8 ≤ hp'` is in the young generation
  (`youngLo ≤ a`, `a + 8 ≤ limit`) and does not wrap. -/
theorem youngInv_bump {arch : Arch} {abi : Abi} {s s' : State W} {n : Nat}
    (inv : YoungInv arch abi s)
    (hl : (s.m.regs arch.heapReg).toNat ≤ (ctxWord abi s .heapLimit).toNat)
    (hn : n ≤ maxInlineAllocBytes) (al : n % 8 = 0)
    (pass : (s.m.regs arch.heapReg).toNat + n ≤ (ctxWord abi s .heapLimit).toNat)
    (hp' : s'.m.regs arch.heapReg = s.m.regs arch.heapReg + BitVec.ofNat 64 n)
    (yl : s'.proc.youngLo = s.proc.youngLo)
    (lim : ctxWord abi s' .heapLimit = ctxWord abi s .heapLimit) :
    YoungInv arch abi s' ∧
      (s'.m.regs arch.heapReg).toNat ≤ (ctxWord abi s' .heapLimit).toNat ∧
      (s'.m.regs arch.heapReg).toNat = (s.m.regs arch.heapReg).toNat + n ∧
      ∀ a, (s.m.regs arch.heapReg).toNat ≤ a → a + 8 ≤ (s'.m.regs arch.heapReg).toNat →
        s.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ (ctxWord abi s .heapLimit).toNat ∧ a + 8 ≤ 2 ^ 64 := by
  obtain ⟨ylo, hal, nw⟩ := inv
  have e : (s'.m.regs arch.heapReg).toNat = (s.m.regs arch.heapReg).toNat + n := by
    rw [hp']; exact heapAdd_toNat hl nw hn
  unfold maxInlineAllocBytes at nw
  refine ⟨⟨?_, ?_, ?_⟩, ?_, e, fun a ha ha' => ⟨by omega, by omega, by omega⟩⟩
  · rw [yl, e]; omega
  · rw [e]; omega
  · rw [lim]; unfold maxInlineAllocBytes; omega
  · rw [e, lim]; exact pass

/-- The addresses the process's own memory regions cover, where compiled code stores: the young
generation up to `heap_limit`, the process stack `[stackLo, stackTop)` and the `ProcessCtx`
fields. -/
def Owned (abi : Abi) (s : State W) (a : Nat) : Prop :=
  (s.proc.youngLo.toNat ≤ a ∧ a < (ctxWord abi s .heapLimit).toNat) ∨
    (s.stackLo.toNat ≤ a ∧ a < s.stackTop.toNat) ∨
    (∃ f, CtxReal abi f ∧ (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat ≤ a ∧
      a < (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat + 8)

/-- **The owned regions are fresh**: no owned address is an old-generation, overflow or
message-fragment word (`proc.off`) or a constant-area word. At the boot it is
`BootEnteredCore.fresh` (G1, META-LOAD); the runtime rows keep it (they put `off` words only in
blocks of their own, `RowSat`). -/
def OwnedFresh (abi : Abi) (prog : Prog) (s : State W) : Prop :=
  ∀ a, Owned abi s a → s.proc.off a = none ∧ prog.literals a = none

/-- **A store to an owned region misses `off` and the constant area** (MACHEV-OFF-IN-MEM, used for
`OffInMem` across Mach stores): every byte of the stored word `[a, a + 8)` is owned, so in
particular `a`. -/
theorem store_outside_off {abi : Abi} {prog : Prog} {s : State W} {a : Nat}
    (fresh : OwnedFresh abi prog s) (ha : Owned abi s a) :
    s.proc.off a = none ∧ prog.literals a = none :=
  fresh a ha

/-- A word of the young generation below `heap_limit` is owned. -/
theorem owned_young {abi : Abi} {s : State W} {a : Nat} (lo : s.proc.youngLo.toNat ≤ a)
    (hi : a + 8 ≤ (ctxWord abi s .heapLimit).toNat) : Owned abi s a :=
  .inl ⟨lo, by omega⟩

/-- A word of the process stack is owned. -/
theorem owned_stack {abi : Abi} {s : State W} {a : Nat} (lo : s.stackLo.toNat ≤ a)
    (hi : a + 8 ≤ s.stackTop.toNat) : Owned abi s a :=
  .inr (.inl ⟨lo, by omega⟩)

/-- A context field is owned. -/
theorem owned_ctx {abi : Abi} {s : State W} {f : CtxField} (hf : CtxReal abi f) :
    Owned abi s (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat :=
  .inr (.inr ⟨f, hf, Nat.le_refl _, by omega⟩)

end MachEv

end BeamcProofs.Sim
