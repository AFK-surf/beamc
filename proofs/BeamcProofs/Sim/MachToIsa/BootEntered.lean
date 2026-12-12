/-
# G1: the machine state beamrt enters an x-entry with (META-LOAD)

`BootEnteredX86` / `BootEnteredA64` state what beamrt's call into a compiled export leaves in the
ISA state at the image's entry, the function's **x-entry** (`Image.entries`, `FUNC` rows: the
x-entry offsets `encode/mod.rs:989-995`). They are the ISA form of `ExportBoot.entered`, trusted
(META-LOAD), each clause tied to the runtime code that establishes it:

* the call (three call sites, see below; the boot one is `exports.rs:2597-2613`), and
  `beamrt_call_xentry` itself (x86-64 `asm_ctx.rs:3908-3935`, AArch64 `:3939-3953`):
  - `ctx`: `mov r15, rdi` / `mov x28, x0` (`asm_ctx.rs:3916`, `:3943`);
  - the return word (`#1200` `entered_ret`, not repeated here): `call rsi` pushes the address
    after it (`:3919`), `blr x1` sets `x30` (`:3946`), both inside `beamrt_call_xentry`;
  - `align`: six pushes and `sub rsp, 8` on a 16-aligned SysV stack before `call rsi`
    (`:3910-3916`), so `rsp + 8 ≡ 0 (mod 16)` at the entry; AArch64 `a64_save!` keeps SP
    16-aligned (AAPCS64);
* the stack: `boot_entry` runs on the process stack (`init_stack`, `asm_ctx.rs:330-362`, the
  process trampoline), a reservation `[stack_lo, stack_hi)` above `2^31 + 64`
  (`stack_lo_supported`, tested `asm_ctx.rs:3974-3979`); `stackLo = stack_lo + CTX_X_EXTRA_COUNT
  * 8` (`exports.rs:1708-1710`), `stack_limit ≥ stack_lo + STACK_GUARD` (`exports.rs:875-888`);
  `stack_limit ≤ sp`: see `limitHi` below;
* `sep`: the young heap, the stack reservation and the `ProcessCtx` are distinct allocations
  (heap blocks, `alloc_stack`, the boxed `Process`); `heap_top ≤ heap_limit` (`ProcHeap`);
* the three ways beamrt calls a compiled export with `beamrt_call_xentry`, with `args` and `noExit`
  per path:
  - **spawn** (`spawn(Fun)` / `spawn(M, F, Args)`, `exports.rs:2161-2165`): `spawn_compiled(apply_entry,
    [target])` deep-copies `target` into the new heap as `x[0]` (`copy_args`, `scheduler.rs:3166-3181`);
    `apply_entry` (`exports.rs:2023-2029`) runs `prepare_apply_entry` (`:2004-2019`), which stores the
    elements of `target`'s argument list, subterms of that copy, in `x[0..n]` (`set_x`), and calls the
    resolved x-entry (`:2027`). `noExit`: `prepare_slice` (`scheduler.rs:2304-2318`) fetches the
    signals at the start of the slice and finalizes a process with a pending exit before it runs; a
    `copy_args` that collects and leaves a pending exit (`scheduler.rs:3172`) is finalized there.
  - **main** (`boot_entry`, `exports.rs:2597-2613`, `Boot::advance` `:2487-2519`): the on-load
    functions (arity 0) and then the entry function run in the init process; before the entry,
    `prepare_main_entry` stores `argv`, a list built on the process heap, in `x[0]` (`:2585-2594`).
    `noExit`: a pending exit is set only by `kill_with` while the signals are handled at the start of
    a slice (`scheduler.rs:3809-3811`, finalized at `:2315-2318` before the slice runs), by the
    `GrowStack` failure (`exports.rs:897`, followed by `exit_helper`, which does not return), or by
    `Proc::exit` (`process.rs:1381`, `die_now`); none of them returns to `Boot::advance`.
  - **user I/O** (`stdio.rs:415-422`, `:625-627`): the I/O server, a Rust-native process
    (`Entry::UserIo`, `process.rs:975-977`), calls an exported function with the arguments of a
    request message (on its heap) in `x[0..n]`. `noExit` is **not** established on this path: for a
    started Rust-native process `prepare_slice` does not finalize a pending exit (`needs_unwind`,
    `scheduler.rs:2314-2315`), and `user_entry` does not test `pending_exit` before
    `CallCompiled`. Open (RC: test it before the call, or the path is excluded from `model.boot`);
* `world`, `mailbox`: the process the scheduler runs is the one booted (its world and mailbox).
* the young heap (`YoungInv` at the entry, E4c `Sim/HeapInv.lean`; the ghost `proc.youngLo` is the
  start of the process's current young block): a new process gets `heap_top = young.start()` and
  `heap_limit = young.end()` (`Process::new`, `process.rs:838-845`, `ProcHeap::new`); later the
  runtime only bumps `heap_top` inside the block or lowers `heap_limit` to `heap_top`
  (`process.rs:1050`, `:1115-1135`, `scheduler.rs:4977-4978`), and a collection installs a new
  block the same way, so at every entry
  - `youngHp`: `young.start() ≤ heap_top`;
  - `hpAlign`: `heap_top` is 8-aligned: a `Block` is 8-byte aligned (`heap.rs:30`, a `*mut u64`
    allocation) and every bump is whole words (`heap.rs:2143-2165`, `alloc_words`);
  - `fresh`: the young block, the process stack and the `ProcessCtx` are allocations of their own,
    so no address of `[young.start(), heap_limit)`, of `[stackLo, stackTop)` or of a context field
    is an old-generation, overflow or message-fragment word (`proc.off`: separate `Block`s,
    `heap.rs:3-5`) or a constant-area word (`literals`: the image's rodata and the literal storage
    registered at load, `program.rs:414-415`, not process memory). These are the places compiled
    code stores to, so `OffInMem` survives its stores (`store_outside_off`, E4c);
  - `noWrap`: `heap_limit + 8 * 2^24 < 2^64` (the largest inline allocation, `lower_rt.rs:77`,
    E4c `maxInlineAllocBytes`): `heap_limit ≤ young.end()` is a user-space address, below `2^47`
    on x86-64 (Linux, OpenBSD) and `2^48` on AArch64 (Linux, macOS, OpenBSD) (platform, trusted).
* `offMem`, `literalsMem` (`MemHoldsOff` at the entry): the ghost `proc.off` and the constant area
  `literals` are views of machine memory, not copies: the old generation, `ProcHeap.overflow` and the
  message fragments are heap `Block`s the process's terms point into (`heap.rs:3-5`), and the
  literals are the loaded image's rodata and the literal storage registered at load
  (`program.rs:414-415`), so every word either view holds is the word memory holds there.
* `offSep` (`MachEv.OffSeparated` at the entry, README `R-RT-SEPARATED`): each word `[a, a + 8)`
  of `proc.off` (else the constant area) lies apart from the young words `[youngLo, heap_limit)`,
  the stack `[stackLo, stackTop)` and every `ctx` word, and does not wrap. The old generation,
  `ProcHeap.overflow` and the message fragments are `Block`s of their own (`heap.rs:484`,
  `process.rs:303`, `mailbox.rs:680`), the constant area is the image's rodata and the literal
  storage registered at load (`program.rs:414-415`), and the young block, the stack slab and the
  `Arc<ProcCell>` are further live allocations (`heap.rs:78-98`, `memory.rs:97-110`,
  `scheduler.rs:3028`): simultaneously live allocations are disjoint, so no word of one overlaps
  another (`fresh` is the per-address form of the same fact, used by E4c). `offMem`,
  `literalsMem` and `offSep` give `MachEv.Init` its `OffInMem` and `OffSeparated`
  (`offInMem_of_boot`, `offSeparated_of_boot`).
* `limitHi` (`stack_limit ≤ sp`) is **not** guaranteed today: `stack_limit` starts at the stack top
  less 2048 (`process.rs:848`, `scheduler.rs:2602`) and nothing bounds the frames pushed before the
  x-entry. It is kept because `MachRel.EntryOk` (every activation, the boot one included) and the
  grow path (`EntryProbe.lean`, `MachEv.lean:600-605`) use it; whether RC clamps `stack_limit` at
  the entry or the invariant is weakened is the lead's decision (12-11).

The arguments are in `ctx.x_regs` (and `x_extra`), **not** in the argument registers: the
x-entry stub (`encode/x86_64.rs:1474-1507`, `encode_xentry`) loads them and jumps to the function.
-/
import BeamcProofs.Sim.MachEv
import BeamcProofs.Sim.MachToIsa.X86Isa
import BeamcProofs.Sim.MachToIsa.A64Isa
import BeamcProofs.Spec.FullRuntime

namespace BeamcProofs.Sim.BootEntered

open BeamcProofs.Spec BeamcProofs.Sim.MachEv

variable {W : Type}

/-- The `MachEv` view of a raw boot state that `Separated`, `ctxWord` and the heap view read: the
heap register's value `heapV`, the memory, the ghost process and stack bounds (they read no other
register, nor `func` / `env` / `pc`). -/
def bootView (heapV : BitVec 64) (mem : Memory) (proc : Proc W)
    (stackLo stackTop : BitVec 64) : State W where
  m := { pc := 0, regs := fun _ => heapV, flags := none, mem := mem }
  func := 0
  frames := []
  outcome := .running
  stackTop := stackTop
  stackLo := stackLo
  entered := false
  proc := proc

/-- The heap view of the boot state: `MachEv.heapView` with the constant area `literals`. -/
def bootHeap (arch : Arch) (literals : Mem) (s : State W) : HeapView where
  stable a :=
    if s.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ (s.m.regs arch.heapReg).toNat then
      Memory.words s.m.mem a
    else (s.proc.off a).orElse fun _ => literals a
  bins := s.proc.bins

/-- The word holding x register `i`: `ctx.x_regs[i]` below `abi.xRegs`, `x_extra` above. -/
def xWord (abi : Abi) (s : State W) (i : Nat) : BitVec 64 :=
  if i < abi.xRegs then ctxWord abi s (.xReg i) else (s.proc.xExtra[i - abi.xRegs]?).getD 0

/-- **G1, target-independent part**, on the values of the `ctx`, heap and stack-pointer registers
(`ctxV`, `heapV`, `spV`) and the memory `mem` at the entry. -/
structure BootEnteredCore (arch : Arch) (abi : Abi) (literals : Mem) (ctxV heapV spV : BitVec 64)
    (mem : Memory) (args : List FullVal) (process : Process W) (proc : Proc W)
    (stackLo stackTop : BitVec 64) : Prop where
  ctx : ctxV = proc.ctxAddr
  noExit : proc.pendingExit = none
  lo : 2 ^ 31 + 64 ≤ stackLo.toNat
  spLo : stackLo.toNat ≤ spV.toNat
  spHi : spV.toNat + arch.raPush ≤ stackTop.toNat
  align : (spV.toNat + arch.raPush) % 16 = 0
  limitLo : stackLo.toNat + abi.stackGuard ≤
    (ctxWord abi (bootView heapV mem proc stackLo stackTop) .stackLimit).toNat
  limitHi : (ctxWord abi (bootView heapV mem proc stackLo stackTop) .stackLimit).toNat ≤ spV.toNat
  sep : Separated arch abi (bootView heapV mem proc stackLo stackTop)
  args : List.Forall₂
    (fun i v => FullRepr (bootHeap arch literals (bootView heapV mem proc stackLo stackTop))
      (xWord abi (bootView heapV mem proc stackLo stackTop) i) v)
    (List.range args.length) args
  world : proc.world = process.world
  mailbox : ArgsRepr (bootHeap arch literals (bootView heapV mem proc stackLo stackTop))
    proc.mailbox (process.mailbox.messages.map (·.value))
  youngHp : proc.youngLo.toNat ≤ heapV.toNat
  hpAlign : heapV.toNat % 8 = 0
  fresh : ∀ a,
    (proc.youngLo.toNat ≤ a ∧
        a < (ctxWord abi (bootView heapV mem proc stackLo stackTop) .heapLimit).toNat) ∨
      (stackLo.toNat ≤ a ∧ a < stackTop.toNat) ∨
      (∃ f, CtxReal abi f ∧ (proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat ≤ a ∧
        a < (proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat + 8) →
    proc.off a = none ∧ literals a = none
  noWrap : (ctxWord abi (bootView heapV mem proc stackLo stackTop) .heapLimit).toNat + 8 * 2 ^ 24 <
    2 ^ 64
  offMem : ∀ a x, proc.off a = some x → Memory.words mem a = some x
  literalsMem : ∀ a x, literals a = some x → Memory.words mem a = some x
  offSep : ∀ a, ((proc.off a).orElse fun _ => literals a).isSome →
    a + 8 ≤ 2 ^ 64 ∧
    (a + 8 ≤ proc.youngLo.toNat ∨
      (ctxWord abi (bootView heapV mem proc stackLo stackTop) .heapLimit).toNat ≤ a) ∧
    (a + 8 ≤ stackLo.toNat ∨ stackTop.toNat ≤ a) ∧
    ∀ f, CtxReal abi f →
      a + 8 ≤ (proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat ∨
        (proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat + 8 ≤ a

/-- **G1 on x86-64** (META-LOAD): the state `beamrt_call_xentry` enters the x-entry with, for
some ghost process `proc` and stack bounds. -/
def BootEnteredX86 (abi : Abi) (literals : Mem) (args : List FullVal) (process : Process W)
    (x : X86St) : Prop :=
  ∃ (proc : Proc W) (stackLo stackTop : BitVec 64),
    BootEnteredCore Arch.x86 abi literals (x.r Arch.x86.ctxReg) (x.r Arch.x86.heapReg)
      (x.r Arch.x86.spReg) x.mem args process proc stackLo stackTop

/-- The AArch64 register file as `MachEv` numbers it: `x0`–`x30`, and SP as register 31. -/
def a64Regs (x : A64St) : Nat → BitVec 64 := fun r => if r = 31 then x.sp else x.x r

/-- **G1 on AArch64** (META-LOAD). -/
def BootEnteredA64 (abi : Abi) (literals : Mem) (args : List FullVal) (process : Process W)
    (x : A64St) : Prop :=
  ∃ (proc : Proc W) (stackLo stackTop : BitVec 64),
    BootEnteredCore Arch.a64 abi literals (a64Regs x Arch.a64.ctxReg)
      (a64Regs x Arch.a64.heapReg) (a64Regs x Arch.a64.spReg) x.mem args process proc stackLo stackTop

/-- **`OffInMem` at the boot** (for `MachEv.Init`): any state with the boot memory and ghost
process, under a program whose constant area is the boot's, has the heap outside the young
generation in memory. -/
theorem offInMem_of_boot {arch : Arch} {abi : Abi} {literals : Mem} {ctxV heapV spV : BitVec 64}
    {mem : Memory} {args : List FullVal} {process : Process W} {proc : Proc W}
    {stackLo stackTop : BitVec 64}
    (b : BootEnteredCore arch abi literals ctxV heapV spV mem args process proc stackLo stackTop)
    {prog : Prog} (hl : prog.literals = literals) {s : State W} (hm : s.m.mem = mem)
    (hp : s.proc = proc) : OffInMem prog s := by
  intro a x hx
  rw [hm]
  rw [hp, hl] at hx
  cases ho : proc.off a with
  | some y =>
    rw [ho] at hx
    simp only [Option.orElse_some, Option.some.injEq] at hx
    subst hx
    exact b.offMem a y ho
  | none =>
    rw [ho] at hx
    simp only [Option.orElse_none] at hx
    exact b.literalsMem a x hx

/-- **`OffSeparated` at the boot** (for `MachEv.Init`): any state with the boot memory, ghost
process and stack bounds, under a program whose constant area is the boot's. -/
theorem offSeparated_of_boot {arch : Arch} {abi : Abi} {literals : Mem}
    {ctxV heapV spV : BitVec 64} {mem : Memory} {args : List FullVal} {process : Process W}
    {proc : Proc W} {stackLo stackTop : BitVec 64}
    (b : BootEnteredCore arch abi literals ctxV heapV spV mem args process proc stackLo stackTop)
    {prog : Prog} (hl : prog.literals = literals) {s : State W} (hm : s.m.mem = mem)
    (hp : s.proc = proc) (hlo : s.stackLo = stackLo) (hhi : s.stackTop = stackTop) :
    OffSeparated abi prog s := by
  intro a ha
  have hlim : ctxWord abi s .heapLimit =
      ctxWord abi (bootView heapV mem proc stackLo stackTop) .heapLimit := by
    simp only [ctxWord, bootView, hm, hp]
  rw [hp, hl] at ha
  rw [hlim, hp, hlo, hhi]
  exact b.offSep a ha

end BeamcProofs.Sim.BootEntered
