/-
**`RT-COLLECT-CONTRACT`: the runtime thunk contract of a collecting OSBODY row** (Front B (b),
`META-RT`, trusted).

A collecting runtime call (`CallRt Yield` first; later GC points, receive waits) enters a compiled
thunk `beamrt_<Sym>_thunk` (R-RT-OSBODY, `asm_ctx.rs:3636-3696`) at `externPc` of its relocation.
The thunk is `naked_asm` and the helper Rust, outside the extracted code, so what it does when it
returns to compiled code is a contract, in two halves:

* **(I) the ISA half** (`X86RtThunk` / per ISA): it returns to the saved return address with SP
  back at the caller's, keeps the listed registers, and changes memory only where `RtWritable`
  allows (below SP in the process stack: the pushed return address and the suspend path's
  56-byte switch frame). Everything here is about ISA bytes and registers.
* **Not covered**: a thunk that does not return to compiled code (the process is killed or exits
  at the scheduling point) is outside this contract; that case belongs to the open item for a
  process killed by a signal at a scheduling point.
* **(II) the Mach half** (`RtCollectSem`, ISA-independent): what only the runtime decides and
  that no ISA byte or register states. Each clause and why it is not in (I):

| clause | what | why not ISA-expressible |
|---|---|---|
| `ctxAddr` | the process keeps its `ProcessCtx` | `Proc.ctxAddr` is the ghost identity of the process; the ISA only has `r15` / `x28` (kept in (I)) |
| `excTrace` | the raw trace is unchanged unless the row writes `exc_trace` | `raw_trace` is a Rust `Vec` (`Proc.excTrace`), not process memory |
| `liveX` | `live_x` unchanged | ghost count of root x registers (`Proc.liveX`) |
| `reloc` | `Relocated`: every root that represented a value represents it after | values are `FullRepr` over `heapView` (constant area, `proc.off`, `proc.bins`): the old generation, heap fragments and binaries are Rust allocations, not ISA memory the model owns |
| `sem` | the row's `RowSem` (yield: trace `[evYield]`, world unchanged by the row itself) and signal arrival (`signals`, mailbox suffix, `pendingExit`) | the event trace, the world, the mailbox and `pending_exit` are scheduler state (`Proc.world`, `mailbox`, `pendingExit`) |
| `sem` / `mboxCtl` | the mailbox's bookkeeping moves only by the kept arrivals, each on its lane; the pid is kept | `Proc.mbox` (`MsgQueue`), scheduler state |
| `sep` | `Separated` kept | where the runtime places the young generation (`youngLo`, `heap_limit`) after a collection; its one register clause (the heap pointer `r13` / `x26` at or below `heap_limit`) is an ISA fact, kept here only because `Separated` is one Mach predicate (to move into (I) with `Separated`'s split) |
| `off` | `OffInMem` / `OffSeparated` kept | a collection moves and grows the heap outside the young generation (`proc.off`: old generation, `HeapFrag`, message fragments, Rust allocations); that each of its words is still the machine word at its address and still lies apart from the young generation, the stack and `ctx` is the runtime's placement (README `R-RT-SEPARATED`) |
| `bins` | `BinsInMem` / `BinsSeparated` kept | the off-heap binaries (`RcBinary` headers and payloads) are Rust allocations the runtime places; that each `data` word still points to the published bytes and that each header and payload still lies apart from the young generation, the stack and `ctx` is the runtime's placement (README `R-RT-SEPARATED`) |

Compiler-produced facts never appear as conclusions of the contract: the StackMap root set
(`machRoots`, from `prog.stackRoots`), `liveX`, the frame layout, the return address and the
`ctx` field offsets are inputs (the rows of `RtWritable`, `rtKept`, the premises `hroots` /
`hdisj` of the `RowSat` proofs), discharged from `RunData` and proved lemmas.

`Proc` field by field (README R-RT-OSBODY, R-RT-Yield, `collect_at_suspend`): `ctxAddr`,
`excTrace` (unless written), `liveX`, `cursor` unchanged; `mailbox`, `dict`, `peers`, the overflow x registers
by relocation (`Relocated`'s `WordsKeep`) and, for `mailbox`, appended by signals; `pendingExit`
and `world` by `sem`; `youngLo`, `off`, `bins` free under a collection (the collector moves the
young generation and frees dead binaries; values are kept through `Relocated`), `off` still in memory
and separated (`off`).

**Relation to R-GROW.** `X86GrowThunk` is `X86RtThunk` (`X86GrowThunk.toRt`) plus `lower` /
`guard`: a non-collecting row whose own effect (`stack_limit`) is an ISA memory word, so its (II)
is empty.
-/
import BeamcProofs.Sim.MachToIsa.X86GrowMachEv

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach MachEv

variable {W : Type}

/-- The `ctx` fields that are roots at a collection (`machRoots`): `exc_reason`, `exc_trace`, the
x registers. -/
def RootField (f : CtxField) : Prop := f = .excReason ∨ f = .excTrace ∨ ∃ i, f = .xReg i

/-- **(II) of `RT-COLLECT-CONTRACT` (trusted, `META-RT`)**: the runtime's own part of a collecting
row's return to compiled code. `s'` is the Mach state after the row. -/
structure RtCollectSem (arch : Arch) (abi : Abi) (prog : Prog) (runtime : Runtime W)
    (signals : Runtime W → W → EntityId → List (Bool × FullVal) → Option FullVal → W → Prop)
    (row : AbiRow) (ms : State W) (tr : Trace) (s' : State W) : Prop where
  ctxAddr : s'.proc.ctxAddr = ms.proc.ctxAddr
  excTrace : row.ctxWrites .excTrace = false → s'.proc.excTrace = ms.proc.excTrace
  liveX : s'.proc.liveX = ms.proc.liveX
  reloc : Relocated arch abi prog (ms.m.pc + 1) (row.liveX ms.m) ms s' row.ctxWrites
  /-- The roots' words move by one function (`RelocFn`, beamrt's `evacuate` forwarding). -/
  relocFn : RelocFn arch abi prog (ms.m.pc + 1) (row.liveX ms.m) ms s' row.ctxWrites
  sem : ∃ w₁, RowSem.holds arch abi prog runtime row.sem ms tr w₁ s' ∧
    (if row.mayExhaust = true ∧ row.sem.ownsMailbox = false then
      ∃ msgs exit, signals runtime w₁ ms.proc.pid msgs exit s'.proc.world ∧
        ArgsRepr (heapView arch prog s') (s'.proc.mailbox.drop ms.proc.mailbox.length)
          (msgs.map (·.2)) ∧
        ms.proc.mailbox.length ≤ s'.proc.mailbox.length ∧
        s'.proc.mbox.ctl = (ms.proc.mbox.arrive (s'.proc.mailbox.drop ms.proc.mailbox.length)
          (msgs.map (·.1))).ctl ∧
        s'.proc.pendingExit = (ms.proc.pendingExit.orElse fun _ => exit)
    else
      s'.proc.world = w₁ ∧
        (row.sem.ownsMailbox = false →
          s'.proc.mailbox = ms.proc.mailbox ∧ s'.proc.mbox.ctl = ms.proc.mbox.ctl ∧
            s'.proc.pendingExit = ms.proc.pendingExit))
  mboxCtl : s'.proc.pid = ms.proc.pid ∧ ((s'.proc.pendingExit = ms.proc.pendingExit ∨
    ∃ w msgs e w', signals runtime w ms.proc.pid msgs (some e) w' ∧
      s'.proc.pendingExit = ms.proc.pendingExit.orElse fun _ => some e) ∧
    -- `RowSat`'s per-row exit clause (probed: A1, #2056).
    (row.sem ≠ .recvPeek → ms.proc.pendingExit = none → s'.proc.pendingExit = none))
  sep : Separated arch abi ms → Separated arch abi s'
  off : OffInMem prog ms ∧ OffSeparated abi prog ms → OffInMem prog s' ∧ OffSeparated abi prog s'
  bins : BinsInMem ms ∧ BinsSeparated abi ms → BinsInMem s' ∧ BinsSeparated abi s'
  /-- The overflow x registers (nparams item 3): written by the row, relocated as roots, or kept. -/
  buf : XExtraPlaced abi ms → ∀ j, j < xExtraCap abi → row.bufWrites j = false →
    xExtraWord abi s' j = xExtraWord abi ms j ∨
      (row.collects = true ∧ j < row.liveX ms.m - abi.xRegs)
  /-- The overflow buffer stays where it is and apart. -/
  xsep : XExtraSep abi prog ms ∧ BinsSeparated abi ms → XExtraSep abi prog s'
  xplaced : XExtraPlaced abi ms → XExtraPlaced abi s'
  /-- HEAP-ALIGN: the runtime keeps the heap register word-aligned (R-RT-SEPARATED). -/
  align : HeapAlignKept arch ms s'

/-- Where a collecting OSBODY thunk may write, seen from the call op's Mach state `ms`: the
process stack below SP (`[stackLo, SP)`: x86-64's `call` pushes the return address there, and the
suspend path stores its switch frame there, `beamrt_t2_suspend` writing 56 bytes at
`[saved_sp - 56, saved_sp)` with `saved_sp` the site's SP (x86-64 `asm_ctx.rs:3804`, writes `:3806-3817`; the AArch64 path, `:3857`, writes 160 bytes, `:3859-3872`); nothing of the
compiled frames lies below SP), the `ctx` fields the row writes, the root locations (`machRoots`:
StackMap slots and root `ctx` fields, which a collection relocates), and memory outside both the
process stack and every `ctx` word (the scheduler's OS stack, the heap, the `ctx` words the model
does not track such as `cs_regs`). -/
def RtWritable (arch : Arch) (abi : Abi) (prog : Prog) (row : AbiRow) (ms : State W)
    (a : BitVec 64) : Prop :=
  (ms.stackLo.toNat ≤ a.toNat ∧ a.toNat < (ms.m.regs arch.spReg).toNat) ∨
  (∃ f, CtxReal abi f ∧ row.ctxWrites f = true ∧ InWord (ctxAt abi ms f) a) ∨
  (∃ p : BitVec 64, MachEv.Loc.slot p ∈ machRoots arch abi prog ms (ms.m.pc + 1) (row.liveX ms.m) row.ctxWrites ∧ InWord p a) ∨
  (¬ (ms.stackLo.toNat ≤ a.toNat ∧ a.toNat < ms.stackTop.toNat) ∧
    ∀ f, CtxReal abi f → ¬ InWord (ctxAt abi ms f) a)

/-- Registers a collecting OSBODY thunk keeps: `ctx` (`r15` / `x28`, preserved by the ABI) and
every CSR that is not a root (reloaded from `cs_regs`, which the collector rewrites only at
roots, R-GC-CSR). -/
def rtKept (arch : Arch) (abi : Abi) (prog : Prog) (row : AbiRow) (ms : State W) : List Nat :=
  arch.ctxReg ::
    arch.csrs.filter (fun r => decide (MachEv.Loc.reg r ∉ machRoots arch abi prog ms (ms.m.pc + 1) (row.liveX ms.m) row.ctxWrites))

/-- **(I) of `RT-COLLECT-CONTRACT` on x86-64 (trusted, `META-RT`)**: `t` is the thunk entry (the
return address on top of the stack), `t'` the state when it returns to compiled code. R-RT-OSBODY:
the thunk pops the return address into `saved_pc` and `return_to_compiled` returns there with
`rsp` reloaded from `saved_sp` (`asm_ctx.rs:3646-3658`, `:982-999`). -/
structure X86RtThunk (kept : List Nat) (writable : BitVec 64 → Prop) (t t' : X86St) : Prop where
  ret : t'.pc = (t.mem.read64 (t.r 4)).toNat
  sp : t'.r 4 = t.r 4 + 8
  keep : ∀ r ∈ kept, t'.r r = t.r r
  mem : ∀ a, t'.mem a ≠ t.mem a → writable a

/-- R-GROW's ISA contract is an instance of (I), with its own effect on top. -/
theorem X86GrowThunk.toRt {ctx : BitVec 64} {offLimit offSaved frame lo : Nat}
    {owned : BitVec 64 → Prop} {t t' : X86St}
    (h : X86GrowThunk ctx offLimit offSaved frame lo owned t t') :
    X86RtThunk x86GrowKept (fun a => InWord (ctx + BitVec.ofNat 64 offLimit) a ∨
      InWord (ctx + BitVec.ofNat 64 offSaved) a ∨ owned a) t t' :=
  ⟨h.ret, h.sp, h.keep, h.mem⟩

/-- **`RowSat` for a collecting OSBODY row** (x86-64): from (I) (as seen from the call op's Mach
state: SP back, `rtKept` kept, writes only `RtWritable`) and (II). Premises from the compiler side:
`hroots` (every root slot is an aligned stack word or a root `ctx` field) and `hdisj` (distinct
real `ctx` fields are distinct words). -/
theorem x86_collect_rowSat {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {signals : Runtime W → W → EntityId → List (Bool × FullVal) → Option FullVal → W → Prop} (row : AbiRow)
    (hcol : row.collects = true) (hkept : row.regsKept = []) (hres : row.resumes = .next)
    (ms : State W) (t' : X86St) (proc' : Proc W) (tr : Trace)
    (hrun : ms.outcome = .running) (henv : ms.m.env = prog.consts ms.func)
    (hsep : Separated Arch.x86 abi ms)
    (hlo : ms.stackLo.toNat + 8 ≤ (ms.m.regs 4).toNat)
    (htop : (ms.m.regs 4).toNat ≤ ms.stackTop.toNat)
    (hroots : ∀ p : BitVec 64, MachEv.Loc.slot p ∈ machRoots Arch.x86 abi prog ms (ms.m.pc + 1) (row.liveX ms.m) row.ctxWrites →
      (ms.stackLo.toNat ≤ p.toNat ∧ p.toNat + 8 ≤ ms.stackTop.toNat ∧ p.toNat % 8 = 0) ∨
      ∃ g, RootField g ∧ CtxReal abi g ∧ p = ctxAt abi ms g)
    (hdisj : ∀ f g, CtxReal abi f → CtxReal abi g → f ≠ g →
      (ctxAt abi ms f).toNat + 8 ≤ (ctxAt abi ms g).toNat ∨
        (ctxAt abi ms g).toNat + 8 ≤ (ctxAt abi ms f).toNat)
    (sp : t'.r 4 = ms.m.regs 4) (keep : ∀ r ∈ rtKept Arch.x86 abi prog row ms, t'.r r = ms.m.regs r)
    (mem : ∀ a, t'.mem a ≠ ms.m.mem a → RtWritable Arch.x86 abi prog row ms a)
    (sem : RtCollectSem Arch.x86 abi prog runtime signals row ms tr
      { ms with m := x86GrowM ms.m t', proc := proc' }) :
    RowSat Arch.x86 abi prog runtime signals row ms tr
      { ms with m := x86GrowM ms.m t', proc := proc' } := by
  obtain ⟨hheap, hyoung, hctxs, hyl⟩ := hsep
  -- A byte of a real `ctx` word the row does not write and that is not a root did not change.
  have ctxKeep : ∀ f, CtxReal abi f → row.ctxWrites f = false → ¬ RootField f →
      ∀ b : BitVec 64, (ctxAt abi ms f).toNat ≤ b.toNat → b.toNat < (ctxAt abi ms f).toNat + 8 →
        t'.mem b = ms.m.mem b := by
    intro f hf hw hnr b h1 h2
    by_contra hne
    obtain ⟨_, _, hst⟩ := hctxs f hf
    rcases mem b hne with hs | ⟨g, hg, hgw, hgin⟩ | ⟨p, hp, hpin⟩ | ⟨-, hnot⟩
    · simp only [Arch.x86, ctxAt] at hs h1 h2 hst; omega
    · have hne' : f ≠ g := by rintro rfl; rw [hw] at hgw; cases hgw
      have := hdisj f g hf hg hne'; simp only [InWord] at hgin; omega
    · rcases hroots p hp with ⟨q1, q2, -⟩ | ⟨g, hgr, hg, rfl⟩
      · simp only [InWord, ctxAt] at hpin h1 h2 hst; omega
      · have hne' : f ≠ g := by rintro rfl; exact hnr hgr
        have := hdisj f g hf hg hne'; simp only [InWord] at hpin; omega
    · exact hnot f hf ⟨h1, h2⟩
  unfold RowSat
  refine ⟨?_, hrun, rfl, rfl, henv, rfl, rfl, rfl, sem.ctxAddr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hres]
    exact ⟨rfl, rfl, rfl, rfl, sp⟩
  · exact keep 15 (List.mem_cons_self ..)
  · intro r hr; rw [hkept] at hr; cases hr
  · intro f hf hw
    by_cases hr : RootField f
    · exact .inr ⟨hcol, hr⟩
    · left
      show (t'.mem).read64 (proc'.ctxAddr + _) = _
      have hca : proc'.ctxAddr = ms.proc.ctxAddr := sem.ctxAddr
      rw [hca]
      exact read64_keep (hctxs f hf).1 (ctxKeep f hf hw hr)
  · intro _ a hin ha8
    by_cases hroot : MachEv.Loc.slot (BitVec.ofNat 64 a) ∈
        machRoots Arch.x86 abi prog ms (ms.m.pc + 1) (row.liveX ms.m) row.ctxWrites
    · exact .inr (.inr ⟨hcol, hroot⟩)
    · refine .inr (.inl ?_)
      unfold InStack at hin
      simp only [Arch.x86] at hin
      have hlt : a < 2 ^ 64 := by have := ms.stackTop.isLt; omega
      have hto : (BitVec.ofNat 64 a).toNat = a := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
      refine read64_keep (by rw [hto]; omega) (fun b hb1 hb2 => ?_)
      rw [hto] at hb1 hb2
      by_contra hne
      rcases mem b hne with hs | ⟨g, hg, -, hgin⟩ | ⟨p, hp, hpin⟩ | ⟨hout, -⟩
      · simp only [Arch.x86] at hs; omega
      · obtain ⟨_, _, hst⟩ := hctxs g hg
        simp only [InWord, ctxAt] at hgin hst; omega
      · rcases hroots p hp with ⟨q1, q2, q3⟩ | ⟨g, -, hg, rfl⟩
        · apply hroot
          have hpa : p.toNat = a := by simp only [InWord] at hpin; omega
          have : p = BitVec.ofNat 64 a := by
            apply BitVec.eq_of_toNat_eq; rw [hpa, hto]
          rw [← this]; exact hp
        · obtain ⟨_, _, hst⟩ := hctxs g hg
          simp only [InWord, ctxAt] at hpin hst; omega
      · exact hout ⟨by omega, by omega⟩
  · rw [if_pos hcol]
    refine ⟨fun _ => sem.reloc, fun _ => sem.relocFn, fun r hr hn => keep r (List.mem_cons_of_mem _ ?_)⟩
    exact List.mem_filter.mpr ⟨hr, by simpa using hn⟩
  · obtain ⟨w₁, h1, h2⟩ := sem.sem
    exact ⟨w₁, h1, h2, sem.mboxCtl, fun _ => sem.sep ⟨hheap, hyoung, hctxs, hyl⟩, fun _ => sem.off, fun _ => sem.bins,
      sem.buf, sem.xsep, sem.xplaced, sem.align⟩

end BeamcProofs.Sim
