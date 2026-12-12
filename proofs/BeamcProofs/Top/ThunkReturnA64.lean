import BeamcProofs.Top.NativeXRetA64
import BeamcProofs.Sim.MachToIsa.A64GrowMachEv

/-!
# The runtime at a thunk entry on AArch64 (`THUNK-RETURN-A64`, META-RT)

The AArch64 counterpart of `ThunkReturnX86` (lead ruling 12-12 13:09). A `CallRt` site
(`aarch64.rs:913`) stores `x26` / `x27` to `ctx.heap_top` / `ctx.reds_left`, `SP` to
`ctx.saved_sp`, the address after its `bl` to `ctx.saved_pc`, switches `SP` to the scheduler's OS
stack and `bl`s the thunk; after the `bl` the compiled code reloads `SP`, `x26` and `x27` from
`ctx`. The trusted clause states only what the runtime does:

* **enter** (`A64RtEnter`): `x30` is the address after the `bl` (`ra`), `SP` the OS stack's,
  `ctx`'s `saved_sp` / `heap_top` / `reds_left` / `saved_pc` hold the call op's `SP` / `x26` /
  `x27` and `ra`, every other register (but the scratch `x16`) is the call op's;
* **returns** (`A64RtReturn`): every native edge from the entry returns to `ra` in the state of
  some `RowSat` successor `s'` of the call op under the callee's row: the registers related but
  `x26` / `x27` / `SP`, whose values `s'` has are in `ctx`'s `heap_top` / `reds_left` /
  `saved_sp`;
* **never returns from the instance** at the entry, and **terminates** (as on x86-64).

The post-`bl` reloads are compiled code, run by the engine (not trusted). `GrowStack` keeps its own
trusted thunk (`A64GrowThunk`, R-GROW).
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Opt.FullPassSound (eraseRuntimeEvents)

variable {W : Type}

/-- `ctx`'s word `f` in memory `mem` (the process `ms1`'s `ctx`). -/
def ctxWordIn (mabi : Abi) (ctx : BitVec 64) (mem : Memory) (f : CtxField) : BitVec 64 :=
  mem.read64 (ctx + BitVec.ofNat 64 (mabi.ctxOff f))

/-- The native entry of the runtime call at `ms1` (AArch64): the `bl` linked `ra`, `SP` the OS
stack (`osSp`, `ctx.sched_os_sp`), the saved words in `ctx`, the registers the call op's but `x16`,
memory the call op's but the four `ctx` words. -/
def A64RtEnter (mabi : Abi) (ms1 : State W) (ra : Nat) (osSp : BitVec 64) (t : A64St) : Prop :=
  t.x 30 = BitVec.ofNat 64 ra ∧ t.sp = osSp ∧
    ctxWordIn mabi ms1.proc.ctxAddr t.mem .savedSp = ms1.m.regs 31 ∧
    ctxWordIn mabi ms1.proc.ctxAddr t.mem .heapTop = ms1.m.regs 26 ∧
    ctxWordIn mabi ms1.proc.ctxAddr t.mem .redsLeft = ms1.m.regs 27 ∧
    ctxWordIn mabi ms1.proc.ctxAddr t.mem .savedPc = BitVec.ofNat 64 ra ∧
    (∀ r, r < 32 → r ≠ 16 → r ≠ 30 → t.x r = ms1.m.regs r) ∧
    (∀ r, 32 ≤ r → r < 64 → t.x r = ms1.m.regs r) ∧
    ∀ a, (∀ f, f = .savedSp ∨ f = .heapTop ∨ f = .redsLeft ∨ f = .savedPc →
      ¬ InWord (ms1.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff f)) a) → t.mem a = ms1.m.mem a

/-- The Mach state `m` with `x26`, `x27` and `SP` as the native state has them. -/
def a64RtOpen (m : MState) (x : A64St) : MState :=
  ((m.set 26 (x.x 26)).set 27 (x.x 27)).set 31 x.sp

/-- A return to compiled code from the thunk of `c` entered at `ms1` (AArch64): at `ra`, in the
state of a `RowSat` successor `s'` of `ms1` under `c`'s row but `x26` / `x27` / `SP`, which `ctx`
holds. -/
def A64RtReturn (mabi : Abi) (prog : Prog) (runtime : Runtime W) (tbl : AbiTable W) (c : Callee)
    (ms1 : State W) (ra : Nat) (out : Trace) (v : EventState A64St W) : Prop :=
  ∃ tr s', RowSat Arch.a64 mabi prog runtime tbl.signals (tbl.row c) ms1 tr s' ∧
    eraseRuntimeEvents out = eraseRuntimeEvents tr ∧ v.world = s'.proc.world ∧
    v.cpu.pc = ra ∧ RegsRel (a64RtOpen s'.m v.cpu) v.cpu ∧
    ctxWordIn mabi s'.proc.ctxAddr v.cpu.mem .savedSp = s'.m.regs 31 ∧
    ctxWordIn mabi s'.proc.ctxAddr v.cpu.mem .heapTop = s'.m.regs 26 ∧
    ctxWordIn mabi s'.proc.ctxAddr v.cpu.mem .redsLeft = s'.m.regs 27

/-- **`THUNK-RETURN-A64`**: the runtime at the entry of every `CallRt` thunk (`sym c`, the symbol
of the `bl`'s relocation; `ra` the address after it; `osSp` the OS stack). -/
def ThunkReturnA64 (code : List Std.U8) (relocs : List Reloc) (abi : EventABI A64St W)
    (runtime : Runtime W) (reds : RedsBackend A64St) (costs : Nat → Option Nat) (mabi : Abi)
    (prog : Prog) (tbl : AbiTable W) (sym : Callee → String) : Prop :=
  ∀ (c : Callee) off, RelocAtA64 relocs off (sym c) →
    ∀ (t : A64St) (ms1 : State W) osSp, t.pc = externPc off →
      ms1.outcome = .running → tbl.calleeAt prog ms1.func ms1.m.pc = some c →
      CallSiteOk Arch.a64 mabi prog (tbl.row c) c ms1 → A64RtEnter mabi ms1 (off + 4) osSp t →
      (∀ out v, EventEdge (a64LTSR code relocs) abi runtime reds costs ⟨t, ms1.proc.world⟩ out v →
        A64RtReturn mabi prog runtime tbl c ms1 (off + 4) out v) ∧
      (∀ value, ¬ abi.returnAt t value) ∧
      (∀ out final, EventFinal abi ⟨t, ms1.proc.world⟩ out final →
        ∃ last, MachEv.Ends Arch.a64 mabi prog tbl ms1 last final ∧
          eraseRuntimeEvents last = eraseRuntimeEvents out) ∧
      ((∃ out v, EventEdge (a64LTSR code relocs) abi runtime reds costs ⟨t, ms1.proc.world⟩ out v) ∨
        (∃ out final, EventFinal abi ⟨t, ms1.proc.world⟩ out final) ∨ abi.failStopAt t)

end BeamcProofs.Top
