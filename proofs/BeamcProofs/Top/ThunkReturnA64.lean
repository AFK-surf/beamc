import BeamcProofs.Top.NativeXRetA64
import BeamcProofs.Sim.MachToIsa.A64GrowMachEv

/-!
# The runtime at a thunk entry on AArch64 (`THUNK-RETURN-A64`, META-RT)

The AArch64 counterpart of `ThunkReturnX86` (lead ruling 12-12 13:09). A `CallRt` site
(`aarch64.rs:913`) stores `x26` / `x27` to `ctx.heap_top` / `ctx.reds_left`, `SP` to
`ctx.saved_sp`, the address after its `bl` to `ctx.saved_pc`, switches `SP` to the scheduler's OS
stack and `bl`s the thunk; after the `bl` the compiled code reloads `SP`, `x26` and `x27` from
`ctx`. The trusted clause states only what the runtime does:

* **enter** (`A64RtEnter`): `x30` is the address after the `bl` (`ra`), memory the call op's with
  `ctx`'s `heap_top` / `reds_left` / `saved_sp` / `saved_pc` written with the call op's `x26` /
  `x27` / `SP` and `ra` (`a64RtSaved`), `SP` the OS stack's, every other register (but the scratch
  `x16`) the call op's;
* **returns** (`A64RtReturn`): every native edge from the entry is a return in the state of some
  `RowSat` successor `s'` of the call op under the callee's row: to `ra` with the registers related
  but `x26` / `x27` / `SP`, whose values `s'` has are in `ctx`'s `heap_top` / `reds_left` /
  `saved_sp` (a row resuming at the next op), or at the restarted function's x-entry
  (`A64RtRestartAt`, lead ruling 12-12 13:30);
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

/-- The memory at the thunk entry of the runtime call at `ms1` (AArch64): the call op's, with
`ctx`'s `heap_top`, `reds_left`, `saved_sp` and `saved_pc` written (in the site's order) with `x26`,
`x27`, `SP` and `ra`. -/
def a64RtSaved (mabi : Abi) (ms1 : State W) (ra : Nat) : Memory :=
  let at_ := fun f => ms1.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff f)
  (((ms1.m.mem.write64 (at_ .heapTop) (ms1.m.regs 26)).write64 (at_ .redsLeft) (ms1.m.regs 27)).write64
    (at_ .savedSp) (ms1.m.regs 31)).write64 (at_ .savedPc) (BitVec.ofNat 64 ra)

/-- The native entry of the runtime call at `ms1` (AArch64): the `bl` linked `ra`, memory
`a64RtSaved`, `SP` the OS stack (the word at `ctx + osOff`, `ctx.sched_os_sp`), the registers the
call op's but the scratch `x16` and the link `x30`. -/
def A64RtEnter (mabi : Abi) (osOff : Nat) (ms1 : State W) (ra : Nat) (t : A64St) : Prop :=
  t.x 30 = BitVec.ofNat 64 ra ∧ t.mem = a64RtSaved mabi ms1 ra ∧
    t.sp = t.mem.read64 (ms1.proc.ctxAddr + BitVec.ofNat 64 osOff) ∧
    (∀ r, r < 31 → r ≠ 16 → r ≠ 30 → t.x r = ms1.m.regs r) ∧
    (∀ r, 32 ≤ r → r < 64 → t.x r = ms1.m.regs r)

/-- The Mach state `m` with `x26`, `x27` and `SP` as the native state has them. -/
def a64RtOpen (m : MState) (x : A64St) : MState :=
  ((m.set 26 (x.x 26)).set 27 (x.x 27)).set 31 x.sp

/-- A restart's landing (AArch64, as `X86RtRestartAt`): at the restarted function's x-entry `a`,
related to some `m₀` (`ctx` in `x28`) whose x-entry post-state is `s'`. -/
def A64RtRestartAt (mabi : Abi) (prog : Prog) (s' : State W) (x : A64St) : Prop :=
  ∃ a m₀, prog.funcAt a = some s'.func ∧ x.pc = a.toNat ∧ RegsRel m₀ x ∧
    m₀.regs 28 = s'.proc.ctxAddr ∧
    s'.m = xentryState Arch.a64 (fun i => ctxWord mabi s' (.xReg i)) (prog.nparams s'.func) m₀

/-- A return to compiled code from the thunk of `c` entered at `ms1` (AArch64), in the state of a
`RowSat` successor `s'` of `ms1` under `c`'s row: a row that resumes at the next op returns to `ra`
(the reloads after the `bl`) related but `x26` / `x27` / `SP`, which `ctx` holds; a restart lands at
the restarted function's x-entry (`A64RtRestartAt`). -/
def A64RtReturn (mabi : Abi) (prog : Prog) (runtime : Runtime W) (tbl : AbiTable W) (c : Callee)
    (ms1 : State W) (ra : Nat) (out : Trace) (v : EventState A64St W) : Prop :=
  ∃ tr s', RowSat Arch.a64 mabi prog runtime tbl.signals (tbl.row c) ms1 tr s' ∧
    eraseRuntimeEvents out = eraseRuntimeEvents tr ∧ v.world = s'.proc.world ∧
    match (tbl.row c).resumes with
    | .next => v.cpu.pc = ra ∧ RegsRel (a64RtOpen s'.m v.cpu) v.cpu ∧
        ctxWordIn mabi s'.proc.ctxAddr v.cpu.mem .savedSp = s'.m.regs 31 ∧
        ctxWordIn mabi s'.proc.ctxAddr v.cpu.mem .heapTop = s'.m.regs 26 ∧
        ctxWordIn mabi s'.proc.ctxAddr v.cpu.mem .redsLeft = s'.m.regs 27
    | .restart => A64RtRestartAt mabi prog s' v.cpu

/-- **`THUNK-RETURN-A64`**: the runtime at the entry of every `CallRt` thunk (`sym c`, the symbol
of the `bl`'s relocation; `ra` the address after it; `osOff` the `ctx` offset of the OS stack pointer). -/
def ThunkReturnA64 (code : List Std.U8) (relocs : List Reloc) (abi : EventABI A64St W)
    (runtime : Runtime W) (reds : RedsBackend A64St) (costs : Nat → Option Nat) (mabi : Abi)
    (prog : Prog) (tbl : AbiTable W) (sym : Callee → String) (osOff : Nat) : Prop :=
  ∀ (c : Callee) off, RelocAtA64 relocs off (sym c) →
    ∀ (t : A64St) (ms1 : State W), t.pc = externPc off →
      ms1.outcome = .running → tbl.calleeAt prog ms1.func ms1.m.pc = some c →
      CallSiteOk Arch.a64 mabi prog (tbl.row c) c ms1 → A64RtEnter mabi osOff ms1 (off + 4) t →
      (∀ out v, EventEdge (a64LTSR code relocs) abi runtime reds costs ⟨t, ms1.proc.world⟩ out v →
        A64RtReturn mabi prog runtime tbl c ms1 (off + 4) out v) ∧
      (∀ value, ¬ abi.returnAt t value) ∧
      (∀ out final, EventFinal abi ⟨t, ms1.proc.world⟩ out final →
        ∃ last, MachEv.Ends Arch.a64 mabi prog tbl ms1 last final ∧
          eraseRuntimeEvents last = eraseRuntimeEvents out) ∧
      ((∃ out v, EventEdge (a64LTSR code relocs) abi runtime reds costs ⟨t, ms1.proc.world⟩ out v) ∨
        (∃ out final, EventFinal abi ⟨t, ms1.proc.world⟩ out final) ∨ abi.failStopAt t)

end BeamcProofs.Top
