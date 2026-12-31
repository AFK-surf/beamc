import BeamcProofs.Top.NativeXRetA64
import BeamcProofs.Sim.MachToIsa.A64GrowMachEv

/-!
# The runtime at a thunk entry on AArch64 (`THUNK-RETURN-A64`, META-RT)

The AArch64 counterpart of `ThunkReturnX86`. `encode_function` lowers `CallRt` to a `CallFunc` of
the thunk's reserved id (`aarch64.rs:1400`, `thunk_calls::runtime_call`): the site is one `bl`
relocated to the thunk symbol (`A64SiteAt`'s `field_func` thunk branch), as x86-64's `call rel32`.
The trusted clause states only what the runtime does:

* **enter** (`A64RtEnter`): `x30` is the address after the `bl` (`ra`), SP and memory the call
  op's, every other register the call op's (in the pre-link machine `a64LTSR` the `bl` goes straight
  to the thunk; a linker veneer would clobber only `x16` / `x17`, which the clause leaves out
  conservatively);
* **returns** (`A64RtReturn`): every native edge from the entry is a return in the state of some
  `RowSat` successor `s'` of the call op under the callee's row: at its op related (a row resuming
  at the next op, the thunk restoring the registers), or at the restarted function's x-entry
  (`A64RtRestartAt`, lead ruling 12-12 13:30);
* **never returns from the instance** at the entry, and **terminates** (as on x86-64).

`GrowStack` keeps its own trusted thunk (`A64GrowThunk`, R-GROW).
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)

variable {W : Type}

/-- The native entry of the runtime call at `ms1` (AArch64): the `bl` linked `ra`, SP and memory
the call op's, the registers the call op's but `x30` (and the veneer scratch `x16` / `x17`). -/
def A64RtEnter (ms1 : State W) (ra : Nat) (t : A64St) : Prop :=
  t.x 30 = BitVec.ofNat 64 ra ∧ t.sp = ms1.m.regs 31 ∧ t.mem = ms1.m.mem ∧
    ∀ r, A64Tracked r → r ≠ 30 → t.x r = ms1.m.regs r

/-- A restart's landing (AArch64, as `X86RtRestartAt`): at the restarted function's x-entry `a`,
related to some `m₀` (`ctx` in `x28`) whose x-entry post-state is `s'`. -/
def A64RtRestartAt (mabi : Abi) (prog : Prog) (s' : State W) (x : A64St) : Prop :=
  ∃ a m₀, prog.funcAt a = some s'.func ∧ x.pc = a.toNat ∧ RegsRel m₀ x ∧
    m₀.regs 28 = s'.proc.ctxAddr ∧
    s'.m = xentryState Arch.a64 (fun i => ctxWord mabi s' (.xReg i)) (prog.nparams s'.func) m₀

/-- A return to compiled code from the thunk of `c` entered at `ms1` (AArch64): a `RowSat`
successor `s'` of `ms1` under `c`'s row represents it, at its op (a row resuming at the next op) or
at the restarted function's x-entry (`A64RtRestartAt`). **The per-row exit clause** (ENV-END v4
P1-2, lifts the AArch64 half of `NO-EXIT-SIGNAL`, as `X86RtReturn`; `U-RT-ROW-EXIT`): it returns
with no exit pending if none was pending at the call: an exit fetched during the call ends the
process inside it (`RowSat`'s clause). The certified callees are `Yield`, `Raise`,
`CallBifDirect`, `ApplyMfaPacked` and `GrowStack` (CERT-RT-RELOCS); `RecvPeek`, whose fast path
returns with an exit pending, is not one. -/
def A64RtReturn (mabi : Abi) (prog : Prog) (runtime : Runtime W) (tbl : AbiTable W) (c : Callee)
    (ms1 : State W) (out : Trace) (v : EventState A64St W) : Prop :=
  ∃ tr s', RowSat Arch.a64 mabi prog runtime tbl.signals (tbl.row c) ms1 tr s' ∧
    eraseInternalEvents out = eraseInternalEvents tr ∧ v.world = s'.proc.world ∧
    (ms1.proc.pendingExit = none → s'.proc.pendingExit = none) ∧
    match (tbl.row c).resumes with
    | .next | .poll => v.cpu.pc = opAddrOf prog s'.func s'.m.pc ∧ RegsRel s'.m v.cpu
    | .restart => A64RtRestartAt mabi prog s' v.cpu

/-- **`THUNK-RETURN-A64`**: the runtime at the entry of every `CallRt` thunk (`sym c`, the symbol
of the `bl`'s relocation, the entry linked to the address after it). -/
def ThunkReturnA64 (code : List Std.U8) (relocs : List Reloc) (abi : EventABI A64St W)
    (runtime : Runtime W) (reds : RedsBackend A64St) (costs : Nat → Option Nat) (mabi : Abi)
    (prog : Prog) (tbl : AbiTable W) (sym : Callee → String) : Prop :=
  ∀ (c : Callee) off, RelocAtA64 relocs off (sym c) →
    ∀ (t : A64St) (ms1 : State W), t.pc = externPc off →
      ms1.outcome = .running → tbl.calleeAt prog ms1.func ms1.m.pc = some c →
      CallSiteOk Arch.a64 mabi prog (tbl.row c) c ms1 → Separated Arch.a64 mabi ms1 →
      A64RtEnter ms1 (off + 4) t →
      (∀ out v, EventEdge (a64LTSR code relocs) abi runtime reds costs ⟨t, ms1.proc.world⟩ out v →
        A64RtReturn mabi prog runtime tbl c ms1 out v) ∧
      (∀ value, ¬ abi.returnAt t value) ∧
      (∀ out final, EventFinal abi ⟨t, ms1.proc.world⟩ out final →
        ∃ last, MachEv.Ends Arch.a64 mabi prog tbl ms1 last final ∧
          eraseInternalEvents last = eraseInternalEvents out) ∧
      ((∃ out v, EventEdge (a64LTSR code relocs) abi runtime reds costs ⟨t, ms1.proc.world⟩ out v) ∨
        (∃ out final, EventFinal abi ⟨t, ms1.proc.world⟩ out final) ∨ abi.failStopAt t ∨
        -- the per-row exit clause: the runtime may end the process inside the call (an exit
        -- fetched there, `EnvEndScope`'s `killed`): no edge, no end
        ∃ e, abi.envEndAt t ms1.proc.world e)

end BeamcProofs.Top
