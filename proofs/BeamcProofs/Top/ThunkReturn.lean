import BeamcProofs.Sim.MachToIsa.X86FirstHop

/-!
# The runtime at a thunk entry (`NativeModel.ThunkReturn`, x86-64)

`MarksRuntime` says where the model marks events (nowhere in the text, the return landing, the
fail-stop scope). What the runtime does once compiled code has called into it is this clause
(lead ruling 12-12 10:34, the generalization of `ThunkReturnX86 yieldClass` to every callee of
`AbiTable.row`): from a native state that entered the thunk of a runtime call op `ms1`,

* **enter** (`X86RtEnter`): `call` pushed the address of the op after the call, SP is 8 below the
  call op's, every register but SP and the call site's setup scratch is the call op's;
* **returns** (`X86RtReturn`): every native edge from the entry is a return to compiled code that
  some `RowSat` successor of `ms1` under the callee's row represents (the events agree up to
  runtime events, the world is the successor's, the pc is its op's address, the registers, flags
  and memory are related);
* **never returns from the instance** at the entry, and **terminates**: an edge leaves, the
  process ends (then `MachEv` ends there with the same final), or the instance fail-stops.

It is a trusted model clause (`META-RT`), next to `BootsAtExports` and `InternedAtomsAgree`.
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Opt.FullPassSound (eraseRuntimeEvents)

variable {W : Type}

/-- The native entry of the runtime call at `ms1` (x86-64): the return address (the next op's) at
the new SP, 8 below the call op's, the other registers the call op's but the setup's `scratch`. -/
def X86RtEnter (prog : Prog) (scratch : List Nat) (ms1 : State W) (t : X86St) : Prop :=
  t.r 4 = ms1.m.regs 4 - 8 ∧
    t.mem = ms1.m.mem.write64 (ms1.m.regs 4 - 8) (prog.retAddr ms1.func (ms1.m.pc + 1)) ∧
    ∀ r, r < 16 → r ≠ 4 → r ∉ scratch → t.r r = ms1.m.regs r

/-- A return to compiled code from the thunk of `c` entered at `ms1`: a `RowSat` successor of
`ms1` under `c`'s row represents it. -/
def X86RtReturn (mabi : Abi) (prog : Prog) (runtime : Runtime W) (tbl : AbiTable W) (c : Callee)
    (ms1 : State W) (out : Trace) (v : EventState X86St W) : Prop :=
  ∃ tr s', RowSat Arch.x86 mabi prog runtime tbl.signals (tbl.row c) ms1 tr s' ∧
    eraseRuntimeEvents out = eraseRuntimeEvents tr ∧ v.world = s'.proc.world ∧
    v.cpu.pc = opAddrOf prog s'.func s'.m.pc ∧ RegsRelX86 s'.m v.cpu

/-- **`THUNK-RETURN` (x86-64)**: the runtime at the entry of every runtime call's thunk (`sym c`,
the symbol of a relocation to it; `scratch c`, its call sites' setup scratch registers). -/
def ThunkReturnX86 (code : List Std.U8) (relocs : List Reloc) (abi : EventABI X86St W)
    (runtime : Runtime W) (reds : RedsBackend X86St) (costs : Nat → Option Nat) (mabi : Abi)
    (prog : Prog) (tbl : AbiTable W) (sym : Callee → String) (scratch : Callee → List Nat) :
    Prop :=
  ∀ (c : Callee) off, RelocAtX86 relocs off (sym c) →
    ∀ (t : X86St) (ms1 : State W), t.pc = externPc off →
      ms1.outcome = .running → tbl.calleeAt prog ms1.func ms1.m.pc = some c →
      CallSiteOk Arch.x86 mabi prog (tbl.row c) c ms1 → X86RtEnter prog (scratch c) ms1 t →
      (∀ out v, X86Edge code relocs abi runtime reds costs ⟨t, ms1.proc.world⟩ out v →
        X86RtReturn mabi prog runtime tbl c ms1 out v) ∧
      (∀ value, ¬ abi.returnAt t value) ∧
      (∀ out final, EventFinal abi ⟨t, ms1.proc.world⟩ out final →
        ∃ last, MachEv.Ends Arch.x86 mabi prog tbl ms1 last final ∧
          eraseRuntimeEvents last = eraseRuntimeEvents out) ∧
      ((∃ out v, X86Edge code relocs abi runtime reds costs ⟨t, ms1.proc.world⟩ out v) ∨
        (∃ out final, EventFinal abi ⟨t, ms1.proc.world⟩ out final) ∨ abi.failStopAt t)

end BeamcProofs.Top
