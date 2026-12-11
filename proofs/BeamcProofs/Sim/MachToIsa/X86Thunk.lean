/-
**Runtime thunks in the first hop on x86-64 (B4)**: the native model at a thunk entry, and the
`CallRt Yield` block.

* `ThunkClassX86` / `ThunkReturnX86` (B4 local form of `NativeModel.ThunkReturn`, wording by V5,
  lead's ruling 12-11 05:10): outside the text `CodeQuietX86` says nothing, so at the entry of a
  runtime thunk (`externPc` of a relocation to the class's symbol) the model's edges are the
  runtime contract's returns and it never returns from the instance there; ending there is the
  runtime terminating the process (`EventFinal.exited`). One structure for every class: a class
  names its symbol, how a compiled call enters it (compiler side) and what a return satisfies
  (runtime side: `X86RtThunk` / `RtCollectSem` of `RT-COLLECT-CONTRACT`, nothing restated).
* `yieldClass`: `beamrt_yield_thunk`, entered by `call stub; stub: mov rdi, r15; jmp thunk` at a
  `MovRR rdi, r15` + `CallRt Yield` pair.
* `YieldKillEnd` (OPEN, scoreboard, not TCB): the process terminated at the yield thunk ends the
  `MachEv` run. `MachEv.Ends` has no such end yet (`MachEv.lean:865-867`, Front C's
  `exitedDuring`); it closes with that constructor.
* `yield_plan`: the yield block: the call and the stub's two instructions are the lane, the thunk
  entry the exit; each return is `x86_yield_machEv`'s two edges, each termination `YieldKillEnd`.
-/
import BeamcProofs.Sim.MachToIsa.X86RunPlan
import BeamcProofs.Sim.MachToIsa.X86YieldMachEv

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach MachEv
open BeamcProofs.Top (Lane BlockExit RelSeg)
open BeamcProofs.Opt.FullPassSound (eraseRuntimeEvents)

variable {W : Type}

/-- A class of runtime thunk: its symbol, how compiled code enters it (`enter ms1 t`: the `MachEv`
state of the call op and the native state at the thunk entry) and what a return to compiled code
satisfies (`returns ms1 t out t'`: the native edge's output and the state it returns in). -/
structure ThunkClassX86 (W : Type) where
  sym : String
  enter : State W → X86St → Prop
  returns : State W → X86St → Trace → X86St → Prop

variable (code : List Std.U8) (relocs : List Reloc) (abi : EventABI X86St W)
  (runtime : Runtime W) (reds : RedsBackend X86St) (costs : Nat → Option Nat) in
/-- **The native model at a thunk entry** (B4 local form of `NativeModel.ThunkReturn`): every
edge from an entered thunk is a return its class allows, and the model never returns from the
instance there (so an end there is `EventFinal.exited`: the runtime terminated the process). -/
def ThunkReturnX86 (cls : ThunkClassX86 W) : Prop :=
  ∀ off, RelocAtX86 relocs off cls.sym → ∀ (t : X86St) (world : W) (ms1 : State W),
    t.pc = externPc off → cls.enter ms1 t →
    (∀ out v, X86Edge code relocs abi runtime reds costs ⟨t, world⟩ out v →
      cls.returns ms1 t out v.cpu) ∧
    ∀ value, ¬ abi.returnAt t value

/-- The yield row. -/
abbrev yieldRow : AbiRow := osBodyRow true true [] (fun _ => 0) .yield

/-- **The yield thunk class**: entered from the call op `ms1` of a `CallRt Yield` by `call`
(RSP − 8, the return address stored there, the other registers as `ms1`); a return is
`RT-COLLECT-CONTRACT` (I) and (II) for the yield row, with runtime events only. -/
def yieldClass (mabi : Abi) (prog : Prog) (runtime : Runtime W) (tbl : AbiTable W) :
    ThunkClassX86 W where
  sym := "beamrt_yield_thunk"
  enter ms1 t := ms1.outcome = .running ∧
    tbl.calleeAt prog ms1.func ms1.m.pc = some (.rt .Yield) ∧
    (∀ r, r < 16 → r ≠ 4 → t.r r = ms1.m.regs r) ∧ t.r 4 = ms1.m.regs 4 - 8
  returns ms1 t out t' := eraseRuntimeEvents out = [] ∧
    X86RtThunk (rtKept Arch.x86 mabi prog yieldRow ms1)
      (RtWritable Arch.x86 mabi prog yieldRow ms1) t t' ∧
    ∃ proc' tr, RtCollectSem Arch.x86 mabi prog runtime tbl.signals yieldRow ms1 tr
      { ms1 with m := x86GrowM ms1.m t', proc := proc' }

variable (code : List Std.U8) (relocs : List Reloc) (abi : EventABI X86St W)
  (runtime : Runtime W) (reds : RedsBackend X86St) (costs : Nat → Option Nat) (mabi : Abi)
  (prog : Prog) (tbl : AbiTable W) in
/-- **OPEN (`YieldKillEnd`, scoreboard, not TCB)**: the runtime terminating the process at the
yield thunk entered from the call op `ms1` ends the `MachEv` run there with the same exit. Closed by
Front C's `MachEv.Ends` constructor for exits during a runtime call. -/
def YieldKillEnd : Prop :=
  ∀ (ms1 : State W) (t : X86St) (e : Exception), (yieldClass mabi prog runtime tbl).enter ms1 t →
    abi.exitAt t e →
    ∃ k before m' last, RelSeg (MachEvStep Arch.x86 mabi prog tbl runtime) ms1 k before m' ∧
      MachEv.Ends Arch.x86 mabi prog tbl m' last (.exited e) ∧
      eraseRuntimeEvents (before ++ last) = eraseRuntimeEvents [.evExit e]

end BeamcProofs.Sim
