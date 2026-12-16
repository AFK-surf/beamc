/-
**Runtime thunk classes on x86-64**: how compiled code enters a runtime thunk and what a return to
compiled code satisfies, one structure for every class. The compiler side (`enter`) is the call
sequence the encoder emits; the runtime side (`returns`) is `RT-COLLECT-CONTRACT` (`X86RtThunk` /
`RtCollectSem`, `RtCollect.lean`), nothing restated. Shared by the first hop (B4, `ThunkReturnX86`)
and the native model's thunk-entry clause (V5, `MarksRuntime` Q3), which keys on `enter`.

* `yieldClass`: `beamrt_yield_thunk`, entered from the call op of a `CallRt Yield`.
-/
import BeamcProofs.Sim.MachToIsa.RtCollect
import BeamcProofs.Opt.FullPassSound.Trace

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach MachEv
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)

variable {W : Type}

/-- A class of runtime thunk: its symbol, how compiled code enters it (`enter ms1 t`: the `MachEv`
state of the call op and the native state at the thunk entry) and what a return to compiled code
satisfies (`returns ms1 t out t'`: the native edge's output and the state it returns in). -/
structure ThunkClassX86 (W : Type) where
  sym : String
  enter : State W → X86St → Prop
  returns : State W → X86St → Trace → X86St → Prop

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
  returns ms1 t out t' := eraseInternalEvents out = [] ∧
    X86RtThunk (rtKept Arch.x86 mabi prog yieldRow ms1)
      (RtWritable Arch.x86 mabi prog yieldRow ms1) t t' ∧
    ∃ proc' tr, RtCollectSem Arch.x86 mabi prog runtime tbl.signals yieldRow ms1 tr
      { ms1 with m := x86GrowM ms1.m t', proc := proc' }

end BeamcProofs.Sim
