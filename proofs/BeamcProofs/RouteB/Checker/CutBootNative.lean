import BeamcProofs.RouteB.Checker.CutBoot
import BeamcProofs.Top.NativeBootX86

/-!
# Rule 12 at the native x86-64 boot (BOOT-CTX-ARGS-REPR, BOOT-HEAP-TOP's `hyh`, G7)

`CutBoot.bootAt_cut_ctx` takes `BootCtxArgs` (argument `j ≥ |cArgs|` in the boot state's `ctx`
x-register word `j - |cArgs|`) beside `BootOk`, and `BootRegion.entry_regionFacts_heapReg` takes `hyh`
(`youngLo ≤ heapReg` at the boot state). This file derives both at the state the runtime enters
compiled code with on x86-64 (`Top.x86BootState`: G1's `BootEnteredCore` after the x-entry stub):

* `x86BootState_youngHp` — `hyh`: the x-entry writes only argument and scratch registers, so the heap register
  is G1's `heapV`, and `BootEnteredCore.youngHp` is `youngLo ≤ heapV` (`BootRegion.boot_youngHp`).
* `x86BootState_bootCtxArgs` — `BootCtxArgs`: every argument of the boot is in an argument register
  when the call has at most `|cArgs|` arguments, so no argument has a `ctx`-word location. That
  bound is the native boot's own premise (`exports` of `Top.General.nativeMachEvConcl_x86_of`,
  `hfit` of `x86BootState_machBootAt`), which the certified build enforces: `check_narrow` refuses
  every function with more than 6 parameters (SCOPE_REJECT NARROW item (2)).

`x86BootState` is the stub's whole post-state, shift included (`xentryOutX86`, memory
`MachEv.xentryMem`, `Top.x86BootState_post`): for a call past `|cArgs|` arguments, argument
`j ≥ |cArgs|` is the shifted word at x register `j - |cArgs|` (`Top.x86BootState_argWord`), which
`BootCtxArgs` reads below `xRegs + |cArgs|`; this file states it for the calls the bound covers.
-/

namespace BeamcProofs.RouteB.Checker.CutBootNative

open BeamcProofs.Spec
open BeamcProofs.Sim.MachEv BeamcProofs.Sim.BootEntered
open BeamcProofs.Top
open BeamcProofs.RouteB.Checker.CutBoot

variable {W : Type}

/-- **`hyh` at the x86-64 boot** (BOOT-HEAP-TOP): `youngLo ≤ heapReg` at `x86BootState`, the premise
of `BootRegion.entry_regionFacts_heapReg` (`CutBoot.entryRegions_real` reads it off `Init`). -/
theorem x86BootState_youngHp {abi : Abi} {prog : Prog} {g : Nat} {literals : BeamcProofs.Sim.ConstArea}
    {args : List FullVal} {process : Process W} {x : BeamcProofs.Sim.X86St} {proc : Proc W}
    {lo top : BitVec 64}
    (core : BootEnteredCore Arch.x86 abi literals (x.r Arch.x86.ctxReg) (x.r Arch.x86.heapReg)
      (x.r Arch.x86.spReg) x.mem args process proc lo top) :
    (x86BootState abi prog g x proc lo top).proc.youngLo.toNat ≤
      ((x86BootState abi prog g x proc lo top).m.regs Arch.x86.heapReg).toNat := by
  rw [x86BootState_reg abi prog g x proc lo top (by decide) (by decide) (by decide)]
  exact core.youngHp

/-- **`BootCtxArgs` at any boot state of a call with at most `|cArgs|` arguments**: no argument
index reaches `|cArgs|`. -/
theorem bootCtxArgs_of_fits {arch : Arch} {abi : Abi} {prog : Prog} {s0 : State W}
    {fc : BeamcProofs.Sim.MachRel.FuncCert} {args : List FullVal}
    (hfit : args.length ≤ arch.cArgs.length) : BootCtxArgs arch abi prog s0 fc args := by
  intro j id v _ hj hv
  have : j < args.length := (List.getElem?_eq_some_iff.mp hv).1
  omega

/-- **`BootCtxArgs` from `BootOk`** (BOOT-ARGS-CTXWORDS): `BootOk.argsRepr` gives every argument
at its `argWord`, which past the argument registers is the `ctx` x-register word for the first
`xRegs` arguments there; so a call with at most `|cArgs| + xRegs` arguments has its `ctx`-word
arguments represented. -/
theorem bootCtxArgs_of_bootOk {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime W} {s0 : State W}
    {fc : BeamcProofs.Sim.MachRel.FuncCert} {process : Process W} {args : List FullVal}
    (boot : BeamcProofs.Sim.F0.BootOk arch abi prog runtime s0 fc process args)
    (hfit : args.length ≤ arch.cArgs.length + abi.xRegs) :
    BootCtxArgs arch abi prog s0 fc args := by
  intro j id v hid hj hv
  have hjl : j < args.length := (List.getElem?_eq_some_iff.mp hv).1
  obtain ⟨ty, hty, hrep⟩ := boot.argsRepr j id v hid hv
  refine ⟨ty, hty, ?_⟩
  have hn : arch.cArgs[j]? = none := List.getElem?_eq_none hj
  have hw : argWord arch abi s0 j = ctxWord abi s0 (.xReg (j - arch.cArgs.length)) := by
    simp only [argWord, hn]
    exact xWord_lt (by omega)
  rw [hw] at hrep
  exact hrep

/-- **`BootCtxArgs` at the x86-64 boot** (BOOT-CTX-ARGS-REPR): at `x86BootState`, for the native
boot's calls (`hfit`, the `exports` premise of `nativeMachEvConcl_x86_of`; NARROW (2)). -/
theorem x86BootState_bootCtxArgs {abi : Abi} {prog : Prog} {g : Nat} {x : BeamcProofs.Sim.X86St}
    {proc : Proc W} {lo top : BitVec 64} {fc : BeamcProofs.Sim.MachRel.FuncCert}
    {args : List FullVal} (hfit : args.length ≤ Arch.x86.cArgs.length) :
    BootCtxArgs Arch.x86 abi prog (x86BootState abi prog g x proc lo top) fc args :=
  bootCtxArgs_of_fits hfit

end BeamcProofs.RouteB.Checker.CutBootNative
