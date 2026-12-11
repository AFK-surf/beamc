/-
# The first-hop relation at boot (`isaMachEvRel_boot`, F0-BOOT G2)

From G1 (`BootEnteredCore`, the state beamrt enters an export with: `Sim/MachToIsa/BootEntered.lean`)
on an ISA state `x` whose pc is op 0 of function `g` and whose return word is the program's
`entryRet`, the `MachEv` boot state `bootState prog g …` satisfies `MachEv.Init` and the first-hop
relation (`IsaMachEvRelX86` / `IsaMachEvRelA64`, `Sim/MachToIsa/IsaMachEvRel.lean`) with `x`.

The image's entry is the function's x-entry stub (`encode/x86_64.rs:1474-1507`), not op 0: the
caller applies these lemmas to the state after the stub (B4's `xentryPost`), on which G1 still
holds (the stub writes only argument registers, `encode_xentry`), with the pc at op 0.

The boot frame is not in `frames` (`Init`: `frames = []`); its return word is `MachEv`'s own
`raOf = prog.entryRet` (`Init`), read through `RegsRel*` (memory word at SP on x86-64, `x30` on
AArch64), so `ret` / `retTop` / `retSaved` hold vacuously.
-/
import BeamcProofs.Sim.MachToIsa.BootEntered
import BeamcProofs.Sim.MachToIsa.IsaMachEvRel

namespace BeamcProofs.Sim.BootEntered

open BeamcProofs.Spec BeamcProofs.Sim.MachEv

variable {W : Type}

/-- The `MachEv` boot state of function `g`: the raw registers and memory, op 0, no frame, the
function's constants. -/
def bootState (prog : Prog) (g : Nat) (regs : Nat → BitVec 64) (mem : Memory) (proc : Proc W)
    (stackLo stackTop : BitVec 64) : State W where
  m := { pc := 0, regs := regs, flags := none, mem := mem, env := prog.consts g }
  func := g
  frames := []
  outcome := .running
  stackTop := stackTop
  stackLo := stackLo
  entered := false
  proc := proc

/-- **`isaMachEvRel_boot` on x86-64.** -/
theorem isaMachEvRel_boot_x86 {abi : Abi} {prog : Prog} {literals : Mem} {args : List FullVal}
    {process : Process W} {proc : Proc W} {stackLo stackTop : BitVec 64} {g : Nat} {x : X86St}
    (ret : x.mem.read64 (x.r 4) = prog.entryRet)
    (pc : x.pc = opAddrOf prog g 0)
    (core : BootEnteredCore Arch.x86 abi literals (x.r Arch.x86.ctxReg) (x.r Arch.x86.heapReg)
      (x.r Arch.x86.spReg) x.mem args process proc stackLo stackTop) :
    Init Arch.x86 abi prog g (bootState prog g x.r x.mem proc stackLo stackTop) ∧
      IsaMachEvRelX86 abi prog (bootState prog g x.r x.mem proc stackLo stackTop) x := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, ret, rfl, core.ctx, core.noExit, core.lo, core.spLo, core.spHi,
    core.align, core.limitLo, core.limitHi, core.sep⟩, ?_⟩
  exact
    { match_ := ⟨pc, RegsRelX86Core.mk (fun _ _ => rfl) (fun _ _ h => (nomatch h)) rfl
        (fun _ h => (nomatch h)) (fun _ h => (nomatch h))⟩
      ctx := core.ctx
      stackLo := core.spLo
      stackTop := Nat.le_trans (Nat.le_add_right _ _) core.spHi
      sep := core.sep
      ret := fun _ h => by simp [bootState] at h }

/-- **`isaMachEvRel_boot` on AArch64**: at a boundary (no pending fused move); `flagless` is the
program's AArch64 flag configuration (`RegsRel`'s `flagless`, a fact of `prog.consts g`). -/
theorem isaMachEvRel_boot_a64 {abi : Abi} {prog : Prog} {literals : Mem} {args : List FullVal}
    {process : Process W} {proc : Proc W} {stackLo stackTop : BitVec 64} {g : Nat} {x : A64St}
    (ret : x.x 30 = prog.entryRet)
    (pc : x.pc = opAddrOf prog g 0)
    (flagless : (prog.consts g).logicFlags = false ∧ (prog.consts g).shiftFlags = false)
    (core : BootEnteredCore Arch.a64 abi literals (a64Regs x Arch.a64.ctxReg)
      (a64Regs x Arch.a64.heapReg) (a64Regs x Arch.a64.spReg) x.mem args process proc
      stackLo stackTop) :
    Init Arch.a64 abi prog g (bootState prog g (a64Regs x) x.mem proc stackLo stackTop) ∧
      IsaMachEvRelA64 abi prog (fun _ => none)
        (bootState prog g (a64Regs x) x.mem proc stackLo stackTop) x := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, ret, rfl, core.ctx, core.noExit, core.lo, core.spLo, core.spHi,
    core.align, core.limitLo, core.limitHi, core.sep⟩, ?_⟩
  exact
    { match_ := ⟨pc, RegsRelCore.mk
        (fun r hr => by
          show x.x r = a64Regs x r
          unfold a64Regs
          rw [if_neg (by rcases hr with ⟨h, _, _⟩ | ⟨h, _⟩ <;> omega)])
        (fun _ _ h => (nomatch h)) (by simp [bootState, a64Regs, Arch.a64]) rfl
        (fun _ h => (nomatch h)) (fun _ h => (nomatch h)) rfl flagless⟩
      ctx := core.ctx
      stackLo := core.spLo
      stackTop := Nat.le_trans (Nat.le_add_right _ _) core.spHi
      sep := core.sep
      retTop := fun _ _ h => by simp [bootState] at h
      retSaved := fun _ _ h => by simp [bootState] at h }

end BeamcProofs.Sim.BootEntered
