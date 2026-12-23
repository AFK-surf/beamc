import BeamcProofs.CertCheck.LimitKept
import BeamcProofs.RouteB.Checker.RunGuard

/-!
# The heap limit along a run from boot (K2, for HOP-OF-MACH's `HopRun.lim`; x86-64)

`limit_kept` asks three facts of the state it steps from: SP is no higher than `stackTop`, the `ctx` words lie outside
the stack (`CtxApart`), and the overflow buffer's place (`XExtraSep`). All three are parts of `RunInv`.

`runInv_at` and `limit_at` read a run position by position: at position `m` they ask the walk's facts (`WalkMem`) of
the positions before `m` only. So an induction that proves those facts along the same run, and uses the heap limit
to go one step further, may use them without a circle. `WalkFacts.pre` is not asked.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.RouteB.Checker.RunLimit

open beamc_core BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.CertCheck.LimitKept (limit_kept)
open BeamcProofs.RouteB.Checker.CutGuardOf
open BeamcProofs.RouteB.Checker.RunFrames
open BeamcProofs.RouteB.Checker.RunInd
open BeamcProofs.RouteB.Checker.RunProbe
open BeamcProofs.RouteB.Checker.RunGuard

variable {World : Type} {prog : Prog} {tbl : AbiTable World} {dep : Nat → Nat → Bool}
  {fl : Nat → Nat → mach.Cond → Bool} {runtime : Runtime World}
  {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}

/-- **A step off the runtime calls keeps the heap limit**, from a state with the run's invariant. -/
theorem limit_of_runInv {s s' : MachEv.State World} {tr : Trace} (R : RunInv prog tbl dep fl s)
    (step : MachEvStep Arch.x86 abiReal prog tbl runtime s tr s') (hc : tbl.calleeAt prog s.func s.m.pc = none) :
    ctxWord abiReal s' .heapLimit = ctxWord abiReal s .heapLimit := by
  have top := R.frames.chain.top
  have ge : (s.m.regs Arch.x86.spReg).toNat ≤ entrySlot prog dep s := by unfold entrySlot; omega
  exact limit_kept step hc (by omega) R.frames.ctxOut R.mem.2.2

variable {f : Nat} {st : Nat → MachEv.State World} {ev : Nat → Trace}

/-- **The run's invariant at position `m`**, from the walk's facts at the positions before it. -/
theorem runInv_at (cs : CodeStatic prog tbl dep fl) (tf : TblFacts tbl) (lf : LimFacts tbl)
    (pr : PackedRow tbl unpack exportOf) (entry : f < prog.funcs.length)
    (init : MachEv.Init Arch.x86 abiReal prog f (st 0)) : ∀ m,
    (∀ j < m, MachEvStep Arch.x86 abiReal prog tbl runtime (st j) (ev j) (st (j + 1))) →
    (∀ j < m, WalkMem prog tbl dep unpack (st j)) → (st m).outcome = .running → RunInv prog tbl dep fl (st m)
  | 0, _, _, _ => .init cs entry init
  | m + 1, steps, walk, run => by
    have s := steps m (Nat.lt_succ_self m)
    have R := runInv_at cs tf lf pr entry init m (fun j h => steps j (by omega)) (fun j h => walk j (by omega))
      (running_of_step s)
    exact R.step cs tf lf pr (walk m (Nat.lt_succ_self m)) s run

/-- **The heap limit at position `m` of a run**, off the runtime calls (`HopRun.lim`). -/
theorem limit_at (cs : CodeStatic prog tbl dep fl) (tf : TblFacts tbl) (lf : LimFacts tbl)
    (pr : PackedRow tbl unpack exportOf) (entry : f < prog.funcs.length)
    (init : MachEv.Init Arch.x86 abiReal prog f (st 0)) (m : Nat)
    (steps : ∀ j ≤ m, MachEvStep Arch.x86 abiReal prog tbl runtime (st j) (ev j) (st (j + 1)))
    (walk : ∀ j < m, WalkMem prog tbl dep unpack (st j))
    (hc : tbl.calleeAt prog (st m).func (st m).m.pc = none) :
    ctxWord abiReal (st (m + 1)) .heapLimit = ctxWord abiReal (st m) .heapLimit :=
  limit_of_runInv (runInv_at cs tf lf pr entry init m (fun j h => steps j (by omega)) walk
    (running_of_step (steps m (Nat.le_refl m)))) (steps m (Nat.le_refl m)) hc

end BeamcProofs.RouteB.Checker.RunLimit
