import BeamcProofs.RouteB.Checker.RunGuard

/-!
# The run's invariant position by position (K2, for LV's `MemRun`; x86-64)

`runInv` asks the walk's facts of every reachable state. `runInv_at` reads one run position by position: at position
`m` it asks `WalkMem` (where a `Store` goes, and the resolver's builtin) of the positions before `m` only, and
`writes_at` of position `m` too. So an induction that follows a run to `m`, and gets those facts there, may use
them for the step at `m` without a circle. `WalkFacts.pre` is not asked.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.RouteB.Checker.RunAt

open beamc_core BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.RouteB.Checker.CutGuardOf
open BeamcProofs.RouteB.Checker.RunFrames
open BeamcProofs.RouteB.Checker.RunInd
open BeamcProofs.RouteB.Checker.RunProbe
open BeamcProofs.RouteB.Checker.RunGuard

variable {World : Type} {prog : Prog} {tbl : AbiTable World} {dep : Nat → Nat → Bool}
  {fl : Nat → Nat → mach.Cond → Bool} {runtime : Runtime World}
  {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}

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

/-- **What the step at position `m` writes may be written**, from the walk's facts at the positions up to `m`. -/
theorem writes_at (cs : CodeStatic prog tbl dep fl) (tf : TblFacts tbl) (lf : LimFacts tbl)
    (pr : PackedRow tbl unpack exportOf) (entry : f < prog.funcs.length)
    (init : MachEv.Init Arch.x86 abiReal prog f (st 0)) (m : Nat)
    (steps : ∀ j < m, MachEvStep Arch.x86 abiReal prog tbl runtime (st j) (ev j) (st (j + 1)))
    (walk : ∀ j ≤ m, WalkMem prog tbl dep unpack (st j)) (run : (st m).outcome = .running) :
    StepWritesKeep Arch.x86 abiReal prog (st m) := by
  have R := runInv_at cs tf lf pr entry init m steps (fun j h => walk j (Nat.le_of_lt h)) run
  exact stepWritesKeep_of_walk cs R.frames R.ind R.probe (walk m (Nat.le_refl m)) R.mem.1.2 R.mem.2.1.2

end BeamcProofs.RouteB.Checker.RunAt
