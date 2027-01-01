import BeamcProofs.Sim.RecvWaitPoll

/-!
# `RowSat` wrappers for `CallRt RecvWait` (`PR B` pure-Lean leaf)

Unpacks `MachEv.RowSat` at the `abiTable` row `.rt .RecvWait` (`resumes = .poll`,
`sem = .recvWait`, `ownsMailbox = true`) and forwards directly to `Sim/RecvWaitPoll.lean`:

* `rowSat_recvWait_extract`: extracts `res` (`.poll` resume facts), `pid`, `world`, and `holds`;
* `ahead_recvWait_of_rowSat`: non-zero / infinite wait (`Ahead.recvWait`, 3 outcomes);
* `ahead_recvWait_zero_of_rowSat`: zero duration (`Ahead.recvWait_zero`);
* `recvWait_infinite_of_rowSat`: infinite wait never returns `1` (`recvWait_infinite`).

This module is a pure leaf outside `Top.Headline`'s import closure (zero `closure_sha256` change,
zero Rust/Aeneas touch, leaves `ShapeOps.no_wait` / `cert.rs:3045` untouched).
-/

namespace BeamcProofs.RouteB.Checker.RecvWaitRow

open BeamcProofs.Spec BeamcProofs.Spec.FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.CertCheck.WorldAhead

variable {World : Type} {arch : Arch} {abi : Abi} {prog : Prog}
  {runtime : Runtime World} {signals : Runtime World → World → EntityId →
    List (Bool × FullVal) → Option FullVal → World → Prop}
  {row : AbiRow} {s s' : MachEv.State World} {tr : Trace}

/-- Unpack `RowSat` for a `.recvWait` row (`resumes = .poll`, `ownsMailbox = true`). -/
theorem rowSat_recvWait_extract
    (hres : row.resumes = .poll) (hsem : row.sem = .recvWait)
    (sat : RowSat arch abi prog runtime signals row s tr s') :
    (s'.m.pc = s.m.pc + 1 ∨ s'.m.pc = s.m.pc) ∧
      s'.func = s.func ∧
      s'.frames = s.frames ∧
      s'.entered = s.entered ∧
      s'.m.regs arch.spReg = s.m.regs arch.spReg ∧
      ∃ w₁, RowSem.holds arch abi prog runtime .recvWait s tr w₁ s' ∧
        s'.proc.world = w₁ ∧
        s'.proc.pid = s.proc.pid := by
  unfold RowSat at sat
  obtain ⟨res, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, holds, sig, pid, -⟩ := sat
  rw [hres] at res
  rw [hsem] at holds sig
  have hworld : s'.proc.world = w₁ := by
    simp [RowSem.ownsMailbox] at sig
    exact sig
  exact ⟨res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1, w₁, holds, hworld, pid.1⟩

/-- `RowSat` wrapper for `WorldAhead.Ahead.recvWait` (non-zero or infinite wait). -/
theorem ahead_recvWait_of_rowSat
    {σs : FullMachine.State World} {duration : Option Nat}
    (hres : row.resumes = .poll) (hsem : row.sem = .recvWait)
    (fa : runtime.FetchApart s.proc.pid prog.f0Adm)
    (ahead : Ahead runtime arch prog σs s)
    (sat : RowSat arch abi prog runtime signals row s tr s')
    (accepted : WaitsFor arch prog runtime s duration) (positive : duration ≠ some 0)
    (view : (heapView arch prog s).Le (heapView arch prog s')) :
    ∃ process, Ahead runtime arch prog { σs with process } s' ∧
      (runtime.waitIn σs.process duration = .blocked process ∧ tr = [.evYield] ∧ s'.m.pc = s.m.pc ∨
        runtime.waitIn σs.process duration = .timedOut process ∧ tr = [.evYield] ∧ s'.m.pc = s.m.pc + 1 ∧
          s'.m.regs arch.retReg = 1 ∨
        runtime.waitIn σs.process duration = .arrived process ∧ tr = [] ∧ s'.m.pc = s.m.pc + 1 ∧
          s'.m.regs arch.retReg = 0) := by
  obtain ⟨-, -, -, -, -, w₁, holds, hworld, hpid⟩ := rowSat_recvWait_extract hres hsem sat
  exact Ahead.recvWait fa ahead holds accepted positive hpid hworld view

/-- `RowSat` wrapper for `WorldAhead.Ahead.recvWait_zero` (`duration = some 0`). -/
theorem ahead_recvWait_zero_of_rowSat
    {σs : FullMachine.State World}
    (hres : row.resumes = .poll) (hsem : row.sem = .recvWait)
    (ahead : Ahead runtime arch prog σs s)
    (sat : RowSat arch abi prog runtime signals row s tr s')
    (accepted : WaitsFor arch prog runtime s (some 0))
    (view : (heapView arch prog s).Le (heapView arch prog s')) :
    Ahead runtime arch prog
        { σs with process := { σs.process with mailbox := σs.process.mailbox.reset } } s' ∧
      tr = [] ∧ s'.m.pc = s.m.pc + 1 ∧ s'.m.regs arch.retReg = 1 := by
  obtain ⟨-, -, -, -, -, w₁, holds, hworld, hpid⟩ := rowSat_recvWait_extract hres hsem sat
  exact Ahead.recvWait_zero ahead holds accepted hpid hworld view

/-- `RowSat` wrapper for `MachEv.recvWait_infinite` (`duration = none`). -/
theorem recvWait_infinite_of_rowSat
    (hres : row.resumes = .poll) (hsem : row.sem = .recvWait)
    (sat : RowSat arch abi prog runtime signals row s tr s')
    (forever : WaitsFor arch prog runtime s none) :
    s'.m.pc = s.m.pc ∨ s'.m.regs arch.retReg = 0 := by
  obtain ⟨-, -, -, -, -, _, holds, -, -⟩ := rowSat_recvWait_extract hres hsem sat
  exact recvWait_infinite holds forever

end BeamcProofs.RouteB.Checker.RecvWaitRow
