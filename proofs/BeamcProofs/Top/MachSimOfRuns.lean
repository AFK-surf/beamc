import BeamcProofs.Refine.HopOfRuns
import BeamcProofs.Top.ComposeX86Narrow

/-!
# `MachSimAtBoot` from facts about each run (HOP-OF-RUNS at the cut hop; G7)

`ComposeX86.MachSimAtBoot` is `HopOfRuns`' conclusion at `MachEvStep` / `Ends`, the resumed lowered
step, any guard and `MidStop`: so the bridge COMPOSE-CUT-TRACE owes `RunFacts` at every boot, and
nothing about one relation for all runs.
-/

namespace BeamcProofs.Top.ComposeX86

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top BeamcProofs.Top.General
open BeamcProofs.Sim.F0 (MidStop)
open BeamcProofs.Opt.FullPassSound (StepFn)

variable {World : Type}

/-- Resuming a blocked run does not hide a stuck state. -/
theorem stuck_of_resumeStep {S : Type} {step : StepFn S} {s : S}
    (h : resumeStep step s = .stuck) : step s = .stuck := by
  unfold resumeStep at h
  cases e : step s <;> rw [e] at h <;> first | rfl | cases h

/-- **The hop from one start** (`HopFrom`), from the runs of that start. -/
theorem hopFrom_of_runs {i : MachEvInst} {guard : MachEv.State World → Prop} {runtime : Runtime World}
    {lowered : FullSsa.Program} {s0 : MachEv.State World} {σ0 : FullMachine.State World}
    (runs : RunFacts (MachEvStep i.arch i.abi i.prog (i.tbl World) runtime) (Ends i.arch i.abi i.prog (i.tbl World))
      (resumeStep (FullSsa.step runtime lowered)) guard (MidStop i.arch i.abi i.prog (i.tbl World)) s0 σ0) :
    HopFrom i guard runtime lowered s0 σ0 := by
  obtain ⟨hop, h0, hg, hd⟩ := hopOfRuns _ _ _ _ _ _ _ runs
  refine ⟨hop, h0, hg, fun r h1 h2 h3 => ?_⟩
  obtain ⟨k, tr, m', p, s⟩ := hd r h1 h2 h3
  exact ⟨k, tr, m', p.toSegment, stuck_of_resumeStep s⟩

/-- **`MachSimAtBootOf` from the runs**: `RunFacts` at every boot split point of a process in `Pr`, for the
source's safe entry. -/
theorem machSimAtBoot_of_runs {i : MachEvInst} {guard : MachEv.State World → Prop} {st : Stages}
    {runtime : Runtime World} {lowered : FullSsa.Program} {Pr : Process World → Prop}
    (runs : ∀ call (process : Process World) s0, MachBoot i st call process s0 → Pr process → ∀ point,
      call.entry lowered = some point → runtime.ArrivalsOk i.prog.f0Adm →
      SafeFrom (FullSsa.step runtime lowered) (State.initial point process call.args) →
      RunFacts (MachEvStep i.arch i.abi i.prog (i.tbl World) runtime)
        (Ends i.arch i.abi i.prog (i.tbl World)) (resumeStep (FullSsa.step runtime lowered))
        guard (MidStop i.arch i.abi i.prog (i.tbl World)) s0
        (State.initial point process call.args)) :
    MachSimAtBootOf i guard st runtime lowered Pr :=
  fun call process s0 boot pr point entered one safe =>
    hopFrom_of_runs (runs call process s0 boot pr point entered one safe)

end BeamcProofs.Top.ComposeX86
