/-
# G7: closure-tail folding is a resumable hop

`LiftIndirect.foldClosureTails` turns selected `callFun … (.keep 0)` rows whose continuation only
forwards X0 into tail closure calls. The folded source refines the source resumably from every
state, for any source and any selection: the step bundle `match_folded_progress` holds on every
pair related by `States` (equal frames and processes, stacks equal up to erased forwarding frames),
every continuing folded step consumes at least one source step (so the rank is constant), and a
stuck folded step has a source run that gets stuck after zero or more steps.
-/
import BeamcProofs.Sim.BeamToSsa.LiftTailSource
import BeamcProofs.Opt.FullPassSound.All12.MatchStepHop
import BeamcProofs.Refine.SyncCommutes

namespace BeamcProofs.Sim.BeamToSsa.LiftTailSource

open Spec FullMachine
open BeamcProofs.Top (SafeFrom ResumableHop)

/-- **G7.** Closure-tail folding refines the source resumably from every safe state, for any
source and any selection. -/
theorem folded_resumableHop {World : Type} (runtime : Runtime World) (selected : Point → Bool)
    (source : LiftGuard.SourceProgram) (start : State World)
    (safe : SafeFrom (LiftGuard.sourceStep runtime source) start) :
    Nonempty (ResumableHop (LiftGuard.sourceStep runtime (LiftIndirect.foldClosureTails selected source))
      (LiftGuard.sourceStep runtime source) start start) := by
  have _ := safe
  exact ⟨Opt.FullPassSound.ResumableHop.ofMatchStep (States source) (fun _ _ => 0)
    (fun related => match_folded_step (runtime := runtime) (selected := selected) related)
    (by
      intro _ _ related _ _ executed
      have matched := match_folded_progress (runtime := runtime) (selected := selected) related
      rw [executed] at matched
      obtain ⟨n, trace, finish, path, same, pair⟩ := matched
      exact ⟨n + 1, trace, finish, path, pair, same, fun zero => by omega⟩)
    (by
      intro _ _ related stuck
      have matched := match_folded_progress (runtime := runtime) (selected := selected) related
      rw [stuck] at matched
      exact matched)
    (States.refl source start)⟩

/-- G7 with explicit `SyncStep` commutation (`Wall 1 A2`, Lead Option 1). -/
theorem folded_resumableHop_sync {World : Type} (runtime : Runtime World)
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    (selected : Point → Bool) (source : LiftGuard.SourceProgram) (start : State World) :
    Nonempty (BeamcProofs.Top.ResumableHopSync runtime commutes drainPrefix
      (LiftGuard.sourceStep runtime (LiftIndirect.foldClosureTails selected source))
      (LiftGuard.sourceStep runtime source) start start) :=
  ⟨{
    hop := Opt.FullPassSound.ResumableHop.ofMatchStep (States source) (fun _ _ => 0)
      (fun related => match_folded_step (runtime := runtime) (selected := selected) related)
      (by
        intro _ _ related _ _ executed
        have matched := match_folded_progress (runtime := runtime) (selected := selected) related
        rw [executed] at matched
        obtain ⟨n, trace, finish, path, same, pair⟩ := matched
        exact ⟨n + 1, trace, finish, path, pair, same, fun zero => by omega⟩)
      (by
        intro _ _ related stuck
        have matched := match_folded_progress (runtime := runtime) (selected := selected) related
        rw [stuck] at matched
        exact matched)
      (States.refl source start)
    sync := {
      pid_eq := by rintro _ _ h; exact congrArg Process.pid h.process.symm
      world_eq := by rintro _ _ h; exact congrArg Process.world h.process.symm
      drain := by
        rintro _ _ pending w' ⟨hf, hp, hs⟩ _
        exact ⟨hf, by simp [hp], hs⟩ } }⟩

end BeamcProofs.Sim.BeamToSsa.LiftTailSource
