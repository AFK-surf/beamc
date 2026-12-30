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

end BeamcProofs.Sim.BeamToSsa.LiftTailSource
