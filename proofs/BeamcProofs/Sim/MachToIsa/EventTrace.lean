/- Event-producing ABI boundaries over an instruction-level execution. -/
import BeamcProofs.Spec.FullRuntime
import BeamcProofs.Sim.MachToIsa.RedsBackend

namespace BeamcProofs.Sim

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (LTS QuietRun ReductionCertificate)

/-- The code address identifies the defining module of a helper call. The
argument list, imported atom ids and result are carried by the runtime ABI. -/
structure BifCall where
  modAtom : Nat
  funAtom : Nat
  args : List FullVal

/-- How the environment or a resource ends a process (ENV-END): no payload, the reason the
runtime records is not in the conclusion (v4 P2-1). -/
inductive EnvEnd
  /-- The stack reservation cannot fit the frame at a grow call (R-GROW, STACK-EXIT). -/
  | stackExhausted
  /-- An exit signal the runtime fetched for this process ends it (R-RT-FETCH, ENV-END v4). -/
  | killed
  deriving DecidableEq

structure EventABI (S World : Type) where
  definingModule : S → Nat
  bifAt : S → Option BifCall
  resumeBif : S → BifOutcome → S → Prop
  gcAt : S → Nat → S → Prop
  exitAt : S → Exception → Prop
  returnAt : S → FullVal → Prop
  otherEvent : S → Event → World → World → S → Prop
  /-- States at which the runtime ends the whole instance (fail-stop): resource exhaustion
  (`fatal::out_of_memory`) or a runtime invariant violation (`fatal::collection_short`, an
  `abort`), a legal `erlang:halt/2` (FAILSTOP-HALT), or in a certified image the BIF gate
  (`fatal::gated`, `_exit(78)`, R-RT-BIF-GATE): a builtin outside `ADMITTED`, `load_nif` of a library
  beamrt does not carry, a call of a `gated_nif` stub, an on-load control name, an `on_load` hook at
  startup. It is not a final state: the run stops there with the events emitted so far, as OTP
  stops the node. Nothing here enforces that the instance really ends there or that no edge leaves
  such a state: that `failStopAt` marks exactly the runtime's fail-stop exits is trusted
  (`META-RT`); its open parts are the `FAILSTOP-*` rows of `top-obligations.sh`. -/
  failStopAt : S → Prop
  /-- **ENV-END.** States at which the environment or a resource ends **this process** (not the
  program; the instance runs on), read with the world the state is reached in. Like `failStopAt`,
  a run may stop there with the events emitted so far, and the theorem says nothing after it; the
  source has no such end. Two kinds (`EnvEnd`):
  * `stackExhausted` (STACK-EXIT, requester's ruling 12-14 15:13, R-GROW): at a call to the
    stack-growth thunk whose reservation cannot fit the frame, beamrt ends the process with
    `system_limit` (`exports.rs` `stack_exhausted`). Only at a relocated call to the grow thunk
    (`MarksRuntime` Q5 `EnvEndScope`); that it holds only where the reservation cannot fit the
    frame (`MachEv.StackExit`) is trusted in THUNK-RETURN's grow clause, whose progress gives the
    other half (K2).
  * `killed` (ENV-END v4, R-RT-FETCH): at a runtime call whose row may exit (`mayExitSym`)
    while an exit signal OTP kills on has reached this process (`Runtime.pendingExit w`, read off
    the process's own world: pending, or delivered by a fetch the call makes, queued at its entry or
    arriving while the process is suspended in it): beamrt ends the process
    (`exit_helper`). Both are necessary conditions read off the image and the oracle
    (`EnvEndScope`); that the runtime really ends the process at a marked state is THUNK-RETURN's
    exit clause. Every observable event emitted before it, including those between the fetch and
    the end, stays in `prefixes`: a prefix of a source run's trace, in the same order.
  Neither kind is an `exitAt` (the model must not mark a kill or an exhaustion as `exitAt`) nor a
  `failStopAt` (`META-RT`). Default: never. -/
  envEndAt : S → World → EnvEnd → Prop := fun _ _ _ => False

structure EventState (S World : Type) where
  cpu : S
  world : World

/-- Architectural steps stay inside the code section. Runtime steps describe
the effect of leaving that section through an ABI boundary and resuming. -/
inductive EventEdge (I : LTS) (abi : EventABI I.St World) (runtime : Runtime World)
    (reds : RedsBackend I.St) (costs : Nat → Option Nat) :
    EventState I.St World → Trace → EventState I.St World → Prop where
  | instruction {s t world} :
      costs (reds.pc s) = none → I.step s none t →
      EventEdge I abi runtime reds costs ⟨s, world⟩ [] ⟨t, world⟩
  | reduction {s t world cost taken} :
      costs (reds.pc s) = some cost → reds.check s cost taken t →
      EventEdge I abi runtime reds costs ⟨s, world⟩ (yieldTrace taken) ⟨t, world⟩
  /-- A runtime BIF call, through the one door `Runtime.bifStep`: a pure MFA (`pureOutcome`) emits no
  event and leaves the world unchanged, any other emits its `evBif`. -/
  | bif {s t world next call outcome trace} :
      abi.bifAt s = some call →
      runtime.bifStep world (abi.definingModule s) call.modAtom call.funAtom call.args =
        (outcome, next, trace) →
      abi.resumeBif s outcome t →
      EventEdge I abi runtime reds costs ⟨s, world⟩ trace ⟨t, next⟩
  | gc {s t world words} :
      abi.gcAt s words t →
      EventEdge I abi runtime reds costs ⟨s, world⟩ [.evGcSafepoint words] ⟨t, world⟩
  | observable {s t world next event} :
      (match event with
        | .evApply .. | .evFunCall .. | .evSend .. | .evRecv .. => True
        | _ => False) →
      abi.otherEvent s event world next t →
      EventEdge I abi runtime reds costs ⟨s, world⟩ [event] ⟨t, next⟩

/-- **A native edge that emits nothing keeps the world**: only a runtime call that is an event moves
it. -/
theorem EventEdge.world_of_silent {World : Type} {I : LTS} {abi : EventABI I.St World}
    {runtime : Runtime World} {reds : RedsBackend I.St} {costs : Nat → Option Nat}
    {s t : EventState I.St World} (h : EventEdge I abi runtime reds costs s [] t) :
    t.world = s.world := by
  generalize hx : ([] : Trace) = out at h
  cases h with
  | instruction _ _ => rfl
  | reduction _ _ => rfl
  | @«bif» s t world next call outcome trace _ step _ =>
    subst hx
    simp only [Runtime.bifStep] at step
    split at step
    · simp only [Prod.mk.injEq] at step
      exact step.2.1.symm
    · simp only [Prod.mk.injEq] at step
      exact absurd step.2.2 (by simp)
  | gc _ => cases hx
  | observable _ _ => cases hx

/-- A native end: the return or the exit the ABI marks, in a world where the process is not killed
there. At the boot landing beamrt takes a fetched exit signal over the returned value
(`exit_reason_at_exit`): that process ends by `envEndAt .killed`, which no source run has to match
(`SCOPE-LANDING-PENDING`); `NativeRefines.progress` covers it. -/
inductive EventFinal (abi : EventABI S World) : EventState S World → Trace → Final → Prop where
  | exited {s exception} : abi.exitAt s.cpu exception → ¬ abi.envEndAt s.cpu s.world .killed →
      EventFinal abi s [.evExit exception] (.exited exception)
  | returned {s value} : abi.returnAt s.cpu value → ¬ abi.envEndAt s.cpu s.world .killed →
      EventFinal abi s [.evReturn value] (.returned value)

/-- A decoded native path can emit several runtime observations over one
source effect group. -/
inductive EventPath (edge : S → Trace → S → Prop) : S → Trace → S → Prop where
  | refl (s) : EventPath edge s [] s
  | step {s mid t first rest} : edge s first mid → EventPath edge mid rest t →
      EventPath edge s (first ++ rest) t

theorem EventPath.trans {edge : S → Trace → S → Prop} {s t u a b}
    (first : EventPath edge s a t) (rest : EventPath edge t b u) :
    EventPath edge s (a ++ b) u := by
  induction first with
  | refl => exact rest
  | step h _ ih => simpa only [List.append_assoc] using EventPath.step h (ih rest)

/-- Caller-sensitive identities are built before calling the oracle, from
the defining module at the call address on either architecture. -/
theorem native_load_nif_event {I : LTS} {abi : EventABI I.St World} {runtime : Runtime World}
    {reds : RedsBackend I.St} {costs : Nat → Option Nat} {s t world path info}
    (named : runtime.atomNames[runtime.atoms.loadNif]? = some "load_nif")
    (atPC : abi.bifAt s = some ⟨runtime.atoms.erlang, runtime.atoms.loadNif, [path, info]⟩)
    (resume : abi.resumeBif s
      (runtime.invokeBif world ⟨some (abi.definingModule s), runtime.atoms.erlang,
        runtime.atoms.loadNif, [path, info]⟩).1 t) :
    let reply := runtime.invokeBif world ⟨some (abi.definingModule s), runtime.atoms.erlang,
      runtime.atoms.loadNif, [path, info]⟩
    EventEdge I abi runtime reds costs ⟨s, world⟩
      [.evBif (some (abi.definingModule s)) runtime.atoms.erlang runtime.atoms.loadNif
        [path, info] reply.1] ⟨t, reply.2⟩ := by
  have request : BifRequest.at runtime.atoms (abi.definingModule s) runtime.atoms.erlang
      runtime.atoms.loadNif [path, info] =
      ⟨some (abi.definingModule s), runtime.atoms.erlang, runtime.atoms.loadNif, [path, info]⟩ := by
    simp [BifRequest.at]
  have notPure : pureOutcome runtime.atomNames runtime.atoms.erlang runtime.atoms.loadNif [path, info] = none :=
    pureOutcome_eq_none (pureBif_load_nif named) (pureArith_load_nif named)
      (pureTyped_load_nif named)
  dsimp only
  refine EventEdge.bif atPC ?_ resume
  simp only [Runtime.bifStep, notPure, request]
  rfl

/-- The full trace labels scheduler transfers with the same yield event used
by the source while retaining the decoded cost proof. -/
inductive EventReductionRun (reds : RedsBackend S) (costs : Nat → Option Nat) :
    Nat → S → Trace → S → Prop where
  | nil (s) : EventReductionRun reds costs 0 s [] s
  | cons {s mid t n taken tr} : RedsStep reds costs s (redsEvent taken) mid →
      EventReductionRun reds costs n mid tr t →
      EventReductionRun reds costs (n + 1) s (yieldTrace taken ++ tr) t

theorem EventReductionRun.quiet {reds : RedsBackend S} {costs n s tr t}
    (run : EventReductionRun reds costs n s tr t) (noYield : Event.evYield ∉ tr) :
    QuietRun (reds.machine costs) n s t := by
  induction run with
  | nil => exact .zero _
  | @cons s mid t n taken tr step _ ih =>
    have hn : Event.evYield ∉ tr := fun h => noYield (List.mem_append_right _ h)
    cases taken with
    | false => exact .succ step (ih hn)
    | true => exact (noYield (by simp [yieldTrace])).elim

theorem EventReductionRun.bounded {reds : RedsBackend S} {costs n s tr t R}
    (run : EventReductionRun reds costs n s tr t) (noYield : Event.evYield ∉ tr)
    (positive : ∀ p c, costs p = some c → 1 ≤ c)
    (cert : ReductionCertificate (reds.machine costs) R) :
    n ≤ redsNat (reds.counter s) * (R + 1) + R :=
  reds.quiet_bound costs positive R cert n s t (run.quiet noYield)

end BeamcProofs.Sim
