import BeamcProofs.Sim.MachEv

/-!
# What the second hop guarantees of a related `MachEv` state (owner K2)

`LandingVal`: at a top-level return with no pending exit, the returned word represents a value
in the state's own view, or is `THE_NON_VALUE` with an exception recorded in `ctx`. `GuardL`: the
call-site guard and `LandingVal`, the predicate the first hop's related states satisfy and the
second hop provides (`machSim_narrow_live` with `flight_landing`, G4-try).
-/

namespace BeamcProofs.Sim.MachEv

variable {W : Type}

/-- **A returned state's result is representable in its own view.** -/
def LandingVal (arch : Arch) (mabi : MachEv.Abi) (prog : Prog) (s : State W) : Prop :=
  ∀ w, s.outcome = .returned w → s.proc.pendingExit = none →
    (w ≠ theNonValue → ∃ v, FullRepr (heapView arch prog s) w v) ∧
    (w = theNonValue → ctxWord mabi s .excClass ≠ 0 → ∃ e, ExcOf arch mabi prog s e)

/-- **What the second hop guarantees of each related `MachEv` state**: the call-site guard and,
at a top-level return, a representable result (`LandingVal`; both from the second hop's
relation, `machSim_narrow`: a returned state's flight ends with `Ends`, whose `FullRepr` /
`ExcOf` it built). -/
def GuardL (arch : Arch) (mabi : MachEv.Abi) (prog : Prog) (tbl : AbiTable W) (s : State W) : Prop :=
  Guard arch mabi prog tbl s ∧ LandingVal arch mabi prog s

end BeamcProofs.Sim.MachEv
